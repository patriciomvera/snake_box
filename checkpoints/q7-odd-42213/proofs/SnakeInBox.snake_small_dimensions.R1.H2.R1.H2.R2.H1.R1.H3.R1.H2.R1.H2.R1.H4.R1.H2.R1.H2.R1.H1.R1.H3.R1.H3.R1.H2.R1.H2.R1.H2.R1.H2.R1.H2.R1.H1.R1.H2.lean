import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 16040845519) (lf 8523800679)) (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 136903762043093) (lf 3490055)) (node (lf 87421711769747) (lf 69823350956087) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 1368227) (lf 118211393151111) (lf 2056427) (lf 136349106503696))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 14027432081) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 15772319828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711606441) (lf 14967087323) (lf 3227941)) (node (lf 8117414157133615939724) (lf 1581121) (lf 12986944728738600452128) (lf 3277149)) (node (lf 6641602578041397330052) (lf 114912455614601) (lf 13503584176538449985582) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 116560447045686) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 14698569875) (lf 139104999932092)) (node (node (lf 696373) (lf 15033417824) (lf 696373) (lf 696373)) (lf 16845873339) (lf 68725718556701) (lf 3178801)) (node (lf 8191210140627843072142) (lf 1728707) (lf 1892579) (lf 3244399)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 958547) (lf 136350046027806))) (node (node (node (lf 110512261111943) (lf 15772155968) (lf 110512261111943) (lf 110512261111943)) (lf 3959873587) (lf 12617996332616565440534) (lf 8389599297)) (node (lf 100615985488019) (lf 103916399665309) (lf 121510330736797) (lf 3211583)) (node (lf 106113677910173) (lf 1630279) (lf 1108016365720846502) (lf 3391869)) (node (lf 876589) (lf 14832738501) (lf 2056403) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 1712209) (lf 7986798647)) (node (node (lf 113811198713999) (lf 1597566) (lf 113811198713999) (lf 113811198713999)) (lf 11437512780695877238806) (lf 123709622493385) (lf 3277077)) (node (lf 120407194820755) (lf 69823216672815) (lf 123710025162911) (lf 3211601)) (node (lf 29140078370853) (lf 8486466154191170060422) (lf 1941709) (lf 10469269532))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 15101206673) (lf 16980599003)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 16711688361) (lf 14967070931) (lf 3211559)) (node (lf 52231030448159) (lf 12953575601) (lf 123709890961617) (lf 3318163)) (node (lf 30239321546759) (lf 7969930299079227113608) (lf 131407143362735) (lf 10470015004))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 12544308438262509879364) (lf 8523735135)) (node (node (lf 3691175955) (lf 16644923512) (lf 3691175955) (lf 3691175955)) (lf 12550824091) (lf 139103322218715) (lf 3375413)) (node (lf 53328528793629) (lf 46734143692805) (lf 15839543460) (lf 3359091)) (node (lf 10920940892388331929636) (lf 1695939) (lf 1007715) (lf 11275624488))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 103367511432038389123694614) (lf 3187075)) (node (lf 118208171532423) (lf 106115557138589) (lf 9298167940976811278492) (lf 3547567)) (node (lf 123708011454623) (lf 47833655336967) (lf 9076870067985174806694) (lf 3506559)) (node (lf 1433773) (lf 15906480269) (lf 1126035161941164210) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 14027448521) (lf 16712130743)) (node (node (lf 927837191354310790) (lf 126457259802696) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819292327) (lf 1008925627905638600) (lf 3490073)) (node (lf 981886983818403986) (lf 106115691405495) (lf 1008928926708973774) (lf 3473749)) (node (lf 10773132750418740527108) (lf 57729259986953) (lf 15906480301) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 6107603027) (lf 2072701)) (node (node (lf 237587) (lf 136353804124246) (lf 237587) (lf 237587)) (lf 136352328220840) (lf 16846119067) (lf 3457321)) (node (lf 105014166282395) (lf 869299194305052832) (lf 1013431976714764496) (lf 3539297)) (node (lf 88859811084653856798556166) (lf 972891882211803272) (lf 15973843152) (lf 100066161770526))) (node (node (node (lf 2751537157) (lf 12885450816) (lf 2751537157) (lf 2751537157)) (lf 12953460905) (lf 990910679573217476) (lf 115457101795695841518534718)) (node (node (lf 3691175943) (lf 1925246) (lf 3691175943) (lf 3691175943)) (lf 68723570860085) (lf 139103053766813) (lf 3522869)) (node (lf 2214830097) (lf 13758963909) (lf 1892455) (lf 3252619)) (node (lf 11342766245) (lf 1679437) (lf 811059) (lf 12215148598))) (node (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 6863008549520194945170) (lf 9076798002144061571270) (lf 3260675)) (node (lf 963870385950048390) (lf 139101174472861) (lf 53332690001999) (lf 3342663)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 66527500509225) (lf 98965710602256)) (node (lf 1925295) (lf 7449747535) (lf 8389566549) (lf 1925155)))) (node (node (node (node (lf 73733) (lf 138549740404776) (lf 73733) (lf 73733)) (lf 3288719399) (lf 123709085556937) (lf 2039929)) (node (node (lf 82209907429028706310520840) (lf 117661971955796) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12282405033) (lf 1794139) (lf 3522847)) (node (lf 121508719730843) (lf 106115691307167) (lf 6510338129) (lf 3473751)) (node (lf 12148088997) (lf 12101532530700077006856) (lf 1957999) (lf 109961632350236))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 14698586323) (lf 139105067049149)) (node (node (lf 434205) (lf 15033262176) (lf 434205) (lf 434205)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3244331)) (node (lf 7010483411371519295630) (lf 680003) (lf 1013431976446263456) (lf 3457383)) (node (lf 100617059360903) (lf 647235) (lf 15973613744) (lf 116558836432926))) (node (node (node (lf 40134926016521) (lf 117660629778496) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 120960776315076) (lf 8523817057)) (node (lf 47832446984211) (lf 95507501207548606221221916) (lf 139103322218701) (lf 3506487)) (node (lf 6509830161) (lf 14295867589) (lf 108203214755541699262988326) (lf 3506553)) (node (lf 11342749833) (lf 5167947789) (lf 2023651) (lf 1335363))) (node (node (node (lf 918828892453707908) (lf 15435874371) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170917) (lf 9076798002144061472918) (lf 3482023)) (node (lf 153933775552520) (lf 139100905906333) (lf 69825364451415) (lf 3539273)) (node (lf 319523) (lf 127008023060679) (lf 1007723) (lf 109960827043856)) (node (lf 1417261) (lf 16040730831) (lf 8523817079) (lf 16912449571))))) (node (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 14966972559) (lf 8523800663)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 11437260579116744491030) (lf 123709622509769) (lf 3211535)) (node (lf 102815008792731) (lf 69823350956063) (lf 123710025195735) (lf 3293515)) (node (lf 1466531) (lf 127008023044231) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 15101206729) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 136353669906516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953493673) (lf 14832853203) (lf 3260709)) (node (lf 990895282651873420) (lf 4362592305) (lf 123710025212121) (lf 3342685)) (node (lf 1368103) (lf 119311039013061) (lf 16040911055) (lf 10469859356))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 8043744303020015894674) (lf 1139548160517701820)) (node (node (lf 5704687645) (lf 136354877866086) (lf 5704687645) (lf 5704687645)) (lf 12819325107) (lf 105181121531399715726917660) (lf 3211569)) (node (lf 8191210140077751713934) (lf 1859779) (lf 15235326117) (lf 3285391)) (node (lf 8486285992611741450374) (lf 1695949) (lf 958515) (lf 138549069316126))) (node (node (node (lf 110512261111941) (lf 136352327729216) (lf 110512261111941) (lf 110512261111941)) (lf 3691405331) (lf 12618104422856248672278) (lf 8389402689)) (node (lf 118208171532435) (lf 139100906021045) (lf 139103053717661) (lf 3277119)) (node (lf 123705863954589) (lf 47834058006599) (lf 1071983720075411622) (lf 3416479)) (node (lf 483375) (lf 15906480325) (lf 2056371) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 53331750363153) (lf 7986667575)) (node (node (lf 96217938911367) (lf 116561655005256) (lf 96217938911367) (lf 96217938911367)) (lf 11437512784544503480342) (lf 136904298930389) (lf 3375385)) (node (lf 120409073901723) (lf 69823216672799) (lf 123710025097375) (lf 3260753)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 1941677) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 105565331554472) (lf 16846151899) (lf 3227943)) (node (lf 86441664369572614550798358) (lf 12953559217) (lf 123709890961569) (lf 3342687)) (node (lf 56628540153895) (lf 936859236700815496) (lf 1076488969238724782) (lf 10603487262))) (node (node (node (lf 2751537159) (lf 136351656640566) (lf 2751537159) (lf 2751537159)) (lf 106114751766673) (lf 121510599237843) (lf 8523604031)) (node (node (lf 5838659603) (lf 16912449643) (lf 5838659603) (lf 5838659603)) (lf 16845856923) (lf 123709890977949) (lf 3391797)) (node (lf 2214846481) (lf 11953832472922519257092) (lf 15168209060) (lf 3391859)) (node (lf 10920940888539839889416) (lf 1794255) (lf 1007699) (lf 12080021539))) (node (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 122610110882003) (lf 3195139)) (node (lf 118209782145159) (lf 139101174472885) (lf 9298154428528259072156) (lf 3178821)) (node (lf 106113677893777) (lf 56629748359175) (lf 66527500755017) (lf 3539327)) (node (lf 1532077) (lf 8707854109071898083468) (lf 8389599349) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 15101206735) (lf 16577781975)) (node (node (lf 1187857) (lf 136352864600136) (lf 1187857) (lf 1187857)) (lf 12282290327) (lf 1117015867454570708) (lf 3522841)) (node (lf 981886983952621714) (lf 106115691405471) (lf 1004422578034032798) (lf 3539285)) (node (lf 99517413531813) (lf 12101424440460528091144) (lf 16980484301) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 136351522422836) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 6107619411) (lf 8389615677)) (node (node (lf 434195) (lf 138552827412566) (lf 434195) (lf 434195)) (lf 1531963) (lf 9224371956933029675162) (lf 3506473)) (node (lf 122606352326811) (lf 1597507) (lf 8302034753247350751392) (lf 3342691)) (node (lf 88859811120685952352403462) (lf 647245) (lf 15973843120) (lf 105563719991326))) (node (node (node (lf 4899020805) (lf 13087801408) (lf 4899020805) (lf 4899020805)) (lf 11879653521) (lf 120960776315090) (lf 8523849849)) (node (node (lf 5838659591) (lf 138555109113976) (lf 5838659591) (lf 5838659591)) (lf 68723839311925) (lf 123709890928845) (lf 3359031)) (node (lf 4362346525) (lf 14295834821) (lf 56631493189671) (lf 3375481)) (node (lf 11879653543) (lf 5436448837) (lf 679987) (lf 12885426211))) (node (node (node (lf 112710479093893) (lf 14362894422) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 8191327264458147414166) (lf 3293443)) (node (lf 270359) (lf 103915996946589) (lf 69825498701911) (lf 3375433)) (node (lf 864779649745649808) (lf 118211393167559) (lf 893035) (lf 100065222246416)) (node (lf 1532067) (lf 6375989319) (lf 8389566517) (lf 1925283)))) (node (node (node (node (lf 565253) (lf 11275321384) (lf 565253) (lf 565253)) (lf 4228259887) (lf 14027432137) (lf 1693419988264583272)) (node (node (lf 82209907429036952849072136) (lf 123159530176596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16711606453) (lf 6376104027) (lf 3211553)) (node (lf 846764701413228684) (lf 105015642808479) (lf 6510338081) (lf 3490135)) (node (lf 11342749829) (lf 114912455614661) (lf 69826438291535) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 14295916691) (lf 139104127525053)) (node (node (lf 696349) (lf 15772418144) (lf 696349) (lf 696349)) (lf 12819341499) (lf 53332555767885) (lf 3260715)) (node (lf 8191075032088930599054) (lf 811075) (lf 1013430876934635680) (lf 3506535)) (node (lf 127005875364007) (lf 745551) (lf 15839396016) (lf 117658348077086))) (node (node (node (lf 4899282953) (lf 123158187999296) (lf 4899282953) (lf 4899282953)) (lf 3691421747) (lf 1761367) (lf 8523817025)) (node (lf 47830836371463) (lf 106115557187765) (lf 123709890863261) (lf 3522871)) (node (lf 6510092321) (lf 13758931077) (lf 127008828350631) (lf 3539321)) (node (lf 792726454291169416) (lf 14027432133) (lf 2023635) (lf 1597603))) (node (node (node (lf 17043571204103) (lf 15436636262) (lf 17043571204103) (lf 17043571204103)) (lf 103915996995749) (lf 9076798001593970114710) (lf 3514795)) (node (lf 1269787) (lf 7084401006900703232156) (lf 52232909938719) (lf 3162443)) (node (lf 417827) (lf 118210990497927) (lf 1941739) (lf 116557896908816)) (node (lf 3288703013) (lf 14966972615) (lf 8121147495) (lf 16912769148))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 16040714383) (lf 8523800631)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 11437512784544503578662) (lf 136904298930391) (lf 3490065)) (node (lf 120407194837147) (lf 69823216705591) (lf 123710025195679) (lf 3342667)) (node (lf 1859747) (lf 7896134315035445444742) (lf 1639370194860736556) (lf 9664708624))) (node (node (node (lf 13221601413) (lf 109963242962996) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 123709085524113) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688373) (lf 16846135515) (lf 3309861)) (node (lf 990895282853224588) (lf 11806208975238779502624) (lf 123710025212113) (lf 3211615)) (node (lf 30239724216359) (lf 114912455598217) (lf 16040911023) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 1744981) (lf 139104060407996)) (node (node (lf 10182981059645553131524) (lf 138553901154406) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12819325083) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 1318945) (lf 1613893) (lf 15906414757) (lf 3342703)) (node (lf 1384489) (lf 1679555) (lf 974931) (lf 10604232734))) (node (node (node (lf 756683911430455428) (lf 138551351017536) (lf 756683911430455428) (lf 756683911430455428)) (lf 92484965266054652776169490) (lf 12618104419007622332438) (lf 8120967233)) (node (lf 118209782145171) (lf 139100906021021) (lf 139103053652125) (lf 3350935)) (node (lf 106113677910161) (lf 56630151028807) (lf 1108012517094375590) (lf 3359103)) (node (lf 876603) (lf 13758931085) (lf 1859795) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 12396644407632502292496) (lf 16712130791)) (node (node (lf 113810124955783) (lf 117661166649416) (lf 113810124955783) (lf 113810124955783)) (lf 93696104730988573316399126) (lf 136903762026697) (lf 3408153)) (node (lf 981871590655615122) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3375445)) (node (lf 29139809902597) (lf 1646665) (lf 16980484301) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 1728595) (lf 16846119099)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 136351657132200) (lf 14967070875) (lf 3309863)) (node (lf 86441664369572614550765582) (lf 12953559201) (lf 123709890896033) (lf 3490145)) (node (lf 56628540203047) (lf 972888033719779464) (lf 16040960209) (lf 92369580261406))) (node (node (node (lf 4899020807) (lf 138550679928886) (lf 4899020807) (lf 4899020807)) (lf 12953460909) (lf 119311307530437) (lf 69827243532351)) (node (node (lf 3691241495) (lf 16913358972) (lf 3691241495) (lf 3691241495)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3473717)) (node (lf 4362346527) (lf 11953868503918561476612) (lf 129757540286628) (lf 3506547)) (node (lf 10920940892388331929608) (lf 1794243) (lf 1007667) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 119311441748167) (lf 3227907)) (node (lf 819742003734659206) (lf 106115557073053) (lf 1826911) (lf 3227973)) (node (lf 123705863938193) (lf 56630687948871) (lf 66527500754985) (lf 9663963152)) (node (lf 1925293) (lf 5436465223) (lf 8121131093) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 123709085573265) (lf 16577781943)) (node (node (lf 44533509529617) (lf 138551887888456) (lf 44533509529617) (lf 44533509529617)) (lf 9076653868811560468630) (lf 1117012018962530504) (lf 3244315)) (node (lf 1286173) (lf 106115691372719) (lf 1843297) (lf 3359063)) (node (lf 11611218085) (lf 12101532526851584983048) (lf 16980484269) (lf 10469531676))) (node (node (node (lf 79187223900077411688054791) (lf 138550545711156) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040452239) (lf 5839151123) (lf 114852565098911132447113276)) (node (node (lf 696339) (lf 14362329174) (lf 696339) (lf 696339)) (lf 4228358203) (lf 1810525) (lf 3522857)) (node (lf 122606352326807) (lf 565315) (lf 1013431976714764448) (lf 3359079)) (node (lf 127005338443943) (lf 630851) (lf 130857723101360) (lf 10603749406))) (node (node (node (lf 2751602697) (lf 109964048269376) (lf 2751602697) (lf 2751602697)) (lf 12953460881) (lf 118761551708356) (lf 8523849825)) (node (node (lf 5838921751) (lf 16644030584) (lf 5838921751) (lf 5838921751)) (lf 68723570810925) (lf 139103322218709) (lf 3408183)) (node (lf 6509830173) (lf 117111478853765) (lf 108203214782563847118798918) (lf 3408249)) (node (lf 11879653541) (lf 6241787981) (lf 111830139851395718072385586) (lf 12886237248))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 4094074917) (lf 9076798002144061571222) (lf 3326211)) (node (lf 188425) (lf 139100905971885) (lf 53332690001951) (lf 3457353)) (node (lf 1335331) (lf 127007486189767) (lf 909419) (lf 105562780467216)) (node (lf 1925307) (lf 14027448519) (lf 7852433461) (lf 16643981347)))) (node (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 15101206733) (lf 16712130777)) (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953510057) (lf 6241869851) (lf 3326241)) (node (lf 990879889489084556) (lf 864796144299327662) (lf 6510321745) (lf 3539287)) (node (lf 12148121765) (lf 119310502125765) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 14698602707) (lf 139105000063196)) (node (node (lf 434181) (lf 136354475212896) (lf 434181) (lf 434181)) (lf 12685107379) (lf 68725987057749) (lf 3309867)) (node (lf 8191210140627843104918) (lf 1614019) (lf 1859683) (lf 3539303)) (node (lf 127005338427527) (lf 745539) (lf 974965) (lf 123155906297886))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 52232641372183) (lf 8523620417)) (node (lf 47832447049751) (lf 106115557187741) (lf 139103322218653) (lf 3391803)) (node (lf 87046201075363972919820304) (lf 14295801989) (lf 131407143297191) (lf 3187075)) (node (lf 385069) (lf 14832771277) (lf 2023603) (lf 13422362659))) (node (node (node (lf 9961593105863934074886) (lf 1925187) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685058213) (lf 123709622509781) (lf 3547567)) (node (lf 10404368998033204142098) (lf 1564735) (lf 69825364418639) (lf 3195211)) (node (lf 811043) (lf 127007083520135) (lf 1958123) (lf 117657408552976)) (node (lf 4094042157) (lf 16040714439) (lf 8121147479) (lf 1032227))))) (node (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 8781650092566125265038) (lf 7986798679)) (node (node (lf 113810124972175) (lf 1032259) (lf 113810124972175) (lf 113810124972175)) (lf 11437512784544503578646) (lf 136903762043081) (lf 3522833)) (node (lf 120409073885339) (lf 34638307647519) (lf 123710025162959) (lf 3178833)) (node (lf 1351717) (lf 8486430125394151096454) (lf 2072813) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 14027399313) (lf 8523833403)) (node (node (lf 10403111059) (lf 14228111444) (lf 10403111059) (lf 10403111059)) (lf 16711590057) (lf 14832853147) (lf 3326245)) (node (lf 1302559) (lf 106115691421857) (lf 123710025212065) (lf 3244383)) (node (lf 56628003282983) (lf 972891882211819716) (lf 16040714415) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 6241820741) (lf 8523833407)) (node (node (lf 1237015) (lf 15436071014) (lf 1237015) (lf 1237015)) (lf 16845889723) (lf 123709890978005) (lf 3277107)) (node (lf 2214846493) (lf 46734412161093) (lf 15839543492) (lf 3482023)) (node (lf 10920688686960707141640) (lf 1794253) (lf 974899) (lf 11274616867))) (node (node (node (lf 900812293645844612) (lf 12885934144) (lf 900812293645844612) (lf 900812293645844612)) (lf 12282405043) (lf 12618104422856248573974) (lf 3162371)) (node (lf 100615985488007) (lf 106115557138605) (lf 8265136760400524181660) (lf 3522881)) (node (lf 123705863954577) (lf 56630687899719) (lf 1108016365720617126) (lf 3383707)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 1859763) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 123709085573321) (lf 16712130775)) (node (node (lf 113811198828687) (lf 123158724870216) (lf 113811198828687) (lf 113811198828687)) (lf 12282388647) (lf 136904298930377) (lf 3473689)) (node (lf 981886983952629915) (lf 96114251522628260181950494) (lf 122609976598687) (lf 3391829)) (node (lf 10773096719422698307588) (lf 44535120453701) (lf 16980484269) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 5839167571) (lf 1135045110511911098)) (node (node (lf 945853788618670227) (lf 15772336214) (lf 945853788618670227) (lf 945853788618670227)) (lf 136352328237224) (lf 14698569883) (lf 3375401)) (node (lf 86441664369572064459407374) (lf 12953460897) (lf 123709622460577) (lf 3514795)) (node (lf 56628540137479) (lf 972891882211819656) (lf 16040960177) (lf 98966650126366))) (node (node (node (lf 40134925950983) (lf 12214845494) (lf 40134925950983) (lf 40134925950983)) (lf 11879686289) (lf 121510599237829) (lf 69826438225983)) (node (node (lf 5838725143) (lf 1032299) (lf 5838725143) (lf 5838725143)) (lf 1548349) (lf 121510733455517) (lf 3506485)) (node (lf 6509830175) (lf 117111747322053) (lf 15839297700) (lf 3539315)) (node (lf 10920940892388331913224) (lf 1053962173398220994) (lf 811091) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 122609976533143) (lf 3252619)) (node (lf 963857191810515078) (lf 139101174472877) (lf 53332690034775) (lf 3342661)) (node (lf 123708011454621) (lf 56630687883271) (lf 57731273269289) (lf 92368640737296)) (node (lf 1532079) (lf 6376005711) (lf 8121131061) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 14027448465) (lf 16577650871)) (node (node (lf 82209907356971112272592904) (lf 13422805064) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12953510069) (lf 1117015867454554312) (lf 3490079)) (node (lf 121506840682651) (lf 106115691372703) (lf 53332690051105) (lf 3408215)) (node (lf 99517145063557) (lf 12101532530700077023240) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 12080627764) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 14430150867) (lf 139105067180253)) (node (node (lf 237573) (lf 126458870415456) (lf 237573) (lf 237573)) (lf 4094124083) (lf 53332555817045) (lf 3162411)) (node (lf 122606218076311) (lf 581699) (lf 1013431976714698912) (lf 3408231)) (node (lf 127004935774343) (lf 745549) (lf 130857723101360) (lf 109961766567966))) (node (node (node (lf 4899086345) (lf 116561118134336) (lf 4899086345) (lf 4899086345)) (lf 7084346957107568115856) (lf 120960574963908) (lf 8523849793)) (node (node (lf 47830836371475) (lf 16912466044) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810909) (lf 123709890928797) (lf 3473719)) (node (lf 4362346513) (lf 13490495621) (lf 108203214782563847118798886) (lf 3473785)) (node (lf 97318121808009) (lf 7315497029) (lf 2056439) (lf 1597475))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 11363716799950764785700) (lf 9076770979996205891734) (lf 3350935)) (node (lf 270345) (lf 139100905971869) (lf 69825498701855) (lf 3490121)) (node (lf 303139) (lf 113812943986823) (lf 876643) (lf 9664225296)) (node (lf 1053944579064430754) (lf 14966989007) (lf 2023543) (lf 16644333688)))) (node (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 123709085556881) (lf 16712122584)) (node (node (lf 97317584773257) (lf 14227955796) (lf 97317584773257) (lf 97317584773257)) (lf 16711688375) (lf 8255168603) (lf 3178789)) (node (lf 990895282853224602) (lf 860289795624386718) (lf 6510223393) (lf 3178845)) (node (lf 12148056197) (lf 119311039013063) (lf 13503516619794991923246) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 109963377180726) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 14430134419) (lf 139105000063164)) (node (node (lf 696325) (lf 138553498501216) (lf 696325) (lf 696325)) (lf 12685107355) (lf 68725718556749) (lf 3326251)) (node (lf 8191210140627843104910) (lf 1630403) (lf 13060772241828601151522) (lf 3244397)) (node (lf 127005875298439) (lf 876635) (lf 958563) (lf 126454441230366))) (node (node (node (lf 110510650499207) (lf 12885778496) (lf 110510650499207) (lf 110510650499207)) (lf 3557187603) (lf 12618104422856248672326) (lf 8389599329)) (node (lf 47832446984199) (lf 139101174472891) (lf 139103053717709) (lf 3309885)) (node (lf 88521357631633) (lf 7822338331541218279556) (lf 1108016365720846534) (lf 3219847)) (node (lf 483373) (lf 15906513101) (lf 2056419) (lf 13423108168))) (node (node (node (lf 9961593105864873598982) (lf 16643981379) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 103366241173668) (lf 119311441764553) (lf 3383707)) (node (lf 10404369013426366930962) (lf 35738356211743) (lf 69825364418591) (lf 3244363)) (node (lf 1351843) (lf 127008023109831) (lf 1925347) (lf 123154966773776)) (node (lf 4094009381) (lf 13893165199) (lf 8121147447) (lf 1335422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a46cc36708bd 0x82c08d48db885e 0x171423048dd8412 0x19fc38a846188ce) (w 0x171607c868b08cf 0x1d9c38a48df89ea 0xe5423086f311c3 0xa22471c3670ade)) (q (w 0x1ce436c85590ba2 0x1c6438d86790cf6 0xd9c2b781ab08c2 0x1d9c36946798c16) (w 0x1d82472c68b0da7 0xf8409147618ec6 0x69414248e787ca 0x1ae40c781e70612))) (q (q (w 0x19b4334866f0d3e 0x63e30280010cce 0x18a4474c5870c79 0x23b6470868a91d7) (w 0x23be02b80f908c6 0x23c62858505079d 0x23ce2e385d308c5 0x23d631e85e108a5)) (q (w 0x23de06e825b050d 0x9fa3b2c7670ec9 0x40408d48f983b2 0x11cc2ed847891f7) (w 0x11e6283837308e7 0x20d247ec35508a9 0x161c45248ff8b0e 0x240e175863e9203)))) (q (q (q (w 0x1f0a482c5d70c79 0x241e45f886502d2 0x2426189831903ed 0x218c42a848d10ad) (w 0x1f040b488629217 0x108c298490d917a 0x19fc3a485d4921f 0x24463a387188e93)) (q (w 0x1b4c36449138e72 0x1c3e3b1870e922b 0x1cb248bc5870a8d 0x142423a472d8e5e) (w 0x246e1a784509233 0x3f248ec423075d 0x88414240fd893a 0xd3c22c42218446))) (q (q (w 0x127630788b48447 0x18fa48fc5870c89 0x1ca438149218bc6 0x1c0e0f383c10d7a) (w 0x1afa491c2eb0c81 0x114a35fc1e70cee 0xbdc3204925886e 0x24a630188d4924f)) (q (w 0x52495c7630d95 0x1912440c7f71102 0x24be272892d8b1a 0x16c2498c7670e69) (w 0x161c2d949338b0e 0x1af635e81e6926b 0x249a49bc4a70a69 0xff42d5493989ba))))) (q (q (q (q (w 0x12841f083ce9277 0x14e429d83fb127b 0x163c12485ba927f 0x7040f782709283) (w 0x7be0c082a9054a 0x1152111c4e10445 0x183430f494386a6 0x251e1ae8454928b)) (q (w 0x24f622a893d08a5 0xcfc07189470029 0xf7c2a34947886e 0xc04142494987b6) (w 0xfec25685109297 0x1c72288c1410272 0x253636d84690cfa 0x17a24a7c3530a95))) (q (q (w 0x12344a149518c5a 0x2556246861e92a7 0x7da4abc3450a8d 0x9da4acc2e305ea) (w 0x13cc22f495b84b6 0x1344259495d8c06 0x164c2a4495f820a 0x258e12d828492c3)) (q (w 0x259617282f903ed 0x50409d82c50639 0x19d633b8674863b 0x17a233bc26b015d) (w 0x255c224496784da 0x25a6397871a92af 0x1bac1a5496b8db2 0xf0437d86eb8cd2)))) (q (q (q (w 0x9e414782aa92db 0x25c62c4854692df 0x16cc1fa8591079d 0x16c24b9c33f0b72) (w 0x187a103c5b9040e 0x25ac23049758902 0x23de30588f692ef 0x7024bcc39f0b71)) (q (w 0xa224bdc22903a6 0x96c230897d92d6 0x25fe30184f301aa 0xe144c0c3f50b71) (w 0x8a44bcc9791307 0x60419f829f0382 0x14443d94985808e 0x144628a8145029e))) (q (q (w 0x1bda46fc0cf11bd 0x198c43346f78e5e 0x26144c4c655130f 0x2616306861f0aba) (w 0x74c4c5c33f12f1 0x187c2ae8047130a 0x19f434949858c1a 0x263632a88a68d27)) (q (w 0x2616306898512ea 0x213a4c7c0bb0f1d 0x19b400049918caa 0xa7c427466d8cde) (w 0x261606089848cdf 0x8b611682290661 0x195441b82a5130d 0x264e081813c930f)))))) (q (q (q (q (q (w 0x206a4c2c985130d 0x15407c49878caa 0x9c1ed835e932b 0x266621e8950932f) (w 0x1b6a35ac67d0d69 0x6d40fb46db8cfa 0x19f633e86d09337 0xa1235cc6b903cd)) (q (w 0x16c1ca46d18ba2 0x1bfe37f83c0933b 0x7da16dc2db03ed 0x1e4c4cfc2f305c2) (w 0x18ac4b349a190c2 0x8a40e981f70382 0x268e0c085b9040e 0x15224d2c1050965))) (q (q (w 0x1d8c34649a78b0e 0x265c2a346cb8d96 0x23444d389a30b0e 0xcfc46b861f08da) (w 0x156c2ae80470c1a 0x6824cbc379088a 0xf84322827d0412 0x26a62a3802706be)) (q (w 0x26a24b7c1d112dd 0x26a60e884450302 0x25bc0d0800503dd 0x18a42f4828f04f2) (w 0x15ec1068593079e 0x11c0c0833f1352 0x183430f846d03a2 0x7be1bf83790ab6)))) (q (q (q (w 0x252a13cc0bb0f31 0x74c49a494b8c0a 0x1d1c37a496f8aba 0x263a4d4c68f0deb) (w 0x2ac13849ab8182 0x9c64b083ce8157 0x9c24b0c25904fd 0x16542a442718c52)) (q (w 0x1814066828a935b 0x25cc1028644935f 0x165c02389a307ba 0x17a42c082708b2f) (w 0x156c306833f051e 0x11b430f427186fe 0x1e4a138c60d04e2 0x24d24b9c15b02aa))) (q (q (w 0x6040e082290aba 0x7bc4b78271008e 0x9c6387868c83df 0x19a633486670001) (w 0x20d2346c65d132d 0x2194152896f8182 0xc2c4d7468d8d1a 0x26140f7868c932f)) (q (w 0x1a36152886483df 0x1e9c0af84270145 0x1f0c44a87830176 0x16c02a822f0452) (w 0x219440c81c105fe 0x1b6414582a5054e 0x354232871b0cf6 0x6041b0884d0c16))))) (q (q (q (q (w 0x12421780470346 0x3e40ad868c8cf7 0x119438a867f0d16 0x213433d860b01aa) (w 0x22cc21783610536 0x1d1c358467b83de 0x437586668cff 0x1a3647684648ccf)) (q (w 0x119233dc67b12dd 0x35412d86b192fa 0x34407c46eb8c16 0x19ee4c2867a8e2b) (w 0xf3a476c14f11bd 0x9b416649af820a 0x182c17f828a9363 0x25ee0c0897a9367))) (q (q (w 0x12441cf855d1265 0x7bc306867b0c3e 0xa0a0f7c515088a 0x210a141c28b0b8e) (w 0x1ec2145c859053e 0x12344c1439f819e 0x11c19f88570902 0x26d624683848cf7)) (q (w 0x229a4dbc33f1132 0x26dc4ba89b98cba 0x7bc2ae80471302 0x25e24c0c60d0c3e) (w 0x8a433d898108b6 0x7bc2ae8047067e 0xbea33dc60d0c3e 0x18f44b282bf0422)))) (q (q (q (w 0x112e2f4844b0c82 0x116c4bcc98b0c3d 0x26ee1fa89329303 0x11c22d833f070a) (w 0x26f424689b8937b 0x18342ae861f03de 0x1ecc2258142937b 0x14444d188df0bc2)) (q (w 0xe141ff83f507f6 0x2184402848d00b6 0xa3c4de88571216 0x70414d82930522) (w 0x6041b0833f0c32 0x7bc2ad855d008e 0x116c33d860d0c3e 0x50c0e989808287))) (q (q (w 0x50e306855d008e 0x112e1bc848d1131 0x25d4288c9b910ad 0x157402381d31316) (w 0x74e306861f03de 0x18ac1e7859703ed 0xdfc23685e90c52 0x145419f88a10922)) (q (w 0x704147855b0aba 0x26da147c0470302 0x74c14784811376 0x11c33d81430896) (w 0x183430f81ef0aba 0x74e12d82888287 0xa3e30f848112f1 0x25ec14789010b65))))))) (q (q (q (q (q (q (w 0x11c3068143053e 0x50e31881ef0aba 0x152a147c4b508a5 0x251c076444b86ba) (w 0xf3c25285e904d6 0x114c22a847507c2 0xdfc2408437127a 0x604023855b0c1a)) (q (w 0x11b60f881bb067e 0x187c023855d1315 0x11b623682290c1a 0xa9c236829b0381) (w 0x2292236c0470302 0x7bc236855b930a 0x7bc2ad446d8286 0x25fc42641ef8286))) (q (q (w 0x26a407c455b9166 0x19ee1ae84588b2f 0x114249ec3530761 0x13cc40d494786a6) (w 0x4040574979901e 0x68c2ad88d692ff 0x260605c87a68ab7 0x95c3e1814102be)) (q (w 0x56c2dc820711be 0xa4c40c886500b6 0xa840dd829f0522 0x20d445988950ab6) (w 0xffc1bf8375130a 0x15741b083fb07ea 0x26d20a1c46d0286 0x50c19f861f12ea)))) (q (q (q (w 0x50e023860d03de 0x47a0f7c7670de5 0x182c3584207820a 0xb2c16485e888db) (w 0x1ac64b584648ab7 0xb6a146c60b051a 0x10bc37542db85ce 0x1bce247861e85cf)) (q (w 0xb9c45347678c1a 0x2514242848b116a 0x12144c142e786c2 0xa9c0e0861f0452) (w 0xcfc0c082e7106e 0x11c460884f0ece 0x18342ae81430346 0x237e06088a685cf))) (q (q (w 0xa6c41b861f0916 0x50c30688c105ce 0x4f41ff89ae85cf 0xffe19f88f10282) (w 0x260e2a583e30a91 0x261618580dd0519 0x262e2dc83df0b65 0x268e1b384ff08c1)) (q (w 0x15924d4c0bb0f21 0x3ba4d7c60d0a82 0x492077c0050006 0x141c23849b580da) (w 0x10f42818470936f 0x16c02a87789377 0xb7417681f6937b 0x27061058124937f))))) (q (q (q (q (w 0x15824e1c4230761 0x1cec2ac49c58a82 0xa3438d85d10e5e 0x14ea146c60708ca) (w 0x1eba38dc4d90832 0x1cee411883111e2 0x14e23a3c7470e71 0x142429c48318826)) (q (w 0x104c283853891e3 0x140c2658534938f 0x68c1b085649393 0x273647087529397) (w 0xb324e7c4230b71 0x40c08f49d18206 0x275632988d093a7 0x275e2b8856d1121))) (q (q (w 0x27662f585ed1149 0x22924edc5870c7d 0x194c42749dd8ca6 0x19d400049df909a) (w 0x150430985648ceb 0xa361b3828c93c3 0x16ea4f1c65710c5 0x195c46a49e58846)) (q (w 0x27a6329886493cf 0x17a24f5c5870a99 0x1ba437349ed8582 0x27be01181248dcf) (w 0x236a4f8c9e311a9 0xe5239cc7391222 0x114a0f7c73503de 0xd442a3473589aa)))) (q (q (q (w 0x194c41b49118b12 0xbbc16f81f693e7 0x27de329883493eb 0x1a624fcc5410abd) (w 0x17f449446998dd2 0x23d62c388f49253 0x177c2a649fb89aa 0x18be2c0862e93fb)) (q (w 0xe2a2d5c57d0b55 0xcfc1c3438b867e 0xe1619f8384870f 0xd7a221c3410885) (w 0x120c23c435f867a 0x7060c081c088f3 0xe220e1c1810385 0x5fc0d04389867e))) (q (q (w 0x24ee2be893a8343 0x2aa4bac60f12e9 0x15cc2c240ab8592 0x6ce0bc81b28b0b) (w 0x9920d8c1790361 0xcd41a6426582f6 0xd2e19a834a869b 0x16821b8c33706e1)) (q (w 0x15d42cf45a18aea 0x14fe2bb853e8aeb 0x26820c8c1770321 0x181c46c459f8faa) (w 0x268606789a291b3 0x24fa4d1c0dd1365 0x58c1ff493f867a 0x63e0bb818e87ff)))))) (q (q (q (q (q (w 0x2339c6730001 0x19c4000466b8cd6 0xd634080348003 0x79a338c6b703cd) (w 0x1b1c13241e78d76 0xae636e82b884cb 0xf02340c6fb0781 0x1c041e046b78dfa)) (q (w 0xf0638283c08d77 0x175229fc7330a7d 0x1d3c2ea46c78e96 0x17563a685d48dbb) (w 0x1b1a15cc7630571 0x1cbc34246c78ec6 0x1a4639786908d0b 0xd234bc72f0d2d))) (q (q (w 0x1ba434340358e5e 0x19c63ae86708d0f 0x19aa340c75d0d01 0x1d7c35b466b8ebe) (w 0x1a863a886a08d6f 0x1bb2355c7510d55 0x1d0c35146e98ea2 0x1bb63a1870a8d47)) (q (w 0x79a000c7430001 0x1d0c35d41e78e86 0x19ce39486728d77 0x1a72353c6e50d4d) (w 0xf2400a469d8dca 0xd061a080148793 0x5219ec33d0029 0xccc00a46e58fae)))) (q (q (q (w 0xcfe19f80148667 0x521a1c3430029 0xf3400a43c5878a 0x1bee4048014879b) (w 0x5237ec86b0029 0x214c00a470190de 0x1c2e44280148e0b 0x52394c8890029)) (q (w 0x20f400a472f90e6 0x1d0e43d80148e67 0x523a5c8770029 0x1e5c00a474d9046) (w 0x4e00983ce802b 0xf3a3a7c7db079d 0x3c1e740098012 0xf3e3f9874e801f))) (q (q (w 0x1b92055c1830155 0x1f6419946e582ea 0xd0e0c283428667 0x1bea29fc17d0a7d) (w 0x1f7c37e46fb8f92 0x1c063f187008dfb 0x1c2a382c7d50e09 0x1ffc394470b8ff6)) (q (w 0x1cbe3f3872e8e53 0x1d0a399c7d10e65 0x1fac3a547438fde 0x1d363e6874c8e97) (w 0x24f200ac78b0029 0x4c440474f8846 0x1d464648009001e 0x1d7617f80dd050d))))) (q (q (q (q (w 0xa1a3afc6150ac9 0x92417d47638db6 0x191431e85bb0c56 0x10742d847978b0e) (w 0xc2c47b47d78b12 0x10d41b4866c8fb7 0x213a3f9c46308c2 0x235a181c30305fe)) (q (w 0x236a404c6610cb6 0x96414348238bfa 0x92c12181f6907b 0x214e064866c8497) (w 0x257a435c5e108ed 0x21be314850d087a 0x9ac21f80e3015d 0x20f413f40af8202))) (q (q (w 0x98c143483d81e6 0x212a43bc0c910e7 0x19fc3ab487b852e 0x213c18b87c48eaf) (w 0x22262e98286910b 0x1a2249ec62b0c81 0x57c3c946898002 0x6ac2ac495f8eea)) (q (w 0x246e26f891a9367 0x2400780130e09 0x24007872893ff 0x3444294a0191a2) (w 0x280e02d80f890a7 0x4aa502c0cd050d 0x79c37146998d32 0x1a920f3c2b5061a)))) (q (q (q (w 0x2202371c1910ce6 0x1122503c0e301d2 0xaba504c339066a 0xcc2505c27f04ce) (w 0x19c43604a0d9212 0x1a043834671847e 0x1b060c389608d03 0x2562383c217047d)) (q (w 0x25860c0857d0462 0x283e10d82190505 0x28460bc81770395 0x1e9a062c6890189) (w 0x1d6a344c2eb05d2 0x284e30d80f90d26 0x1e143e281651419 0x72a506c7ff11a2))) (q (q (w 0x2c42624a1580b6 0x1aec3368721016a 0x163c48444c58dfe 0x9fc2f186408d77) (w 0xe5a50cc2eb142f 0x9c19e4a1b80b6 0x1c560258714943b 0x1d6250fc67f0399)) (q (w 0x5fc50e4a218dee 0x27fe43089fe943b 0x1e12511c2550ee5 0x3341444a2584aa) (w 0x21c20b80a0944f 0x28ae009833e9453 0x1aee19886bb0b75 0x28b62d281bb0ac1)))))))) (q (q (q (q (q (q (q (w 0x4c004800f0e5d 0x10c422448af915e 0x139426887508863 0x1f6341807c945f) (w 0xcc2518c1ab0395 0x1aea519c25502ca 0x1aee12a842702ca 0x28d607c88e5132d)) (q (w 0x15942af823103ed 0x19042c785df0c56 0x33451a4a378c8a 0x104420d8750946b) (w 0x28ee49787509473 0x112251ec62b0c7d 0x3c50e4a3f84e2 0x290e26f892c9483))) (q (q (w 0xa0a39ec6db0e79 0x2802522c0f911ca 0x2912500c8d10026 0x12042294a47819a) (w 0xbfc5234a49886e 0x292e17b892e948f 0x2936126824503ed 0x28ae1b9837b1455)) (q (w 0x702527c6091365 0x8c62b2855f0462 0x861d78021074d 0x29461bd80eb08e5) (w 0x282529c43f0681 0x1eea123c247010a 0x28244364a55819a 0x214c0d7828894af)))) (q (q (q (w 0x6be35e86b90ce6 0xfc61f883ed0aa9 0x294040806b0e09 0x740504a598146) (w 0xbfc1414a5b8146 0x18240d74a5d819a 0x157c1738560835f 0x28c00e807885cf)) (q (w 0x103c29c401d8142 0xe2a530c50b14bf 0x195c40d4a6387f6 0x299e26a845894cb) (w 0x16ea534c6531031 0x2437d4a6b8b12 0x208a536c013001e 0x15ac4094a6f81ba))) (q (q (w 0x10e422b4a719016 0x162c0ce854894e7 0x29de2a2845694eb 0x50e2af81430ac1) (w 0x118a53cc5410a91 0x15042a34a7b91c2 0x29fe0cf86fa94fb 0x1182540c35308b1)) (q (w 0x15040a14a8386ce 0x34c33a4a858c1a 0x1bfc1e087f30196 0x244e4898558950f) (w 0x251a544c43708a1 0x122454049478912 0x249623e89249503 0x19120e1c2290385))))) (q (q (q (q (w 0x4dc08e4a8b89aa 0x103c2984135826a 0x108c29c41378a0e 0x1192547c483151b) (w 0x15c3bb4a9181aa 0x102421483931527 0x3e254ac335066e 0x1b4c3a94a939526)) (q (w 0x2a662a085e8952f 0xd542284a9b870e 0x221a54ec0c110da 0x129c54e4a9f8602) (w 0x183c23a80a70666 0x2a6c2568487095e 0x9cc05584b10796 0x183c25784ad08e2))) (q (q (w 0x2a76060886c9537 0x2a6e54d8aa18902 0x21b2551c0bb10d9 0x2e43ca4aa588a6) (w 0x2aa6307861e954f 0x12f407c82711411 0x1ed444180cd0be2 0x2ec3ca8105124e)) (q (w 0x21d4436805b02b6 0x121c242848110d2 0xa9c42888071552 0x20ec54d8821054a) (w 0x221a138c4a70962 0x19544434a9b8cae 0x2ab632e88509557 0x2abe25e85f11411)))) (q (q (q (w 0x201a558c0c11041 0x4143da4ab3854e 0x2e43ae8ab58f2a 0x20823aec60b04b6) (w 0x16c403875d054e 0x1b6c06a815b01f2 0x21a4548871d0d26 0x1d7630583370672)) (q (w 0xbac1788aa71041 0x1d744288641156f 0x221a3aec4a70962 0x96c2f986c70c46) (w 0xce454887170676 0x2ad255cc60b066e 0x201a55ac14f02aa 0x2aee15380f900b6))) (q (q (w 0x220c55c8821156a 0x1c7434980d50eba 0xcdc19c88691522 0xe4a3aec8710c16) (w 0x51402d85370812 0xcdc1538abb100e 0x35425384ad066a 0x1c6437a871d0d26)) (q (w 0x182c19b83391522 0x122c2294ab590ea 0x2ad441080c110da 0x12bc434875d10ea) (w 0x243a3aec871094e 0x2ad625684a7091e 0x129c257848d08a5 0x1e544938ab09573)))))) (q (q (q (q (q (w 0x21b455780bb1106 0x2a4438b870f1572 0xcdc3ae8ab510ea 0x182c25384b10672) (w 0x9c641d827110e2 0x182c19c83371521 0x2abe15288208ebb 0x13062f884c11411)) (q (w 0x221a55ac659110d 0x2af64418ab98ca6 0x12c455c89231105 0xa8c4034abf894e) (w 0x9c455c887e9583 0x108c24185309587 0x2b1e5488870958b 0x220c32082f1154d))) (q (q (w 0x208425384b11586 0x2afe138887f157e 0x23a2561cab510e9 0x220c564c4a70962) (w 0x2b3621485369597 0x2b2a567c42310d1 0x21fc55f88510cc2 0xdd42af427184e2)) (q (w 0x2b2e0478140957f 0x221a34cc6990e39 0x1a642344ad18cb6 0x214234cc339066e) (w 0x241994ad395a2 0x2b5e2098ad58026 0x17b444184d510d9 0x15c41ca4ad98bd6)))) (q (q (q (w 0x11da56dc335066e 0x135455e4add8c26 0x2b8610681a095bf 0x161c571c2f10c89) (w 0xcec19b89b295cb 0x2b5e20e8ad69367 0x9ac08889391585 0x9c413f85e304d2)) (q (w 0x142c5654ae785d6 0x4c0fb81691212 0x137426c862b021e 0x21f43ec86450c7e) (w 0xccc2c38ac3014e 0xbac573819f033a 0x2822565cabd04e2 0x188443687490e1a))) (q (q (w 0x247c31f8a8b096a 0x28262c3833b0672 0x23c11a87d70025 0x242428481690282) (w 0x27d4088810f014e 0x282415f82f105de 0x1f6444386531106 0x20ec12d85ff10fa)) (q (w 0x21d456588210bde 0x221a3ebc271156a 0x1b6c36382870c8e 0x2a4406a871d0e2e) (w 0xce419b87d710e2 0x20ec12d85ff0676 0x191e56588210bde 0x1c723ebca95159d))))) (q (q (q (q (w 0x191c56947638ec6 0x282632e88868c8f 0xccc245835d14cd 0x37427a869894cf) (w 0x2b2e5048874952b 0x28244284a6794ce 0x142c1ef80089413 0xbdc5584acf8a76)) (q (w 0x2b9e15f81111563 0x9fa567cacf0a69 0xa1c12d882113de 0x3543ae871d0db6) (w 0x58c567848510e2 0x18ac30283010226 0x13743228641110e 0x1e524f7cae710fa))) (q (q (w 0x21d44f78acf8176 0x20ec533886d1412 0xccc323887f04e2 0x24e456549ef90a2) (w 0xb2408888510bc6 0xb2613889ef0156 0x2a74092802508ad 0x1784315811302c2)) (q (w 0xcce17883330c82 0x208419984e31539 0x21fc1648271054a 0x105429c42c98c8e) (w 0xafc16589da8667 0xb2613882c90222 0xb2e23a83fb08ed 0x2a8a4f7c60b1529)))) (q (q (q (w 0x1cd44364a098916 0x1a62533ca090176 0x1ed406e84ff029a 0x3ec53387950202) (w 0x299e1808605015a 0x141c00984d91259 0x299c438848508ea 0x24b605380ad10fa)) (q (w 0x221c496865d10e9 0xa9405c8820925b 0x2a562458a9c94cf 0x292248cc4851231) (w 0x299c3ca4aa389be 0x2b9e2eb892d10a2 0x2922574c25b1409 0x1b1c2fa886d09c6))) (q (q (w 0xcec19c8ae90daa 0x1b6c47b4aeb84b6 0x37427f84690e3a 0x1ed41858aeb10e2) (w 0xa944108ae70202 0x221c302892d10a2 0xcdc4ed85d70c42 0x246456546218672)) (q (w 0x21b4558860f021e 0x11dc1fd80131546 0x29c056887d08ea 0x2b3a087c60f057e) (w 0x120443689199562 0x282439a410f821e 0x246443687951596 0x122c4f78874925b))))))) (q (q (q (q (q (q (w 0x1ed422982ff029a 0x21b449681010232 0x3ec08788711232 0x2adc428410f815a) (w 0x20ec1648621021e 0x43e323887f04e2 0x4661528a9b10a1 0x21d40878aab1105)) (q (w 0x18242b789b28593 0x24660ad88508c43 0x2142496caab10e9 0x21f456b49b38cae) (w 0x282632b888293df 0x26ca54dca9b1105 0x2e4551c821054a 0x14e429881170f2a))) (q (q (w 0x2ac606a84689557 0xce419b8485158d 0xce419b8ab0956f 0x2b1e1858ae89563) (w 0x2ac443885090f6a 0x175436e89690db6 0xcec19c825b0be6 0x1b7627686230c0a)) (q (w 0x5bc29b4ad79546 0x96c2f985d495cf 0x188c302833b0672 0x2ba64b48aa30bab) (w 0x1162555c9ef1555 0x2adc5554aeb89a6 0x20ec3028ad715d2 0x220c323887f04e2)))) (q (q (q (w 0x187a087c2c9021e 0x43c4434271890a 0x11c40228474821f 0x7be0f786208593) (w 0x20843078aa10c3d 0x2a862b78ab28c8f 0x21a4555c4870c3d 0x7ba550c60f1542)) (q (w 0x121c403886900b6 0x191c550861f054e 0x183c41d8335066e 0x2594497835e83df) (w 0x161c3ca81bd0a8e 0x1f6405d89e10a82 0x21b41c1800310fa 0x183c30f848712ea))) (q (q (w 0x187c242892c8c8f 0x191e32388830c1e 0x152a496c60f04e1 0x191c43c4aa186be) (w 0x21420f7c10f03de 0x5140b7869905fe 0x14d2323c0dd0c16 0x2a5443a469982c6)) (q (w 0x1242551caa30caa 0x10341c94ab78a2a 0x2aec42880f702ae 0x130c39086ed054a) (w 0x2a5441084490176 0xcd419c83b9066e 0x1a4c06a83bd076a 0x1bd438b870f0e3a))))) (q (q (q (q (w 0x3de43a875d0e32 0xa94143830110a1 0x3dc2e185f51042 0x3543ae871d0db6) (w 0x182c4368aa3156e 0x246207bc86910e2 0x2b921c9cabb054a 0x299c3ca83b589c6)) (q (w 0xa1c441830110a2 0xe4c410825b0baa 0x1c744b486db0d26 0x122c43a895d01aa) (w 0xce419b886901ee 0x2ab207bc8710c16 0xe4e0608821054a 0x1234247886d10ea))) (q (q (w 0x7bc4a2888701ee 0x188455943b99076 0x30441087190e8e 0x21a4245886d0eba) (w 0x1cd21dec875091e 0x15222eac61f0bb6 0x1bb631f85f584fa 0x161c30f85d70bb2)) (q (w 0x175c49c8ace8e43 0xef439049198c3e 0x21d41de89fa8e43 0x1074007495d90f2) (w 0x14d429d84ad07ee 0x299e54e882093f7 0x23843ae47218e42 0x1c8254aca570e1a)))) (q (q (q (w 0x2a52390c87912ba 0x3e24aec4450be2 0x59c5494a9580ae 0x1a4c4188a93828a) (w 0xce419b8a910e3a 0x43406a850b0c16 0x21b426984d7001e 0x21f425a84a712ba)) (q (w 0x257643a83bd0016 0x1c743498a9313f5 0x21f419b80d51522 0x432549c60b0672) (w 0x3ec27684ad0c8e 0x1f5c29846478f6a 0x2a4438c86f50c8e 0x220c4ae8a9313f6))) (q (q (w 0xce443e83370e42 0xef443a860b0016 0x243a390c87110f2 0x2c43e89fb0c8e) (w 0x21a443c83bd10ea 0x221a323c8710e42 0x14e4276846915d2 0x45c441800f081e)) (q (w 0x129c08684dd09b6 0xce443e83370c8e 0xef443a860b0016 0x374390886910f2) (w 0x14e2086c8710f6a 0x5a455784230dba 0x21b208bc65710a2 0x1d72323c9190baa)))))) (q (q (q (q (q (w 0x35414386d912d2 0x20ec410825b0c16 0x45c44186470602 0xef43908869021a) (w 0x21c41dc887910ea 0x243e41d810f03de 0x1c6c00784ad126d 0x214248cc16914c2)) (q (w 0x45c4418919121e 0x1c84434810d10fa 0xee443c8875077a 0x20ec08781ef10e2) (w 0x6ac375410d910e 0xa941548821100e 0x221c5568339066e 0x20ec0f78871022f))) (q (q (w 0x43608683b910f2 0x7be21b847f1235 0x4421c0c38108f5 0xec21dcc62b0962) (w 0x2ad443f43bd8822 0x15c430d44b1821a 0xafc56481108dd7 0x2c26a83b90c82)) (q (w 0x43e2588875021e 0x43c1dccacf10d9 0x434568887e821f 0x1c8457288508e43) (w 0x12c443a810f09ba 0x175c2f082c8821f 0x1c8633088828963 0x15c430d8a2115b5)))) (q (q (q (w 0x21fc0878abc921f 0xd441d4410d821a 0x12d426b8a56821f 0x5bc174811e8753) (w 0x3044108ad31233 0x1c5c3ca870f0752 0x21b454885ed0176 0xcdc241848910e2)) (q (w 0x20ec2ff810d0672 0x208448c87948753 0x295c06084b50176 0x9442dd491b90da) (w 0x15c44038587126f 0x1d544aec7d70c36 0x21a4388870f0dea 0x1bd43a9895c8e23))) (q (q (w 0x21c4548871911c2 0xcdc388891b08fa 0x20ec2ff810d0672 0x2b4442883a910d2) (w 0xbac48f43a9957a 0x2b6444188210e23 0x21441d485eb0bde 0x16448743a995a2)) (q (w 0x17ac47a888292bb 0xd0247ac05b121e 0x7c1d3843b0076 0x1d3c1a98947129e) (w 0x1f6447a88690846 0x1e540b78ad291eb 0x17fc47a886d0176 0x1984151885091eb))))) (q (q (q (q (w 0x6642a485871106 0x20ec1d488f5100e 0x243e00789ee91eb 0x220c2c3863d0c52) (w 0x14ec20e84131572 0x23d61d488f510fa 0x1d54387891b15a5 0x246e2f68445021a)) (q (w 0xa8c17b872110a1 0x66405d827f0f2a 0x246c30d856d100e 0x21e42f385ff0bda) (w 0x2a9441d88f50a82 0x1c861d488f50bca 0x293247ac43b08a5 0xbac2dd863f0c56))) (q (q (w 0x221c32988830b0e 0x1f642968ad110a2 0x220a48dc72110fa 0x27ee31589ef8ca6) (w 0xb6c4fd89db13dd 0x1f6443e8a4d048a 0x3c56a49ef910e 0x16e41f3840113f7)) (q (w 0x27bc250887d0b76 0x2572292c7210a4a 0x21a43bb8ac10bfe 0x149429c84230852) (w 0x1c8456c891b0752 0x161c51e45259076 0x104c43e890e8e43 0x14962928ad2921f)))) (q (q (q (w 0x186a48dc87d13f5 0x15042a5495d8bda 0x27ee2928a6693df 0x288628185071235) (w 0x261251ec8eb1579 0xc9c3da82370346 0x14ec298850b0806 0x243c48d82450b4e)) (q (w 0x1904438858d13ea 0x1cd42f084370c7a 0x194c32d888310a2 0xce443e87d9066e) (w 0xea451e888704b6 0x27ec41d85251042 0xe9a193c9fb15be 0x30c3ca43a986a6))) (q (q (w 0x25343ed440389b6 0x178431e452581ba 0xf6c1ef84510fb7 0x2ac406a8762929b) (w 0x21c24fdc25b130b 0xc044fd8a3d9552 0xc9c43f88870c0a 0x2a9a4fdc4ed1076)) (q (w 0x14ec4fd885102de 0x221a4fdc4d90a62 0x1b76441883b0dba 0x100e269840310d9) (w 0x27ec20186dd0a61 0xc044c28a3c8807 0x214444384ed0c0a 0x134c52b46dd854a))))))))) (q (q (q (q (q (q (q (q (w 0x1544034985896a 0x1e540b68777054e 0x35419b80bb0b8a 0x2aec4344777828a) (w 0x1ddc4368459069e 0x1c3c4c2853b028a 0x35438e87170d26 0x170c2e38a3d1562)) (q (w 0xee21a7c4ed0dba 0xd3c29884d309b6 0x21fc41d84031042 0x5bc155434f864e) (w 0x100e18082868773 0x171e154885101aa 0x149644385250f69 0x13b419c83370a0a))) (q (q (w 0x246c28585248dbb 0x13b419c83370dba 0xa0a292ca2110e2 0x2ac438e86db153e) (w 0x201c42881ab01aa 0x149441082a7054a 0x18242768a2110e2 0x221c3238a088a4b)) (q (w 0x2a9a323c2a510a2 0x2a6a1dcc8210772 0xaa44288a9d09aa 0x2084193887f0772) (w 0x149429885390c8e 0x21fc1a7894510f2 0x21fa1a7c83b064e 0x13021dcc3270c3e)))) (q (q (q (w 0x21a431087370e1e 0x132c43687950846 0x18342598879098e 0x43441d85d70bb6) (w 0xee41a7832710fe 0x243a260c34f121e 0x12cc48745258992 0x175c2ed8525021a)) (q (w 0xd3c26088830772 0x21e43068a988983 0xa0c14381ab04b2 0xc2c234871d0db6) (w 0x141444387b501ba 0x246c30584a90956 0x13b451083f710e2 0x20ec19c83370982))) (q (q (w 0x11a61a7832710fe 0x182c15386dd1041 0xaa44d988828957 0x43448784b30992) (w 0x175c2348807069e 0x21fc1dc88870bb6 0x12ac48d410d864e 0x183c438810d07ee)) (q (w 0x20ec23488070772 0x10741a7832710fe 0x464441410d869e 0x122c43680c11042) (w 0x466193887f021a 0x7dc2ef82031359 0x8ac4ac87210c7e 0x1f5c2c385b10b76))))) (q (q (q (q (w 0x208408c887d0fb2 0x2a4438c86f50182 0x122c438886d0c16 0xc9c43f810d090a) (w 0x43641d8339066e 0x2aa208cc2d304ed 0x176c4a14327890e 0x45c3068878869f)) (q (w 0x43443a883b0c3e 0x2b2a08bc32710e2 0xa9453343b9821a 0xee44288117091a) (w 0x108403780a4822f 0x96c2e388868773 0x1c7436d82a71042 0x11a641d860b0eba))) (q (q (w 0x183430f80f7110d 0x11a4403862110f2 0x116c3ae87190e8e 0x3de08b88691076) (w 0x21b208bc2f7123d 0x3dc43889750726 0x3de443810d10ea 0xe4e2dd83f90b65)) (q (w 0x11a61b984110751 0x2b0a255c5a70b65 0x3de07b887f021a 0x11d2086c3531511) (w 0x17942a344c1887a 0x152c57085468a4b 0x1192310c5e50b8f 0xce419b861b139a)))) (q (q (q (w 0x135422846478bfa 0x1cde10581a08dbb 0xa223aec29701ed 0x4c380477791e6) (w 0x1e56450800f0012 0x11cc23a838314a5 0x9042d947b58c26 0x1f5e32289650b4a)) (q (w 0xec41fe803b0715 0x184c1c247d9874e 0x259a41dc5610ac6 0xc2438148518c2a) (w 0x122c30f4703860a 0x21b601381a090d3 0x152443ac5470412 0x247c31e85df10f3))) (q (q (w 0xbdc3c9487d8b0e 0x170c2de82869143 0x44616281108b7b 0x243e2078419001d) (w 0xa1a48dc5ef0c35 0x354305896791e6 0x11924c2c8e10da6 0x1b6c47082890066)) (q (w 0x26ce06f875b0ea6 0x4624fdc65d0ff9 0x4662f9817702f6 0x23b2504c6630fd1) (w 0x1562510c05b06ce 0x5f40bc860706ce 0x5dc0bc8a14947b 0x294e32987f4942b)))))) (q (q (q (q (q (w 0x271252bc65b0ff9 0x197c3f44a678376 0xa6c52b87f49513 0x29e2549c2970fa6) (w 0x1fb40cc8a9b8b0e 0x252c3fe4a9d8ad6 0x1b5c3a385569297 0x2a8e54b8288953f)) (q (w 0x2a960bd81790c36 0x252e35786d31295 0x2400780130dc9 0x2a742b887c68dcb) (w 0x248c2f08946953b 0x2a9e52b87d309aa 0xd841bc85590fd9 0x1eac241850908e6))) (q (q (w 0x35406689310fca 0x186c5528753018e 0x5e455387e10bda 0x2a4c3e785ff02fa) (w 0x285415187c6954f 0x17fc30d875b0d6a 0x2a2a554ca930f9e 0x17b43f08aad8b0e)) (q (w 0xbac55387dd1552 0x2792553ca570fa6 0x15240ce81f7048a 0x161c31f85df0c56) (w 0x1f4c17587f102ea 0x2a9c54e87dd14ae 0x295c15287f494af 0x13640cf835e953b)))) (q (q (q (w 0x161c43485490a8e 0x1fb43068541123e 0xa9c3e387dd0ade 0x276a553ca570fea) (w 0x2a9c247861f0bae 0x269a553ca570fea 0x9f4247861f0bb2 0x2aa652b87f5154e)) (q (w 0x1f742b78a9b0fd9 0x1f1c553827d1552 0x2a9e52b87f5054e 0x5e44a5c94b0395) (w 0x1f1c553817702f6 0x1f3c54e87d3054e 0x2a7652b87f51526 0x175c49c80bb0f11))) (q (q (w 0x123c2ea861f0fc2 0x1f1c54e805b0fba 0x295e52b87f5054e 0x1f4a54ec0d50511) (w 0x13cc3fe4aa7854a 0x1fb43048aa991b6 0x1f3c06a8a570fd2 0xd3c30f4aaf9526)) (q (w 0x1f84559c48d1563 0xa2436c8969155e 0x18240bd817901aa 0x2abe54987cf0fda) (w 0x2abe55783270fc9 0x1f742b7805b1295 0x5ec0bc87ed155e 0x1f1c15287d302ee))))) (q (q (q (q (w 0x252e54987cf054e 0x21bc2a3800906bd 0x1e242c38a4b0b46 0x2a142a087f10176) (w 0x21be3f08a570fd2 0x1eaa557c19d1359 0x1f7402d8a4710de 0x5e43f28975090e)) (q (w 0x1f1c15287d302b6 0x1f3c52b87e9054e 0x252c306861f1526 0x123455487e090df) (w 0x25a407c805b0fba 0x35414486d90d22 0x183430f886f0c16 0xa943e9815b1296))) (q (q (w 0x2a4c3e7817b02f2 0xa9c3e38a570fd2 0x252e32c87e890df 0x21be43787f514ae) (w 0x291e21b847f1285 0x1ff252bc2eb13b5 0x354552486f90de 0xa9433187d2954b)) (q (w 0x1fa2554c86f0ff2 0x182c3f28aa904e2 0x9c654987cf0bee 0xa943e9892d1411) (w 0x1b1a2fbc86f0ff2 0x5f40bd85f1085e 0x15bc4a187dc9413 0x12448e87dc9553)))) (q (q (q (w 0x15645088a3d06c2 0x176c30687ed1552 0x28243f0848b10d2 0x21bc3fc817d0c46) (w 0x19fc36a82a70f8e 0x35414486d70e8e 0x1f3c13885f70fca 0x1ff40bd81791526)) (q (w 0x5ec0bc8a9c84e3 0x21bc33187f88bef 0x9c655382710fd2 0x1ff2504c0c708f5) (w 0x21bc3fc8a118ca6 0x1fd2138c2710fea 0xfd441d486f9422 0xff41c2483b8ac6))) (q (q (w 0xcc251ec5611423 0x4643e54a938472 0x1224544411984e2 0x2a9e2168a899286) (w 0x1fc427084cf0dc9 0x15c454487dc9553 0x285455387dc9513 0x2a2430d875b0d6a)) (q (w 0x1b1c216829f0fea 0x5f413887cb0be6 0xa743e387e102f6 0x2a9e49581190fa6) (w 0x1f7450a82a90f8d 0x17cc55287f512a6 0x35414486d70cfe 0x5ec0bc82710f96))))))) (q (q (q (q (q (q (w 0x2a96154886e942b 0x168c4848aa91369 0x56454287ab0eda 0xcc443487e9029e) (w 0x1fb411c81450c1a 0x15bc0e380f90fea 0x2a943e3805b0ae2 0x5dc3f8817502f2)) (q (w 0x2a244a987f48edb 0x135c0b7853a8f57 0x1fa43f6c4230912 0x1f1c15487f50cbe) (w 0x28543b687dd0f56 0x1b643c4867f0d22 0xa2405c82cf0dae 0x2a9c3e780d504ee))) (q (q (w 0x1b1c21681190fa6 0x5f40bb817b02f2 0x1f8413887cb0be6 0x18cc13b41199256) (w 0x5dc0bd892b0232 0x46613887cb0be6 0x1fa20bec29f10dd 0x1fd4308866310d2)) (q (w 0x1f840be87d30cc2 0x5f454e87ce82fb 0x46436a817b02f2 0x5e61a987d88233) (w 0x9c43e580c10231 0x9c406087ca8233 0x18ce26e864082fb 0x1f842eac48b0ba9)))) (q (q (q (w 0x1db608c87f902fa 0x2e443e84e30f11 0x1f8413887cb0552 0x1eae08c87f902fa) (w 0x1f4c3b689fb0fd1 0x113c53e476d8f56 0x21be2f084568f57 0x14ea4dac4e3123d)) (q (w 0xc6c0a049fb87ee 0x196c3fa431b8106 0x122429d4a158eda 0xa743e34a898846) (w 0x17dc30d87cf0ae2 0x1b2449586d30eaa 0x1fd413887cb0bde 0xb3c48f45f78eda))) (q (q (w 0x2a243ee85f704ee 0x1fd42f7817702f6 0x135413887cb0eda 0x4643fc817d0fc2) (w 0x5de05c87888233 0x9c43e5811902de 0x1fd450a87d31296 0x185453341198eda)) (q (w 0x46608c87fc82f7 0x46608c86030ff9 0x1f940be89750fc1 0x1fc437241198232) (w 0x16ec1fc85aa82fb 0x9c1af45ab8b66 0x15242a384e50bef 0xf6c0be46e58c8a))))) (q (q (q (q (w 0x9042d985bb0b4e 0x15242a380270342 0x177c31482f912ca 0x5d42c388e9123e) (w 0x1fa426e82710fe2 0x4643fa87fd0cb2 0x163420e85ba82eb 0x1f2c0ba817682fb)) (q (w 0x11f439a417584e2 0xbc44974177886e 0x5d60ba87f884e3 0x1ff40ba811914a5) (w 0x41431785e88233 0x14fa055c55b0156 0x11fc08641758676 0xcee244874e821b))) (q (q (w 0x25720a1c60d0285 0xf744a6453f8bfa 0x11a623f84688c5f 0x2a423a7c4cd11d5) (w 0x120c09b476d8c16 0x1e2630589b2826f 0x1dda3e3c15f14b1 0x17642b347778c16)) (q (w 0xf9409045638ac6 0x12ec1e0456787c2 0x137408b44b7896e 0x285c2f08a768f97) (w 0xbdc27186410c8a 0x1f4e0098a408f9f 0x199a3eec9d714e1 0x93c2dd46678232)))) (q (q (q (w 0x13cc433424f8b1e 0x1f9626e87928fc3 0x21744ff85a30285 0xa2449381ab09a2) (w 0x292c12c85e30bce 0x18a426889268287 0x276c2ef85488fd3 0x121c37247f18b0e)) (q (w 0x161c4ed861f0bbe 0x138c17b88590c1e 0xe8c2d847f5822e 0x187c2a386e50b4e) (w 0x6742eb85df03ee 0xbdc2c3872113b6 0x1c7436d814304fe 0x1f8430580d511b6))) (q (q (w 0xbdc43087d50fea 0xa6c41c82a7100a 0x137442d84e310ae 0x1fa452589ff022e) (w 0x50e1f18644822f 0x28dc26f84cd13fd 0x158c2d285a312b2 0x1b4c47087770346)) (q (w 0x21741b0868b0c1a 0x16c33c85c501f2 0x45c4b988610faa 0x3542ea885b0fc2) (w 0xa6c41c897510b2 0x1b4c47087768dcb 0x21544858ab08fc3 0x111430c88050dca)))))) (q (q (q (q (q (w 0x2ec42b46e5854e 0x45e08b87930dca 0x1252372c3e10bed 0x1fd629a85370846) (w 0x86c368c6d10aad 0xd9c2aa47f9843a 0x163c17a86448aab 0x242e06584628ffb)) (q (w 0x1ade35b87250a01 0x249e303836708c9 0x252e06c82630511 0x1b8a4a6c1fb0321) (w 0x7ec05f80c1016a 0x46402d81cd0396 0x26ce4e6853e8dc7 0x13d445a49cd9046))) (q (q (w 0x13cc3e244f789ee 0x213a27bc4f70f76 0x235a4ebc5f90bfe 0x17fc4214a158cb2) (w 0x182c4584a178bfa 0x14d250bca171096 0x136c29b49fb93f6 0xec2394a37883a)) (q (w 0xde44dd4a418072 0x3741414a538c26 0x59c09d4a598616 0x33c27d84628277) (w 0xdc6378837094cf 0xb4378c0bf0cea 0x29c608c80b501f2 0xa0c43b80330de1)))) (q (q (q (w 0x23843b68a710252 0x1d6c3a986db0d26 0x33c217853f139a 0x179422b46f18232) (w 0x33c0a680f890ef 0x19a608c866894e3 0x19aa000c1190001 0x46433a466b8232)) (q (w 0x19b608c866c8ceb 0x1af2339c1190ce5 0x46435f46bd8232 0x1ae608c86b88d7f) (w 0x19c23f9c1190fe5 0x46426246718232 0x31608c80c4898b 0x214a0f3c11903cd))) (q (q (w 0x4640d748538232 0x29de08c8a86835f 0x16ea08cc1190e05 0x1ab40d847038812) (w 0x19b43a046ad8ce6 0x83410185b4950f 0x2a4630688c68b6b 0x4c004800f0e95)) (q (w 0x19d41e04a9d9176 0x2a9e0b58330954b 0xa24554c5d10aad 0x1d6c3a986db1262) (w 0x185c0728474956b 0x161c2dd4475887e 0x4cc0924ab78846 0xf840a141338246))))) (q (q (q (q (w 0x2ae62ff861a8287 0x2aee2fc85fb118d 0x30455ec0b90f35 0x84c10881249583) (w 0x266e0c0899a9587 0x2b263da838708e5 0x184c0db83830ac9 0x13c427786fe836f)) (q (w 0x2b2e1a38aa489e3 0x2b3e2ef85e70599 0x96c30580d5050d 0x13fc067846295a3) (w 0x160431f4ad58c06 0x17dc2a44ad78af6 0x11c2af4ad98a8e 0x1d5c0e64adb8ac2))) (q (q (w 0x6ac4b147578c36 0x6ac066828295bf 0x1524152886c95cb 0x15fc2bd81ed0a8e) (w 0x2ba60a580f88aff 0x2b5c46689d51191 0x15522bfc57f0656 0x6ac0e645558ba2)) (q (w 0x15fe128857e93ab 0xdc2576c0d50fc1 0x174c3b643718cea 0x160431e4aef8512) (w 0x21b42a345818af6 0x3642314af18a92 0x114020831c95e7 0x2bde26b853695eb)))) (q (q (q (w 0x354444c8890ed9 0x1d4c470875b0db6 0x218432d88d095f3 0x197445d4afb8afe) (w 0x2b5c26e82fa95fb 0x22ec46682a70b02 0x7d40f6865d0cae 0x2bec46488d110c2)) (q (w 0x10a457e41f58afe 0x21842bd857d0b62 0x7c42bf81ed04ae 0x17120f6c8d103ea) (w 0x73a0f8c14d019e 0x1afc3a241f580b6 0x15f42d942578b42 0x9da0f6c1ed0af6))) (q (q (w 0x1a04206425d84ba 0x9bc070897e8af7 0x16c1cc426f8876 0x1ae40d4866c8afb) (w 0x32c06986748aff 0xb40158aee8b03 0x1374571402b81aa 0x1a0621485b6805b)) (q (w 0x119235fc0330399 0x21862c0867506de 0xf041a5849b0861 0x9943a444318dde) (w 0x155a132c57903ca 0x142c53648bb8b42 0xbdc3f487f5125e 0x1afa464c1ed02c6)))))))) (q (q (q (q (q (q (q (w 0x160433a84650096 0x9962bb82648d7f 0x2336426829710c9 0x1e4a450c2eb1141) (w 0x213a468c791052e 0x8640d9497f852e 0x27fa10cc1cb039e 0x219a536c4cb09b6)) (q (w 0x72a56bc4f912fe 0x34c02584650066 0x282e4508a0a95df 0x24e442284f3109d) (w 0x22843c8827f0bc6 0x17c3e34afb852e 0x1f2c460405f8e0a 0x2bf625a891e8f8f))) (q (q (w 0x109408f810100bd 0x216c3ba895f09ba 0xf4c1ec8521012e 0x1fc57e84490cce) (w 0xd9c1b6823910aa 0x72c10c81cf034e 0x282c4508187033e 0x1d6c34386b50c32)) (q (w 0x1d6439687550e1e 0xcdc33586a90d06 0x14fc3a988e108be 0x1ecc2f685fd085e) (w 0x194c433405f8f26 0x7340ee81b2812f 0x69e10c894d0322 0x17e02f809710c9)))) (q (q (q (w 0x7740ff830f0649 0x25e4a6819103be 0x235a0eec7c70f51 0x196c0efc1dd0cc2) (w 0x3cc07a805f0cca 0x32c06a80bb017e 0x17e4e680cf01a6 0xcc20ffc2eb15f9)) (q (w 0x866468888505d2 0x14842c3802d1089 0x7fc224866707a6 0x1d5438782970f22) (w 0xd9c2f687590e5a 0x1aa433986a5034e 0x1d6c35a83370cd6 0x10bc2fe845f04e6))) (q (q (w 0x7fe29f875311c2 0x7fc466865312fd 0x2ec05f80f301ea 0x32c069805f0642) (w 0xf0202fc9cd01aa 0x199c1328a1b07de 0x35419a85810002 0x8620ffc45d0196)) (q (w 0x198443342198642 0x10c426184fd061f 0x2ec3aa870f09e2 0x19a438f866d0cea) (w 0x10bc3a9800104ca 0x2fc05a85ed0bfa 0x126c13980d501a6 0x1d6437b8447072a))))) (q (q (q (q (w 0xc9622e80f50a7e 0x1c140fb831b00ed 0x8c10581010206 0xbdc0928a0b023e) (w 0x216c3c9886502c6 0x7b43ea88390f66 0x12ec280865b0637 0xc941d983d1097e)) (q (w 0x13b430c84b50936 0x33c06380bb00be 0x2fc05a866b0e4a 0x1032192c0d501a6) (w 0x219c04b81cf047a 0x199c1dd84f91436 0x117406781ff09e2 0x99438486e10cda))) (q (q (w 0x19ac33986a50002 0x25e13980d501a6 0x1e4c18d84dd10c9 0x194c32d823d90b6) (w 0x31c27686190a02 0x34c3358725019e 0x1994433431b81aa 0xf4418d84f30777)) (q (w 0x112404b83b3076e 0x10bc2fe85ed064a 0x1d6c35a86e70ea6 0x1d6437b87550e1e) (w 0x2fc05d805f0a7e 0x25e07a80f3016a 0xc6e0b0816f0f79 0x1a404e82971445)))) (q (q (q (w 0xc6c10c81250472 0xfbc27e88d105d2 0xc8425a849b0782 0x112456b81fe80d3) (w 0x9cc21784f100d2 0xc8406780d301aa 0x73c4848a9280d3 0x5fc0c3819d02c2)) (q (w 0xa5c57d87b10f22 0x7b41908689119a 0x1d6c35a85010ca6 0x2761db83b30a7e) (w 0x1a404e84f312fd 0x19b43928265012e 0x17b433580010cea 0x1d4c139842f0bfa))) (q (q (w 0x1d54387875b0d0e 0x17c29f87590dee 0x35405a80bf0176 0x3d407980cf01a6) (w 0x1a43ae8ad280d3 0x19d44a68aee80d3 0x1c1204bc6a70d7e 0x3840738a0b033e)) (q (w 0x12fc04ec23d10ca 0x20e43d983c107a2 0x64457741ff90be 0x78413286a30002) (w 0x196c0ff400191c2 0x2ec27686190a02 0x17b432380970e56 0x1d6c35a80bf016a)))))) (q (q (q (q (q (w 0x1a423283f304e6 0x10bc2fe875311c2 0x12dc29f805f0936 0x17c23283f30002) (w 0x17b40348647012e 0x1d4c47080bf016a 0x9cc29f875b0d6a 0xaba0ffc5fd085e)) (q (w 0x18640ff82198502 0x247c17b87a883ff 0x1e0c0b687f4847b 0x186411e87a7117e) (w 0x12fc4338a7100aa 0x116c22280010782 0x191c04b80bb0d26 0x238405f80b50bda))) (q (q (w 0x14fc3ad86b50ea6 0x12d42fe842f04e6 0x16c5728370847b 0x53453882ff0e2a) (w 0x13d427f823d10ce 0x1a4c36d849b03fe 0x17c23283f309da 0x2d42f680690c8e)) (q (w 0x1d6c3a988e1017e 0x5362fe842f0a7e 0xf041e886530139 0x217c276861909f2) (w 0x69a04ec8390f66 0x19ac33986a90d4a 0x10c402d836706d2 0x2740ffc501076e)))) (q (q (q (w 0x17c23283f30176 0x1a432380970e56 0x1d4c47080bf016a 0x17f4139875b0d6a) (w 0x10bc29f87550e1e 0x186410c885f0bda 0x432d81fe813b 0x11941f987550e1e)) (q (w 0x17b432380970e56 0x1d4c47080bf016a 0x10bc29f875b0d6a 0x186404e82190bfa) (w 0x276139806900be 0xeb20ffc51b01f1 0xd1c42a81ff0092 0xd84349885f0782))) (q (q (w 0x191c04b846507e6 0x238405f80b500d2 0x9cc3ad86b50ea6 0x53422483450bfa) (w 0x10bc29f87550e1e 0x124c02f84ef0bda 0x186422d809d0a2a 0x27604e8665088a)) (q (w 0x13fc43380bb03bd 0x27602f809d09ea 0x40429b890f0e65 0x5840a6c1ed023e) (w 0x213457d87e9033e 0x1ec43c88845107e 0xf0425f8689052e 0x238404b84ed0002))))) (q (q (q (q (w 0x12d4190842f04e6 0x194c26140018936 0x1b0457741df8e46 0x23843ad86b50f12) (w 0x193c55442198ea6 0xdc40d582830512 0x12fc344823d8432 0x24c436d800103be)) (q (w 0x11941f9849b0a02 0x17b432380970e56 0x1d6c35a875311c2 0x17f421782730a7e) (w 0x15f41ea81de8003 0x111c24d85010002 0xfcc05d87590dee 0x191c04b872b08ca))) (q (q (w 0x238405f80b50bda 0x14fc3ad86b50ea6 0x62fe842f04e6 0x58426e819f0299) (w 0x211441f8afb0fd2 0x13b442687b10f22 0x8f434482970642 0xedc28086530d12)) (q (w 0xfcc49886db0696 0x25c39586ef08ca 0x1ad43a988e10c8e 0x11242fe82730eb6) (w 0x10bc29f87550e1e 0x1f2c465414d8bda 0xf0445c87a30ca6 0x80404c41df89f2)))) (q (q (q (w 0x98435e823b039e 0x14041df849f0e92 0x69c0d2807f03be 0x1a6c35486a502ba) (w 0x19ac33986e30d06 0xe3c1b480f902ea 0x53402d8367068e 0x1a1c34980010892)) (q (w 0xfcc05d87550e1e 0x191c04b872b08ca 0x238405f80b50bda 0x14fc3ad86b50ea6) (w 0xc842fe842f04e6 0xc1c2e888ba8003 0x1bc40d58ae50512 0x24c436d8297109e))) (q (q (w 0x17b432380970e8a 0x2384139875b0d6a 0x10bc2fe853f0ea6 0x1bfc29988b880ff) (w 0x19b420483d5028a 0xda42be849501f2 0x111c03f838d00b6 0x116c2228619096a)) (q (w 0x1d6437b875b0d26 0x17b432380b5017e 0x1d4c4708a6708ca 0x26621785fd0a7e) (w 0x5360e5894d0399 0x18d429a84dd1195 0x22e43d186df05b2 0x15cc2bc81e503c2))))))) (q (q (q (q (q (q (w 0x3e41e08673028a 0x16c1a38369092a 0x264224807f071a 0x186400084ff14ce) (w 0x1c3c349845b088a 0x2ec27687550ec2 0x191c04b846507e6 0x238405f80b50bda)) (q (w 0x14fc3ad86b50ea6 0xc842fe842f04e6 0x155c112830c8003 0xa0c14485d104c2) (w 0x19ac1b886e10356 0x1b6c344897f0432 0x238423289310eb6 0x197c19085fd0ea6))) (q (q (w 0x16c0ff407f8c8e 0x427984f500fe 0x1a423283f3013a 0x17c05d80bf016a) (w 0x1d6c3a9869311c2 0x10bc2fe85ed0a7e 0x17e32d881a8003 0x1a606a82971005)) (q (w 0x1a403fc05f1009 0x13e440d40698002 0xfcc40a880712da 0x1fe000807e812f) (w 0xda433a81df1035 0x2d405f8807012e 0x236c217846507e6 0x14fc3a988e100d2)))) (q (q (q (w 0x25e00080bb0bfa 0x1eb413f810114fd 0xda43c486f104b2 0xf0433a88610052) (w 0x112425a849b1232 0x205440385ed012e 0x2d405f87550e1e 0x236c217846507e6)) (q (w 0x14fc3a988e100d2 0xba414b88030bfa 0x204403f80bb0f1a 0x137446440978002) (w 0x1c9428086531032 0x201c22286190cd6 0x2663d6881107e6 0x175c49c8a691035))) (q (q (w 0xdbc40985410462 0x206a04ec3610052 0x116c04e809909fe 0x10bc23280b5017e) (w 0x1d4c470806911b6 0x204414b85fd0a7e 0x405d878d00fe 0x236c4bc8097076e)) (q (w 0x14fc3a988e100d2 0x62fe845b0002 0xb2034c6190562 0x20ac41a807f91fe) (w 0x1a406089ab13e6 0x23fc31e40698002 0x26632d8836812f 0x103c212800900ed))))) (q (q (q (q (w 0x84c2c98629092a 0x190429b81250a6a 0x5bc26e802d05e2 0x27cc41a409d83da) (w 0x14841e9866683bf 0xd9c1b684b70892 0x19cc35486a5034e 0x3cc07a85810cd6)) (q (w 0x1ad42f6882f017e 0x1cb43aa870f0eb6 0x34c06580d50eb2 0x17f422f8337139a) (w 0x14fc3a988e1085e 0x13cc41b40cb8182 0x30403480010196 0x32e060880080d3))) (q (q (w 0xe9a000c00100d2 0xd8c55240698846 0x196c46740f58692 0x78632c83ba834f) (w 0x1d220f2c1bf0ac9 0x27a20ffc5790aee 0x161c2db42018cb6 0x8962d285688433)) (q (w 0x63e12d8189031d 0x235a11ec5950a99 0x12e437f4265923e 0x161c2a742d9897e) (w 0xc363f2885a860f 0x280212ec2d104b9 0x25fc41b43258a0a 0xd1c1b480f48697)))) (q (q (q (w 0xd1e3148a0081eb 0x1cda1b8c6651181 0x177c2a3438f8046 0xefe2ec85468777) (w 0x29f206cc0d910e5 0x7da1eac82d11fe 0x7b449f41f783da 0x10360f6890887b3)) (q (w 0x267a212c1ed12c9 0x7b416d443183da 0x111e0f689be85b7 0x27d21ffc1ed07fd) (w 0x7b44ac445d83da 0x260f680088927 0x3a125c1ed0495 0x7b4009400f83da))) (q (q (w 0x127e0f686ba8027 0x28aa25bc1ed1499 0x7b43eb44c383da 0x13c60f6890e89df) (w 0x266a28dc1ed0fa5 0x71400041ed83da 0x15ce004874c8a67 0x1cca2c0ca6113fd)) (q (w 0x1c2a323c0090026 0x3c3a1464f8026 0x16e2333c0090026 0x30441b46838b32) (w 0x1a6e32f88d68d0f 0xc6c3cf81690f0d 0x1a8e15180008637 0x15ce009800f0ae5)))))) (w 0x1a8e43386a30d0d 0xece1d983b70a01 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,756671264831758421),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,515044718053547161499015979150),(16,972891882211819653),(21,103374595089849082835968007),(22,1139540463197888669),(26,129659876868988179732037639),(47,92367097438248),(52,1013428676904665284),(62,14462598659849064669190),(63,76472859994752159264505908),(75,9335178522162235408436),(76,98964167204916),(78,626472621581253276056335949981),(85,5111776354931606614421562975297691),(87,968373436358566035),(98,25389877416327517323706372),(101,98967321485352),(108,11437512798288868728851),(119,117658348609669),(122,2150158273491421285300415744196626),(123,1491011),(126,10404382508832086253586),(134,120960709206217),(135,7969930301278451712136),(136,981889732597473426),(139,1139547607808778304),(140,2576128490155799620174094440783916),(153,8228238752157246136460),(154,8228238736214193266828),(155,1013430876867518665),(157,68010268423848631332905102),(161,139101979844796),(166,732948758678933967724783665156),(186,27381252195),(187,139103322169557),(188,72241804197143181134528713),(189,130857387352239),(190,139103322087600),(199,3456788386828252150479121295447848218536230916),(200,1315079681447600132),(208,810742502202318980),(211,8121049153),(215,421967749342159459622661963987299036446724),(216,10847144907794660253702),(217,10847144912193109417990),(219,1040455773166313607),(224,819750800968704134),(225,1035925232349929606),(233,11437512780696078565398),(238,1139510219983552540),(239,138550545686580),(240,12885893217),(242,9076838540037124972679),(243,311992928795602618697247981598),(246,1040433780048076967),(247,1139528917520589001),(248,3468379737512246239240),(250,10920940906132697063460),(251,102266259734690),(255,15237542093418975084594),(256,138551351042169),(259,8117553784115428581533),(268,139104194527408),(272,11437512780695877312527),(273,972894631259349149),(274,9076838540037124907174),(278,869298093920936096),(280,74357461319984127709347974),(286,1139534963693428900),(291,7674633752569565028492),(293,869296994543485073),(295,139102180974737),(299,38085258972469627871150124),(302,11363757363134139375652),(306,120958896554108),(311,959367336615452819),(312,139101979811997),(316,109961632456776),(321,1396149973036613654),(325,1121513960731312182),(326,2109625640725028683870277619466262),(327,118761551708253),(348,126035017979635242799349786),(356,9076798002144061571207),(357,9076770979996205965462),(364,119688268305299409180672066),(365,869298644079460514),(371,9187586565073077551230),(385,100059920719903),(387,16980148388),(390,9335047902374241239068),(391,105561573007481),(397,869283245211238428),(398,549703412597448901392638066830),(402,8302039249149591019646),(403,16711868617),(409,8302034751047723122833),(413,123709353959560),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,1139548708260118654),(421,106111328239668),(422,1459212463857246212),(423,135804183290057),(431,954875284611965060),(440,123153759019073),(448,74357129229057803783684231),(450,963883583378350214),(451,1035941177416278150),(452,1035945575462789254),(453,1035945575865442438),(455,98967322140813),(457,15839387824),(463,819741999438938135),(468,972894631460675782),(473,12913288357932668919838),(474,139102516682909),(476,7563957791726800871560),(477,16846258372),(478,972891332455989384),(479,16577822916),(480,15053020595190753755202),(482,923326993851793540),(484,932334193106534532),(486,986377388634980484),(487,119860593524899),(490,882804491333451828),(492,8302007725051375820960),(504,108203214755541699263078479),(511,68009604521225754697244822),(513,93696437024588977114857494),(518,869299742987010207),(530,1139514621251829917),(536,851279847053607069),(545,981902380739747986),(547,869298643609600157),(549,124259109470341),(558,1139516821281816738),(560,1540282755446259734),(563,1860038328989564950),(564,118211795869897),(566,26297162157928486757777430),(569,999917878962077846),(570,999917878961954963),(572,1013428127551529110),(585,1139514621721690274),(590,136905774579798),(591,76471974551041019588370577),(597,129756265054383),(600,1130525566757953671),(603,106115355779234),(608,9076798003793396162710),(609,65894390187793823386845316),(610,2515281262251981704483690610999300),(631,76473265994280557752893597),(632,1013429776953188487),(635,117658348167263),(648,116561118240852),(653,981897982156251301),(658,15839420612),(665,544992735355641897),(671,1693419987324821589),(682,886400735498763035596462563379),(685,1108009767241474203),(689,130857387475110),(691,7564052382712339865754),(697,981897982156111924),(698,1648378493358686254),(701,262472305868950137102397882384),(702,12101532530700077006889),(703,17613609726801645310645872814238875652),(704,4564081967968275707289125445165120),(706,200118431744044),(715,180871810433032),(719,7084401004151520624668),(720,1648386740299874350),(725,129757808558254),(730,130855843766437),(734,1396180210076278806),(738,3468379737510031573000),(739,1017921280006226052),(746,139104932864213),(762,129757540229301),(763,954875284611965093),(784,950367285595668612),(791,1139529467276435661),(793,1139548159779242141),(803,8043708269823003770934),(807,76170370343991457789018236),(819,1035947774888738918),(820,1751936540138848260),(821,1769950938648330244),(822,1787965337157812228),(823,136902150701110),(824,32038895664264827462058000),(825,1823994134176776196),(826,1842008532686258180),(827,945855437886111891),(828,31133308234815862091358230),(829,120960776315013),(830,3547445),(831,3481897),(832,1071986468787191953),(833,13960085615),(834,3514641),(835,12080627797),(836,869298644079050780),(838,10367601642015057035286),(840,3514649),(841,3547417),(843,3514655),(844,8302034753247350349981),(845,138546921807969),(846,3350817),(848,3252517),(849,4649124499310162649152),(853,3252519),(854,252559716987521837668862312452),(856,11474406286437630132246),(858,3547433),(859,2555846082366163931527589801771038),(860,1783483730447679532),(862,1819512527466643500),(867,126035018231867610875183154),(869,2531609),(872,7261870196599025378302320429162534),(873,3383607),(877,3547447),(878,9335065929974743187652),(882,995412079304810661),(884,3252549),(885,13872496543863465910313),(886,1139548160517750965),(889,136905708282057),(890,3481929),(891,3514697),(893,756685010740740136),(894,900800198816596040),(895,14610298737421724516418),(896,954843394345042004),(897,15839133777),(898,864771401797632064),(899,11216408561937858002960),(901,1134987379439861884),(903,3416405),(904,139102986444981),(909,9335065929974206242976),(912,16980082875),(916,80273342496894),(919,963850593599782998),(921,819735405523927094),(922,1139534415280120018),(924,13245293721362373451798),(925,8302039248048467902494),(926,2941239),(929,1035908187637710950),(931,3481959),(932,124826092412252981700476978),(933,1008886589873487968),(934,810728206269186100),(935,16980336853),(936,1117012568181407864),(939,299617157098853683939135242248),(943,1040455772025577638),(944,3416445),(945,12654997893409333985302),(946,3383679),(947,136904701649097),(950,1540278906820018231),(955,103374594981762691779313686),(970,981901280825409620),(971,76472675594872015193186460),(981,1062976520485282005),(986,69823657410009289765077124),(997,139103321890973),(999,139102516584605),(1004,72241804197143180798927044),(1005,139104060408019),(1006,1035937876733272169),(1008,15237433991081509568534),(1012,139102919237789),(1014,1013427027637182621),(1016,16980082852),(1017,8052963399303364416785811996065796),(1018,74961702850860256048349344),(1020,7261870196598804012843447135625254),(1022,139102986346669),(1028,16912425025),(1041,12618117933655130808342),(1048,1013431976446255264),(1053,71939609680760917881831558),(1054,767579650548917667905761894433),(1064,9224412492627606724791),(1065,1787965339640979460),(1076,136905708282069),(1077,9261373529272213880982),(1078,887308094182588581),(1079,138003474981060),(1082,8707881120222623891621),(1083,124809335447748),(1084,1062973769558425768),(1085,1116998822607650870),(1086,139102986338472),(1088,1116972980930379896),(1092,846844682976043694842144284694),(1104,1139514621720789020),(1111,981902380337037398),(1132,12618036868861838114889),(1133,12618104422856248696854),(1134,779213455983091866),(1135,14228111413),(1136,3383639),(1137,255044061059611549399232200712),(1138,2547993),(1139,923346238124040346),(1140,16980590812),(1141,16980345051),(1142,436896997308620808),(1143,292182262238213492791027351569),(1144,8302007728900270194847),(1145,1540282755446104086),(1146,120960776315027),(1147,11437373172956055117855),(1148,846776247694729353),(1149,6936696435076882391180),(1150,972894631594893445),(1151,130304208502836),(1152,130306355986516),(1153,1139548160517480629),(1154,139104798736604),(1155,9297884160865784561694),(1157,12618104422856248672275),(1158,9150310206077084893214),(1160,15168282825),(1161,103669742931986839857840166),(1162,2548021),(1163,16980394180),(1164,8302025731202339807386),(1165,1693419988264484917),(1166,1013428676904665224),(1167,16980345020),(1168,139104060145843),(1169,1139548159443738805),(1170,123709823836373),(1171,12618036865013211799574),(1172,16643973207),(1173,3416373),(1174,16711950551),(1175,139101979771037),(1176,3383655),(1177,16980492496),(1178,16980492464),(1179,129756332302505),(1180,1139548159779184797),(1181,131407076188334),(1182,139102986404027),(1184,139102180974761),(1185,118761551708361),(1186,16711999704),(1187,1013430876733325513),(1188,15168315597),(1189,11437512798288398827539),(1190,1315079681783144452),(1191,124259109773476),(1192,9076816018191502762162),(1193,136903493566665),(1194,136905708183753),(1195,102767402548323564393242706),(1197,11363716799950899028004),(1198,1693419988264484949),(1200,1139542110049312935),(1201,11437512784544503603238),(1203,846844682976075229385384714262),(1204,3514711),(1205,2810167),(1207,138550545711189),(1208,15168282820),(1209,105563586043937),(1210,16711868629),(1211,1400671166997774358),(1213,100067437764742),(1214,12654997889560707645462),(1215,106115019817014),(1216,138548935098421),(1217,15168282788),(1218,1860038328989499447),(1219,92367366135848),(1220,12885925985),(1221,15973589168),(1222,116556621946964),(1223,98966516178996),(1224,100063947530294),(1225,67102393593621030745907350),(1226,1261030437799772177),(1227,1396185707164516383),(1228,9076816018191838306482),(1230,12101532526851584983081),(1232,12618144960200697258015),(1233,11437373174605322436639),(1234,75566055071195379098968221),(1235,16980394148),(1236,100066027806774),(1237,12080873557),(1238,139103388934308),(1239,136904701427878),(1240,9224227824150620070042),(1241,1544801199621595221),(1242,139102516641949),(1243,74357239914028594649227462),(1244,116554742792257),(1245,9076811514592278274246),(1246,109960826789897),(1248,8117414164280978440349),(1249,1013428676904648840),(1250,135255904018598),(1251,1013428677844263072),(1252,8302021240249377882269),(1253,1108012517093335079),(1254,4464580491881843695638),(1255,130856984846512),(1256,75564874335441879278280861),(1257,8117414171977224282269),(1258,89464348038150891925479432),(1259,12214804599),(1260,138552693170293),(1261,16980590780),(1262,1135023662853726292),(1263,138550679904310),(1264,127008023036070),(1265,1116998269227999352),(1266,129757473218736),(1267,136347831435329),(1269,139103389122724),(1270,9076816013242291151026),(1271,15503753380),(1272,136352327770232),(1275,1135006070667681844),(1276,135255904018630),(1277,1013430876934627488),(1278,138004548583588),(1279,981897982156210240),(1280,119860593524862),(1281,1261048030589878294),(1282,11437512784544503578655),(1283,9150553421901131186296),(1284,9076798001593970114583),(1286,58337607564905673344139280),(1287,1396146124343336982),(1288,1076477972109123718),(1289,36574359997418661516328968),(1290,138546787590241),(1291,136353804632183),(1292,1139531664957284516),(1293,12101532530700077023273),(1294,108312969494662),(1295,15680200863405396246536),(1296,3800466176181677662239),(1298,106114751381520),(1299,11437512780695877238815),(1300,7637744768021773295756),(1302,1108012517094252719),(1303,9335169515514481582200),(1304,89464348038150891455676424),(1305,869299194304913553),(1306,4685720713594600153096),(1307,1013431975707672733),(1308,1117012568382709880),(1309,76473708657583836319948920),(1310,609136323133382041686701817990),(1311,10367592637564782788676),(1312,999917878961578119),(1313,139102516781244),(1314,2287643984012358369288),(1315,14430150857),(1316,136903963369685),(1317,139101979713693),(1319,108202698242201285109932073),(1320,8191327264457543311495),(1321,8523409192380991725769),(1322,963857187447693335),(1323,139104999710901),(1324,11437553330685045162015),(1325,7674638256168252850309),(1326,1396151622304055327),(1327,8302034751047723458720),(1328,8302007724501753921695),(1329,1035950524204638342),(1330,92367365873704),(1331,12618104421206981230623),(1332,1134999473597915176),(1333,13960323248),(1334,8302030241949530955840),(1335,103367622112502831582208031),(1336,1261055728781877256),(1337,120960977641668),(1338,15168086189),(1339,465525886210949823445525536671426889138180),(1340,15839584420),(1341,15237542081323005001750),(1342,15839584452),(1344,123709823819977),(1345,12618036868861838041110),(1346,136905171460193),(1347,1652857348336697348),(1348,1013430876733251744),(1349,1139540463198052540),(1350,1013431976446206112),(1351,1013431976379097248),(1352,136905774579814),(1354,1261048029985816593),(1355,3088695),(1356,1126035162276708530),(1357,16980435108),(1358,1008926177124515936),(1359,93998336402091954316001318),(1360,8338883196601329025156),(1361,13909376486572957155350),(1363,7121298999746992775313),(1365,136905708200137),(1366,139103322153148),(1367,139103388999853),(1368,136903694917833),(1369,16711852233),(1370,933442456991607486040481513494),(1371,139103322054832),(1372,1693419988130267191),(1373,15436030071),(1374,116558702215221),(1375,9076870067985174880457),(1376,14228357173),(1377,1067474069577007261),(1378,1013431976714756297),(1379,11437553347727475515423),(1380,4503229787095005882048728666259588),(1381,17614096571487847391846150224063021060),(1382,1013431976714305681),(1383,1022421581635739802),(1384,1396163717401862197),(1386,1540300897388216351),(1388,1062973771102126280),(1389,1108016365720846471),(1390,8523368657784919343254),(1391,93696104915640006664953897),(1392,1067452079008948356),(1393,1139540462862344349),(1394,11437445230550092947487),(1395,8302034753246813757597),(1396,1261024939570503688),(1397,1013428677710028996),(1398,1860038328989442086),(1399,6937316980619277223369842771656711),(1400,1062973768954380456),(1401,103367511432038389123571731),(1402,549705528586604144961552375943),(1403,8302034749398522790045),(1404,13909376504166485573687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xede00480130df5 0x2352c0c10f5d 0x3c32746a78532 0x2024351464f8012) (w 0x154e2a981b08d47 0xc1a35dc0c11055 0x1d543878449068a 0x17b421781990a7e)) (q (w 0x1a8e34380010d46 0x2fc07c802b0989 0x1afe1518838898b 0x1b0621789b30ed9) (w 0x2d405f802b0ce9 0x1b7e06e85fd01f2 0xa0c01980bf0cd9 0x238436f812901b2))) (q (q (w 0x1d6c3a986db0d26 0x3742fe86c10a7e 0x12fc16c83c10d6e 0xfcc351849b097a) (w 0x12ec26244bd8d82 0x35424d85fd0a2e 0x1a4c36d86c107e6 0x14fc3a988e10eb6)) (q (w 0x90412481f687e7 0x1eca25dc1db0937 0x1ec2262c16302de 0x154c3a4451782d2) (w 0x206c14e884e8aa7 0x221c25e830f0a66 0x1a1c353884e861f 0x3040ee8836897b)))) (q (q (q (w 0x221c35183f30176 0x77625e830f11ae 0x207a187c6a70d7d 0xc3e187881d053a) (w 0x521f9c0d51399 0x560048013001e 0xeda25ec2d90891 0x3c32343b7801e)) (q (w 0x1a8e18881f68c8f 0xfcc42786a7106d 0x6c20eec0c103ba 0x19640ee41b1843e) (w 0x1ade32981dc8d4f 0x273a28bc5171089 0x26aa35fc2510fb2 0x1b7e4158445013a))) (q (q (w 0x75403b84150145 0xc242a941938326 0x154e14382890c9a 0x96413f88f90325) (w 0xf44007808d0aa6 0x19d433583c10d52 0xa0407b87050052 0xbf40a0408d8546)) (q (w 0x7dc12c808f050e 0x1c4078827f0012 0x234001819700e6 0x47c08181050202) (w 0x228418684c5024a 0x2ec05a80bf0f26 0x216c3ea88650f66 0x116c15180d50d82))))) (q (q (q (q (w 0x14cc2fe85ed085e 0x13f427c84ff09da 0x1b6c140875303ba 0x20d2046c53f0eb6) (w 0xc3c046881f0dbe 0x186422d84ed0d6e 0xc3a046c6a70002 0x6046800107e6)) (q (w 0x16ca046c3150d45 0x1964415419391fe 0xc3e1a48aca832f 0xc5605a80bf0ce9) (w 0x60ee865b0001 0x20eec4130a6d 0x161c1dd40018182 0x12dc198434991d2))) (q (q (w 0x9fc17b87a28777 0x66433088cb0176 0x217c3aa86c704b2 0x17b421782a30a7e) (w 0x20542bb85790bfa 0xfce000882f0a66 0x96c55c81ff0ea5 0x217c0d3800083ff)) (q (w 0xfcc0ff8849053a 0x17f42998001102a 0x1592000c42f0bda 0x2ec3d241a7947a) (w 0xfce05d87a883ff 0x26b2299c0bb0f3d 0x16942b0453f832a 0x15de26587508aa7)))) (q (q (q (w 0x14e429a8a370826 0x105420f87508af3 0x1a8e489876c8c9b 0x28ea353c4290a75) (w 0x1d4235bc6290a16 0x1adc3fa46c18a16 0x58c46982f71272 0x1b7e28581dc8d6f)) (q (w 0x1d421efc3df0a6d 0x1b8632286290b1a 0x904371c5a70b6d 0x7da373c4930c76) (w 0xf841af46f18b2a 0x132c26d80128df7 0x1e3c178881e8e13 0x1c7e32e881e8e2b))) (q (q (w 0x7dc3a885a7139d 0x18ac314858d0936 0x25043fb86410c8a 0x158c46147238846) (w 0x1cb60ab88ee8e4b 0x1cde38e86db0b79 0xf6c3a2c19b06bd 0x18f42ef85470a92)) (q (w 0x414c884a8e93 0x104c373475d854e 0xbdc26e87228dcf 0x136c2bb472391a6) (w 0x16241a8854e8aef 0x415189f08f0f 0x13fc47787808f13 0x27ec3e0814502da)))))) (q (q (q (q (q (w 0x137449787510d6e 0x224c46982f70fd2 0x11140ff845b092a 0x35445e860b085e) (w 0x1c8c0ff46b791aa 0x1e2435bc6b7117a 0x218a391c0010eba 0x197446a475d8546)) (q (w 0x1c8e00087230f13 0x1d723e3c4a109cd 0x1c8e15380010e46 0x195c3aec2a9103d) (w 0xe5a3e9c0011066 0x3ec09547d780ae 0x20d43e9883681f7 0x7b42a9412b8e46))) (q (q (w 0x7b62ef862b03ee 0x64c129872d0ee1 0xa1a0c9c5990c92 0x1c6436d87470aaa) (w 0x155630589270e3a 0x7540cd817d06bd 0x20b41ea8541134e 0x10bc41281930aaa)) (q (w 0x354222860b0c62 0x20cc150881d0602 0x7544f241938002 0x187c2ec8587134e) (w 0x44198193091e 0x1c8c41b87230256 0x64e32e88368257 0x1c8c09581d59056)))) (q (q (q (w 0x439188330eba 0x132426c85728257 0xec41fa838a87ab 0xd5c2a743ad875a) (w 0x10643a845558336 0x1c8e32b88d28c93 0x14ea396c41d06bd 0x1d442bb87d3883a)) (q (w 0x15e62bc85050a16 0x4aa3f2c65511a9 0x106c2dd412b8182 0x20562478a8c900f) (w 0x211a424c657109d 0x47242fc6070c16 0x195c4604861820a 0x221632a886690e7))) (q (q (w 0x28a45dc65d11ad 0x1d8c46d48c9810e 0x132426c87508ec7 0x100e12d8402919b) (w 0x269a2b4c3850ad1 0x12aa468c8e90bbe 0xb9617284250936 0xb94390849b0725)) (q (w 0x154c0fb42e58b0e 0x104c20e851a8727 0x23443cb83490c52 0x3fc097479791d2) (w 0x24740ec89a681ff 0x23e606187a8825f 0xb9426884e51401 0x63a272c7ff11d2))))) (q (q (q (q (w 0x25f4231418f831a 0x243e248861e9213 0x244e1fd83f50a6d 0x8c248ec117103d) (w 0x5644ca492f9422 0x21b412685ba9273 0x15042a385490746 0x187c095893f8b0e)) (q (w 0x116c222890f054a 0x109c34149418a2a 0x24e43b8855704aa 0x19e434585d1104a) (w 0x3540d587e11212 0x1c643a388010d07 0x20b440e80d511b6 0x13cc301842f054a))) (q (q (w 0x4ac4a080c1053e 0x152426c85f68e33 0x24262c3887d14fa 0xc3a4a0c4c9076d) (w 0xa94415430f866a 0x8ac1198330866b 0x16540fb822d0ac2 0x18cc0b7802d0c56)) (q (w 0xa943e689ab05e2 0x1fc4d546338a82 0xcd4152807f8c62 0xa9440049598182) (w 0x1c6638c895892bf 0x151c2a482ef10d9 0x175c4acc58713b6 0x4ac38c82730bb2)))) (q (q (q (w 0x35439c868292cb 0x180c217882d103a 0x18342eb8a5709e6 0x257c4b287190c22) (w 0x26aa095c12b12ca 0xc2c3b1468385e2 0x295c03f473989fe 0x4ac38c85d7066a)) (q (w 0xa9441b407f92ca 0xa7c40e407f80fe 0x1fe060807e8257 0x2472095c2a50255) (w 0x1fe03f83358182 0x124238cc5a30ac5 0x116c222861f127e 0x1d8e15282a90a2a))) (q (q (w 0x6ac4cb849f0d49 0x26ac1788763105a 0x24e43b886db0f9a 0x180c46d871d0d26) (w 0x200409580d509e6 0x111430f84910552 0x304152851508b6 0xcd619a82a50d0e)) (q (w 0x127e422848f107d 0x30441586331059 0x2092319c335054a 0x15bc060882b091e) (w 0xa9430f86330196 0x18ce03f83350552 0x15040e281171211 0x1d8e060881e8d4b))))))) (q (q (q (q (q (q (w 0x1a94484c805054e 0x187c42d848f088a 0x2422352c633066a 0x2154352885d0ade) (w 0x187c319885b091e 0x256203fc07f066a 0x17642eb82a50552 0x5a43d6433580fe)) (q (w 0x71408b82aa8c67 0x1fc30883351212 0xcd62d185b880ff 0x7da352c5a30b61) (w 0x9c456c49098116 0x1ce249fc5410b0e 0xbbc0a1473981ba 0x1524013886d06be))) (q (q (w 0x25662a085870a8e 0x152a114c2290ac5 0x15921abc357033e 0x50c1af40438086) (w 0x16ea4b2c19f12bf 0x12dc1a8851b0822 0x25b62a485470c52 0x117449ac5a51269)) (q (w 0x25f639084b692f3 0x26560bf8185134d 0x25b249ac4b71269 0x161c4ed87210bbe) (w 0x279432c88b692db 0x161c4b682df096e 0x26544b6499b8fde 0x25e24d6c959133f)))) (q (q (q (w 0x26b416f8995096e 0x26b64b6889692f3 0x25924d9c7ef12d9 0x25642a4854705d6) (w 0x25963ee85410b0e 0x161c0cd895f0a8d 0x25b24afc541134e 0x26fe03f88930fee)) (q (w 0x273640587c912d9 0x276c25a85df12ad 0x20ca4abc587123e 0x26fc17589e58182) (w 0x2740ff49bf80fe 0x2a7c144409d888a 0x1a0a2dfc5c30b7e 0x25b441f45c385d6))) (q (q (w 0x25b444746838fa2 0x7144ac889093d3 0x25e44d949f38ada 0x714222827313e6) (w 0x20924d9c0010ada 0x255a4fac99512da 0x1c5c38785ed085e 0xa5c34180d51046)) (q (w 0xeea341c9b313ea 0x1c840b483bb881a 0x22443db8541155e 0x27a44cf89950ada) (w 0x1a0c4ca84ff09e6 0x26b400089b313ea 0x25e44634683932a 0xb7c49a899a9123))))) (q (q (q (q (w 0xbac4f9889108ba 0x7142b689950d06 0x1a0e4e68001088a 0x1bf2448c1450661) (w 0x24d60098009001e 0x247c2dd84c90826 0x27a44b6817d0b0e 0x1a0e32c868304a2)) (q (w 0x255e06a80cf0a2d 0x26b4341c9950d05 0x26fc34187ff137e 0x1fc4f246838b86) (w 0x16cc2d2845c92f3 0x23fc128895f1337 0x30431887cd105a 0x25e4000856b12ca))) (q (q (w 0x257e341838d088a 0x19e40ff893f1185 0x24fe06a8445071a 0x13b4279809d1179) (w 0x1a0c03f845b127e 0x27603f895f10f6 0x257c04e82a3102d 0xa8c4b2409d80fe)) (q (w 0x274000838d088a 0x235204ec68312be 0x257a04ec09d00fe 0x27400089650546) (w 0x2762228683071a 0x1d8a341c3750e31 0x104419a4719813a 0x1d8e2c685ba866b)))) (q (q (q (w 0x27fc2d284110b61 0x276c390862903ee 0x8a249fc5870faa 0x16942d885b30736) (w 0x151c1a8893f0926 0x215442e8541155e 0x161c3ea85710ada 0x25841d284ba8453)) (q (w 0x90442a85b30b76 0x217424982e30ad6 0x15242ef854113b6 0x8a44028199060e) (w 0x218c00087d50b0e 0x1fe38c807f013a 0x280204ec4d10c81 0x168c55f42298b46))) (q (q (w 0xe6e2d385b085c7 0xe8c1d2c2030b75 0x276a1d1caf10a92 0x161c2eb85d910f2) (w 0xe8e1d185468977 0x209437981d500fd 0x15220eac4bb0182 0x1fa1d2caf1074a)) (q (w 0x80c2a444d18f12 0xc84158471995e2 0x25020eac1d500fe 0x184448747898e36) (w 0x243e0d1856290f3 0x18ac49fca2d03ed 0x50c2fb49418bbe 0x276c2ef85470a92)))))) (q (q (q (q (q (w 0x1974463495f8b0e 0x25e626e89aa92c3 0x21f4222845b10f2 0xe3403f83210556) (w 0x134445e41d583aa 0x1e924d9c1d509a3 0x247c26e89bf8186 0x23a42ef8af0939b)) (q (w 0x161c26e82f913d3 0x75441989b3139a 0xbe44df883285f3 0x18ac37841d583aa) (w 0x1bc64b5846285f3 0x19124b5c04b01f1 0x109417cc64105f2 0xaee15d82fa884b))) (q (q (w 0x109217dc9850d15 0x62413b49b389ba 0x27362568112937f 0x2b605684af0885) (w 0x12be1368851059a 0x15a2027c04f0399 0x15a6047808b046a 0x252a428c48314a5)) (q (w 0x17bc55c494b8c16 0x36630580d893e7 0x28b2201c6050805 0x10cc53349f58c2a) (w 0x27562b689d493ff 0x2b7a375c5ef0dd5 0x182c57c4a0b8c12 0x3d619b80f49423)))) (q (q (q (w 0x16fa39cc60b0e71 0x8bc2b445bf8c12 0x6b60d687f88ad3 0x6b2015c60b0055) (w 0x17e448d41ad8c12 0x1bb62c386ec8ff3 0x288e37985d70bb2 0x16ec2d8822b03ed)) (q (w 0x28ae2ef8411155e 0x161c4af827d14f1 0x10442d385b8945b 0x28f60cc89a69477) (w 0x1d263a482410b75 0x1b02526c4bb0c3d 0x197445e46c18a0a 0x7dc2ef8aae94a7))) (q (q (w 0x8ac249872113b6 0x16942494a578b62 0xd7c20e81430b62 0x150453c8547033e) (w 0x1cf42ac41438b0e 0x1cf652b8ab68ab3 0x1ea252bc65d1401 0x7da533c0bb0cba)) (q (w 0x1c845154a7f8b4e 0x295c515c9db0b0e 0x299c17b8a4b0fd2 0x28ac54e4a5780fe) (w 0x14cc17b8a4b0fd2 0x19743ff47e994ae 0x1fa603f87e90fd6 0x182c35185d108d9))))) (q (q (q (q (w 0x1fa40ea46a381aa 0xbdc222895e8fd3 0x292e03f8a671457 0x7545258a2b0a65) (w 0x2ec3c547e98fd2 0x28ae05d878c8f17 0x13fc06e86f114b1 0xa6c4d446f18c16)) (q (w 0x58c29b4a4b8f96 0x6ac2b7828c94af 0xa340a187a0851b 0x2ec06a8a2304f2) (w 0xc043c5842f088a 0x1f2c1f98a2b00fe 0x7560ea87e91496 0x14da146c8f9106d))) (q (q (w 0x20ca511c1630d82 0x1f2e0ff80c10f96 0x1c7a0eac1d50fd2 0xc8406088370182) (w 0x25a35dc6bb00fe 0x18c4247861f0bae 0x1aec06089ab09ba 0x18c447f8748812f)) (q (w 0x1f344d984dd088a 0x75406080971356 0x2ec3d040978d76 0x75415380968d77) (w 0x2792268c4d1012f 0x1adc4254749812e 0x25c0ea86310532 0x25e3a484d10a2a)))) (q (q (q (w 0x196c04b837100fd 0x1bb20eac09700fe 0x18542a08aaf1282 0x206c2b688c686e3) (w 0x1f74211873c89a3 0x44ca858706e2 0x1fc19082af0562 0xdc60ea80970c32)) (q (w 0x1ade2a0887514f1 0x26542c384dd09dd 0x146c21186a489df 0x1e5c26484d906be) (w 0x151c0cd81d509de 0xc84222854114f2 0x13be2c3837100fe 0x1ca228dc6651055))) (q (q (w 0x26cc47c40e781ce 0x265444b8ab70482 0x13bc0ea88c70ad6 0x196c04b800106e2) (w 0x1fc04c809700fe 0x24f40fb407f812e 0x241a140978926 0x1b9c277c00f0026)) (q (w 0x132426c85df13b6 0x6644ca88d1134e 0x1fe1b8807f03aa 0x226a0eac5df0c81) (w 0x18f2352c8a30ece 0x161c1d146e78c52 0xeda1d1c541128a 0x2b8a39ec4cd09be)))))))) (q (q (q (q (q (q (q (w 0x16942dc474989c6 0x1e5e03581248ecf 0x1fa628580870281 0x21d626484d90f29) (w 0x1d4247cc541129d 0x1e6a47fc4cd09be 0x1fd249ec4d509ba 0x61c46847f58a0a)) (q (w 0x279613682949367 0x1e52525c4350d59 0xc245254a59882a 0x23844c287e108c6) (w 0x35414080f70c16 0x299e24589449497 0x16e2546c60d12a9 0x13143c94a9384aa))) (q (q (w 0x2a7e0b68acc898b 0xf3c00780130679 0x25aa552c35d06b2 0x10e44d240d381a6) (w 0x11824b5c4e30c52 0x3543f08a4b0066 0x55c54a4a4b91c2 0xe7e06a839e9553)) (q (w 0x2ae627c843308c5 0x36e33680db0fe5 0x258a55fc43515e5 0xeea184c309034a) (w 0x1904322862b0b1e 0x27a617789e88777 0x161c1a985251285 0x133421c84508a4b)))) (q (q (q (w 0x2b361fb85b69597 0x15b40d58aa31235 0x2e43d24aa384b6 0xab256bc2f115a7) (w 0x26d456942ad84e6 0x161c35b4ad795ae 0x138c0b083ba95b3 0x2b7e05c87a88777)) (q (w 0x15ac4d64ae385e2 0x26d43d44af38ffe 0x26d632c8ae30172 0x2b5a571c97d0661) (w 0x197443149b5936a 0x26d40f0c1e111aa 0x3744bb88f6936b 0x19e44d649778616))) (q (q (w 0x89257cc0dd0ffe 0x1ff40ea80970bae 0x206a0eac2eb1246 0x8961758af90546) (w 0x16cc55785a503ed 0x161c2a0897d0e42 0xbac3ff8225118e 0x13dc3e2897f106e)) (q (w 0x19644da845b106e 0x1b6c4708966844b 0x17f430d875b0ea6 0x89611281e092cf) (w 0x16fe2df8ab50c35 0x24e255ac0d51271 0xe5c06a86f90d26 0x28cc3c2840b00b2))))) (q (q (q (q (w 0x10340ce827e80b3 0x178c51e881b00b2 0x26b44ed83670bbe 0x20dc17587ff15e6) (w 0x133426f822880b3 0x161c48f897d0b66 0x1ffc1758059118e 0x26d441b897f106e)) (q (w 0x1660f082250cb2 0x4b42ce859b00f9 0x1a5c3b586510cd6 0x10d4028804b00aa) (w 0x28d436c86db0b96 0xc2c0d58ae50de2 0x1f0443f887b019e 0x169404b404b902e))) (q (q (w 0xcd42dc824f11fe 0x16c12a8893084e 0x1a2c49c80f90f02 0x13d43fb830b130a) (w 0x33c3e787a50292 0x205c02588c310f6 0x1e943e0814909ea 0x1b84491404b8f9e)) (q (w 0x12a03ec2eb11fe 0x24a40f088d50546 0x12e4da80591066 0x1240b282551191) (w 0x28e449c80f90f02 0x19e43f088930d16 0x4b61e580d50356 0x68c29084b503a9)))) (q (q (q (w 0x1a2c34987e10e62 0x105c1fa89bd01f2 0x52606a84090822 0x1a2c1b0890f0fc1) (w 0x1e0402a89390b8a 0x168c0a4821904aa 0x212c06a812d1186 0x13cc40b8155052e)) (q (w 0x78446a82a300fa 0x20cc3e787a50096 0x12e4da80590fee 0x24007834108ad) (w 0x164c55283cf0026 0x16cc1fc800880b3 0xbbc19581a10b76 0x151c2a785df13b6))) (q (q (w 0x133426f861f089e 0x1f643e85870976 0x1974402412d8096 0x258442e41499036) (w 0x20e432e884e83ab 0x1f145108896844b 0x13d605c8792849f 0x21f42718adf0cba)) (q (w 0x64c40f4521825a 0x4b609685210b37 0xe5a290c44f0a8d 0xd1c27245978b2e) (w 0x16ec3d4842107f2 0x1e1412980b90b66 0x56c2c385c500ae 0x2a941a4415b81aa)))))) (q (q (q (q (q (w 0x1ea427182e512d6 0x56c27684f70172 0x56e4ca845b06ce 0xd1e1a983bf12a9) (w 0x56e433815b112d 0x23a41a486291549 0x13d427182e50693 0x26541a3815b0cba)) (q (w 0xa8415482250b0e 0x2a920adc04b025a 0x29f42d1844f11d6 0x8964a28587150a) (w 0x4b4154815b03aa 0x4b4154859b0096 0x173c2ac412d8096 0x165a0adc46d0512))) (q (q (w 0xd9c02d86790a32 0xc8c50f41d581aa 0xc8e07c8a450d1e 0x56e35185d302b5) (w 0x1e1421383af06c2 0x219c191804900aa 0x75444b848d054a 0x7560d580d50c16)) (q (w 0x225c1a3c587068d 0x55402581d50ade 0x75609687cf0f52 0x12c0ea8225118d) (w 0x75414d884e83ab 0x756025812d1036 0x19741dfc2a5022d 0x756096804b03aa)))) (q (q (q (w 0x12c0ea82a70259 0x4b656f88368097 0x1d240eac0b90f3d 0x1396415846d8b0e) (w 0xb7c22e84b70dc5 0x13544f48a8a89eb 0x1396025858709ca 0x216c27bc65b1181)) (q (w 0xac627282b08a33 0x1fac272c4ab03ed 0x137c54e827f033a 0x1c8448f85e30c52) (w 0x1fac17589db12fa 0x12c45e85190b0e 0x104c1cd45598562 0x25c2f08457154a))) (q (q (w 0x161c3fe87ff012f 0x166e26a88e90c52 0x166c32d87d5012d 0xbac31485870ffa) (w 0x135415888e9123e 0x1fdc04b459b8ab2 0x161c47486290b36 0xac42ac84d50ffa)) (q (w 0xac622e82f8812f 0xbe626684df1539 0x126c27245598692 0x161c2ef862b0a7e) (w 0x944255845c89cb 0x13944ed85190957 0x1fac45e85870ab2 0x2a522cdc0970096))))) (q (q (q (q (w 0x13fc4bb467982a2 0xe261c484068d1f 0x265447484e50691 0x25c2cd86a389aa) (w 0x56e06a815a812f 0xd9c0ad459b8356 0x176c22b415b8356 0x122420c85308dc3)) (q (w 0x26143458a708dc7 0xa94154887c8df3 0x1f61df807c8e63 0x1f427284ab13b5) (w 0x1fac42d873105f2 0x177c2fa407d8b0e 0x161c474891f10fa 0x1e7c05c882a877f))) (q (q (w 0x25122fac3bf09c6 0xc8c0d588b70f56 0x21140a9805b01aa 0x138c3cf85f50536) (w 0x161c4478811077e 0x1f6025809700fa 0x1e7c05c82a71055 0x1f42ac82e50647)) (q (w 0x1f602587eb012e 0x1f22cdc6070b35 0xefa03ec097068e 0x22dc4a285870f56) (w 0x15622fac8110ade 0xc8c2fa87eb05ca 0x1f404b804b0bea 0x1f41a3888e80fb)))) (q (q (q (w 0x1b72025c0970096 0x135455280590fb6 0x1f61e7834080b3 0x12e04b85d50095) (w 0x14e204bc4911289 0x56a172c4130a16 0x13fc37c43238c16 0xd8444443478602)) (q (w 0x1a2c2b186d311c2 0x182c52280f90346 0x13fc0f8455981aa 0x175632c88a683e3) (w 0xc8a2fac07f0096 0x25c44e83238ade 0x210403f888b08b6 0x17d4451845b10f2))) (q (q (w 0x1fc025889b101a 0x175415488a2812f 0x25c03f804b1136 0x12c03f889b0a22) (w 0x15c42fe815a812f 0x12c03f880d1116 0x50e0a1895882b7 0x210405c8297104d)) (q (w 0x1e6c0a1889d02b6 0x25c3f18587005a 0x50e03f804b1146 0x215c0adc65b114d) (w 0x12c45181430bab 0x104c27a414380fe 0x161c1df895f10ea 0x12c03f80970fc6))))))) (q (q (q (q (q (q (w 0x16c0f887b88beb 0xafc30f852b027e 0x7dc1b384bb0576 0x1014200889d0926) (w 0x16c410285a30456 0x21d445384130b76 0x161c1df895f09ba 0x25c406888b0fc6)) (q (w 0x1fc2fa88570286 0x1b9c3ca41438096 0x5f42dd841310ea 0x1fc0f8c58704a2) (w 0x17540258143012e 0x26ca102c04b00fe 0x170405c8277127a 0x29e40e889ae8457))) (q (q (w 0x249c232889d06c2 0x24ac4b482cf0456 0x240436a86d912be 0xaa442b88a70806) (w 0x210412d860b01aa 0x228c15382a1104e 0x222c04b8143040a 0x25e025807f0c62)) (q (w 0xbac3cd80b9104d 0x12c3f1896d05e2 0x14440a1c09700fe 0x816025807f1136) (w 0x1172115c2f11579 0xaee4b68ab7048a 0x175c2ec86ed0975 0x215c0ad88a30de6)))) (q (q (q (w 0x25c025807f0286 0x17640974143840a 0x1a94379848f1276 0x16c4120815b1146) (w 0x7c42c38ab710ae 0x8140a185150846 0x12e03f804b012e 0x7204bc2f10775)) (q (w 0x2bc2097c0a1041e 0x247c2ef82ef05d6 0x117a0a1c58711d2 0x1c520adc3370672) (w 0x35c06d42059142 0x8a42dc40d78fe6 0x2f4059867481b7 0xafe1a983aa841f))) (q (q (w 0x151a070c0e101cd 0x2a94004800f0686 0x1d3c31783f90026 0x161c12889370b66) (w 0x231c2b5889681cf 0x20b42b58824866f 0xeae1b3899c8673 0x100a1ddc6331009)) (q (w 0xec1d3440381aa 0x106c00444bb8762 0x10d448545118822 0x17560a380f8886b) (w 0xc444d845f5819e 0x67c1ae854c8c5f 0x10dc23e847086bb 0x1a9619686448c67))))) (q (q (q (q (w 0x11ea36ec5a313f1 0x6942bf46ed885a 0x229419d8894834b 0xf5c2c2457f917e) (w 0xfbc2e7845e87af 0x11c0e043ef87e2 0x2b1a1f8c5610abe 0x1324475445f8c0a)) (q (w 0x173e02588988b0b 0xbbe2c782ef0c89 0x22d22c7c37308e1 0x141c0ee47158bf2) (w 0x1cc605c893c83bb 0x19123a4c16f1579 0x7743ca85930456 0x209c2c287310e92))) (q (q (w 0x77602582971132 0x7760ee84d50285 0x7760ee81f10d46 0x2bc20f8c3fd0b6d) (w 0x163a115c5490416 0xd022c7c5070906 0x163c52884750042 0x185c241840f06e6)) (q (w 0x27a432244758a0e 0x25e414e82970b0e 0x297a0eec1dd052e 0x2ba23a7c4830a0e) (w 0x130c03447ab80aa 0x3c0098009067a 0x1fc3ca47db8906 0x2a5c4b147e1915e)))) (q (q (q (w 0xfd400783868ffb 0x21e620e857290eb 0x2a3a199c5070665 0x3b243dc50902d2) (w 0x120c034487f8a12 0x22262c284c3067a 0x3c2838a41075d 0x1614261888909e2)) (q (w 0x5a407644f18906 0x341e7874f08f2 0x13c62c281dd09e2 0x120c20c8039021d) (w 0x175c435403986f6 0xe42c9863d021f 0xe624184d906f6 0x5fc50c80c10e99))) (q (q (w 0x7bc01c83c50e02 0x2401cc4f109b2 0xc076437b8026 0x12c32a88d289e3) (w 0x3ac072833c8c7b 0x6600c80f890d7 0x1142444c60d13f1 0x232655288a189a6)) (q (w 0x11c247fc2d5137d 0x2512485c33f0682 0x1fc420490f890a 0x195445249279086) (w 0x24ee32b88a6926f 0x256621984f911b1 0x25860c081850ac9 0xf3a4bbc04b1051)))))) (q (q (q (q (q (w 0x51440a497f8996 0x25fe26d897e933b 0x6140c0800d034d 0x26b626b8124834f) (w 0x26c60c2817f13d5 0x253a4d9c56d0c35 0x1ffa4dac18502fe 0x5fc4c149bf8ca6)) (q (w 0x5a44784185830a 0x27a60d681ae9307 0x14d24f5c3dd0a69 0x287e28189f9898e) (w 0xe12492c4d71249 0x131c1e749139226 0x16644444a2189a6 0x2d405f86729473))) (q (q (w 0x294623e8450947b 0x2b0c2a682091381 0x297e28382c89383 0x234a164c5030591) (w 0x2b440624a8f8096 0x31614080f701b2 0x235a06cc199106d 0x2b0e0258abd8cc6)) (q (w 0x23041528ac790ce 0x2ba624088b50916 0x1b72578c04b11ad 0x127430f4af386fe) (w 0xec4213878495f3 0x16aa02ac04900aa 0x7a60f48203041a 0xd4c213c323112d)))) (q (q (q (w 0x187c2ed8a9108aa 0xa6c4278af91036 0x364453883715d2 0xc8c54840d991aa) (w 0x206c4348ae9893a 0x213c308886895f3 0x135c56f4af995f2 0x2be657c88971502)) (q (w 0x2bee56f84e31579 0x235457ec29f10cd 0x235457c88c115f6 0x213c574861e95f7) (w 0x206c558889715f6 0x9c22c4ae991aa 0x2bfe1a9862095f7 0x2bec0d0894503d1))) (q (q (w 0x2ba646a827315d2 0x2bc457dc6631181 0x120445a8af915e3 0x1b2c07c4b0190ce) (w 0x2a12365c0d512b6 0xc8c3374b038452 0x1384337cb03118e 0x230405c87a9099e)) (q (w 0x225c24088b515f2 0x2c0e580881b091a 0x206c22b84390cdd 0x120445a848d112e) (w 0x1b7421585ba8cdf 0x23b44638a9106c2 0x5ac0b087c5049e 0x80c104820b024a))))) (q (q (q (q (w 0x2304337886d0a8a 0x225c02d8481116a 0x25c2101c81b091a 0x1ea4101835910ee) (w 0x2c0457c82730172 0x80e46a8ae91606 0x219a127caff1285 0x1074192442b8552)) (q (w 0x135c29a853b13f6 0x2b0c460848b02c6 0x1ea42158975116a 0x2cc35643258172) (w 0x1b2c14480190056 0x10ae12d80d50c16 0x19be07180e90e51 0x364101832511a9))) (q (q (w 0x12c45a4325914e 0x23da365c8d512ea 0x213c181895b122a 0xb4c4ba82a1116a) (w 0x235c2f982a910ce 0x80c46a81870d96 0x229c06c83250f8a 0x80e0cd872881b3)) (q (w 0x15c42a081b71035 0x28020dbc897066e 0x141c2818aa51142 0x80c40d42d3886e) (w 0x6de44b8571036e 0x992101ca47114d 0x12ac1a442658cbe 0x197c07388d68607)))) (q (q (q (w 0x12841fd8aa481cf 0x184c21b87b508ee 0x12945798aa4864b 0x184c19280a90bd2) (w 0x10dc3ff8337036e 0x11c20dbc543004e 0xd26309855f0802 0x15141fb84010b61)) (q (w 0x11de453843708aa 0x39c46b89030341 0x18640f0865f03d2 0x11542a2802701b2) (w 0x206a255c8a7086e 0x284c365c19900b6 0x2e40a385eb106e 0x135c39a87a911ae))) (q (q (w 0x175c25547b588a6 0x150c1a4847708e2 0x21ac4eb87b51182 0x9c33787c50ffe) (w 0x115422981b7018e 0x36421b8203112e 0x197c4604477914e 0x21ac4eb87b50957)) (q (w 0x114c0db80c70ffe 0x1f1406c8203112e 0x10dc22a80270cde 0xfd42d84543914e) (w 0x1334552847707fa 0x114c2a2854311ae 0x11de453843708aa 0x18fc2dd83f5021d))))))))) (q (q (q (q (q (q (q (q (w 0x13341758aa512fa 0x7a407388d70342 0x151430c81e10cbe 0x39e3ff8027064a) (w 0x150e1fe840108e5 0x114c23b80e701b1 0x39e453843708aa 0x2e41ca86cb106d)) (q (w 0x17ac30d87590dee 0x11cc3d488d706c2 0x230416984d70e6a 0x11dc1928abb01ce) (w 0x114c1a28027036e 0x229c21b87ff08aa 0x39e06c8203112e 0x50a0dbc05b1461))) (q (q (w 0x1ffc0f082650606 0xbc409642038c32 0x80c46b412d85d6 0x3642a2844f0cbe) (w 0x229c073847d1182 0x23042c3869a8407 0x229c06c80e708fa 0x13401780f884cb)) (q (w 0x235c09689da805f 0x36430c81e10cbe 0x229c073847d1182 0x80c13285470bbe) (w 0x10e021823081cf 0x4b627084cf0011 0x80e309837f136d 0x12aa132c4d30fa5)))) (q (q (q (w 0x15043af42d38912 0x29e053811a8607 0x12aa08dc29d0341 0x129c089439582de) (w 0xe5446e80a7024a 0x38408d81eb0416 0x12c46b80b90f52 0x12aa053c837116a)) (q (w 0x3bc0b0812509ae 0x2e43d480a70046 0x20dc45a804b11ae 0x225c204857c814f) (w 0xecc3f68af7069a 0x1c9c377865f1182 0x206c577866d0cea 0x23cc0b084ed0336))) (q (q (w 0x9dc3d485d304be 0x19f447086f70172 0x1d6c3a987590d6a 0x17f40c388871236) (w 0x22d402588d70bd6 0x29c1678837018e 0x5c45380d9052e 0x5e07380ef024e)) (q (w 0x206c2b8833b112d 0x235c32f88c1053a 0x22d4025801f002e 0x46c45380d901ce) (w 0x39c14b80a70412 0xa5200bc0d9114e 0x68c12c84d70dc2 0x72c05c82770f52))))) (q (q (q (q (w 0x1bac3ad86b50cfa 0xcec44b805b0ae2 0x206c0d0886d003e 0xb3c104808d053a) (w 0x20dc2f581870ffe 0x135c0b78124814f 0x20dc1c780b90f52 0x197c46080a7053a)) (q (w 0x22d402588d70bfa 0x3644538017052e 0x10ec22a401781ce 0x1ea43f684aa814f) (w 0x38602588d705ae 0x1ab444b8891005d 0xb5416881af01c2 0x87c05980bd059e))) (q (q (w 0x2b44144895b05fa 0x233c36d86930cfa 0x235c2f585fd110e 0x96c0e280d50096) (w 0x10a403b402f84a2 0x7dc2d285b91316 0xcc4092811f058a 0xb5c3d4816f09ae)) (q (w 0x16e2070c7ff059e 0xa42d280ef9076 0x2f43d486ad088e 0x221c3ff80b90166) (w 0x10ac0a283310346 0x2b4414482fd043e 0x1b2436786d30d22 0x15ac2a080e112b6)))) (q (q (q (w 0x17f44438897066e 0x35402588d70bd6 0x76419d40e184b6 0x1c7432f88c101c2) (w 0x235c0c38251005e 0x6540cd81c50096 0x4a4230402f906e 0x1ab401580331426)) (q (w 0xb5416881e7035e 0x256c10f80b3017a 0x19f44708ad10512 0x246c3ad87530db6) (w 0x66441b825b005e 0x61c44388cf038a 0x12c46b85eb0bfa 0x22d406a8321114e))) (q (q (w 0x36400b884f01ce 0xbe16881a48057 0x256c47f80b3017a 0x17ac36d867d0512) (w 0x7c57040e184b6 0x23041a9833b14fa 0x1d6c375865f112e 0x20dc55188c701c2)) (q (w 0x17f40c38887119e 0x206c06a804b11ae 0x44e2638a7281c3 0x1a42c483751402) (w 0x150424483530a8e 0x13442b888c1112e 0x17ac2fe861b0cbe 0x46e40d804b11ae)))))) (q (q (q (q (q (w 0x1f1450085050a71 0x3e42fa8375028a 0x108c3d4805500d2 0x197c46087ed0912) (w 0x1562c4804b11ae 0x225c2a083530a8e 0x206c06a84d10ae2 0x4a608d875b0d26)) (q (w 0x235c21d82d308a9 0x66e1a988b50096 0x283c0288a870b41 0x252c0e481cb0b7e) (w 0x17f42cd81ab06da 0x15453e405181aa 0x1ca40148051118e 0x221c0cf83530336))) (q (q (w 0x206c45a80d5030e 0x1d6c35a86930db6 0x22d409480e10236 0x1514381857c80a3) (w 0x12ac46b4055868a 0x36a0cdc8b50096 0x1e140cd81130852 0x26b206dca7d0b12)) (q (w 0x1dc3d488c105d2 0x36c04986791272 0x67c02a8a7d0b12 0x284c11c8145033a) (w 0xc8c02d81f5118e 0x17f40c38051112e 0x35402588d70bd6 0x1d6c35a86931036)))) (q (q (q (w 0x38408d87590dee 0x213c01588b50252 0x36407388a7002e 0xae2b881f4802f) (w 0x5c028c80910cd 0x36407388b50096 0x1561e9834c802f 0x24e54d874514f9)) (q (w 0x1a206cc5030981 0x127437940db86f2 0x39e267845281c3 0x257a089c975114d) (w 0x2a44173411b92da 0x164440341298a82 0x79e20e8a6a8337 0x7ae1e183cb09d1))) (q (q (w 0x82626183730011 0x238457689cb08c1 0xd64575425f81aa 0xb4e32b883685a3) (w 0x24216bc04b1069 0x10843b14091846a 0x64e0c9875c846b 0x26ac41384811499)) (q (w 0x64c16b8829106a 0xbc43e6811a8327 0x20a44ba88350326 0x46e41b871f05ae) (w 0x271c1ea87d30ae5 0x104c43c41938b0a 0xb9e4bb883485af 0xb9a1a6c1471469))))) (q (q (q (q (w 0x46e08d882b125a 0x25a446d8943104d 0x35427f89970db2 0x2054488873a85cf) (w 0x4ac17387af02d2 0x1bcc2ed85d9091e 0xc8c41281ab0c02 0x20a441688010256)) (q (w 0x27da173c2a9125a 0x195408d439592ee 0x108622383308767 0x692215c0ad0ab5) (w 0x354095447384c2 0x129e2d28a8488ef 0xece41b83b31065 0x22242b080471225))) (q (q (w 0x12ae30686f30a82 0x157c2b0804712f5 0xa0c0fc8472808f 0x130617e840d050e) (w 0x160c25584b50c69 0xb3c22386b70b4a 0x2d405f84c10662 0x1e3c154812b1002)) (q (w 0x1c5c36d87610176 0x20bc41088db0e3a 0x116c30186230f9a 0x46c43488270be2) (w 0x20cc41b82e70c1a 0x20cc23b83b31056 0x130e095883288ef 0x19440d185991389)))) (q (q (q (w 0x1da4261830b132e 0x236c38e89690db6 0x188c23b87af019e 0x46c43488270c06) (w 0x20cc41b82e70c1a 0x15ca23bc3b31056 0x11c26d84cb0b46 0x40c2238acf023e)) (q (w 0x1eac3d789ab0626 0x35446d871d0d26 0x21a441386030502 0x12dc12282e70c1a) (w 0x20ac12a87710f9a 0x11dc12888010766 0x20cc09588371066 0x11dc0b7898e88ef))) (q (q (w 0xb9c3068869104e 0x20cc41b83b31056 0x20ac48782e688ef 0x130e41988370766) (w 0x10a056c0ad0155 0x13043b6813d06c2 0x1c4c38686db11c2 0x3c41ff44c181aa)) (q (w 0x23740028231081a 0xc3c4f785c70052 0x2fc2608449068a 0xaa42a0842f016a) (w 0x5a451b860d053e 0x111c11581208053 0x12ac29b85a50b5a 0x26ac0568029096a))))))) (q (q (q (q (q (q (w 0xaa4095829f1002 0x209441385f10a82 0x1ebc0b4881510d2 0x13b427f84f909fa) (w 0x130c414860308ee 0xecc41582e70c1a 0x20cc08d8631106e 0xa63e6882f1042)) (q (w 0x2792056c41b14d5 0x25f2078c6170622 0x15ca090c24508ba 0x2a42f4422b9192) (w 0x114c22a84a5064a 0x2a62a08613086e 0x29f2173c61315e5 0xc46552830f8b12))) (q (q (w 0x19b2048c4050121 0x20da026c053009a 0x14b40c940538cb2 0x25dc029882b0a52) (w 0x14e029882a864b 0x207a192c32503bd 0x46c1d9c0290cae 0x20dc192883307ff)) (q (w 0x120421b8470880b 0x11744b644778c1e 0x130655b851a894b 0x20ca261c5851055) (w 0x13e6318811b0cca 0x5cc52080e30e99 0x15cc1d7840108f2 0x120c21187cd0412)))) (q (q (q (w 0x20ac2c783d482e7 0x17942ec897709f2 0x48440f85870e32 0x1c642ef88e90f9a) (w 0x5cc2d843d58b0e 0x120c0c984dd09b2 0xc944bb882b0986 0x1994318811b1066)) (q (w 0x94c24d862b11d2 0x48440f83d50aaa 0x46c41985870f9a 0x20cc26081738c62) (w 0x1b9a0c9c6310236 0x16ec51d8573080a 0x64c40f84a5015a 0x5ce3e6858702e6))) (q (q (w 0x90c0b28085025d 0x59612a8aa6825f 0x2b720c9c2d70a61 0xddc15f42438706) (w 0x95434042bf80c2 0x20d432983b2864b 0x5cc4fb43b382e6 0xf5630c83fe82e7)) (q (w 0xffe1ea86591065 0xf540cbc1971065 0xf0c21b822b080b 0x133c4d2422b878e) (w 0x140c28385728937 0x20d426a8192894b 0x161441a41938ca6 0x20ac25286530326))))) (q (q (q (q (w 0xf54419822b07fe 0x8ae26788608327 0x65a0acc1591529 0x64e0c9848108fa) (w 0xd7a0cbc5410a7d 0xfba1eac02507ca 0x24a438a43e587da 0xfbe05c879c87db)) (q (w 0x193a1ffc6790ee1 0xd3c37944c18a0a 0x18541be81e48987 0x13e62a08a7486fb) (w 0x193c0fb844112a1 0x18543fd82e313ea 0xa4e149867689fb 0x1c2c133858909f9))) (q (q (w 0x13e42a0837d06ae 0x5ec119829489fb 0xe1228dc6150376 0xff4296c0131222) (w 0x10fc00585410ebe 0xb8c009453f8882 0x152c2a483e306be 0x150430a84af04fa)) (q (w 0x10fc21d85e1000a 0x14fc2b043e38882 0x150430a83e30522 0xff4072852c87c7) (w 0x2c3af8561052a 0xf8c2f482c70c5a 0xa4c30a854104ce 0x150430a83e30ab6)))) (q (q (q (w 0x6ec53a81f68527 0xf8e14980110a82 0x6742a4821104fd 0xa4c1f183930423) (w 0x99c2a086150022 0x234c10088d68527 0x7dc22189ec8727 0xe142c583cb04fe)) (q (w 0xc0cf83570a92 0x190437d854687c7 0x146c24985871282 0xdf40df875f008a) (w 0x150455782670c2a 0x1c041b8872e8883 0xdc614c82930882 0x229a220c17f1535))) (q (q (w 0x194c39444af8ca6 0x216a29fc8810a5b 0x8022a2c6570caa 0x195445e45558c62) (w 0x1ca22aac2970aaa 0x15c444b837d06ae 0x206c45388d50002 0x150414c8555116a)) (q (w 0x11043fd42998526 0x16a41c2875e8aab 0x9fc24981bb02f6 0xdc4001819f06ae) (w 0xe4c1b8c2670a82 0xa6614b82990aaa 0x6040df83e3067d 0x18542b0855f02f6)))))) (q (q (q (q (q (w 0x5ee14982670a82 0x60613385410421 0xd7c2a385ad0a61 0x110c25484a3078e) (w 0x125414c82c70bd2 0x1d7c022829b052a 0x150430a837d037e 0x8460bd829304ce)) (q (w 0xa6c1c9c6531101 0x84439483e38e16 0x6040fb83710526 0x12a425185308423) (w 0x168c2d685e90012 0x9fc14c84950582 0x152c2a4829b06b6 0x7dc108819f06ae))) (q (q (w 0x5ec13385410c2a 0xd5c1c242118302 0x146c3af8045067e 0x150410881bb0b52) (w 0x5ee0bd829304ce 0x155414d86530fed 0x5ee0bd82118ffe 0x3a14cc9b5034d)) (q (w 0x17a421c8aa512e2 0xe140228295058e 0x29d40fb82670aba 0x5ec14c854113ea) (w 0x1c2a022c5a30c2a 0x6fc0cf80170726 0x152c225833c858f 0x161c14d82c686e3)))) (q (q (q (w 0x15940df8371088a 0xa642a08293008a 0x28742a3861502f6 0x1142b281bf06e2) (w 0x5ec14c82930a82 0x67c1b840458c2a 0x15842af81bf067e 0x5ec14c82930a82)) (q (w 0x19543a541bf8c2a 0x16b427e83a70912 0x5c19f85470b0e 0xdf41ab835311f2) (w 0x111414c81bf008a 0xa4c2a0861502f6 0x157c1f18228808b 0xcfc1e283cd1282))) (q (q (w 0xa4c1b8819f033a 0x99c02284370bd2 0x5ee10886150a82 0x6fe30a838303c9) (w 0xcf41ad85a30011 0x8a42c383e283cb 0x152c2a3819f078a 0x6040fb899903ca)) (q (w 0x15942af89610376 0x6fc14982670c2a 0x24fa0f2c541008a 0x152c1ad80091332) (w 0x18540c0833f033e 0x15040df829304ce 0x60602281e506fe 0x1c0bf81851541))))) (q (q (q (q (w 0x5ec0f283790302 0x1162a08045037e 0x5ee0ce82f504fd 0x151a0c0c19d0479) (w 0x1fc45841bf954a 0xe3c1f541e59146 0x8f621c84548423 0x99e26384d3076d)) (q (w 0x2a6a149c1710665 0xa662c38a7d0dca 0xa0c00c80330189 0x1a4c36d80d51422) (w 0x134c3a840198eb6 0x1ac414140c5898e 0x702163c42f01aa 0x101c30a803f045e))) (q (q (w 0x4fa117c55f0ac6 0x18641f642f58206 0xbe626a82f88667 0x2b0a094c5510251) (w 0x59c3f4435b8cba 0xdc626986e282cf 0xb221bec60b157d 0x12341d442c9887a)) (q (w 0x36e24180da871f 0x13921d4c4390935 0x17ec4d943e3932a 0x10f62f988fe87db) (w 0xd220f6c5d703d9 0x15bc1d5434986fe 0x110e1e787da8757 0x24a1f2c60707c9)))) (q (q (q (w 0x15bc0db40938b0e 0x126e0ad87f2836f 0x35a251c6090b7d 0x15ac46240d782b6) (w 0x804028415b912a 0x139603f82a30953 0x13f6060807f13ed 0x13f228dc4e50d0d)) (q (w 0x1e1a272c51b09ca 0x13f2108c5890422 0x1fd43e144fd808a 0x18ba28dc515120e) (w 0x15563168447020e 0x15762cc8255139d 0x1da43d586510f06 0x17344c289690d16))) (q (q (w 0x1ce418588651046 0x1fc2fe865b09fe 0xdd4117455f81aa 0x159621185a30a16) (w 0x1e9a2b9c351061d 0x1fc26585918176 0x166c404851a8b37 0x193c30c844508b6)) (q (w 0x157c3e185650ae6 0x206427e884d0a82 0x13f6329807f09ca 0x219c4e787ab1449) (w 0x1c7436d86931346 0x13b43e28a6f01ba 0x159440d884f0346 0x28041ba8683045e)))))))) (q (q (q (q (q (q (q (w 0x13942a084230452 0xa3206ec57309fa 0x28041a8821109b6 0x374022861505c6) (w 0x13f427285410846 0x84627e83f281bb 0x8be265850514ad 0x12b4404891910cd)) (q (w 0x142146c4cb00fe 0x132c343828d15ce 0x1fc27e80dd0422 0xa8c34340518846) (w 0x2b9a108c86701bb 0x19b425e428d8996 0xa8c10044bd868a 0x15b440c84e592de))) (q (q (w 0x144462807f0002 0x13f603f88d700fe 0x134427e86610421 0x13f432980510002) (w 0x846209840680a3 0x101e44a85711031 0x225c2b880dd1035 0x1fc404865310ce)) (q (w 0x101a06ec0510002 0x1fc06e88d709ca 0x56a000c0510002 0x110a06ec3370ca6) (w 0x36c173885106a2 0x137417b812481b7 0x215c000885882b7 0xad4143433790c6)))) (q (q (q (w 0x27f44ed42b5856e 0xd4632b8854856f 0x224c06082a51049 0x23c2203c8550002) (w 0xe1a221c50913d6 0x14c425884710832 0x10662f085d70786 0x27e2268c04b1031)) (q (w 0x14243e144e58a0a 0x13f6201845f1166 0xcea28dc423071d 0x116c28d8a630076) (w 0x225228dc48b128a 0x2514462851b1506 0x35446d88a50916 0x1b644b484ed0c0a))) (q (q (w 0x13f4190820111a6 0x1bcc44a44fd906a 0x157e4a288c48a37 0x1a622b2c0570f05) (w 0x26843d387c309ae 0x7644a745738172 0x25a42b988950afe 0x231427e84030db2)) (q (w 0x21a44a285d911ae 0xaa443288a50916 0x24b445982a7106a 0x206428a82a1109a) (w 0x76640c82a712de 0x15ce17f805b0df1 0x136c09982470861 0x1e0c3d3841f00de))))) (q (q (q (q (w 0x5140ab81530c9e 0x1f0c07c85050a16 0x16c4c285730d16 0x235c18084fd01aa) (w 0x4ce0ec87fb09da 0x14d20a9c1530f4d 0xc8c2af424789ae 0x6f418e44fd83b2)) (q (w 0x8c402189af0102 0x5140ab83610f06 0x1a444b480f90eda 0x183406a83210502) (w 0x51457a40818a82 0x1c7434980f90aa6 0xd841fe876d070a 0xa0c0d189af0ac2))) (q (q (w 0x116c2a080810db2 0x35418083210502 0x23141a387c30c1a 0x2294191805b085e) (w 0x7640e284fd0916 0x235c040c133071a 0x2044ba88b28267 0x122c261408191ae)) (q (w 0x3e2040c081112a 0x236c02484ed133a 0xd843488969075e 0x35414182c70db2) (w 0x22cc30283010356 0x24b421188d7118a 0x22940ec848f128a 0x24b445940818102)))) (q (q (q (w 0x20444a813302af 0x76419181568103 0x55e152811a8267 0x22920ecc1330a35) (w 0x176c152896f1286 0x123c040886503b2 0x4ce2af8133112a 0x122c45280c102ad)) (q (w 0x20604088650266 0x204426829b0235 0x187c24588a50182 0x206040884d0c22) (w 0x41608284cb0965 0x4ce21c84c7128d 0x234a0ecc30b0f85 0x234a18ec0810002))) (q (q (w 0xd1e18e88bf142a 0x22fc15288bb10c9 0xc761a3896f063a 0x186a1a3c5c114f5) (w 0x23843ac84630b82 0x158c0208236870b 0xb4c08d4041837a 0xa630c8029103e)) (q (w 0x46e067868d14e1 0x1794310801f129d 0xb4e2b88a1a837b 0x247a261c1691511) (w 0x20ca27ecad90532 0x146e40f80290cb6 0x26601480991065 0x11822afc3d50429)))))) (q (q (q (q (q (w 0x7740ef4573819e 0x26440f80291066 0x14e014883300a6 0x20da04cc54104bd) (w 0x146c41b41df880a 0x101457389aa880b 0xffc3c7451b83be 0x16341388599064a)) (q (w 0x194c2e688350ca2 0x1ebc18580cd140a 0x146c2768509094a 0x1d4c36d86930eca) (w 0x64c413895d0eb6 0x207420281df0bfe 0xa4419883700a6 0xa44198837072a))) (q (q (w 0xb5c47589f680a7 0x20cc0ef882500a6 0x20cc0b988370052 0x20da029c8370052) (w 0xe5441b41738766 0x27da16bc0291066 0x79c16b81930126 0xce42b8880104a2)) (q (w 0x20cc0ef8405104a 0x5cc02988370052 0x14c4bc81de80a7 0x20cc41b89f7104e) (w 0x13544fb40938052 0x20cc41b80530126 0x284a014c1df0052 0xb32029c0570296)))) (q (q (q (w 0x194c45a40578c5a 0x13d431f40939166 0x22a432c88b482e7 0x216432d88b48327) (w 0x79e16d802883bf 0xb5e5728a9707d9 0xfba16dc7fd13e5 0x6ac16d433985e2)) (q (w 0xa6417e85711156 0x247c5458331111a 0x1f9c2c381210576 0x203c19c81dd1086) (w 0xe5619c891e85b7 0x13643f083e313b5 0xb6c19c83950992 0x2ab216dc2db0d46))) (q (q (w 0x100429c433985d6 0x13643f084130b6e 0x276c48f84950c52 0xce42c381210576) (w 0x22cc16d802905d6 0x196432988591152 0x1f9c45a83330cb6 0x2ec3ce42bb8c32)) (q (w 0xa216dc2bb02de 0x5bc3ce87110172 0xb6c44c84d50576 0xb6e38880288577) (w 0xa20c9c2bb0325 0x108c35f42a38546 0x24e0c980928577 0xce626484d9115d))))) (q (q (q (q (w 0xa20efc09303bd 0x16f430d42eb85d6 0x1a2c34886d30eb2 0xece32583958bfe) (w 0xb261648a5f001d 0x1a2a1ffc2550f05 0xd1e07c8a13068e 0xae2202c47d143d)) (q (w 0xae63138261060a 0x2232103c4cf040d 0x98c23944a58096 0x22cc18e88a484c7) (w 0xa227ac65508e7 0xbc427a451b854a 0x11ca27ac0b90f36 0x1f8c27a865512da))) (q (q (w 0x253a27ac0c1114e 0x13d22bfc445002e 0x13d6193851b1566 0x103418c858b0b55) (w 0x25d4446459b8652 0x16bc38c45a99116 0x13d432a88968b57 0x16ec1fc89348b63)) (q (w 0x161c26684df0b66 0x30444581430242 0x16c444a82a90fbe 0x270a0a1c51b09ea) (w 0x108c1ec8a630076 0x25542ec857e87b3 0x13d628d88df112e 0x134c26d89ab1081)))) (q (q (q (w 0x21022bfc53b04e6 0x191c1fd80c1071e 0x205429d84a10afe 0xa7c422849f0846) (w 0xe3a24fc51b0286 0x123c2118a8d07b2 0x3ec166438f902a 0x175c2ee86970296)) (q (w 0x12dc37986d90ef6 0x117c19482550656 0x10043dc85b90616 0x3043f1879514c2) (w 0x108c29d84a109da 0xe3c06a8815091e 0x134c26d8ac081f7 0x123c211853b01f6))) (q (q (w 0xb36060889881f7 0x3ee49680fb071e 0x254c195c0c11135 0xcaa1c7c61f0bb6) (w 0x127c07d838f091a 0x3ee27a851b0286 0x121444584071119 0x114a1c7c3210916)) (q (w 0x2e43cc83d989ae 0x101c44588690bb6 0x50c07d888f071e 0x22321c7c3210a36) (w 0x3ec447838f125a 0x2e43cc40fb8286 0x225a1c7c16f0287 0x16a2203c6d308be))))))) (q (q (q (q (w 0x1a2a24fc0c1156a 0x5ac3bc849f080e 0x50a203c0b90f32 0x223c20387b702c2) (w 0x202c14f883f071e 0x25b20a1c0fb0552 0x26321c7c995065a 0xcac4aa84078182)) (q (w 0x121c23986f312aa 0x226a24fc9550c3e 0x11cc20380c10e92 0x127c2ed860f12a6) (w 0x146c07d8143071e 0x416282810481f7 0xe9a0a1c16f048d 0xa5c014424786ee))) (q (q (w 0xde61bc8020871f 0x141c09b863309d5 0x14ec26d8008880f 0x127e0b789c9138e) (w 0xa405c89ab0f35 0x2b400484c709d7 0x13d62118483093e 0x2b1428180ad0011)) (q (w 0x101a056c29709ea 0x101e1e183cb06e6 0x14e4078846f0041 0x2b419784b70386) (w 0xde414e8003000e 0x108c241849f080e 0x66a056c1dd0c2e 0x14400b40f1849a)))) (q (q (w 0x11cc3c38653116a 0x12ba0cdc1dd015a 0x144a0e1c1df0002 0x66c1b884d30986) (w 0x66e05683c3078e 0x122400484c708b1 0xdd4034437186aa 0x14e419789ce86f3)) (w 0xc2118a6307fa 0x12241aa837106f2 0xd5621184890042 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(11,11073994836),(12,113944468610484082428870684),(14,515044718053547161499015979150),(16,972891882211819653),(20,1474612),(21,10921017467326362361892),(22,1139540463197888669),(23,170158797070203461017491916287379673071620),(26,129659876868988179732037639),(28,76472860093842898354847876),(32,8781690615065086386311),(33,74357461319984127709347991),(34,15503646901),(35,9076870067985174675633),(37,2072663),(38,1787969188669833225),(39,89464347903039054343880711),(40,1013420425197838421),(41,299617157098853697682359369745),(42,1459212464192790532),(43,8080529691580627828890),(44,9335065931074456166606),(47,92367097438248),(52,1013428676904665284),(62,65894242622850078675615876),(63,16979255381),(64,138555177050236),(70,869299743725289634),(72,131402243891334),(73,117660697174102),(75,9335011874131408052381),(76,15238118617392324730935),(78,1139548159376588957),(83,118761551593619),(84,571994494808431418821982707844),(85,5111776354931606614421562975297691),(86,8302003217603054985349),(87,968373436358566035),(98,9150598491986426708088),(101,98967321485352),(105,1261055727171272711),(107,983027758704023976658424029188),(108,9076811514592278274198),(109,127008694264009),(110,1135033563357323369),(112,1121520015763292246),(115,986407079945846941),(119,71939609680755968468893830),(120,112713432309933),(122,262470492369558262365773406226),(123,1491011),(125,16711688264),(126,10404382508832086253586),(127,389329884951174371177438964367626783047694),(130,9224385467181551575197),(134,120960709206217),(135,1130522268155822230),(136,981889732597473426),(137,136903627096148),(139,1139547607808778304),(140,2576128490155799620174094440783916),(141,35666521781434042829496328),(144,139101174374562),(148,136905171460222),(149,136902150111284),(150,995412629462950021),(151,515044718680813029445344657553),(153,123709756711113),(154,8228238736214193266828),(155,1013430876867518665),(157,68010268423848631332905102),(161,8302034751048126046365),(164,105564391350312),(166,732948758678933967724783665156),(169,1134992876326363169),(171,136902150684724),(172,1261061226876813329),(173,9335065910729732497548),(178,869299194304897169),(179,8301967182756440096913),(185,76473782525626025237815458),(186,27381252195),(187,139103322169557),(188,72241804197143181134528713),(189,139100369076397),(190,139103322087600),(192,1139534963693494445),(194,1679523),(199,421971238626495623837783361260723659489286),(200,1315079681447600132),(201,1139528366421909590),(203,139103724478633),(205,68009641423722752248946809),(208,810742502202318980),(210,2150098843603716459575852614696964),(211,1108012516289085603),(214,108210298305266000844955695),(215,421967749342159459622661963987299036446724),(216,10847144917140509089798),(217,10847144912193109417990),(219,10920936402533539455012),(222,64383085325809398305849481),(223,1062973771504853198),(224,819750800968704134),(225,1013427578130636921),(233,11437512780696078565398),(234,123155772080181),(236,9297870651718048931895),(238,139103321989303),(239,14362288214),(240,16644571233),(242,1139547059529613432),(243,869298643609600052),(244,15436456101),(245,1135030266232430748),(246,9335183031808640229538),(247,1139528917520589001),(248,1062963875161890992),(250,10920940906132697063460),(251,102266259734690),(255,136349911810133),(256,138551351042169),(257,8523409190731657134287),(258,1139514613868953628),(259,8080633274370245255325),(260,8043748802220925706402),(263,224854557499398),(264,8781663611061588770958),(268,139104194527408),(272,11437512780695877312527),(273,972894631259349149),(274,1139547610426286177),(276,1076487319165960318),(277,8080633258977015341196),(278,869298093920936096),(279,1013430326641549469),(280,74357461319984127709347974),(282,139101979672721),(286,120411020501188),(289,8523368657784918950023),(291,7969930302377963323527),(293,869296994543485073),(295,7969952817076155777156),(299,38085258972469627871150124),(302,11363757363134139375652),(303,124830667713750492433276983),(305,262463237633895815541051154436),(306,1013428677710028960),(307,8302030245798761267240),(311,959367336615452819),(312,139101979811997),(316,109961632456776),(321,1396149973036613654),(325,1121513960731312182),(326,8302034752697057943709),(327,118761551708253),(329,8302007728900203356305),(332,1139537714150539464),(337,12953395252),(342,136351657033781),(344,1139531664957227170),(346,11437512783995016241174),(347,1139540461251690660),(348,15385156547615750807578),(349,569520428118585570021531459753),(351,7859249837935705792647),(355,35666521794944841510477862),(356,74357239914028594649202823),(357,9076770979996205965462),(358,117661971955765),(360,123709555384525),(361,12101609091893742321705),(363,36574286151872483321782303),(364,119688268305299409180672066),(365,139102986444852),(369,1108012517094449353),(370,1013428677307007135),(371,15503909071),(373,139101174472756),(375,139102986444973),(378,67102393593621030745907342),(380,1139532216055480416),(381,1265563178176593975),(385,127006882062502),(387,16980148388),(388,93696437024583479422476329),(390,9335047902374241239068),(391,15503827140),(392,1040451374985887949),(394,224855832674310),(397,869283245211238428),(398,138546787311701),(401,463918595274367017),(402,1071986468787331217),(403,16711868617),(405,123159530176565),(409,14362288247),(410,127007486189744),(411,9150598488138068787264),(412,9335065932723589333078),(413,123709353959560),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,299617156656086811613704929288),(420,8523413694331284504783),(421,106111328239668),(422,4685720713594533027848),(423,135804183290057),(424,900825487114215496),(426,68009973519165323071725701),(427,124258304303237),(429,6510272577),(430,1062973771169046661),(431,954875284611965060),(445,626465669999504545310672756929),(446,1540282755446136851),(448,74357129229057803783684231),(450,1059801499683804273550593548310),(451,1035941177416278150),(452,4827783005190447967763901656973446),(453,1035945575865442438),(455,12953509940),(457,9150242659781672165501),(458,10367615162158445682710),(461,129756332417199),(463,100066162040855),(465,9335174024611331735720),(466,1062973770833494184),(468,9224371956382870790301),(469,12101528030948740333609),(470,69521204585161854402232454),(473,84931724845915157641486358),(474,139102516682909),(475,981897982156013608),(476,7563957791726800871560),(477,8301791526421677801502),(478,972891332455989384),(479,16980345000),(480,15053020595190753755202),(482,923326993851793540),(484,932334193106534532),(486,986377388634980484),(487,119860593524899),(490,116561655931021),(491,200118431686700),(492,1013428677710069917),(495,8744770122915042140320),(497,139105066934441),(498,108211478896886720404004943),(502,1693419988130258985),(503,117658213859381),(504,74357719596934550942761128),(505,10470015061),(511,1135013220848730128),(513,11437553330685716389941),(514,1013430327111753888),(518,869299742987010207),(524,621515421257923492424256774349),(528,58337681351883070110957725),(530,1139531663682060445),(531,7379265139667557081129),(533,9076816015442857910427),(536,851279847053607069),(538,1540295950055694355),(542,11363757328498919055401),(544,16980435107),(545,8302007728900068868255),(547,869298643609600157),(549,124259109470341),(558,1139516821281816738),(559,1396185707164639263),(560,1540282755446259734),(563,1860038328989564950),(564,118211795869897),(566,9335061424724505264181),(569,138552828133500),(570,8302003220902126739618),(571,1121518367436087494),(572,1013428127551529110),(585,1139514621721690274),(589,983027758704023976658423955460),(590,136905774579798),(593,36574064795469738422878230),(594,139102583849032),(595,136904701239393),(596,16913006713),(597,75264413961644975618441376),(600,1130525566757953671),(603,106115355779234),(605,972891882211803271),(606,3791394847026880089692596381216815180366790660),(608,76170628674970787597508732),(610,8301899612812734611484),(616,92367298945064),(626,8302021240249243664543),(629,14228553884),(631,124809201172684),(632,819742003734659205),(635,123153423269953),(636,15503630509),(638,9335092949372611494056),(648,119860794826885),(651,7121262956101197283358),(652,123158188204128),(653,16711688244),(656,1062973771706212565),(658,139102718173385),(662,657599221734547577),(665,123155772080213),(671,1116972980930379901),(673,1076479072627450006),(674,123158188253309),(681,1108012517094187174),(682,66195809909387146512580765),(684,71939609054679745840807944),(685,1108009767241474203),(686,1013420430030151791),(687,584371778990724007074964283556),(689,130857387475110),(690,1134986279256662025),(691,7564052382712339865754),(692,609136323133382041685091147919),(697,1540282755446259743),(698,1648378493358686254),(699,9150598491985956544632),(700,74961702823805669243854968),(701,262472305868950137102397882384),(702,12101532530700077006889),(704,4564081967968275707289125445165120),(706,16980386011),(711,9076811512392852299977),(712,138548935098453),(715,31435023117833409923301384),(717,1035934029986414751),(719,7084401004151520624668),(720,1648386740299874350),(725,1076484567836532904),(730,130855843766437),(737,139101174472789),(738,3468379737510031573000),(739,1017921280006226052),(743,139102583947348),(746,1261024940040306696),(762,1261055726500159496),(763,954875284611965093),(784,950367285595668612),(798,1116962534630105175),(803,981897982156128310),(804,74961702832839809687953528),(806,9150598490336890331256),(807,1135026966690889852),(819,1035947774888738918),(820,1751936540138848260),(821,1769950938648330244),(822,1787965337157812228),(824,32038895664264827462058000),(825,1823994134176776196),(826,1842008532686258180),(828,1261048029784490001),(829,120960776315013),(830,3547445),(831,3481897),(834,3514641),(836,869298644079050780),(839,4685864846376405737503),(840,3514649),(841,3547417),(843,3514655),(845,138546921807969),(846,3350817),(848,3252517),(849,139103322153129),(850,1139540462862344353),(851,1013430876934242449),(853,3252519),(854,252559716987521837668862312452),(858,3547433),(860,1783483730447679532),(861,126454307012693),(862,1819512527466643500),(864,9150598493085333971064),(867,126035018231867610875183154),(872,7261870196599025378302320429162534),(873,3383607),(877,3547447),(878,135255434059974),(879,1013430876330262687),(884,3252549),(885,13872496543860580065321),(886,9076798001593164415059),(888,4685864852973475381279),(889,136905708282057),(890,3481929),(891,3514697),(894,900800198816596040),(895,14610298737421724516418),(896,954843394345042004),(898,864771401797632064),(899,11216408561937858002960),(900,1013431426018943123),(901,1134987379439861884),(903,3416405),(908,1062973768954421416),(909,9335065929974206242976),(912,16980082875),(913,1135043454063018049),(914,9150657026134043983974),(916,80273342496894),(918,8301989711202689261700),(919,963850593599782998),(920,1139534415614607413),(921,819735405523927094),(923,1544798997779505174),(926,9335047913926496157736),(929,1035908187637710950),(931,3481959),(933,1008886589873487968),(935,1013428127551529120),(936,1117012568181407864),(939,299617157098853683939135242248),(944,3416445),(947,127007553093807),(955,103374594981762691779313686),(963,13758963876),(964,5132006769542672493382499042590760),(965,10940022869),(970,981901280825409620),(971,8117414157133615865989),(981,1261030437732663313),(995,8265145769249046364316),(997,1139547060267057237),(999,139102516584605),(1001,1013430876934611104),(1003,12101532530700077023249),(1004,72241804197143180798927044),(1006,1035937876733272169),(1010,136347831435361),(1014,1013427027637182621),(1016,16980082852),(1020,1693423287000694837),(1028,16912425025),(1048,1013431976446255264),(1053,71939609680760917881831558),(1054,767579650548917667905761894433),(1060,100063947268150),(1065,1787965339640979460),(1071,126456051982423),(1076,136905708282069),(1077,7932987261437885997188),(1079,138003474981060),(1081,123153691705409),(1082,8486484173537817460935),(1083,124809335447748),(1085,1013428127148810399),(1086,139102986338472),(1087,68010305569553751114662022),(1088,1116972980930379896),(1090,105561505669184),(1124,68010121106633660036661453),(1126,9335169517714511872120),(1128,16980344996),(1132,12618036868861838114889),(1133,12618104422856248696854),(1135,14228111413),(1136,3383639),(1137,255044061059611549399232200712),(1138,2547993),(1139,923346238124040346),(1140,16980590812),(1143,292182262238213492791027351569),(1145,1540282755446104086),(1146,120960776315027),(1148,127007888842916),(1149,6936696435076882391180),(1150,972894631594893445),(1152,130306355986516),(1154,139104798736604),(1155,9297884160865784561694),(1156,6862963503626974257287),(1157,609133602681357510002217107588),(1158,9150310206077084893214),(1159,136904701649111),(1160,15168282825),(1163,16980394180),(1164,8302025731202339807386),(1165,1693419988264484917),(1166,1139547607807819828),(1167,16980345020),(1168,139104060145843),(1169,1139548159443738805),(1170,123709488275613),(1171,1139528367697477686),(1172,16643973207),(1173,3416373),(1174,16711950551),(1175,4990064567660894311008860789604486),(1176,3383655),(1177,16980492496),(1179,1135023662853529684),(1180,1261061224729329681),(1181,116556621840449),(1182,1139534415614607388),(1185,118761551708361),(1186,16711999704),(1187,1013430876733325513),(1188,15168315597),(1190,1315079681783144452),(1191,124259109773476),(1195,7121262956101197553687),(1196,12618144960200965808201),(1198,1693419988264484949),(1199,139102449631420),(1201,11437512784544503603238),(1202,76472380410938587771510889),(1203,299616552193177004301131112470),(1204,3514711),(1205,9335052420825128099997),(1206,1139521219596877986),(1207,138550545711189),(1209,105563586043937),(1210,16711868629),(1215,1013431426018992285),(1216,138548935098421),(1217,8302007728900270465183),(1218,1860038328989499447),(1219,92367366135848),(1220,12885925985),(1224,100063947530294),(1225,67102393593621030745907350),(1226,2072739),(1227,1396185707164516383),(1228,9076816018191838306482),(1229,76473265994265715688210594),(1231,139101711376572),(1232,12618144960200697258015),(1235,16980394148),(1236,100066027806774),(1239,136904701427878),(1240,16980148387),(1242,14295834787),(1244,116554742792257),(1245,9076811514592278274246),(1246,109960826789897),(1247,10939768953),(1248,8338919220998489505949),(1251,1013428677844263072),(1252,8302021240249377882269),(1254,1004404982089474194),(1255,130856984846512),(1256,75564874335441879278280861),(1257,8117414171977224282269),(1258,89464975227449398050234376),(1259,12214804599),(1260,138552693170293),(1261,16980590780),(1262,1135023662853726292),(1263,138550679904310),(1264,127008023036070),(1265,1116998269227999352),(1267,136347831435329),(1268,32704555895081730669069113375939151433695290867716),(1271,15503753380),(1272,136352327770232),(1273,1693419987324559413),(1274,127008761110703),(1277,1013430876934627488),(1278,138004548583588),(1279,1540295949854367775),(1280,119860593524862),(1281,1261048030589878294),(1283,9150553421901131186296),(1284,9076798001593970114583),(1285,11437445230550093045801),(1286,58337607564905673344139280),(1289,36574359997418661516328968),(1290,138546787590241),(1291,136353804632183),(1292,1139531664957284516),(1293,12101532530700077023273),(1294,108312969494662),(1296,1013431426489106595),(1297,614086269680406192556596240504),(1298,106114751381520),(1299,11437512780695877238815),(1300,7637744768021773295756),(1301,92369446412328),(1302,1139537713546461365),(1303,9335169515514481582200),(1305,869299194304913553),(1306,4685720713594600153096),(1307,1013431975707672733),(1308,136904701427823),(1310,222656809418758),(1311,10367592637564782788676),(1312,999917878961578119),(1313,139102516781244),(1314,2287643984012358369288),(1316,136903963369685),(1317,1022576859608056048777142009860),(1319,108202698242201285109932073),(1320,8302025743299115630788),(1321,1117015861414002753),(1322,963857187447693335),(1324,68010121088617062100770900),(1325,7674638256168252850309),(1326,1396151622304055327),(1328,8302007724501753921695),(1329,1035950524204638342),(1330,92367365873704),(1331,136904701649109),(1332,1134999473597915176),(1334,8302030241949530955840),(1336,1261055728781877256),(1338,15168086189),(1339,465525886210949823445525536671426889138180),(1340,15839584420),(1342,15839584452),(1343,1076474122878681250),(1344,123709823819977),(1345,12618036868861838041110),(1351,136347764326487),(1352,136905774579814),(1353,130855843930257),(1356,1126035162276708530),(1357,16980435108),(1358,1008926177124515936),(1359,1013431976714281105),(1362,119861063303365),(1364,1261048032200409105),(1365,136905708200137),(1368,136903694917833),(1372,12618144968447303016470),(1373,15436030071),(1374,138546921611329),(1376,14228357173),(1378,1013431976714756297),(1379,105561572778071),(1380,4503229787095005882048728666259588),(1381,1139531116745236676),(1382,1071986468653228208),(1384,1396163717401862197),(1385,136349911810101),(1386,1540300897388216351),(1387,9335169511115562352693),(1389,1108016365720846471),(1391,10470015029),(1393,9334921800491338055840),(1394,11437445230550092947487),(1395,8302034753246813757597),(1398,1860038328989442086),(1400,123153758740545),(1403,8302034749398522790045),(1405,123153759051841),(1406,136901479612480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc629c84a10a75 0x7740e1c1c308e5 0x2b40cd835506f3 0x1f8c02887e6815b) (w 0x1e74000879a80a3 0x193c3298a008337 0x1a2203c1dd06ab 0x14e41fd83530912)) (q (w 0x192034c4890846 0xd4c19d83a706ee 0xdde0b884890846 0x9444e7833502f1) (w 0x101c244842306ee 0x4cc1bc840700d2 0xe9a034c0ad06f2 0x3ac072886b067e))) (q (q (w 0x4c19e83a681cb 0x39406c8209001e 0x36630b848308ea 0xebc1e7829300c9) (w 0x39600684831376 0xf3c281828d0f15 0x3643f180e506e6 0x39630b8423053a)) (q (w 0x2b1206cc42301b1 0x163c1e78a210a06 0x185c06c80e5086e 0x1e1a034c0ad00d2) (w 0xa7414b80f10342 0x225a034c0ad00d2 0x774056c8950ca6 0x4842dd406980d2)))) (q (q (q (w 0x20c11b40d98b0e 0x111c4e940838372 0x3960b08245096e 0x22a2075c04b0325) (w 0x10c12140f18096 0x12c42141798706 0x13f20c9c9450902 0x6e60c982a9054a)) (q (w 0x65c0f6829911d1 0x6e43e882ab032f 0xa641df41b98326 0x64c51681b883db) (w 0x123424389268327 0x16e20c9c9450326 0x195c41c41b9808e 0x64c4268209909e))) (q (q (w 0x191c26587908487 0x6e41f385a30186 0xa362a08529074a 0xb74083816f023d) (w 0x30c0fb86470f22 0x30e3e8858b0b12 0x15242dd80270e59 0x16942d580c30a8e)) (q (w 0x4ac146848f0b46 0x122c4208541054a 0x6e2061c60d128a 0x30c25581078a5e) (w 0x90c152812b051a 0x210424285410c1a 0x30e4a288450916 0x213406182a90411))))) (q (q (q (q (w 0xf6c2dd40c38326 0x151c38c802706be 0x64c4c8884c8257 0x12040f640c38186) (w 0x2194025828b090e 0x30c14f82a1110a 0xe8c0f64193928a 0x235c1508045044a)) (q (w 0x30c0c986630cba 0x11415084fc8327 0x20604088be8413 0xefc1d185210411) (w 0x1142a08587128a 0x122c439885a8413 0x90e1048081053e 0x22d2146c65711bd))) (q (q (w 0xa3401442978cae 0xcd60608856851b 0xa7c0228029051a 0x251412182090102) (w 0x30c15081930186 0x1f0c0a78a02808b 0x1cc09a40c3912a 0x58c0048a3709b6)) (q (w 0x132c0044073820a 0x129444a413589b6 0x4b609684528327 0xa2104c2a70051) (w 0xa3615382438182 0xd1418782290251 0xc3c21588e686ef 0x169411481f70862)))) (q (q (q (w 0x12d4255854114ea 0x10a411783770892 0x3e43c287c5028a 0x124402d8aa90236) (w 0x11143ff860d112e 0x1c3c03f831d0be2 0x1c7434983f30e2e 0x354217860b08ca)) (q (w 0x114146881b116a 0x123c57d411b928a 0x1fc18e811b06f3 0xc7208dc8b5128a) (w 0xde645a807f06f2 0x17c421783770891 0xdde45a807f063a 0x8a43c280870421))) (q (q (w 0x1a4c51b8aa91402 0xddc3e2871302c6 0xd8406a849909f6 0xfcc27684450922) (w 0x251408d8379112e 0x29c2108c8b5008a 0x84428080f5147e 0x3dc05a83150e56)) (q (w 0x17c421788cf0502 0x16c022807f063a 0xda41b1828d1036 0x124428a88b5112e) (w 0x2514222811b06f2 0x12e418a83c08423 0xa0407b8211097e 0x11403f831d119e)))))) (q (q (q (q (q (w 0x22d444b836906c6 0x8464a2811b06f2 0x11241bb849901e9 0x2fc05a866d05b2) (w 0x84446d87170e1e 0xde444b836306d2 0xa0407b80d50236 0x17c4217860b119e)) (q (w 0x251445a807f063a 0xa9443340f5808a 0x3d612180f50237 0x846001835f0b8d) (w 0x2af2121c90f01e9 0x1ffc2d2843112be 0x3040148129088a 0xa408d82431182))) (q (q (w 0x3d455583f30182 0x5c47c40f58c1a 0x22d208dc0f5114e 0x3d44538a49158e) (w 0x3d44538a671182 0x5143458a028487 0xaf4276833104be 0x156c2f484b30586)) (q (w 0x183425381f70c5a 0x8a42d5804501aa 0x4a42a483590b16 0x2304226881b0a82) (w 0xa9443489450552 0x229c00b87ff0c1a 0x90c08d889701ea 0x22d407a81128237)))) (q (q (q (w 0x113c4a241138236 0x27bc07a88a70226 0x48a07ac0f5002e 0x138403a81250262) (w 0x37c1b484608227 0x46e32a80f481bf 0x11a091c65701e9 0x12aa023c5410b56)) (q (w 0xa0430681b90a52 0x4a64a28541008a 0x3dc14382630505 0xb5401741318502) (w 0x11da017c28101ee 0x39a0dcc37f0a1e 0x9ec32140e78872 0x18a426684391532))) (q (q (w 0x4d4384833e8453 0x90e06a8a54826b 0x1dd203ec00900f9 0x131427f885511de) (w 0x41c094425f828a 0x150402282810c1a 0x9ee5048a44820f 0xaf602581230101)) (q (w 0x215c44d84851132 0x5b412f42c3928a 0x1e4c2cf8a6d023e 0x16940fb842b0176) (w 0x150427c81070b46 0x1f5442d848f01ea 0x182c06a842f0246 0x18344a2804508b6))))) (q (q (q (q (w 0x2162083c2c30052 0x41c091885b090a 0x123c0f64107928a 0x121c0f6416d9152) (w 0x41c040804b02da 0x41e4a28029054e 0x216c24082bd1151 0xa944a281070916)) (q (w 0x195443241078052 0x15e2ad805682db 0x41c014811702d9 0x1f208bc51b01ea) (w 0x197408b407d801e 0x2252083c0f5020e 0x225208bc473090e 0x215208bc117091a))) (q (q (w 0x223c07a80fb0cba 0x26ba12fc485090e 0x2a6c53e81d1073a 0x41c13983a30b0e) (w 0x64e318825f0326 0x746083804b0599 0x74424582251151 0x65c0f641d18096)) (q (w 0x7442408193071a 0x226a0c9c9450882 0x45c246848f0236 0x3041c68193128a) (w 0x3040834117820e 0x74607d8854832f 0x3b20f6c0b9020d 0xc09682cb0372)))) (q (q (q (w 0x114140860d000a 0x2292096c4370902 0x6e60c98975032e 0x2a447a84e10025) (w 0x9cc09585488153 0x4ae2a08117020e 0x1d2a0dcc11b0371 0xaa40bc83490152)) (q (w 0x1e7c2408437025a 0x150448787eb1136 0x65c02282810c1a 0x2042a280f48153) (w 0x6e448780a90326 0x162410840a983da 0x4ae094812b125e 0x5bc53385410552))) (q (q (w 0x9cc02282810c1a 0x2a43ce8117020e 0x48c459412d83da 0x2a409688590326) (w 0x64c08d88b28247 0x2a605481231152 0x1f0c06188e508bd 0x26627980988187)) (q (w 0x44c0368a290c9d 0x111c5198207081a 0x24e43c18255094e 0x30c0b080990d16) (w 0xaa440c80b90f4e 0x11cc07a865d10ca 0x41c30680810ff6 0x35422d81170326))))))) (q (q (q (q (q (q (w 0x1954036c0450152 0x21a4060889e8133 0x30e083860d1172 0x11414085410255) (w 0x116c08b810704e6 0xaa430688690152 0x13ac0b1865710ae 0x3d408382730182)) (q (w 0x46e306886900da 0xcc409f8569088d 0x162c226840d0156 0x27bc2a0804714f2) (w 0x9cc1408277030e 0x17cc0c9804504b6 0x25140d3810700da 0x2a422d860d022e))) (q (q (w 0x168c1f841238552 0x10340898319153a 0x71c11c85410662 0xb3c13a802f040e) (w 0x2cc408805b0502 0xfc09c402f817a 0x10344d780430462 0x11342c583610156)) (q (w 0x27bc53c854108c2 0x9dc091818709da 0x24ac33f8969005e 0xa0436a86d70db2) (w 0x69c2f9819304e6 0x251422d81170c1a 0xc6c3cf81971136 0x96c06a82a90172)))) (q (q (q (w 0x1b4061811b0a8a 0x49c02281070152 0x1082017c0f50132 0x68c2a080470aa6) (w 0xbc568828905fa 0xaa405c879f0636 0x9cc140811b0a8a 0x354305810704b6)) (q (w 0x3d404c8127008a 0x45c30681a700da 0xd42017c0a908b6 0x1b408b802f01f6) (w 0x195c42b402f81ea 0x1664094403f8182 0x5bc36d876b0ca2 0x2b0422f830b09fe))) (q (q (w 0xfc305845b0f72 0xbc30688690c46 0x41c054806d01ea 0xfe08380c1008a) (w 0xd843b58a390ca1 0xc2c27f868f0db6 0x41c32a87bd08be 0x188c02280a90c16)) (q (w 0xfc017806d01ea 0xfe14d8028805f 0x2042021c2e90051 0x170c4af4045930e) (w 0x16cc1fc873d101a 0xefc2c381210b76 0x3ec1c687c91032 0xa940654045808a))))) (q (q (q (q (w 0x99417283b6808f 0xc843d683bb09ca 0x271c13283b680db 0x1e34407816f1392) (w 0x1b644b480b91342 0x2034245806d08be 0xa944018029008e 0x3ec0178813053e)) (q (w 0x2742022c0451036 0x11e17482690626 0x1b62ff80cd00a5 0x206c407865309a1) (w 0x29a204cc045102e 0x108c241853b0f12 0x11440b881b0132 0x10dc13389468153))) (q (q (w 0x2ac05d880c8157 0x2a40b7878d0132 0xebc52080648153 0xa4c28383730042) (w 0x108c04c84830152 0x8ac17680768043 0x2661e38161040e 0x19a054c2e70fb9)) (q (w 0x1f4a033c0a314b6 0x2ae4e383b709b2 0x203c0258a651031 0x30e4968045100a) (w 0x17e061805f102d 0x32e2c38aa514f9 0xe543ee80a912ca 0x1dbc066830b0cf2)))) (q (q (q (w 0x5bc0b883bb0f1a 0x8440180ab1016 0x194c40c81dd0b0a 0x205c02f88051036) (w 0x12dc0be40218186 0x13642c6864505be 0x1374573405f8f92 0x2a628384131456)) (q (w 0x17c0548585076d 0x11f4406865b100a 0x206c06188170042 0x17e329881a8043) (w 0x20640258021101d 0x86061881700be 0x8440886591035 0x205c022814880bf))) (q (q (w 0x86010881100be 0x2962022c26b0051 0xbcc014405f883e 0x2ae13f80288153) (w 0xa2061c2690051 0x66401440f585c2 0x44e0ce8028820f 0xaaa08bc19f0051)) (q (w 0x9cc0d0411b84e6 0x4a613e80288247 0xa2095c2f70051 0x2bc014412d8926) (w 0x4e641e8028815f 0xa209fc6890051 0x246401441499432 0x64e491802882f3)))))) (q (q (q (q (q (w 0x18820cbc27310f9 0x1f3c014419984e6 0x67e1ab8028833b 0x25ba0d0c35d0051) (w 0x5ec01441a784e6 0x6060c0802882f7 0x6f20adc15b0051 0x9cc12741b984e6)) (q (w 0x71e27c8028837b 0xa20f6c2290051 0xbc44e4029808e 0x11405540479146) (w 0x103408880a10416 0x59c043813b0652 0x4460db80fa808b 0xfbc44c84e3032d))) (q (q (w 0x4ee154851b0182 0x446366867f0221 0x59e45a8305031d 0x22ac1548111101d) (w 0x59c190828b005e 0x258c14480c901a2 0x21c445686c90da6 0x6ac304851b04b6)) (q (w 0xaa440783210516 0x22d2088c02f1156 0x22b410d86b9060a 0x444154880f087a) (w 0x146c12d813b1166 0x22a20c7c3210516 0x18d444c851d10d2 0x172419882cf0182)))) (q (q (q (w 0x160c2c58557081a 0x10242dc85bb0b32 0x17cc0d586090fce 0xaa440780fb0ade) (w 0x1e740b0802f1156 0x146c09d88b30172 0x1b543b083210516 0x18d20cbc6d70e8e)) (q (w 0xb3c31282b901fa 0x87419886b90b42 0x14f42c58557081a 0xf5c1b2854b0a9e) (w 0x65c1cc8a1b068a 0x1b5c3b086f50e8e 0x1d040c78a0b0daa 0x63442986950e7e))) (q (q (w 0x21c43f388ad030e 0x10f42f981ab0c12 0x16c01788ab0ade 0x334154880f01f6) (w 0x1e7412181610192 0x4ec45981110172 0xc84145851b04b6 0x24c44f440fd8472)) (q (w 0x6dc35780bd0da6 0x21c445680fd04ba 0x96c088843d0be6 0x15bc28d813b1166) (w 0x22ac154880f01f6 0xc8414580c9005e 0x884205809a81fb 0x28cc0d788a90efa))))) (q (q (q (q (w 0xb3c05e80f310d2 0x97406082771132 0x10f42f98871115a 0x4ec459825b0222) (w 0x1acc34280c90486 0x1abc369896305fa 0x3ec2b7805b039a 0xc8414581ab0c12)) (q (w 0xbc45582a9101e 0x1b4c4b181670a36 0x22b407e81cd0d5e 0x146c0d5860910e2) (w 0x16c01788ab0ade 0x324154880f01f6 0x26e190828b01a2 0xc2418280bd035d))) (q (q (w 0x6ac304825b12c6 0xa3c44c40c98192 0x160c16780c10c6a 0x61c11c85490662) (w 0x1d8433f81b7039a 0x188c06486d50dae 0x176c30e849d0b36 0x1f9c456809b0bb2)) (q (w 0x10f42f981ab10e2 0x16c01788ab0ade 0x584154880f01f6 0x44405c879d0486) (w 0x146c12d813b1166 0xcc204dc3210516 0x1eec10b84470b36 0x5640a2814f0ce2)))) (q (q (q (w 0x22b443488a901f2 0x2e43ce843d0fce 0x1b5c33f81cd0472 0x30444c856f00b6) (w 0x96c14486d90d22 0x44404d81ab0c12 0xc84145813b1166 0x3ec28d802f1156)) (q (w 0x18d2064c2a9101e 0x160c13a85f3051e 0x187424e85490c46 0x1b543b085d90bb6) (w 0x1b5c33f81b7030e 0x96c14480c11132 0x22cc04d81ab0c12 0x22ac190828b0276))) (q (q (w 0x203c07d851b005e 0xdac50d40d18552 0x1eec36181970cd6 0x564059814f047e) (w 0x32445481e301f2 0x8e444c80d110d2 0x6dc0e680c1031a 0x1b6433f86f50d22)) (q (w 0x16c04d82890dae 0x182443880fb0ade 0x10f401788ab0356 0xc84145825b0222) (w 0xaa4407813b1166 0x3d4055409b8a36 0x192429d40b38186 0x1d3c24185771392)))))))) (q (q (q (q (q (q (q (w 0x34609781e68193 0x3ce25083dd0ea1 0x31207ac72311a9 0x134c496846906aa) (w 0x3f608684d5098e 0x293a086c163146d 0x1b6c49882850ba2 0x2aa088c75b0ea6)) (q (w 0x4be17589db0bc6 0x216c447896d117d 0x1fc18e413b8fd6 0x6ac3048110829f) (w 0x5660cd87a48223 0xec20b0c63d11a9 0x26c45841678a22 0x22a432e88b4831f))) (q (q (w 0x66e04d8858832f 0x6be42c81df031d 0x22c2103c04b03bd 0x1f94469420b8096) (w 0x1a6a10bc8bd0423 0x194c460421b8cb2 0x13bc2c381be843b 0x87445f422189d2)) (q (w 0x250a10dc21b044b 0x104411082298872 0xd4c1d383dd0846 0x23e432c80168463) (w 0x116c02581eb0716 0x8fe28a8231088a 0xd4c0f78acb0441 0x197c50a81ef88d2)))) (q (q (q (w 0x8fe11f81df0a2a 0x894127c4d501e1 0x6e44a14225847e 0xcec1a982bb0373) (w 0x7c009833e84b7 0x26d42a088f905c6 0x14e404f85b8803f 0x7c12d84a8813f)) (q (w 0x134c11f824f069e 0x8c4112833b0266 0xd4c03181b8803f 0x22fc07e821c80c7) (w 0x8fc00f80fd03de 0x3f44ba8216803f 0x6e632a80168267 0x7c07e81ef0265))) (q (q (w 0x48c0eb89ce8267 0x18c0f583fd0b6a 0xd4c1d6838b0742 0x22f20ebc1330462) (w 0x75c1ba80c50372 0x7c118844511a6 0x4cc00f88b10096 0x7ac12d89f08373)) (q (w 0x23e4183838b11a6 0x7c11883530372 0x13a200fcab10266 0x179403089110676) (w 0x8f44a18525037a 0x11641a9801f0006 0xef4007401f86a6 0x6641a0891100c2))))) (q (q (q (q (w 0x19ec47a85e50872 0x1861a989b508a2 0x6641a08411057d 0xd4c4da843b00fa) (w 0x3c20882468267 0x133c09989428333 0x4ce00f806109c2 0x133c099806302cd)) (q (w 0x7e1a9801f00c2 0x1f40cc819f0791 0x88c4a180e70bca 0xd4c00f80a7136a) (w 0x1144211822080c3 0xf141e48341074e 0xd4c05389b5067e 0x106c25d406180c2))) (q (q (w 0x179447e40638332 0x18c03040a7833e 0x7e00f80a706a6 0x1861cf82431085) (w 0x86a00fc229003d 0x11fc103801f0912 0x10e403e4063803e 0x58445e407d8876)) (q (w 0x11fc24688b10912 0x22c200fc01f00c6 0xe3c431406382c2 0x68c0d58724814f) (w 0x4b61cd812c81cf 0x2aa069c0d3041d 0x45c0a441338226 0x14c420c88748293)))) (q (q (q (w 0x19120b0c5e108e2 0x15c402741678256 0x165408982b6809f 0xcc417589b1081a) (w 0x24a0ccc2eb0242 0x149c23841b980fe 0x18fc32285d70bc2 0x75e2c2837a837b)) (q (w 0xa8a0f5c00509e1 0x1941d741ef9582 0x7ac01c800b03de 0x1d3c149898302de) (w 0x75c1b9840f08f2 0x120c07e82810b26 0x18e400881728017 0x260c0f581bd0072))) (q (q (w 0x103c23c874f026e 0x2c241828106e6 0x1364352871a8073 0x120c005803903ae) (w 0x26a01cc0eb0017 0xe404dc1e50096 0x1354540400b8016 0xcb448f400b8016)) (q (w 0x82a01cc4d513f6 0x3ac01c848b08fa 0x26c01cc03908fa 0x161c1f181728137) (w 0x1fdc075c2ad0826 0x26e04d8281125a 0x3f6003835f1361 0x3f430c828101d5)))))) (q (q (q (q (q (w 0x26c00583c30072 0x11f42c280588073 0x1d44017866680b3 0x3ae025818e8137) (w 0x1614122817d0ea1 0xe43fb88cd0562 0x2b02075c0eb125a 0x16143ca40fd84e2)) (q (w 0x3f601c80fd0182 0x3f402580590125 0x191201cc03901d6 0x229a02cc4d907be) (w 0xa8c01040938616 0x3f6445857101d7 0x1ee40a3893d123d 0x8402d80f905d6))) (q (q (w 0x1b7c3ca41379116 0x5ce2c282eb00b2 0x114074825500cd 0x19e43bd805f010e) (w 0x1e540b984dd127a 0x4dc284858500b2 0x8402d80f9028a 0xa8c175888b0fc6)) (q (w 0x1ee40b48ae2808b 0x1141ca82fd0126 0x146c45180fd0fc6 0x2c01c82eb0b9e) (w 0x66408b835e808b 0x142402c87e3025e 0x11406687b902d2 0xe4175800b0b9e)))) (q (q (q (w 0xe426a82da808b 0x80c0b04045808a 0x1662f085d70a0e 0xcfc485887f021d) (w 0xb240048013079e 0x175c2f080590b1a 0x2c14081930c8a 0x1662c2803905d6)) (q (w 0x141c00ac0bb0029 0x136426e8585008a 0x3b4564405f80b2 0x3c0048013079e) (w 0x60c0bf80aa80cf 0x7c423840938792 0xcbc4ed85d70c6e 0x104c01c843f05d6))) (q (q (w 0x136402f8067138e 0xa04005858500b2 0x24c25889da81db 0x19c01c82eb01da) (w 0x161402c84d900be 0x862076c2810016 0x1c0f585430242 0x17c033841301da)) (q (w 0x13642c2800b0502 0x271c00a405f80b2 0x1614022805f02d2 0x16602c84d909ba) (w 0x1da02fc0390545 0xb41f482130292 0x146c0ff815b09ba 0x247a016c039008a))))) (q (q (q (q (w 0x164175802d0a56 0x2240fb402d8072 0x60200ec3c3003a 0x92c00e81130abe) (w 0xbac31f85df0c56 0x14dc26e81fe80cf 0x5c40228507082a 0xb601c851b005a)) (q (w 0xbac01688cd123d 0x24a016c0390a36 0x2260088007001a 0x24e01c82eb0242) (w 0x1c842db8233063d 0x3b6198840d0b0e 0x14a429582810126 0xe4175808900b2))) (q (q (w 0x6a4027409383f2 0xa0411c80ec809f 0x22402c85290a56 0x3b60fc803905d6) (w 0xacc2ca824b0039 0x7244de81a500ce 0x22414080f7039e 0x13c334401d85d6)) (q (w 0x24c00e81910d3e 0x14ac222828101ee 0x1d6c35a80590a52 0x842b8895d016a) (w 0xb426e85ff00be 0x76022800b0072 0x1e402480a51379 0x5ec0c381170396)))) (q (q (q (w 0x12614282590156 0x184c0ba86ed0d8d 0x1aec33a862706fe 0x6ac0d481a504c6) (w 0xa0407b83f30092 0xcc417e8131018e 0x136400e823901da 0x16429485230a56)) (q (w 0x1d6c35a86db05d6 0x15c44ae8755016a 0x13742ff805f0042 0x2c01c802d0bda) (w 0x7602280bf008a 0x137400e80bb0f45 0x137413c401d808a 0x54022800b003a))) (q (q (w 0x11426e84d90992 0x2e01c82eb123e 0xe40dc851b03c9 0x2e0058045088a) (w 0x56453807f1169 0x211442080011085 0xc84140811a803b 0x104c096402d838a)) (q (w 0x161c3f883bf0672 0x1160e2802d0fce 0x7a4499872114fd 0xb40228413025a) (w 0x1f9c2c383bf0672 0xbc0e2800b10b2 0x1a8c1468898805b 0xb32016c02d0042))))))) (q (q (q (q (q (q (w 0x210c308803f10d2 0x257a016c197005a 0x41c01040458252 0xf0c1e584e68093) (w 0xb6016819a809f 0x15ac2ff811112b9 0x17e32c872880b3 0x26a033c2090041)) (q (w 0x18ac25b40799192 0x75203fc5bb0c7e 0x2a72044c2eb05e2 0x852049c50f0a1a) (w 0xbc45540ed849a 0x3f61408609142e 0x16e2083c2a90041 0x26fc440410f8852))) (q (q (w 0x1bf419187ef005e 0x142088c33d0042 0x1cbc088833d136a 0x1f5432b872880a3) (w 0xe3402887f701f6 0x14619e872f0222 0x2654496853f0e15 0x2c3994111867a)) (q (w 0xa7c3fb412983ba 0xcf402887d10ca6 0x14608881290e16 0x1c2c02882a90725) (w 0x1c2a028c7290252 0x28741a189a70cae 0x1ffc19e80510faa 0x198c3ea4051867a)))) (q (q (q (w 0x4461af838d01f6 0xaa439983230041 0x1cbc3318705053e 0x1d2c4da86fd12ea) (w 0xbc3a1833d00a2 0xd0c50e89a70e16 0x269c0c2870b0222 0x1d2c19e8a1d0686)) (q (w 0x17c3a5411180a2 0x444440805100bf 0x44638589b100a3 0x1c2c0288343122d) (w 0x3f630580fc8253 0x442098c04b0059 0x196431e41118022 0x3ce1fb80f2826f))) (q (q (w 0x1552049c5090125 0x110406c414983e6 0x56e1e1831081b3 0x74a09ac97f0269) (w 0x13740b341618bfe 0x1062d2804082cf 0x3420b9c60b058d 0x17f41a340d18086)) (q (w 0x27e214809e82eb 0x82096c63b0259 0x944010417b8492 0x60e15080208303) (w 0x820c2c29d0041 0x904010418f84a6 0x17602e80208323 0x820c9c1b50041))))) (q (q (q (q (w 0x76c0104195832a 0x65e0e281c08043 0xaba091c1c50245 0x7140324199838a) (w 0x6960e282ac80cb 0x4a208dc1c50235 0x6d644081a98a5a 0x297451382610ce1)) (q (w 0x186c3ad86db00da 0x6f632981288373 0x1c120e0c0490a95 0x4a408381c58cc6) (w 0xf241e6892d153a 0x7260d48881078a 0x724091851b0389 0x151c2a58a9d041a))) (q (q (w 0xd0c0d48881125a 0xf341e2812900a2 0x83409141c98792 0x152a0e5c5470a96) (w 0xd0c02881c902fe 0x11542ed861e82ff 0x6d20e4c1b500a2 0x17c0dac1c90916)) (q (w 0x22040e5810680bf 0xd0c028870500be 0x6d43a581290cc6 0x17c060870080bf) (w 0x194531809e80bf 0x19c1d887d9074e 0x17c0288423091e 0xfc3994065805e)))) (q (q (q (w 0x1bf402f809f8646 0xbc3a1845b00ca 0x17c1a180510382 0x27c02f806680a3) (w 0x196017874300be 0x1d2c03280fb0389 0x146440812900a2 0x146028817f0e5d)) (q (w 0x142c26040658352 0x19e41ff85b8813f 0x193c3d384130b46 0x219426984c709ae) (w 0x1cda094c4d702a6 0x170406a8ad50616 0x15f428f815c82a7 0xac05b801b0476))) (q (q (w 0x1d6c3ac86b50dee 0x62c2b88a130c36 0xc0418581190362 0x126c2e0804d06ce) (w 0x37c3bb8461130a 0x1bfc355846306fa 0xa0407b83c10d3a 0x1b4c2fe80d51572)) (q (w 0x174c32582868037 0x6c36985fd01aa 0x51409485368037 0x96012886e809b) (w 0x1e9c08280990456 0x193c3c184c70cf2 0x104c20e842900fa 0x1f0c43288bf009a)))))) (q (q (q (q (q (w 0x1360a289dd118a 0x3e208cc01f1129 0x4a606a81750766 0x13b427f83b30099) (w 0x35404088d3029e 0x1a441c2415d9166 0x193a0bac5fd0d16 0x134285850502b6)) (q (w 0x202410d86590f86 0x53c239861b02a6 0x22cc19188c50bfa 0x22fc04f804c82a7) (w 0x4dc3e188b3029e 0xc041b1801b07a2 0x261423084630616 0xc8c0a9875311c2))) (q (q (w 0x5d42fe86191196 0x292c3a9401b9166 0x1362fe891b017a 0x1343a9836708cd) (w 0x6c10080eb1236 0x1ab200dc8b30bfa 0xce0198367017a 0x232c35e830511ad)) (q (w 0x13644180bd0ce6 0x220c0c480330231 0x259a019c4731166 0x10d42f78033009a) (w 0x246c3a988e108c2 0x462019c8b30bfa 0xcc0d9804d86ce 0x19ac354846108e6)))) (q (q (q (w 0x238405e84351106 0x22cc2fe891b0ea6 0x11cc02688b28067 0x7f40fa8118809b) (w 0x1ab40d982b50d72 0x11cc4658277009a 0x19b423086b50db6 0x10d4441866b0d52)) (q (w 0x1d4c47088f3017a 0x246c3ad867d0bde 0xce01988b30bfa 0x13631482f10139) (w 0x2760bd819103ed 0x27e2c483590a9d 0x16ea08cc43714a1 0xf1c0ad41538302))) (q (q (w 0x23844d088d482eb 0x10742c4815282f7 0x8c091838e82a7 0x8c43b854c8047) (w 0x1e9405c838e8047 0x10741f5802300ea 0x224c0a983231096 0x46445888c30912)) (q (w 0x162424584d306b2 0x22c402580f48047 0x218c26983590232 0x282011c48b0046) (w 0x8a01bc0a5006e 0x7c447402382ea 0x2962008acc80eb 0x14208cc545117d))))) (q (q (q (q (w 0x50408081031212 0x2244cf4051827a 0x169422e863e8113 0x22410d41018b5a) (w 0x402044c4f710b6 0x25242d98a9d0c52 0x3c406c858705ce 0x60445b85410436)) (q (w 0x22444785710ad6 0x22627b885b0fd6 0x1d6c36d8ae501d5 0x12206cc5ff0c36) (w 0x51c05580f900b6 0x6744ed879f0bc6 0x18c42f6889b0276 0xb9c0f681be8203))) (q (q (w 0x150448f899f0532 0x184c17585871536 0xe5408080d9116e 0x3c4190830b019a) (w 0xe3409d40d985d6 0x40617586310642 0x6f2081c3f503e1 0x11ec0d080e901c6)) (q (w 0xbe408185d70bbe 0x161c48f812113b6 0x3643de82eb0fd6 0x24a071c0f1086e) (w 0xbac07880e31486 0x1fa071c0d90f7a 0x1fac2c6864507ba 0x12dc081407f85d6)))) (q (q (q (w 0x18a43158471153a 0x1fac31f85d70bc2 0x125c03f80930b0e 0x3643de810101c6) (w 0x1fe078861905d6 0x25c0ea40938182 0x117c3de80931136 0x1fc3fc875b0db6)) (q (w 0x1fe04487eb1182 0x21141c7846d0655 0x1fe28c821b00fe 0x226003800d0221) (w 0x266c48f899f0531 0x219a049c1210b0e 0x196410d8665076a 0x19644538adf00fe))) (q (q (w 0x1994433812f00fe 0x1fc32c80170436 0x36613883f2812f 0x25a071c2eb0c7d) (w 0x1994433821b01b2 0xd2a06cc07f0cb2 0x4bc44b8187036e 0x1d6c35a82eb133e)) (q (w 0x3042f688c707da 0x24c32c866510ce 0x1994433865f0112 0x111410d807f0cb2) (w 0x1341f94093812e 0x16cc2dd83f91402 0x25c10d81810b0e 0x1994433809301b2))))))))) (q (q (q (q (q (q (q (q (w 0x1b42026c07f0cb2 0x24c43ad86db0356 0x4c032407f8ea6 0x1324004c009001e) (w 0x5f42fb400f89b2 0x177c04e8547134e 0x22448f88e90582 0x59a009c5870c62)) (q (w 0x196c02683f30182 0x24e32d88a70b0e 0x215c00581dd1081 0x247c05d8204812f) (w 0x304049804d012e 0x2760268093012e 0x25c28a80bb0619 0x366026809d0126))) (q (q (w 0x36400581dd1351 0x24c04b809d09ba 0x9c0914093809a 0x77c0bb8092804f) (w 0xe5a025c04d0096 0x24e20484290aca 0x229204bc04b0951 0x1f0a04ec04b034e)) (q (w 0x366462884d05ae 0x3c646283231099 0x1d4c47080df0065 0x3540b08ad1043e) (w 0xce4f9875b0db6 0x69206fc16f146d 0x5bc21041018c32 0x1c006805e8223)))) (q (q (q (w 0x194c56f41238022 0x37602580dc825f 0x4ee04e865311bd 0x4f602581c30099) (w 0x50602589dd114d 0x2602056c04b0159 0x24a097c12f0096 0x1f5a049c8c506ce)) (q (w 0x194c463878506ce 0x11f420481df0126 0x135c0a18ae7153e 0x186c3ac86f7025e) (w 0x2b404b804b009a 0x4ec2f780dd1576 0x54e13280088127 0x58623e85070a06))) (q (q (w 0x2a0a0b3c0331099 0x194c42788c701aa 0x23840b081df02ce 0x24c3a9816f09da) (w 0x12c026891b025e 0x4ec06e8abb015a 0x271c0044093812e 0x11f40b4844309ca)) (q (w 0x58602589de825f 0x25a0b3c65307e5 0x2ec09f417581d6 0x265c11c89070662) (w 0x235c46281ab13aa 0x504190804d0a2a 0x186c3ad86b50db6 0x16c55d804b13b2))))) (q (q (q (q (w 0x2b406e816102ea 0xfca0bec0970126 0x1f140b483310086 0x8e40d681fb0372) (w 0x231c0d581b713aa 0x16c0be8653119e 0x1b6c0a0804d02ea 0x1d4c498875b0d6a)) (q (w 0x2b402589d90c36 0x25c0498abb01ba 0x24c075417582c2 0x28f435e417d812e) (w 0xc42ce81fb04c2 0x1fc4ea82850506 0x23140d581b700b2 0x1b6c35a88d71196))) (q (q (w 0x16c55d861b0eb6 0x7ec13082568063 0x27541428365035a 0x6ac0db805900fe) (w 0xc432988cf118e 0x5d417e817d00b6 0x1ad436d814101ee 0x186c3a989310eb6)) (q (w 0x374056804b13b2 0x362018c1611576 0x19e202cc8d703b2 0x1fe18580cd072a) (w 0x4bc3d3834d0f85 0x3c40d581df124a 0x12c02688d7118a 0x2b402d803102c2)))) (q (q (q (w 0x6e43e240d9812e 0x6dc09781ad03f6 0x1ad449881df0eae 0x1d4c19181ab0db6) (w 0x186c46788c70eb6 0x16c06c85eb0ca6 0x2b406e8abb009a 0x3ac0188161012e)) (q (w 0x25a018c0970126 0x54a049c031030a 0x36623e89c7080a 0x1340a9c16f1301) (w 0x1520bac0970096 0x1ba404a802b031a 0xf0437f857b01a6 0xeac16983d307ca))) (q (q (w 0x3640ef836712b2 0x24c437b818502ea 0x1d6434986b511c2 0x231448d875b0ea6) (w 0x145446b88831196 0x2b404b804b009a 0x111401880dd1576 0x2f453b40558276)) (q (w 0x2b7a04ac8d90866 0xf9404a84ed15ee 0xeac16983d30812 0x13406c81df06ce) (w 0x231c46788870276 0x24c447080550ca6 0x246c3ac86f70ea6 0x24c55d80ad01ba)))))) (q (q (q (q (q (w 0x2560b78ade8127 0x13402a86530126 0x25c018838f012e 0x139428580088063) (w 0x24e0c2884c80ab 0x192c0ae80b90031 0x13428a803313e6 0xc42a880970642)) (q (w 0x111402588d7015a 0x3ba019c1df013a 0x15042d281930082 0x34c088898081a7) (w 0x12c0c081230062 0x1e0a06ec097009a 0x19440a58599021e 0x2b541c885cb01f2))) (q (q (w 0x1a4406a868f09fe 0x1b6c3b586d912d2 0x162c53c40ef95a2 0x3bc3e1840d032a) (w 0x77c01980dd05fa 0x2b4091804d01b2 0x27402588d70bf2 0x54c04b81810062)) (q (w 0x24c0258097009a 0x442049c04b012e 0x150418189f50522 0x1e0c1b0825501bb) (w 0x13fc3d585730f4e 0xc404b80b9019e 0x1d6c34981df0246 0x2134375875311c2)))) (q (q (q (w 0x17e40ba80d90066 0x15c4026809d11ae 0x3be02580ad0126 0x179402f80730529) (w 0x23c04585df0bce 0x16940dd82370ad2 0x1854091826f0222 0x3644c0805f862e)) (q (w 0x16bc2b04073909a 0x61c0d1854114f2 0x1cc11c802b039a 0x213430a80ef0f86) (w 0x3643ad80330d6a 0x15c402d81750dd6 0x235c2fc809d0126 0xc404b804b009a))) (q (q (w 0x34c0884033815a 0xec01040738302 0x64c2dc883b0ac6 0x25c0c080310b4a) (w 0x111c162811e8043 0x135c039802103ee 0x29e42c580b90f52 0x4ec22280170a82)) (q (w 0xcc3298123009a 0x13404a80970062 0x860198653012e 0xd8406e403b8202) (w 0x1e1454f84ed08c2 0x135c3e280cf00a6 0x17bc018809700be 0x15c401986530246))))) (q (q (q (q (w 0x1d4c47081df0076 0x4ec06c83330dd6 0x2b7c01080ad009a 0x1f1202fc0330ca6) (w 0x1ea402984d701ca 0x68c14a80b9018e 0x4ec06c83330eae 0x12dc512808d04da)) (q (w 0x13402f8239049a 0x194c09185ef012e 0x8402d85710066 0xc401d8615015a) (w 0x1340198653012a 0x25c0758021812e 0x4a40ae801a8067 0xc8428a81df01aa))) (q (q (w 0x15c402680310aa2 0x25c056803300b6 0x5e200dc04b11ae 0xe0c09a831f058a) (w 0x68c01dc9e10aa6 0xcc420687c3132e 0xe3c46b87a7027e 0x71c2a086130112)) (q (w 0x50401880bb05ce 0x276430d875b0db6 0xe3c0b0801b01b2 0x15c402588d70bf2) (w 0x25c010804d0066 0x2cc3d34053815a 0x12dc01581870176 0x1d6c35a80530472)))) (q (q (q (w 0x3644ec81410c36 0x1341c781610036 0x8405680330ae2 0x235c2fc8089012e) (w 0x841c7401b8096 0x1fc0b04053812e 0x241c3d3878300a6 0x235c00d816f02e2)) (q (w 0x25c190804b0a2a 0x2b40198571009a 0x1504173803a8037 0x49c06682830346) (w 0x103201dc61305fa 0xc401d87c5038e 0x186c3ad86db02c2 0x194c3ff838f13ae))) (q (q (w 0xcc2b8801b0bd6 0x2b404b8021009a 0x5c09c80188077 0xbf401d81df0002) (w 0x5843d480430662 0x275c30d875b0db6 0x6c2f58653071e 0x8402680330ae2)) (q (w 0x6a000c0ad012e 0x283200cc11502ce 0x1ffc0e3809f01a2 0x1e1421487850f8a) (w 0x77c06a85f50cf2 0x64453801701b2 0x58402d80310002 0x275c30d875b0d26))))))) (q (q (q (q (q (q (w 0x6c2f58653071e 0x8402680330ae2 0x2aa000c0ad012e 0xac0f380c3030e) (w 0x411c8245096e 0x275c30d875b0d6a 0x2b40198571071e 0x1ffc2f580970042)) (q (w 0xd2a000c01b0ca6 0x5c43e2878500da 0x17ac329800102d2 0x8401985710036) (w 0x604b804d015a 0xdc429d83e70011 0x4ea00cc4830e9e 0x25c0758001003e))) (q (q (w 0x12c2c881408037 0x59c04b804d02de 0x25c026816f0282 0xc943d587848043) (w 0x1d6c2cc80190d26 0x15b41f684a30042 0x1f1446380cd0356 0x108c4ec80590ca6)) (q (w 0x1a40b0813d10f6 0x41c6804d0096 0x4f406d801b012e 0x400f8001009a) (w 0x6604380088003 0x266200dc0a90265 0x3a41c040218186 0xc626680088057)))) (q (q (q (w 0x44003800d00c9 0x3606685d4800f 0x57c1dc80190145 0x4420b80088023) (w 0x460af818f0772 0x26e200cc32103c1 0xce00c80c112ea 0x177c4d380270a8d)) (q (w 0x226a013c58711d2 0x3040198975125a 0x12e32b80808077 0x22f445181770e45) (w 0xec46a803b0066 0xbbc01340338182 0xb744e6811c804f 0x140b5879700d6))) (q (q (w 0x2c0ee884a800b 0x13606088a28077 0x212a029c16f01b2 0x2b5c4314059830a) (w 0x11c202fc8bd0422 0x175c2f08103014a 0x48448f89db145e 0x1a600382f10b0e)) (q (w 0x218c02f84970422 0x22f400c88bd15a6 0x17c00f804c80bf 0x314326853a80bf) (w 0x5c423e8293080a 0x1b600381f680d7 0x79a039c0070819 0x1c1a0407f800e))))) (q (q (q (q (w 0x22600384b6810f 0x1092045c0070119 0x1c090408d800e 0x24e003859a811f) (w 0x34204ac0070259 0x1c0284097800e 0x1e003811080a3 0x218c05c80530f49)) (q (w 0x244192405380be 0x162403780370142 0xde12a842902de 0x132037c16f0191) (w 0x14c07a805f02ee 0x24dc178895e80a7 0x25d40608ac1114e 0x246060884080bf))) (q (q (w 0xcaa02fc05f00a5 0x14c02f8975125a 0xcd44ba805280bf 0x14c193803300be) (w 0x1d42029c0630067 0x22c202fc0790046 0x1e60198063951e 0xb4204ec0230a75)) (q (w 0x104c511409f8046 0x941d440a18786 0x1b043a880990456 0x2745114025883a) (w 0x9404cc7a509ae 0x963d284d70142 0x2e401284290131 0x235409b88bd121a)))) (q (q (q (w 0xcc458812710c6 0x8c1324025809a 0x2663b380068047 0x943e0868f11a9) (w 0x224c01988b106ce 0x27643188c300b2 0x15d40f1822701fd 0x194406b86950e82)) (q (w 0x1dac05e89ff086a 0x1b6436d869712d2 0x2e4185845f06c6 0x13fc31180cf0d1e) (w 0x235449480590143 0xcc458809d0aa2 0xec46980250f82 0x224c4318053117a))) (q (q (w 0x1a04ec1a500b3 0x22c04384010106 0x115c4e0843b00fa 0x2a7c002816f006e) (w 0x52c3c084d710ee 0x13fc47185c5068a 0x304451836700b6 0x27405c87a51126)) (q (w 0x33c02c8053117a 0xcc45880250f82 0x1646188d510c6 0x1e040bd868b0f55) (w 0x218c461800504aa 0x22c401287c1019e 0x1602c88930066 0xc0c4fa8291000d)))))) (q (q (q (q (q (w 0x33c2e283610a82 0x16c4318053117a 0x1404e889300b2 0x235427f80b90f4a) (w 0xcc45880250f82 0x16ec2c5808a800f 0x52c3c084290132 0x22f401287c1000e)) (q (w 0x1404e886300a6 0x17a003c0b90f4a 0xd84451842d0dba 0x13fc2e280c111de) (w 0x235449481490296 0x95404482450f02 0x185405c87a5000e 0x16c04e80050aa2))) (q (q (w 0x1f04067889300b2 0x22f401988b1004a 0x132002c86300a6 0x22f405c87a50fda) (w 0x16002886300a6 0x1600289e700f1 0x264a003c07300a1 0x4c2012c0890652)) (q (w 0x20201bc0050066 0x1428a80330262 0xb601688b2809b 0x231a028c13110c9) (w 0xcc0cd4053884e 0x99402a4059800a 0xb432b805880bf 0x22d202cc0050066)))) (q (q (q (w 0x213202cc0590066 0x1e600280330262 0x41c002803300a1 0x41c0024051800a) (w 0x21e00f88568107 0x14602880830a89 0x146028808310cd 0x14d2045c01f10a9)) (q (w 0x1e4c26284d700be 0xd9c34780b90f66 0x184443388390116 0x215c42e848b10d2) (w 0x16401780510106 0xe22028c0c1000a 0x21402e85a7082e 0x25ac04680110012))) (q (q (w 0x204271818f046a 0x1e7c3de877f09da 0x268455484610cae 0xcc1c683670172) (w 0xbc45b869101aa 0x100c36c89690cba 0x1d4002805100b2 0x46028865d1136)) (q (w 0x440288af100b1 0x211433180790023 0x2412008c0510022 0x4a02ec86909aa) (w 0x142c3805d0e62 0xf643d44013871a 0x21a42ed86570172 0x24ec02880050916))))) (q (q (q (q (w 0x1402880130102 0x42009c0110a2a 0x253c44b404d809a 0x21a42ec8657002e) (w 0x14200bc051000a 0x4c02680171276 0x30400281830022 0xcc09880f08023)) (q (w 0x1640088005005e 0x30404340138caa 0x1400980fb10aa 0x217401c88468027) (w 0x5e002802f116e 0x211449384d5004d 0xcc00b83231072 0x50a00bc01100b2))) (q (q (w 0x1e84245826500aa 0x2e444e831b0f7e 0x217442380c10142 0x5c078885f116e) (w 0x1401780590026 0x145c29c40178022 0x13b427f84090916 0x3042e285971082)) (q (w 0x21141b3856f00b6 0x20c400440278646 0x122c13284e500aa 0x255c03080910073) (w 0xc8c4228033004e 0x9e00280590022 0x1e443b984d70d4d 0xe43d881470296)))) (q (q (q (w 0x9c04881450916 0x5c1918839108a 0x4c00280590022 0x5e07d811a8027) (w 0x4e00880050026 0x4400983210235 0x1401788c68027 0xc8c42740278026)) (q (w 0x4c0088059004e 0x460088005002e 0x5b4009c005053e 0x21a442d4017806e) (w 0x4430880170026 0xdc0254013800a 0x4c00bc65d000a 0x30414f88568027))) (q (q (w 0x5c0098011000a 0x4c57e80108027 0x5e02c835b000a 0x184445388691181) (w 0x5c00980050022 0x22002c0010182 0xb9c065401182b6 0x5e26f80308027)) (q (w 0x3aa010c0050041 0x7b454d4027800a 0x142c386130026 0x234c32e80808027) (w 0xc646b88650002 0x14000815711a5 0x25d40f040318062 0x5dc45e4033804e)))))))) (q (q (q (q (q (q (w 0x44ba8033006f 0x78401b40338062 0xde4ba80310002 0x28d423d8a070f81) (w 0x212c2db81ab01e6 0x44c036838f0b4e 0x40c0aa81a10156 0x5c3d285d70bbe)) (q (w 0x1c8407189211186 0x23c48f88d5033a 0xbac21b85870026 0xec45e889300b6) (w 0xc40008005003e 0xdc28d80370066 0x1244684013800a 0x40314017800a))) (q (q (w 0x1403340318026 0x3c201bc0310067 0xbc00f8895007e 0xdc0098031005a) (w 0x4c0188131000a 0x42018c6570027 0x112a008c50b0a0a 0x235201bc005022e)) (q (w 0x9c4f140398002 0x446a80010026 0x12e01388628077 0x13600089e70025) (w 0x22f4028c7e50025 0x15600087a5124a 0xd2028c00100a1 0x1a7c334807b06d6)))) (q (q (q (w 0x19fc05880b7029a 0x3344cb86d70db2 0x4bc03587c10f02 0x6ac02d828101ee) (w 0x195c43180050ade 0xec00988d51126 0x14445e8055003e 0x114a01ac0011162)) (q (w 0xd44618203018a 0x10dc02888bd08fa 0x2201ac0011162 0x2a7c2dc84ad0b46) (w 0x49403b82550852 0x218c021816f02f2 0x15040e38037009a 0xec01a83231186))) (q (q (w 0x27c26b801f1126 0x140008051117a 0x1b404480408013 0x12cc084810b1102) (w 0x150401b80c50ea2 0x175c0e380730022 0x28ca008c0050bb6 0xde3c08429012e)) (q (w 0xc2c27f82fb0019 0x2bb41b080e6801b 0x3542ac864b0b8a 0x4406180568083) (w 0x1fc036807d0ea2 0x1cc2a085a50b46 0x1a2a008c005038e 0x16c0a886790082))))) (q (q (q (q (w 0xdc19188c301aa 0x1cc32a88bd0022 0x218c0e3800d0f82 0x230c00487a50cae) (w 0x224c02d80350646 0x4009803b003e 0x344868023000a 0x4c32b8655117a)) (q (w 0xd400487a500b6 0x400f88930076 0x29a004c00111aa 0x4004884b009a) (w 0x364ba8009800a 0x4600682970025 0x36008800d035d 0x4600280670011))) (q (q (w 0x24017801f00a5 0x8e00680310022 0x4e01188490025 0x44191851b10b9) (w 0x24017801f03a2 0x36009800d000a 0x4c006851b1071 0x22006c0050012)) (q (w 0x26002800d007e 0x7944cf849700d1 0x84400280430012 0x428a801910c6) (w 0x400488a303fe 0xc9c32e8014801b 0x3ec0048857114a 0xc9c0164011871a)))) (q (q (q (w 0x460068011029e 0x229c1c3830104f5 0x1f1c44c835f0006 0x17642f2804f07c2) (w 0x25cc0d5832300b6 0x269c468854f10ae 0x114175812b00ce 0x240444588a512be)) (q (w 0x18640178515008e 0xfca001c0050012 0x2446b895f0256 0xe001865d000a) (w 0x146c001891d10c9 0x4ac4d44003800a 0xc420884d12be 0x1400680090022))) (q (q (w 0x46002851a8007 0x3400889890005 0x360a7802c8007 0x2aa009c005071d) (w 0x140614015800a 0x7e00281168033 0xfa011c0050255 0x14057402d800a)) (q (w 0xd6002894c8063 0x71a01bc005033d 0x14014403b800a 0xfe00280428053) (w 0x252020c0050165 0x140244043800a 0x16002801a808b 0x158456d822d032d)))))) (w 0x257c01185328037 0x464004889b064e 0xc00088bd0022 0x11c0031182))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,1491041),(2,11946795165),(3,4503172828855548908593704898429048),(4,213),(5,139103321989175),(6,136903559970901),(7,139103322218702),(8,2040001),(9,1581239),(10,12617924772),(11,16980344872),(12,1532083),(13,4990062091780815645666121746743337),(14,7896161326732369723446),(15,1351813),(16,1108009767845683387),(17,15034146998),(18,67102504229049476729512086),(19,1581096),(20,1126006022265364637),(21,74357129229057803783757959),(22,2039991),(23,2040039),(24,118208171581587),(25,2039848),(26,160531986292740),(27,15168249989),(28,2031742),(29,1892525),(31,12953559197),(32,12550701213),(33,1139532215719944381),(34,1351720),(35,116556286443604),(37,136347495432232),(41,8486403063106939314217),(50,9798992004),(54,12483674284),(55,74961702819324611886555256),(57,106115691282591),(68,12953534641),(73,126456790769823),(77,981897982155620454),(111,1013431975707943069),(112,1121520015763292246),(118,8707732500884695056524),(123,1491011),(125,16711688264),(126,14362271799),(130,9224385467181551575197),(134,1013431975707664541),(152,16980582614),(172,9150598488138068492316),(178,869299194304897169),(185,3210116313280856645670),(204,136352328237097),(215,14362001472),(219,10920936402533539455012),(232,136902620020800),(242,1139547059529613432),(255,136349911810133),(279,1013430326641549469),(321,1396149973036613654),(371,15503909071),(378,67102393593621030745907342),(391,15503827140),(401,463918595274367017),(411,9150598488138068787264),(490,116561655931021),(569,138552828133500),(606,3791394847026880089692596381216815180366790660),(610,8301899612812734611484),(685,1108009767241474203),(686,1013420430030151791),(691,7564052382712339865754),(699,9150598491985956544632),(700,74961702823805669243854968),(704,4564081967968275707289125445165120),(831,3481897),(848,3252517),(864,9150598493085333971064),(873,3383607),(888,4685864852973475381279),(889,136905708282057),(899,11216408561937858002960),(903,3416405),(936,1117012568181407864),(981,1261030437732663313),(997,1139547060267057237),(1016,16980082852),(1081,123153691705409),(1149,6936696435076882391180),(1158,9150310206077084893214),(1160,15168282825),(1171,1139528367697477686),(1174,16711950551),(1204,3514711),(1218,1860038328989499447),(1227,1396185707164516383),(1278,138004548583588),(1280,119860593524862),(1283,9150553421901131186296),(1305,869299194304913553),(1306,4685720713594600153096),(1321,1117015861414002753),(1328,8302007724501753921695),(1352,136905774579814),(1353,130855843930257),(1386,1540300897388216351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x216a024c00310e5 0x8c00680490022 0x2444d8001117a 0x104c021400d8006) (w 0x11400b87f1001e 0x3c00088d2801f 0xe432b800d125a 0x24b40cc800d125a)) (q (w 0x792007c321001a 0x5e00484730262 0x8e00780010cae 0x12f2021c03311a9) (w 0xe9c38780bf016a 0xd841b6836f0daa 0x10bc06a81730506 0x298450040458be2))) (q (q (w 0xbfc3e28163045e 0x6ac05d87a9008a 0x176454888cf1222 0x123c37980e1114e) (w 0x5c004842311aa 0x14c45a40178086 0x10c00b88d5005e 0x3dc00780010046)) (q (w 0x4025400f801a 0x5e006892d001e 0x24451806f03fd 0x1b143834023925a) (w 0x59402086a1063e 0xfc0c3803503f6 0x1e040db81cd017e 0x51c0a5867f0f4a)))) (q (q (q (w 0x49c4cb8a350dae 0x6ac02d80091146 0x218c01188930ade 0x344968001001e) (w 0x140394035802e 0x31c12c80250662 0x142401f8283050a 0x4140158750800b)) (q (w 0x27f403285d90bca 0x3b41ea80710a9a 0x8e419880730b16 0x240db81cd030e) (w 0x224c2b781ab00b6 0x434018803f125a 0x7c00a402b8a12 0x2240128019140e))) (q (q (w 0x1b4c00282fd0662 0x181401f802b0d5e 0x14240d5892d0046 0xd43e0890d03fe) (w 0x5c00788630006 0x24b400480011146 0x11ac2ad4005801a 0xc3c06f853b0ace)) (q (w 0x1b4010809b083a 0x5bc2bb801b0b4a 0xb9c01d8541007e 0x7fc49688c30c26) (w 0x3c4318017000a 0x24b400480011146 0x24b400088d5001a 0x8bc2c04005801a))))) (q (q (q (q (w 0x2ec3d98793098a 0x123c37985d91222 0xc8c37881d10846 0x216421780330356) (w 0x560048857066e 0x1c17a803d00c9 0x244403b86c111f6 0x93401485df006e)) (q (w 0xfc1988a330112 0x243404981ff000f 0x228c21786f10f82 0x41c680fb1162) (w 0xc8c44940178012 0x6ac00b80111162 0xc2a88015004e 0x3400780050002))) (q (q (w 0x21740178336802b 0x19442ae8780802f 0x25a434587690f56 0xc2c27f8ad5130a) (w 0x2ec0ac401981aa 0x1f044868073000e 0x10bc01d80270032 0xe3407d88b11186)) (q (w 0x2c239862301fa 0x40048047002e 0x16642148a92800f 0x1da43d586510f02) (w 0x2b544c289690d16 0x6606a830b09fe 0x5bc00c85790f81 0x125421780bb02b2)))) (q (q (q (w 0x11cc31180fd1162 0x4400480470016 0x5400b8007004e 0x1400080030012) (w 0x2352003c00d001e 0x219c013832301f6 0x3c00381af0002 0x4446a400b800a)) (q (w 0x4003800b002e 0x34004800f000a 0x24b4000884a800b 0x1e0018005108a) (w 0x212c32b80111071 0x1c493801d109a 0x213c00180050012 0xb44514003800a))) (q (w 0x1600180090002 0x1e01c800114a5 0x1400087cb11a5 0x446a8657000e) (w 0x140168002800b 0x40098862800b 0xc01680050006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h44 h64 h92 h114 h116 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u101 Z1998 101),(R u57 Z3010 57)⟩,⟨⟨Z331,Z4098,Z331,Z331⟩,Z1341,Z2252,Z3347⟩,⟨Z645,Z1560,Z2406,Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u101 (R u85 Z2746 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u120 Z2053 120),Z3105⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,(R u92 Z1429 92),(R u101 Z2304 101),Z3491⟩,⟨Z721,Z1606,(R Z2457 u44 44),Z3746⟩,⟨Z930,Z1851,(R Z2830 u56 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),(R u121 Z2109 121),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),(R Z4140 u127 127),(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u85 Z1482 85),Z2348,Z3545⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R u121 (R u114 Z2516 114) 121),Z3821⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),(R u57 Z2917 57),Z3978⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,(R u57 Z1248 57),(R Z2192 u44 44),(R u64 Z3277 64)⟩,⟨Z550,Z1532,Z2373,Z3608⟩,⟨Z806,Z1765,(R Z2642 u116 116),Z3874⟩,⟨(R u21 Z1048 21),(R u101 Z1936 101),(R u121 Z2940 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),Z2011,(R u57 Z3014 57)⟩,⟨⟨Z336,(R Z4102 u127 127),Z336,Z336⟩,(R Z1365 u28 28),Z2260,Z3417⟩,⟨Z657,Z1571,Z2415,Z3690⟩,⟨Z894,Z1815,(R u120 (R u114 Z2791 114) 120),Z3941⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1156 85),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1438 92),(R u101 Z2313 101),Z3500⟩,⟨Z734,(R u92 Z1637 92),Z2472,Z3756⟩,⟨Z944,Z1866,Z2851,(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u120 Z1221 120),(R Z2138 u44 44),(R u64 Z3219 64)⟩,⟨⟨(R u12 Z515 12),Z4157,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u85 Z1490 85),Z2358,Z3563⟩,⟨Z781,Z1727,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3833⟩,⟨(R Z1011 u28 28),(R u101 Z1894 101),(R u57 Z2923 57),Z3982⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,(R u121 Z1268 121),Z2196,Z3318⟩,⟨Z556,Z1538,Z2379,Z3620⟩,⟨Z813,Z1774,Z2646,Z3885⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),(R u120 Z2043 120),(R u121 Z3029 121)⟩,⟨⟨(R Z352 u69 69),Z4107,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1372 92),(R Z2271 u76 76),Z3437⟩,⟨(R Z669 u69 69),Z1580,(R Z2429 u127 127),Z3712⟩,⟨(R Z908 u50 50),Z1828,(R u120 Z2795 120),Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u57 Z2070 57),Z3158⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4130,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u92 (R Z1446 u76 76) 92),(R u101 Z2322 101),Z3512⟩,⟨Z753,(R Z1656 u128 128),(R Z2482 u128 128),Z3764⟩,⟨Z959,(R Z1870 u116 116),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3965⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4065,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1226 120),(R Z2164 u122 122),Z3237⟩,⟨⟨(R u12 Z520 12),(R Z4161 u127 127),(R u12 Z520 12),(R u12 Z520 12)⟩,Z1507,Z2365,Z3570⟩,⟨(R u12 Z788 12),(R u114 Z1750 114),Z2594,Z3854⟩,⟨(R u92 Z1017 92),Z1905,(R u57 Z2927 57),Z3986⟩⟩,⟨⟨⟨Z290,Z4083,Z290,Z290⟩,Z1282,Z2217,Z3323⟩,⟨(R Z562 u76 76),Z1542,Z2387,Z3651⟩,⟨Z823,Z1788,Z2667,Z3901⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),(R u57 Z2952 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4032,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1130 21),Z2048,Z3052⟩,⟨⟨Z376,Z4114,Z376,Z376⟩,(R u92 Z1422 92),Z2276,Z3467⟩,⟨Z707,Z1587,(R u64 Z2443 64),Z3721⟩,⟨(R u114 Z924 114),(R Z1844 u44 44),Z2806,Z3949⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u121 Z2096 121),Z3194⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4135,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,Z1470,Z2335,Z3521⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3789⟩,⟨Z979,(R u37 Z1878 37),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3970⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,Z1235,(R (R Z2169 u74 74) u122 122),(R u64 Z3270 64)⟩,⟨Z528,Z1521,Z2369,Z3578⟩,⟨(R u12 Z795 12),(R u114 Z1755 114),Z2618,Z3863⟩,⟨(R u92 Z1029 92),(R u37 Z1912 37),(R u121 Z2936 121),Z3991⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4089,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1316 92),Z2221,Z3335⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1546,Z2394,Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,(R u37 (R u21 Z2720 21) 37),Z3906⟩,⟨Z1076,(R u101 Z1987 101),(R u57 Z3000 57),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u57 Z3011 57)⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,(R Z1362 u28 28),Z2254,Z3384⟩,⟨Z647,Z1563,Z2409,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2753,Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u120 Z2054 120),(R u57 Z3106 57)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,(R u92 Z1431 92),(R u101 Z2307 101),Z3493⟩,⟨(R Z722 u74 74),(R u64 Z1615 64),Z2462,Z3749⟩,⟨Z936,Z1855,(R u120 Z2838 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,Z2112,(R Z3209 u122 122)⟩,⟨⟨(R u10 Z478 10),Z4151,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u85 Z1484 85),Z2353,Z3546⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u114 Z2577 114),Z3823⟩,⟨Z985,(R u101 Z1889 101),(R u57 Z2918 57),Z3979⟩⟩,⟨⟨⟨Z183,Z4076,Z183,Z183⟩,(R u57 Z1251 57),(R Z2193 u44 44),(R u64 Z3280 64)⟩,⟨Z551,Z1533,Z2374,Z3610⟩,⟨Z807,Z1770,(R Z2643 u116 116),Z3875⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z2941 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),Z2029,(R u57 Z3015 57)⟩,⟨⟨Z343,Z4103,Z343,Z343⟩,(R Z1366 u28 28),Z2261,Z3432⟩,⟨Z660,Z1572,Z2417,Z3692⟩,⟨Z895,Z1817,(R u120 (R u114 Z2792 114) 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),Z2059,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R Z1441 u76 76) 92),(R u101 Z2316 101),Z3501⟩,⟨Z747,(R u92 Z1643 92),Z2474,Z3757⟩,⟨Z945,(R Z1867 u116 116),(R Z2858 u127 127),Z3961⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4062,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1222,Z2144,(R u64 Z3221 64)⟩,⟨⟨(R u12 Z516 12),Z4158,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1493 85),Z2359,Z3564⟩,⟨(R u12 Z782 12),(R Z1735 u50 50),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3835⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),(R u57 Z2924 57),Z3983⟩⟩,⟨⟨⟨Z284,Z4080,Z284,Z284⟩,(R u121 Z1271 121),Z2197,Z3319⟩,⟨Z558,Z1539,Z2380,Z3632⟩,⟨Z817,Z1775,Z2655,Z3886⟩,⟨(R u85 Z1062 85),Z1957,(R u57 Z2947 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R u120 Z2045 120),(R u121 Z3039 121)⟩,⟨⟨Z353,Z4111,Z353,Z353⟩,(R u92 Z1375 92),(R Z2272 u76 76),Z3439⟩,⟨(R Z670 u69 69),Z1582,(R Z2434 u127 127),Z3715⟩,⟨Z920,(R Z1840 u44 44),(R u114 Z2796 114),Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4047,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u64 Z3162 64)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4131,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1447,Z2325,Z3514⟩,⟨Z754,Z1659,Z2483,Z3774⟩,⟨Z962,(R u37 Z1873 37),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3966⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4066,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1227 120),(R (R Z2166 u74 74) u122 122),(R u64 Z3265 64)⟩,⟨⟨(R u12 Z521 12),Z4165,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1513,Z2366,Z3572⟩,⟨(R u12 Z789 12),(R u114 Z1752 114),Z2610,Z3858⟩,⟨(R u92 Z1020 92),(R u37 Z1906 37),(R u57 Z2928 57),Z3987⟩⟩,⟨⟨⟨Z291,Z4084,Z291,Z291⟩,Z1288,Z2218,Z3325⟩,⟨(R u12 (R u10 Z566 10) 12),Z1543,Z2388,Z3652⟩,⟨(R Z824 u76 76),Z1796,(R u37 (R u21 Z2710 21) 37),Z3902⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),(R u57 Z2953 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4033 u127 127),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1131 21),(R u120 Z2049 120),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,(R u92 Z1424 92),(R u37 Z2278 37),Z3470⟩,⟨(R Z718 u74 74),Z1596,(R u64 Z2445 64),Z3722⟩,⟨(R u114 Z925 114),Z1845,Z2823,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R u121 Z2100 121),Z3204⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4136,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u85 Z1475 85),Z2340,Z3522⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3791⟩,⟨Z980,(R u37 Z1879 37),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3971⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4070,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1239 57),Z2170,(R u64 Z3271 64)⟩,⟨Z530,Z1527,Z2370,Z3579⟩,⟨(R u12 Z796 12),(R u114 Z1757 114),Z2636,Z3864⟩,⟨(R Z1038 u116 116),(R u101 Z1932 101),(R u121 Z2937 121),Z3992⟩⟩,⟨⟨⟨Z305,Z4090,Z305,Z305⟩,Z1319,Z2222,Z3337⟩,⟨Z618,Z1547,Z2395,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z3001 57),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R u57 Z3012 57)⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R Z1363 u28 28),Z2255,Z3397⟩,⟨Z648,Z1566,Z2412,Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R (R Z2776 u50 50) u56 56),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,(R u92 Z1433 92),(R u101 Z2310 101),Z3495⟩,⟨(R Z723 u74 74),(R Z1627 u28 28),Z2463,Z3752⟩,⟨Z941,Z1857,(R u120 Z2839 120),Z3958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1217 120),Z2117,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u10 Z484 10),Z4152,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u85 Z1487 85),Z2354,Z3547⟩,⟨Z777,Z1712,(R u114 Z2586 114),Z3825⟩,⟨Z989,(R u101 Z1890 101),(R u57 Z2921 57),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4077,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1256,(R Z2194 u44 44),(R u64 Z3283 64)⟩,⟨Z554,Z1536,Z2375,Z3613⟩,⟨Z811,Z1771,(R Z2644 u116 116),Z3880⟩,⟨(R u21 Z1057 21),(R u101 Z1938 101),(R u121 Z2942 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R Z2035 u56 56),(R u121 Z3027 121)⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,Z1367,Z2263,Z3433⟩,⟨(R Z666 u69 69),Z1577,Z2421,Z3707⟩,⟨Z897,Z1818,(R u120 Z2793 120),Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2064,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R Z1444 u76 76) 92),(R u101 Z2317 101),Z3505⟩,⟨Z749,(R u92 Z1644 92),Z2476,Z3762⟩,⟨Z954,(R Z1868 u116 116),(R u120 Z2888 120),Z3963⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4063,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1223 120),Z2145,Z3227⟩,⟨⟨(R u12 Z518 12),Z4159,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1496,Z2361,Z3568⟩,⟨(R u12 Z783 12),(R Z1737 u50 50),(R (R u114 Z2592 114) u122 122),Z3840⟩,⟨(R Z1014 u28 28),(R u101 Z1898 101),(R u57 Z2925 57),Z3984⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R u121 Z1274 121),Z2198,Z3321⟩,⟨(R Z559 u76 76),Z1540,Z2382,Z3635⟩,⟨Z818,Z1782,Z2656,Z3898⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u57 Z2949 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,Z2046,(R u121 Z3040 121)⟩,⟨⟨Z373,Z4112,Z373,Z373⟩,Z1393,(R Z2273 u76 76),Z3445⟩,⟨Z671,Z1584,Z2435,Z3716⟩,⟨(R u114 Z922 114),(R Z1842 u44 44),(R u114 Z2797 114),Z3947⟩⟩,⟨⟨⟨Z113,Z4048,Z113,Z113⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3183⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R Z4132 u127 127),(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u21 Z1449 21),Z2329,Z3515⟩,⟨Z757,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3784⟩,⟨Z969,(R u37 Z1874 37),(R u120 (R Z2908 u116 116) 120),Z3967⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4067,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1228 120),(R (R Z2167 u74 74) u122 122),(R u64 Z3267 64)⟩,⟨⟨(R u12 Z522 12),(R Z4166 u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1518,Z2367,Z3574⟩,⟨(R u12 Z790 12),Z1753,Z2615,Z3859⟩,⟨(R u92 Z1026 92),(R u37 Z1907 37),(R u57 Z2929 57),Z3988⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,(R u10 Z1305 10),Z2219,Z3327⟩,⟨(R u12 (R u10 Z567 10) 12),Z1544,Z2389,Z3656⟩,⟨Z830,Z1797,(R u37 (R u21 Z2716 21) 37),Z3903⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u57 Z2956 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u120 Z2051 120),(R u92 Z3088 92)⟩,⟨⟨Z379,Z4117,Z379,Z379⟩,(R u92 Z1425 92),(R u37 Z2285 37),Z3475⟩,⟨(R Z719 u74 74),(R Z1601 u127 127),(R u64 Z2449 64),Z3724⟩,⟨(R u114 Z927 114),Z1846,Z2824,Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,(R u121 Z2102 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4138,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u85 Z1478 85),Z2341,Z3524⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2488,Z3792⟩,⟨Z981,(R u37 Z1882 37),(R u57 Z2914 57),Z3972⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u57 Z1242 57),Z2188,(R u64 Z3274 64)⟩,⟨Z531,Z1529,Z2371,Z3591⟩,⟨Z801,(R u114 Z1758 114),Z2639,Z3866⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R u121 Z2938 121),Z3993⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4092,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1325 92),Z2250,Z3339⟩,⟨(R Z640 u5 5),Z1553,Z2399,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R u57 Z3002 57),(R Z4015 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),Z2009,(R u57 Z3013 57)⟩,⟨⟨Z335,(R Z4101 u127 127),Z335,Z335⟩,(R Z1364 u28 28),Z2257,Z3399⟩,⟨Z654,Z1570,Z2413,Z3689⟩,⟨Z883,Z1814,(R u120 (R u114 Z2790 114) 120),Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),(R u120 Z2056 120),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),(R Z4123 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1435 92),(R u101 Z2311 101),Z3496⟩,⟨Z724,Z1635,Z2465,Z3753⟩,⟨Z943,(R Z1865 u116 116),(R u120 Z2842 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1218 120),(R u10 Z2135 10),(R u64 Z3215 64)⟩,⟨⟨Z512,(R Z4153 u127 127),Z512,Z512⟩,(R u85 Z1488 85),Z2356,Z3559⟩,⟨(R u12 Z778 12),Z1723,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3830⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),(R u57 Z2922 57),Z3981⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4078 u127 127),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1265 121),(R Z2195 u44 44),Z3317⟩,⟨Z555,Z1537,Z2377,Z3619⟩,⟨Z812,Z1773,(R Z2645 u116 116),Z3881⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u121 Z2943 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),Z2042,(R u121 Z3028 121)⟩,⟨⟨Z346,Z4105,Z346,Z346⟩,(R u92 Z1369 92),Z2266,Z3436⟩,⟨(R Z668 u69 69),Z1579,Z2426,Z3708⟩,⟨(R Z906 u50 50),Z1819,(R u120 Z2794 120),Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R Z3155 u127 127)⟩,⟨⟨(R Z455 u74 74),Z4128,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u92 (R Z1445 u76 76) 92),(R u101 Z2320 101),Z3508⟩,⟨Z750,(R u92 Z1649 92),Z2479,Z3763⟩,⟨Z956,(R Z1869 u116 116),(R u120 Z2889 120),Z3964⟩⟩,⟨⟨⟨Z151,(R Z4064 u127 127),Z151,Z151⟩,(R u120 Z1224 120),Z2154,Z3231⟩,⟨⟨(R u12 Z519 12),(R Z4160 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1500,Z2362,Z3569⟩,⟨(R u12 Z784 12),Z1749,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3841⟩,⟨(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3985⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,(R u121 Z1277 121),Z2214,Z3322⟩,⟨(R Z560 u76 76),Z1541,Z2383,Z3641⟩,⟨Z819,Z1785,Z2657,Z3900⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R u57 Z2950 57),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4031,Z35,Z35⟩,Z1129,(R u120 Z2047 120),(R u121 Z3041 121)⟩,⟨⟨Z375,(R Z4113 u127 127),Z375,Z375⟩,(R u92 Z1421 92),(R Z2275 u76 76),Z3465⟩,⟨Z701,Z1585,Z2439,Z3718⟩,⟨Z923,(R Z1843 u44 44),Z2799,Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4049 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u121 Z2093 121),Z3192⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4134,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u21 Z1452 21),Z2330,Z3517⟩,⟨Z763,(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3786⟩,⟨Z972,(R u37 Z1875 37),(R (R u120 Z2909 120) u128 128),Z3969⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4068,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1229,(R (R Z2168 u74 74) u122 122),(R u64 Z3268 64)⟩,⟨⟨Z525,(R Z4167 u127 127),Z525,Z525⟩,Z1519,Z2368,Z3577⟩,⟨(R u12 Z794 12),(R u114 Z1754 114),Z2616,Z3862⟩,⟨Z1027,(R u37 Z1911 37),(R u121 Z2935 121),Z3990⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1310 u28 28),Z2220,Z3328⟩,⟨(R u12 (R u10 Z576 10) 12),Z1545,Z2392,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,(R u37 (R u21 Z2719 21) 37),Z3904⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z2999,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2052,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z396,Z4118,Z396,Z396⟩,(R u92 Z1427 92),(R u37 Z2290 37),Z3488⟩,⟨(R Z720 u74 74),(R Z1605 u127 127),(R u64 Z2455 64),Z3742⟩,⟨(R u114 Z929 114),Z1849,(R Z2829 u56 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u56 56),(R u121 Z2106 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4139,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u85 Z1481 85),Z2346,Z3525⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R Z2511 u50 50),Z3813⟩,⟨Z982,(R u37 Z1885 37),(R u57 Z2916 57),Z3974⟩⟩,⟨⟨⟨Z174,Z4073,Z174,Z174⟩,(R u57 Z1245 57),(R Z2191 u44 44),(R u64 Z3276 64)⟩,⟨Z532,Z1530,Z2372,Z3603⟩,⟨Z805,Z1760,(R Z2641 u116 116),Z3868⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u121 Z2939 121),Z3994⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4097,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1339 u74 74) u122 122),Z2251,Z3341⟩,⟨(R Z643 u5 5),Z1559,Z2401,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u57 Z3003 57),(R Z4016 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
