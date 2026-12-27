import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2751470 : Store4 := (node (node (node (node (node (lf 286725) (lf 8707709976289488437388) (lf 105785658223678075989245982) (lf 3473751)) (node (lf 96767761850508) (lf 855785096552431766) (lf 62129722662957) (lf 10939990040)) (node (lf 1253401) (lf 21475344432) (lf 17114816731) (lf 15033172003)) (node (lf 88255274414894044026257412) (lf 188022327394326) (lf 3490073) (lf 15302418532))) (node (node (lf 872488965) (lf 16040583343) (lf 9371954918370892693662) (lf 3424615)) (node (lf 46730922074117) (lf 4094124085) (lf 69826572574767) (lf 139648178307096)) (node (lf 981886983818403986) (lf 1794253) (lf 210015244632126) (lf 17046986878)) (node (lf 88858040197222780681601030) (lf 2040033) (lf 3375401) (lf 131955623329876))) (node (node (lf 4765048839) (lf 132503030849705) (lf 1612349146650951718) (lf 3375481)) (node (lf 117110136348821) (lf 139100905971885) (lf 1657386792662171728) (lf 136349911810076)) (node (lf 8117414157133615890572) (lf 129757137707148) (lf 1157564758855909600) (lf 12080144436)) (node (lf 1333091880732508196) (lf 53332555767837) (lf 3473719) (lf 15772418144))) (node (node (lf 918828891648401540) (lf 103916265447573) (lf 2040037) (lf 83572547584016)) (node (lf 84022336846697872777953286) (lf 69823216672815) (lf 991333) (lf 138549069316126)) (node (lf 1008894837821505688) (lf 14698586323) (lf 3383707) (lf 117659958689846)) (node (lf 4094042157) (lf 8265136760400524181660) (lf 3195205) (lf 138553901154406)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 140202833862863) (lf 3277149)) (node (lf 10134659219) (lf 136901614297269) (lf 139104396091621) (lf 10201096216)) (node (lf 153933305790472) (lf 1728707) (lf 141304224768221) (lf 15435874339)) (node (lf 125906229469349) (lf 1761493) (lf 3522845) (lf 16643981379))) (node (node (lf 2483200005) (lf 3288719401) (lf 193520556818512) (lf 3178861)) (node (lf 83418980840616371454885892) (lf 4094074925) (lf 110621361574202983892762670) (lf 92369446043676)) (node (lf 10478020865789331144716) (lf 1925327) (lf 1153061709118554334) (lf 13087604776)) (node (lf 96218610196615) (lf 1794139) (lf 3522857) (lf 123159664394326))) (node (node (lf 13745036271623) (lf 132503030833297) (lf 16711999717) (lf 3506553)) (node (lf 17044108140563) (lf 1135011022429847708) (lf 1657386792527724592) (lf 92369580261406)) (node (lf 122606352326807) (lf 6375989319) (lf 3195139) (lf 123157382692916)) (node (lf 828759099802173604) (lf 105181121517887267174711324) (lf 3326269) (lf 139653010145376))) (node (node (lf 96217938927759) (lf 846776247694688404) (lf 1974441) (lf 92368640737296)) (node (lf 100615985504407) (lf 140200551866551) (lf 1024085) (lf 12080021539)) (node (lf 319523) (lf 8043744303020015894674) (lf 3326217) (lf 15772074038)) (node (lf 4094009357) (lf 69825498701915) (lf 3342663) (lf 16643981419)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 122610245099679) (lf 3408225)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 139104127590573) (lf 123155503644696)) (node (lf 1269787) (lf 56630687948871) (lf 1153060609606910172) (lf 1925283)) (node (lf 8412490009117514285188) (lf 15101255833) (lf 3178789) (lf 17046683715))) (node (node (lf 11074117765) (lf 3288702993) (lf 15369789605) (lf 3309935)) (node (lf 117108525670547) (lf 8389107757) (lf 140203773452495) (lf 13087506460)) (node (lf 88521223397525) (lf 1679437) (lf 1148555359906676926) (lf 125355600674856)) (node (lf 100617059360903) (lf 14832853203) (lf 3260715) (lf 15772336214))) (node (node (lf 22541666230281) (lf 12148170899) (lf 1974503) (lf 3391869)) (node (lf 30238650343447) (lf 8523341883) (lf 2056419) (lf 116558836432926)) (node (lf 8191210140627843104910) (lf 14966972559) (lf 3293443) (lf 15772057652)) (node (lf 1433773) (lf 139103053766813) (lf 3350935) (lf 131956697071716))) (node (node (lf 113811198828687) (lf 170428463505446) (lf 909419) (lf 116557896908816)) (node (lf 118208171532435) (lf 140200551833759) (lf 696373) (lf 548899)) (node (lf 1859747) (lf 14295916693) (lf 3178773) (lf 139650191573046)) (node (lf 11879686285) (lf 53332690001951) (lf 3260747) (lf 17046683755)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 140202699579551) (lf 3514795)) (node (lf 15944596496389) (lf 12819341499) (lf 69826572574823) (lf 15771828248)) (node (lf 102815008792731) (lf 745551) (lf 1153060608667254972) (lf 16644333688)) (node (lf 56628540153895) (lf 16711950549) (lf 3162407) (lf 125358553464916))) (node (node (lf 1006706695) (lf 62125695639569) (lf 61029808136231) (lf 3457393)) (node (lf 99516071190661) (lf 103916399665309) (lf 1974385) (lf 125354795368476)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 141304358904033) (lf 136350717116456)) (node (lf 8486285992611741450374) (lf 68725987057755) (lf 3391797) (lf 139652339056726))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 1892521) (lf 3441023)) (node (lf 47832447000599) (lf 4228243487) (lf 1859763) (lf 126454441230366)) (node (lf 88521357631633) (lf 62128917192781) (lf 3482023) (lf 139650057355316)) (node (lf 1532067) (lf 139103053717709) (lf 3473729) (lf 15435915366))) (node (node (lf 87970662170764) (lf 105015642742935) (lf 2056427) (lf 136349106503696)) (node (lf 118209782210711) (lf 4228358193) (lf 2039993) (lf 14227767331)) (node (lf 29139809902597) (lf 1761367) (lf 3375385) (lf 14362894422)) (node (lf 15906218149) (lf 69825364451415) (lf 3293521) (lf 139654083887216))))) (node (node (node (node (lf 155655) (lf 1433647) (lf 140202833862875) (lf 3490135)) (node (lf 1543675923) (lf 855784546461073558) (lf 68727060930637) (lf 92369177608216)) (node (lf 13745439023113) (lf 21475328048) (lf 17114816699) (lf 15033720928)) (node (lf 99517413531813) (lf 1540282755446259734) (lf 3522841) (lf 15435874371))) (node (node (lf 1409359877) (lf 16040452239) (lf 1843297) (lf 3457383)) (node (lf 46732801155093) (lf 4094124061) (lf 69826438291535) (lf 86871887822876)) (node (lf 981886983952621714) (lf 1925325) (lf 210015244501054) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 1843353) (lf 3424553) (lf 136353669906516))) (node (node (lf 11208351879) (lf 132503030849681) (lf 16040911015) (lf 3424633)) (node (lf 117110136283269) (lf 139100905971869) (lf 1657386792662171696) (lf 138548935098396)) (node (lf 1302559) (lf 1695823) (lf 1157563659344281824) (lf 13087703092)) (node (lf 1333088032240467976) (lf 68725987057741) (lf 3506487) (lf 131956428636256))) (node (node (lf 918828892453707908) (lf 846777897163571364) (lf 1876137) (lf 85771570872336)) (node (lf 87421443301523) (lf 69823216672799) (lf 991317) (lf 139648580960286)) (node (lf 1008894837687255184) (lf 14295916691) (lf 3178761) (lf 123157516910646)) (node (lf 7315267629) (lf 9298167940976811278492) (lf 3227973) (lf 139653412798566)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 123710025097375) (lf 3211615)) (node (lf 10403094675) (lf 101716973658265) (lf 139104396091597) (lf 13087473688)) (node (lf 153933305774088) (lf 1859779) (lf 141304224768189) (lf 876579)) (node (lf 125906229502117) (lf 16711868629) (lf 3359007) (lf 16644595832))) (node (node (lf 4630814725) (lf 62125695688745) (lf 193520556802128) (lf 3309933)) (node (lf 86321931657363) (lf 4094074909) (lf 140203907735783) (lf 98966515908636)) (node (lf 10478164998020038606868) (lf 1794243) (lf 1153061709118554302) (lf 116559507521576)) (node (lf 127005338443943) (lf 6376104027) (lf 3162411) (lf 125358687682646))) (node (node (lf 22541666164743) (lf 1080961229026328744) (lf 1892581) (lf 3539321)) (node (lf 30238247673875) (lf 1564735) (lf 16175194349) (lf 98966650126366)) (node (lf 7010483411371519295630) (lf 7449731143) (lf 3227907) (lf 125356405981236)) (node (lf 385069) (lf 139103322218715) (lf 3211583) (lf 126459138850916))) (node (node (lf 113810124972175) (lf 846777897163456660) (lf 2039977) (lf 98965710602256)) (node (lf 100615582834823) (lf 140200551866527) (lf 1024053) (lf 12080930868)) (node (lf 1351843) (lf 1744981) (lf 3178765) (lf 131953610063926)) (node (lf 7315365933) (lf 53332690034719) (lf 3162443) (lf 16644923512)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 140202699612319) (lf 3440993)) (node (lf 29138736029715) (lf 4228358203) (lf 8855504637150434525356) (lf 125354526933016)) (node (lf 50029859676187) (lf 56630687883271) (lf 1153060609606910140) (lf 16107044899)) (node (lf 1368103) (lf 2040023) (lf 3227941) (lf 17047249022))) (node (node (lf 11074183301) (lf 7583703085) (lf 15906676901) (lf 3342703)) (node (lf 117110136283283) (lf 8389107741) (lf 140203773452463) (lf 116558702215196)) (node (lf 121506840682651) (lf 6241787981) (lf 141304359002361) (lf 11275165736)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 3309867) (lf 131955757547606))) (node (node (lf 9739988966106397196292) (lf 12550856883) (lf 16175128745) (lf 3416479)) (node (lf 47830836387863) (lf 4228309039) (lf 2056403) (lf 117658348077086)) (node (lf 8191210140627843072142) (lf 16040714383) (lf 3326211) (lf 131953475846196)) (node (lf 1417379) (lf 139103322218709) (lf 3375425) (lf 136354743648356))) (node (node (lf 927837190414786694) (lf 170428463505430) (lf 1941739) (lf 125353990062096)) (node (lf 118209782145171) (lf 140200551768223) (lf 2039929) (lf 1597475)) (node (lf 1351717) (lf 121510330785941) (lf 3277077) (lf 14227767363)) (node (lf 15906250925) (lf 69825498701903) (lf 3293515) (lf 17047576702)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 140202699514015) (lf 3539297)) (node (lf 29139004497941) (lf 12685107379) (lf 62129856897103) (lf 131951596797976)) (node (lf 120407194837147) (lf 12175328519692063703106) (lf 2089087) (lf 16912449571)) (node (lf 56627600613383) (lf 15101239449) (lf 3227943) (lf 126458065109076))) (node (node (lf 2617319431) (lf 7583703057) (lf 196819964190790) (lf 3482023)) (node (lf 117110136316053) (lf 139100906021045) (lf 62129856946257) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 141304224751857) (lf 138549740404776)) (node (lf 1384489) (lf 53332555816989) (lf 3359031) (lf 125359358771296))) (node (node (lf 95117487743109) (lf 1387141674136010772) (lf 16712081637) (lf 3473791)) (node (lf 47832446984211) (lf 8523341871) (lf 1728691) (lf 10604077086)) (node (lf 123705863954589) (lf 53331750395921) (lf 3514795) (lf 12214362166)) (node (lf 1053944579064430754) (lf 121510330736797) (lf 3506497) (lf 15772467302))) (node (node (lf 96766755192972) (lf 855785096552530086) (lf 1941613) (lf 85772107743256)) (node (lf 118209782145159) (lf 175926021685296) (lf 17114833147) (lf 14228414548)) (node (lf 55528894308389) (lf 52232641372183) (lf 3408153) (lf 15033172035)) (node (lf 12684992653) (lf 52232909938719) (lf 3391829) (lf 138555109113976))))) (node (node (node (node (lf 286727) (lf 3288719399) (lf 123710025195679) (lf 3539287)) (node (lf 1812111379) (lf 101717107974313) (lf 62129722466349) (lf 98966247473176)) (node (lf 153933305790484) (lf 565315) (lf 2072701) (lf 15301640227)) (node (lf 125905692598437) (lf 122060220809366) (lf 3293467) (lf 16107044931))) (node (node (lf 2483101701) (lf 8781505959783715618958) (lf 53332690051153) (lf 3506535)) (node (lf 46731190509573) (lf 8389107771) (lf 69826438291503) (lf 10469269532)) (node (lf 1286173) (lf 1695939) (lf 1720444884026638398) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 2039961) (lf 3457321) (lf 138552693194836))) (node (node (lf 11208417415) (lf 97318390276241) (lf 130857387704486) (lf 3449251)) (node (lf 7822122132367603810436) (lf 139100905906333) (lf 13577312605488510795824) (lf 139648446742556)) (node (lf 10551960982613777399830) (lf 5436465223) (lf 3162371) (lf 116560312827956)) (node (lf 1333091880732508168) (lf 53332555702301) (lf 3522871) (lf 136354475212896))) (node (node (lf 87420906365063) (lf 846777897163571348) (lf 2040049) (lf 86871082516496)) (node (lf 100615582834835) (lf 96114251522628260181950494) (lf 991285) (lf 11274616867)) (node (lf 1335331) (lf 14698602707) (lf 3211529) (lf 125356540198966)) (node (lf 4094009381) (lf 1826911) (lf 3227975) (lf 16107044971)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 140202833862815) (lf 3318163)) (node (lf 7748434236364146507923) (lf 136901614280873) (lf 139104396091565) (lf 116558433779736)) (node (lf 10268893333) (lf 11953940565911115702338) (lf 141304224522429) (lf 1925155)) (node (lf 125906229436549) (lf 1843415) (lf 3490079) (lf 16912449603))) (node (node (lf 78582687194285503361908741) (lf 7583703087) (lf 8634112179769926238370) (lf 3342701)) (node (lf 99516071190675) (lf 8389107765) (lf 140203907735759) (lf 100066027552796)) (node (lf 10478164998020038606860) (lf 1925339) (lf 1153061709118423230) (lf 117659019165736)) (node (lf 100616656707719) (lf 6241869851) (lf 3195179) (lf 126458199326806))) (node (node (lf 13745036271621) (lf 12282405043) (lf 15504023721) (lf 3187075)) (node (lf 47830433718291) (lf 4228341815) (lf 17248952557) (lf 100066161770526)) (node (lf 8191075032088930599054) (lf 7449862223) (lf 3252619) (lf 126455917625396)) (node (lf 385059) (lf 139103053766869) (lf 3277119) (lf 15301697636))) (node (node (lf 113811198713999) (lf 1499191) (lf 1117024664420122792) (lf 100065222246416)) (node (lf 118209782161559) (lf 105015642808479) (lf 827477) (lf 12214255651)) (node (lf 1368227) (lf 1531274456545656852) (lf 3326221) (lf 136351656640566)) (node (lf 11879686309) (lf 53332690001999) (lf 3195211) (lf 16912449643)))) (node (node (node (lf 1335431) (lf 11879702671) (lf 140202699579599) (lf 3473761)) (node (lf 46730922074131) (lf 4094124059) (lf 9298240007368015970476) (lf 126454038577176)) (node (lf 10404369013426501156891) (lf 12027736546106338197510) (lf 1153060609606779068) (lf 16107462768)) (node (lf 56628003282983) (lf 1761433) (lf 3309861) (lf 117661971955796))) (node (node (lf 90169886736517) (lf 3288670225) (lf 129757741858980) (lf 3375473)) (node (lf 99516339658901) (lf 33538661785629) (lf 140203773255855) (lf 117658213859356)) (node (lf 88521223348365) (lf 7315529805) (lf 141304359002353) (lf 15771959336)) (node (lf 127005875298439) (lf 1810525) (lf 3326251) (lf 136353804124246))) (node (node (lf 9740061023700435124228) (lf 12282388627) (lf 2040039) (lf 3359103)) (node (lf 30238247673863) (lf 4228309023) (lf 2056371) (lf 123155906297886)) (node (lf 8191210140077751713934) (lf 130856783569038) (lf 3350935) (lf 136351522422836)) (node (lf 1532077) (lf 139103322218701) (lf 3408193) (lf 138553766936676))) (node (node (lf 927837191354310790) (lf 170427993604118) (lf 1958123) (lf 9664552976)) (node (lf 100615985488007) (lf 860289795624386718) (lf 3080313) (lf 1335363)) (node (lf 29140078370853) (lf 14832803989) (lf 3326229) (lf 14228676692)) (node (lf 12684992677) (lf 53332689936415) (lf 3342667) (lf 136355548954736)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 8265145767599913156766) (lf 3359079)) (node (lf 46731190542357) (lf 9224227824150620029082) (lf 62129856897071) (lf 136349643374616)) (node (lf 120409073901723) (lf 1695949) (lf 69826438225983) (lf 16912769148)) (node (lf 56628540203047) (lf 2040021) (lf 3309863) (lf 14227955796))) (node (node (lf 4764803079) (lf 91882494582086001678942224) (lf 196819964190758) (lf 3539313)) (node (lf 99516339626117) (lf 139100906021021) (lf 62129856716849) (lf 10469859356)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 141304224751841) (lf 139649252048936)) (node (lf 26940786663433) (lf 53332555767885) (lf 3408183) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 99517816152213) (lf 1974501) (lf 3506559)) (node (lf 47832447049751) (lf 8523341855) (lf 137454121795762) (lf 131951999451166)) (node (lf 88521357598865) (lf 62128917192721) (lf 3522821) (lf 13087719478)) (node (lf 1417261) (lf 139103053717661) (lf 3522881) (lf 131956831289446))) (node (node (lf 792721505079378060) (lf 855785096552530070) (lf 68727060930661) (lf 86871619387416)) (node (lf 7895918115861830975622) (lf 21475344444) (lf 16980599003) (lf 14362001443)) (node (lf 55528088969221) (lf 188022797295686) (lf 3424537) (lf 15033983072)) (node (lf 15906349229) (lf 69825364418639) (lf 3359063) (lf 139654620758136))))) (node (node (node (node (lf 286739) (lf 4228259887) (lf 140202833862871) (lf 3178845)) (node (lf 1234000593027235859) (lf 101717107974297) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 1261021641035644936) (lf 581699) (lf 1711436585126035516) (lf 15302156388)) (node (lf 99517145063557) (lf 15101255893) (lf 3391773) (lf 16107724912))) (node (node (lf 4630585349) (lf 1450033) (lf 193520556818524) (lf 3539303)) (node (lf 83417800140907063963435012) (lf 33539064504349) (lf 110621361578709332567638062) (lf 10940022812)) (node (lf 51131384569877) (lf 1794255) (lf 140203773386943) (lf 11274838056)) (node (lf 100617059377319) (lf 1117015867253227672) (lf 3506473) (lf 139652204838996))) (node (node (lf 91269532598407) (lf 132503030833321) (lf 16175128805) (lf 3473785)) (node (lf 1237015) (lf 851282596235411612) (lf 1657386792661942320) (lf 10603487262)) (node (lf 10551960982613777367054) (lf 7449747535) (lf 3187075) (lf 117659824472116)) (node (lf 1333091880732491784) (lf 68725987057693) (lf 3277117) (lf 138553498501216))) (node (node (lf 113809185431687) (lf 828761849185206420) (lf 16712081577) (lf 9663963152)) (node (lf 87421443301511) (lf 105015911309471) (lf 1024101) (lf 11275624488)) (node (lf 303139) (lf 14430134419) (lf 3227913) (lf 12214689846)) (node (lf 7315234853) (lf 53332690034775) (lf 3293511) (lf 16108052592)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 140202699612375) (lf 3375457)) (node (lf 1220629) (lf 1116994424628641944) (lf 139104127590605) (lf 117657945423896)) (node (lf 828750302635278484) (lf 11953940561512599404548) (lf 139104127525053) (lf 1335403)) (node (lf 6641602578041397330052) (lf 16711950551) (lf 3522847) (lf 16913031292))) (node (node (lf 10000375941) (lf 3288703017) (lf 1876069) (lf 3285391)) (node (lf 99516339626131) (lf 4094009373) (lf 140203907735727) (lf 10469531676)) (node (lf 10478164998020038557708) (lf 1053962173398220994) (lf 1153061708313116862) (lf 123156577386536)) (node (lf 127005875314855) (lf 14967087323) (lf 3244331) (lf 14362173526))) (node (node (lf 22541666164741) (lf 12550840499) (lf 16712081639) (lf 3219847)) (node (lf 17044108140551) (lf 4228341791) (lf 1153054011731837104) (lf 10603749406)) (node (lf 8191210140627843104918) (lf 16040845519) (lf 3260675) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 121510733455517) (lf 3326271) (lf 15772450916))) (node (node (lf 96217938911367) (lf 1396149973036613654) (lf 893035) (lf 9664225296)) (node (lf 100615985488019) (lf 140200551833775) (lf 827445) (lf 12215148598)) (node (lf 1466531) (lf 14832804051) (lf 3391763) (lf 138550679928886)) (node (lf 12685025453) (lf 69825498701911) (lf 3244363) (lf 16913358972)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 122609976598687) (lf 3490145)) (node (lf 46731190509587) (lf 4228341787) (lf 1957999) (lf 10201423896)) (node (lf 87421711769747) (lf 745549) (lf 1139548160517701820) (lf 16643981347)) (node (lf 30239321546759) (lf 1843413) (lf 3326245) (lf 123159530176596))) (node (node (lf 1105927) (lf 7583703081) (lf 1892455) (lf 3441009)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 8855513644349823500462) (lf 123155772080156)) (node (lf 121506572181645) (lf 7315497029) (lf 141304359002337) (lf 131952670539816)) (node (lf 6715398561535624495238) (lf 53332555817045) (lf 3178801) (lf 138552827412566))) (node (node (lf 9887797121270329483268) (lf 1482805) (lf 16711999657) (lf 3383707)) (node (lf 47830433718279) (lf 8523341879) (lf 1859795) (lf 125354929586206)) (node (lf 88521357631641) (lf 62128917192783) (lf 3449251) (lf 138550545711156)) (node (lf 1532079) (lf 139103322218653) (lf 3440961) (lf 139653278580836))) (node (node (lf 44533509398537) (lf 1396149973036613654) (lf 1925347) (lf 131951059927056)) (node (lf 118208171532423) (lf 1144019321196232862) (lf 2105593) (lf 1597603)) (node (lf 55528357437477) (lf 120960574963860) (lf 3211543) (lf 14362001475)) (node (lf 11611185293) (lf 69825498701855) (lf 3178833) (lf 138554572243056)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 9371954918371161194654) (lf 3408231)) (node (lf 29138736029701) (lf 1548349) (lf 69826572574799) (lf 138548666662936)) (node (lf 981871590655615122) (lf 1679555) (lf 210015244632158) (lf 17046683683)) (node (lf 56628540137479) (lf 1745049) (lf 3326247) (lf 15772319828))) (node (node (lf 4764917767) (lf 97318524493969) (lf 196819494158374) (lf 3252619)) (node (lf 117108525670533) (lf 103915996946589) (lf 62129722499121) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 141304224686305) (lf 100067638165556)) (node (lf 10920688686960707141640) (lf 68725987057749) (lf 3424567) (lf 15033262176))) (node (node (lf 112710479126669) (lf 103916265447589) (lf 16175112361) (lf 3539327)) (node (lf 47832446984199) (lf 69823216705567) (lf 1024121) (lf 136350046027806)) (node (lf 88521223381137) (lf 12396716465226540220432) (lf 3547567) (lf 116560447045686)) (node (lf 3288703013) (lf 139103053652125) (lf 3547567) (lf 136354877866086))) (node (node (lf 96767761850510) (lf 828762948696850582) (lf 62129722662989) (lf 10200834072)) (node (lf 7896026202252887867526) (lf 175926021685296) (lf 16980598971) (lf 14362632278)) (node (lf 88255274378863047984037892) (lf 188022797295638) (lf 3473689) (lf 15301640259)) (node (lf 15906218125) (lf 69825364418591) (lf 3424599) (lf 139654889193596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdf2400c2d505f9 0x1b02401c31107da 0xa7c155851707ba 0x201e3228612900b) (w 0x93413e48098afa 0x48c20583549017 0xe0a406c1d7042e 0x203e2bc85610bfa)) (q (w 0xe0a408c3f10212 0x195c2fe481387e2 0x1564311843e902b 0x195c2dd45598c02) (w 0x4141398579102f 0x194240dc0a31033 0x364082481d8ca6 0x208624c8520903f))) (q (q (w 0xcbc031806700f5 0x209640a85789047 0x1964291482786fe 0x9ca414c5ff0aae) (w 0x13ec288482b81ba 0x20be32b8654905b 0xffc414c82906fd 0x94c090483181ba)) (q (w 0x34c409483384aa 0x1e9424487989027 0xe743a248358f42 0xe7c3d148378eaa) (w 0xe743464839874a 0x20e641c869d1077 0x20f61d283a30f89 0x20f434e83a10d21)))) (q (q (q (w 0x161e3298586907f 0x194c2ea46118c22 0x17b632785ec9083 0x183a421c4fb0a29) (w 0x211e32a88458cae 0xbc413e48498852 0x17ee32985fa9097 0x213634984610d39)) (q (w 0x185a422c8450bf9 0x21462ed884f8c32 0x13ec28948538852 0x215e16b852290ab) (w 0x210a42cc6570ba5 0x15dc070485b8a6e 0x15de40b85d281c3 0x1aca42ec30104e2))) (q (q (w 0x53242fc6ab0176 0x11ec28b414d82ae 0x195c31a4861876a 0x21962bb830090c7) (w 0x17ca433c60f0851 0x73c18d85b30c1a 0x21ae128826490d3 0x15542da486d8166)) (q (w 0xb0c28a45b5839e 0x21c6165830090df 0x217c05a80b70e89 0x16e632985b890bf) (w 0x1e2e38c878b0039 0x21ce1ef848b0a31 0x21d61ca83a50f69 0xa0243bc2c304c9))))) (q (q (q (q (w 0xba40ed4879834e 0x21f642c865490f7 0x136c1bb487f8602 0x220e0c482691103) (w 0x175c321c6450c85 0x221e32b861c910b 0x73a444c4db04fd 0x218c32a45b38b66)) (q (w 0x218e1eb886e8cab 0x1bba445c87d1041 0x22360b6816f04fe 0xbf243bc24d10ed) (w 0x15dc137488f8aee 0x15de16b827084df 0x224616b888f04e1 0x175a328c8410ca1))) (q (q (w 0xdf2420c5a30c8a 0x17fa449c55b0c06 0x225e32c88958c8a 0x22662b085fd06f9) (w 0x16fa44dc4fb0a51 0x148c13886590c8a 0x16bc31f854a8b7f 0xb040ed489d8012)) (q (w 0x228632285a2913f 0xaec44f48a38c6e 0x20ca452c265113f 0x9f40a9815502b2) (w 0x22a64278428914f 0x15862b085bb04e9 0x99a455c63f0bdd 0xfbc1be48ad849a)))) (q (q (q (w 0x22c62768692915f 0xeca459c5d30601 0xc0245ac11b07a2 0xb140ed48b785ae) (w 0x15542a942bd857a 0xb9c0fa81da8aa7 0x934405826704ca 0x22e630c86028aab)) (q (w 0x21aa45dc3ef084d 0xb2c291486b815e 0x5ec0e048bd84fa 0x230612981da917f) (w 0x16fa461c0bd10ed 0x214417e48c585ae 0x211421348c7884e 0x156c2e182749193))) (q (q (w 0x140c0ed455b8c06 0x204606988108c07 0x232e33781590d5d 0x10a22c1c55f0b05) (w 0x152c00448cd86ba 0x4640a7454b8a9a 0x233e02881088a9b 0x9f2468c0c70209)) (q (w 0x23060b681b31182 0x168a469c24d04c5 0x157c2d445a3900e 0x17162af85c48b53) (w 0x234a403c89d039d 0xa24456489d8316 0x16be2d781ce91ab 0xc6a46bc2cb0a61)))))) (q (q (q (q (q (w 0xae40ed45ef8bde 0x18ec31c48d9857e 0x132430ac6150c73 0x13b43ea48db8856) (w 0x237e27687d691bb 0x104c1d9c11b0765 0x8dc45f48e18a02 0x13242af863c917f)) (q (w 0xcc132455f8bba 0x23960fa826491c7 0xc02473c28911a5 0xa2440548e98bae) (w 0x151c2a2800891d7 0x151e2ad83808a8b 0x15fc2d2c63b0b49 0x23be1e0842691db))) (q (q (w 0x422301c4790c05 0x19142be48f181aa 0x414479c5d70afb 0x9da47bc30111eb) (w 0x232445748f985aa 0x13ec29548c987de 0x23f606986cc91f7 0x22922fec8590bf9)) (q (w 0x6de0b681b7049a 0x17fc2ab865910ad 0x21661f783830aaf 0x14c2452c4e70f31) (w 0x211421448ff85e2 0xfbc39e49018706 0x95426e49038e5a 0x45c046490586c6)))) (q (q (q (w 0x9561b182550162 0xc04483c8510855 0x242e32b85a09213 0xb8c41845bb8b76) (w 0x243608d813a9063 0x148a42ec2d510b9 0x17fc457490f85ba 0x1d7a2ffc6590c8a)) (q (w 0x17b4305491189d2 0x1ca200c4010636 0x176c18140738436 0x17b621586170c32) (w 0xb22305c2350605 0x195426141f583ea 0xfbc42b46178a3e 0x9be13783008cab))) (q (q (w 0x1e5a489c47b0985 0xe743cb491589d2 0x23d647a8302922f 0x243a48cc2b30605) (w 0x86c03a490f87fe 0x6400a80fc80eb 0x246e04e86ac8437 0x147a48ec06900fd)) (q (w 0x191432c491f8932 0xbdc0ea824a9243 0x2c07e49238426 0x238c47340fd801a) (w 0x193c2f048e3849a 0x93c0c882628bc3 0x1294434492583aa 0x191431b49278946))))) (q (q (q (q (w 0x18de21e86210986 0x1882494c4650fcd 0x18ec31149219242 0x1876485861c8c47) (w 0x111231dc4650f41 0xa640fa490b892e 0x9ea0fac26704ca 0x2054320492b8366)) (q (w 0x46414e492d86fe 0x225e44b837e925f 0x24c626f84e30f49 0x1e6a499c4890a25) (w 0x98a49ac7a10932 0x154c004493789b2 0x24e603481528aa7 0xbda49dc06500fd))) (q (q (w 0xbbc43d493d8532 0x24fe0eb82c890f7 0x9ea4a0c18d04cd 0x13ec177852b043a) (w 0x202c10c827e9287 0x21f42924219849a 0xbfe24c82ff10fb 0x13fc4a2c21903b5)) (q (w 0x202c10c893c928f 0x23964728266927b 0xbfe1ff82dd05fd 0x14c24a4c4990985) (w 0x8d433b494b892e 0x177c2ee494d846e 0x253e43d880a8bbb 0x25461ff8897121d)))) (q (q (q (w 0x99410c85551279 0x1ac1aa493d849a 0x9344a1889e92a7 0x4c00580c492ab) (w 0x2566022827a92af 0x163a310c6450c41 0x2214180458f8bbe 0x14b425786028c8b)) (q (w 0x22ac2f1495b8a5e 0x21fa187c30f0636 0x212a2f1c90f05ba 0x10d243fc24d01d2) (w 0x257628888ab89a2 0x180c0ed82eb0a59 0xc40fb819092bf 0x1d6021807492c3))) (q (q (w 0x2582039c04300e5 0x11d425b496182d6 0xc2e185842c896f 0x6e21b4c30906d1) (w 0x11cc24941b982da 0x124e2398494885b 0x63a0c8c16b0321 0xa1c43f418f82d6)) (q (w 0x121e2378486892b 0x6920d0c1690341 0x5a40d141a582d2 0xc36182830c8347) (w 0x129a18ac3070629 0x11c425444a788e2 0x5fe0b3817e8953 0x238a0c0c1670301))))))) (q (q (q (q (q (q (w 0x37447c487f8512 0x7660ec892491c7 0x203247cc471124d 0x8642aa4215842a) (w 0x203600b88228aab 0x222a8c5510011 0x153c00445498a92 0xb62ae802c8013)) (q (w 0x73a043c56f010d 0x16b40e7454f8b56 0x73e2d881ce8abb 0xc6a2b7c5eb0635) (w 0x17cc18d45ab8be2 0xc6e2fa831a8b5b 0x21a2c5c6570b15 0x18642c040878ca6))) (q (q (w 0x163630c858c8b03 0xb22c4c5df0b11 0x19342cc402d8bbe 0x153e326854e8b33) (w 0x15222b7c64d0add 0x193c2ae45498c9e 0x159e31f85668abb 0x166a2c9c63f0b25)) (q (w 0x18fc2f2459b8c7e 0x2631780088b63 0x16aa0e7c62f039d 0x18342c245ab8c5e) (w 0x177e30685e68b0b 0x15422f2c60d0bf1 0x18342d645518c1a 0x173e2e885ce8b5b)))) (q (q (q (w 0x167a2cbc5d10b2d 0x17442b4459f8ba2 0x15d62e885748ad3 0x15b22e4c5d10b91) (w 0xc9400e456d8ba2 0xc26184801c864b 0x722e8c6f30039 0xcac00e431f863e)) (q (w 0x179e394801c8657 0x722f5c7810039 0x1e3c00e45f18eea 0x17d63c9801c8be7) (w 0x722fcc7870039 0x1d7400e460d8ef2 0x18be345801c8c33 0x7231fc77d0039))) (q (q (w 0x1ac400e464d8e86 0x6e00d832e803b 0xcba327c6f7065d 0x5c19740118022) (w 0xcbe388864e802f 0x1742185c1710615 0x1b9c2f345d182ca 0x17ae38385ea8bcf)) (q (w 0x17ca2f8c6fb0be1 0x1c842fa45f38e3a 0x17e638a85f88beb 0x1862306c6ff0c19) (w 0x1a0431746198dde 0x18fe381863e8c5f 0x72326c6eb0c99 0x2304140401d8d4e))))) (q (q (q (q (w 0x85600982148c9f 0x1e2a329c00b1019 0x1fac00880170036 0x3ac072878a8caf) (w 0x1ac616a882a8d17 0x197c379c5c504e5 0x1bfe0fe85148def 0xb241324711885a)) (q (w 0xb2626a850311ca 0xbf2281c87b04f9 0x13843cc4729910a 0x88417a474389c6) (w 0x1d7627d889b0a5a 0x14423bac18704cd 0x13843ea47118e22 0x1d2a3bec4df0ef3))) (q (q (w 0x13223c0c4e109ca 0x1441ae81c71146 0xed421347878472 0x1e4e14f83028f1f) (w 0x764127803304c5 0x7664b081408067 0x201e0ca819b100d 0x130a406c4fb0a59)) (q (w 0x992411c47b092e 0x152a019c24f0066 0x66421e48858196 0x24961f485229183) (w 0x249e1ab83590635 0x145a4b1c0af0be1 0x264085496589aa 0x10ac43084c892cf)))) (q (q (q (w 0x25a61f5842690c3 0xc0a4b5c24f125d 0x1d0c3d1496d846e 0x11bc23884c292df) (w 0x5a40b381c092e3 0x10441b288b492e7 0x3c4046441189fa 0x2bc08b825106ce)) (q (w 0x16b43158486811b 0x22d642384268c57 0x25d61db83e9124a 0x109a4bbc0cb04e5) (w 0x25ee1db897987d2 0x20324bec1a50381 0xedc4b4497f8832 0x254064810492d3))) (q (q (w 0x260e20786569303 0x14524c2c17304d1 0x1ac03e498789fe 0xadc0e785c69313) (w 0x262e27687d28b8f 0x15ca4c6c96f0e86 0xeec4bc40098012 0x25e624c843c8ae7)) (q (w 0x1eaa4c7c199087d 0xcec28a499189c2 0x265604885509327 0xc0a4cbc4990875) (w 0x266627a864b0bba 0x13b44cdc3890f45 0x267e0cb8274933b 0x1fcc00880170be9)))))) (q (q (q (q (q (w 0x268e02c80809343 0x148a4d2c3590855 0x33c08442df85be 0x35444249a78096) (w 0x6f60de8108910b 0x1e924d4c82f0a45 0x12fc21549ab914a 0x268c49d878a897f)) (q (w 0x3c407b878a935b 0x26be27387d281e3 0x26c610382090a49 0x9ac134824d051d) (w 0xd7c2b785f69367 0x26de3f28785136b 0x20324dcc5351135 0x14d440649bb85e2))) (q (q (w 0x11d410e889e937b 0x17941af49bf82da 0x2600480a88bcb 0x82610482050879) (w 0x270602780a10215 0xd361a4834d0875 0xd7a4e1c5830c95 0xf2218bc319062e)) (q (w 0x152c30480950122 0x145218cc5ef0b56 0x147a4e2c26909aa 0xb4429149c788e2) (w 0x270e4e184f49393 0x147a4e5c29f05f9 0x27361f98429068e 0x273e15282cf05f9)))) (q (q (q (w 0x23c24e8c0b30bd5 0xe243a148f18096 0x6c00b85ea93a7 0x13c0e349d58022) (w 0x16940e2417d82fa 0x23b40e349d78afe 0x7644d949d98216 0x276e14f899883b3)) (q (w 0xc024eec0f90505 0x34413a49df85b2 0x278e256889a93c3 0x2796160848d10a9) (w 0xa0a421c5351085 0x13fc49749e78326 0x8a411785b293d3 0x30416189b293d7))) (q (q (w 0x27be29a89e493db 0x18324c8c9d31321 0x1ec400d8011002e 0x26a64d485d293a7) (w 0xb924d6c1591359 0x21ec29645cd8b9a 0x27c627d853513ca 0x27ce15189a905f9)) (q (w 0x215a4fac9c910d1 0x23cc08549f7905e 0x27ee417852493f3 0x195a43ec87d0601) (w 0x145a4fec3df07a2 0x26743e949ff89fe 0xc024cec9910f6a 0x205c13949a99352))))) (q (q (q (q (w 0x280e24b851e9403 0x148a502c58311e1 0x21fc0c848b5916a 0xc02503c28911a6) (w 0x123428949f993f2 0x152a504c1db113e 0x26064d389811382 0x189a4d3c2d704e5)) (q (w 0x17141384a0b8b8a 0xfcc1f485ac941b 0x1fcc00d89a087d3 0x27ee4fd860e9343) (w 0x283e3d384190da1 0x2152428c851084d 0x23b40844a118a66 0x21da509c1c511db))) (q (q (w 0x14cc4064a15811e 0x28660dc827e942f 0x109a1dfc3bf084d 0x5ac1314a1b878e) (w 0x20242144a1d82de 0x28860b98786943f 0x288e06080c30039 0x17e2512c4ed0ec9)) (q (w 0x17e63f3801b002e 0x174a513c9270855 0x139c2f54a019402 0x288e0598a229453) (w 0xc2a474c57d11d1 0x27dc459430b88ee 0xe4c4ce447785ae 0x28ae11084b69167)))) (q (q (q (w 0x1e62516c9931421 0x10b45084a2f89d2 0x222e44583009463 0x211e21388470a3d) (w 0x28ce24583d91059 0x28d625782f30a55 0x28de1448955140d 0x992495c2ed1255)) (q (w 0x1e5251cc0c111b2 0x239a51dc39d09da 0x255451b851303f2 0x28de144853309f6) (w 0x28f61fb82dd10f9 0x188621e86210bad 0x22cc4ce8a3b0f55 0x1cc414287649167))) (q (q (w 0x82610483009477 0x28fe06882d504e5 0x51a1a6c34d0851 0x9c20a3c0d105aa) (w 0x9d2520c2d3033a 0x15444428a43833e 0x10ea522c5b30b5e 0xd341a3c347068a)) (q (w 0x8c61188302869b 0x9ea1fac3f50851 0x126430b4a47834e 0xcf409b80628c2f) (w 0x1e403f81f1005e 0x109c422837e826f 0x29261ae84c8908b 0x292e11d835d11b5)))))))) (q (q (q (q (q (q (q (w 0xb741fb84990a49 0x131c30a842a949b 0x29461b08376949f 0x10a2529c4e50e45) (w 0x20541bf4a5587e2 0x15d62ba831a94af 0x2566126895911d5 0x6e252cc9210879)) (q (w 0x164c2f74045808a 0x2976088812a94b7 0x251252fc8150701 0x145428c84ff03f2) (w 0x2484290494591a6 0x227615f889c94c3 0x2112531c0bd1281 0x9c2532c3b907ce))) (q (q (w 0x3641c04a6782d2 0x29ae40b864094d3 0xdb2536c2d50601 0x155a537c09d0782) (w 0xc1c534455787de 0x23be1f788ee94e3 0x14ba379c6f30c09 0xfc44224a73895e)) (q (w 0x1a2253bc0dd14eb 0xe241cf877714d2 0x13ec2984a79860e 0xa2c0c4826a94f7) (w 0x29fe255852894fb 0x14ba4c7c307131d 0x145a540c4ad0836 0x20545344a8387ba)))) (q (q (q (w 0x164c0bf4a858c82 0xe044128104950f 0x43e0ae810e904b 0x263e3c1898f0e4d) (w 0x2002544c2350601 0x16342e14a8b8ba6 0x28fc16a81450b1b 0x3dc1c24a3f81a2)) (q (w 0x2a3e2e289a6951b 0x28ae2948a2b0a59 0x1452548c4e30f11 0xe7c3b94a9389a6) (w 0x2a5e32084f4952b 0x4f254cc213099d 0x7f4249413d80be 0x11ac22a898e8927))) (q (q (w 0x1a224c7c75b0c46 0xe4c3bb8a71074a 0x18064c786010eb6 0x14924c7c237098d) (w 0x17c0404a9b9092 0x13ec1618932953b 0x2a463008a909267 0x1dcc40a8a790eb5)) (q (w 0x18043c48a971522 0x1d6e1f884268c03 0xbf253cc4e31529 0x126443e4a918556) (w 0xe943c44a95846e 0x122429a8510953f 0x29e454f448989f6 0xf4c29b882c94f3))))) (q (q (q (q (w 0x2a860d7827e953f 0x2a8e18383f106f9 0x692204c40913c5 0x7dc0c741a58b36) (w 0x7de1788282831f 0x22b24f1c28504c9 0x17c2456c2850312 0x1e7c00b80110036)) (q (w 0x25ae175896a954b 0x2a9e19c83ab0635 0x2554289843311cd 0xaf44ff4aa989f6) (w 0x6c31749ff83b6 0x2aae34c8011002e 0x9ca556c87b11f5 0x2ac640b8aaf81b2))) (q (q (w 0x7f4559c29903b5 0x17e255ac5150a22 0x23922fcc7e70022 0x267c0bf4ab78172) (w 0x16bc2a8859301be 0xd4c25b499f8b66 0xd1418a4ab98446 0x2af61f7837e9577)) (q (w 0x125c37e84190a5d 0x1c7c36382cb01b2 0x27845338275087a 0x168440b88870aee) (w 0x1c4c384823712e6 0x27860b4846508aa 0xe7455fc4ed0df1 0xe944f0867e9583)))) (q (q (q (w 0x2b0e274871a93c3 0x3742e188b906fd 0x13a437c482b9056 0x174c417890e958b) (w 0x17444a088b2958f 0x93437e80fb01e6 0x28543524ac98512 0x18142c188ef020a)) (q (w 0xfbc1bf88150c1e 0x2b2e11b8972942b 0x2b0a560cac10e09 0x76c0c588e70582) (w 0x23ac10c86c705ce 0x1c340b280c701a6 0x28545614acd8512 0x15d40544ac38512))) (q (q (w 0x183c32e8105139a 0x181440a88b90b06 0x21141bf83c3078e 0x1c2c37880070002) (w 0x95c38d8a6507de 0x2b3450a40079586 0xa24560839d0df2 0x1be451c86a48153)) (q (w 0x213c17e83bf0566 0x148c32f865d0bba 0x31c47582190596 0x594054871b000e) (w 0xfbc144824d0e1a 0x99404485d0800f 0x9ec0d3889f10fe 0x1c340b288eb12b2)))))) (q (q (q (q (q (w 0x2502054c289049a 0x3ac07285d10172 0x22844b943bf849a 0x15d611b83010bae) (w 0x22ca50ac45b0e26 0xe6455f4007800e 0x1c1d2867e9583 0x2b063828ac10e02)) (q (w 0x1c7c23586e5142a 0xca50ac2cb05de 0x174407a82f708d6 0xa2412682650112) (w 0x1c3450a889f10fe 0x28da561c51b02ca 0x227c131887b0306 0x9340b2870d142a))) (q (q (w 0xe843804acd8512 0x1744056867f000e 0x21fc1328acd0e3e 0x5943868a15113e) (w 0x1c02567c289049a 0x19fc06280070732 0xa24126826510fe 0x2b4405d8abe95a3)) (q (w 0x1c7c56780130e0a 0x1c3450a889f04ca 0x2b34144824d02ca 0x14f41eb8944959f) (w 0x2d433f80070e02 0x2b3438f8ac3159e 0x1c3450a889f04ca 0x1e144824d02ca)))) (q (q (q (w 0x62438985750dc9 0x227c131800708b6 0x1c340b282cb142a 0x23d2003c289049a) (w 0x174443f829f046e 0x31c4ac808f0112 0x116c38980a90dca 0x1c47583bf0cfe)) (q (w 0xbfc36343bf8512 0x8dc38480ef1592 0x250414f81b30ba2 0x1c341df8265036e) (w 0x1b94126827b12b2 0x23ac22d87130152 0x2aa20dbc289000e 0x5940db871f0a66))) (q (q (w 0x1c7a0dbc2890e1a 0x5940db8a371582 0x1e00380a90e1a 0x2b12054c61d0879) (w 0x1c0dbc71b073a 0xbfe1ce86f8800f 0xefe028823513f1 0x4d603f813500f5)) (q (w 0x112c38989790e11 0x1904443816908ba 0x15d606187748a7b 0x1c3bac4df0e2d) (w 0x25e62708704928b 0x26640d482270391 0x2cc14f889f0ba2 0x1c140c488ad04c6))))) (q (q (q (q (w 0x1c340b2857509c2 0x1c6c0038717049a 0x1be2456c285128a 0x1c5c45689f989c6) (w 0x125c21e48ad800e 0x11444f28aad0e12 0x25cc11b87130a6a 0x192c32085a9110e)) (q (w 0x1c340b2816909ea 0x22b437289450e36 0x25e2456c0070e2e 0x22b438f84f50a7a) (w 0x27e2003c0070e2e 0x2e42e8453d8176 0x34c4a848ad815a 0x25461f2837e928b))) (q (q (w 0x4124bcc4e10e2d 0xfbc28f49e59386 0x285621e870893f3 0x10f2554c0510215) (w 0x99a560c5c10c46 0x205c54b4ac389b6 0x1be2564c577158b 0x1c5a566c4e3072e)) (q (w 0xdfa566cacd0742 0x2784372455b8ab6 0x278600386ed08d6 0x9d2567c1bb051d) (w 0x1c7a568c169158a 0x299c165897f0aee 0x1b1c27a864b0b8a 0x2b4406c80d10dfa)))) (q (q (q (w 0x1c3768ad182d2 0x2b4e4f087170cfe 0x2b5600382d70dd9 0x14a56bc4ab11f5) (w 0x129c11a86330ad2 0x10fc18881c312e6 0x2b5c38484a7887a 0x16a44438acb0e26)) (q (w 0x1bf427a864b0c82 0xb5438f86c712fe 0x2b1453385770596 0x2b4c080828b0dca) (w 0x59c002800102d2 0x1bb44f08717039a 0x5a42534973800e 0x7340b380050002))) (q (q (w 0x1904443864b0b52 0x423486e48003 0x1b1c4bf86fd01b2 0xb2c38f84b905aa) (w 0x1bb432585c504ea 0x1c5c27a8169000e 0x29ac533400193c2 0x1c5c000800589ea)) (q (w 0x600386ed13c2 0x1c2456b82cb0009 0x278438b871f0002 0x1c5a000c0070dda) (w 0x15da002c9e109ea 0x1432585c502d2 0x600080070dda 0x16a40008acb0e25))))))) (q (q (q (q (q (q (w 0x25e20b3c0050c96 0x22b408741cd93c2 0x8ec0e486670352 0xa7c44f8999044e) (w 0x1c4c4b9870d02ca 0x5a413a80c70002 0x1b940e687050312 0x299c16a86c702ce)) (q (w 0x1c5c002864b0b8a 0x600386ed13c2 0x1b94000853d14f9 0x1c144f0871702ce) (w 0x2b4433f4001839a 0x1c5c00386ed0002 0xa7c28b400193c2 0x13244cc83b508f6))) (q (q (w 0x1611d835d0856 0xa343898acb0dc9 0x190427a87170a76 0x42e088170b4a) (w 0x1c5c29d8712821f 0x190421e84f50932 0x15dc2e088170c46 0x10641c2416782d2)) (q (w 0x19fc26d80d90dfa 0x1b1c0c4815d04c6 0x199c16a80c70dca 0x1453382751596) (w 0x17142d4884f0c72 0x192c324864709f6 0x138427a85410e0a 0x1c376816909e6)))) (q (q (q (w 0x12e40008acd0e02 0x1c141c58abe8353 0x7361f786fd0892 0xb5c0b385bf0e12) (w 0x6a438b85330e3e 0x1c0400386ed02d2 0x29620b3c001159a 0x6a60b488210932)) (q (w 0x1bb40b481cd0b7d 0x1c245668701000e 0x1c7c2a082d70352 0x456680070dda) (w 0x10640a941a98972 0x174406c80650dfa 0x2ec06180b30cfe 0x199c363818904d6))) (q (q (w 0xb2c16a80c70dca 0x299c13a8acb000a 0x17142d4884f0c72 0x1c1432586490c8e) (w 0x138c27084f50df2 0x6a427d85330e2e 0x1c376816902ce 0x59e0008acd0e02)) (q (w 0x5a424b84b31429 0xeac1e284008353 0x12f4214842b06f6 0x1c2421e843f069a) (w 0x1a40d482250356 0xbf413a86c70596 0x213c37286671002 0x8ec2ee85c5110e))))) (q (q (q (q (w 0x19043248227046e 0x1c5c27a89990c96 0x1bc40b4851b0a66 0x224438f41a98e16) (w 0x227c16186a50352 0x5940b48167053e 0x1c0400386ed0e1a 0x1bf20b2c001159a)) (q (w 0xa2c33f80d90712 0x192c2d48acb0dca 0x1c5c27184f50df2 0x9d456a871f0a66) (w 0x5a40b2810f14ce 0x43e00080070dda 0x14d438b8ac90e3d 0x5a408787130a76))) (q (q (w 0x600080070dda 0x1e24b83e50a5d 0x43e29884d30709 0x23120b2c001036d) (w 0x5943ba416787de 0x1682000c0010e36 0x7fc21641658ac2 0xef44d24169867e)) (q (w 0x427886e88353 0x1542b489268357 0x6ae0d582fe836f 0x2af20e6c4d306ed) (w 0xa2e06c82258aae 0xbf2146c23f1239 0xccc1e442ff85ba 0x94e129892e8717)))) (q (q (q (w 0x1ba40d584e50e2d 0x31c1bf40018002 0x14620d5c3ef0502 0x248448f43ab891a) (w 0x129e53c86888803 0x129a29dc28912b1 0x14d456b453d94e2 0x15de29a89328aaf)) (q (w 0xb222e8c46f154d 0x13ec51642c989f6 0x85619382148ccf 0x1082315c46f0c55) (w 0x199a20fc41f064e 0xef418d44218a66 0x2644ca4667876e 0x73428a467f8002))) (q (q (w 0x30416183dd0d13 0x1b1e0b481408d4b 0x66e0cd804b0385 0x9d2372c5371135) (w 0xf4443746e98332 0x3341c046ed89fa 0x1be641381048de3 0x137237ec7cf13a9)) (q (w 0xb0428c470189f6 0x3341bf4705891a 0xd961b283848e13 0x54c0aa81570241) (w 0x1c2e06d82748243 0x29a106c20d0951 0x29e00085450ae2 0x15c61fb83f10f71)))))) (q (q (q (q (q (w 0x15c436983ef0dc5 0x1b4e25985308ae3 0x29a386c5331135 0x1c4e06c80db01be) (w 0x18aa38bc3d70a2d 0x78e26084c703c6 0x278a38dc849123d 0x7ec559471f849a)) (q (w 0x53409c813b043e 0xfe428f4139829e 0x34c1fd837e829b 0xfee2f4831483f7) (w 0xdda2f4c5371375 0xccc21344d789ae 0x447c47758852 0x201e00088069003))) (q (q (w 0x15222a2c0010a89 0x42a945498002 0x152e000854a8aa7 0x16ca2a8c0010aa1) (w 0x42da45b38002 0x16be00085ae8b6b 0x15722a7c0010a9d 0x40e7455d8002)) (q (w 0x208600089f4839f 0x27aa413c00110d1 0x42e348498002 0x21a600089808b8f) (w 0x2218cc0010631 0x444240098002 0x22460008a44910b 0x1822000c001133d)))) (q (q (q (w 0x18261c585ab8b56 0x154456c5450ac5 0x23e606c86f8918b 0x6c00880170c7d) (w 0x154c18d49218f82 0xc0c16688489267 0x7f40a0495985fa 0xa1c10c497383fe)) (q (w 0x3862a480e092f3 0x234a4bfc0d30df1 0x20c0534981850a 0xfb41f385ee814f) (w 0x2e41438940932b 0x267e43d85308173 0xdda2bac2850ae9 0x11e428949a58186))) (q (q (w 0x16c418a49d588e6 0x138c3cf45b18bde 0x278e2c1810693c3 0x9f24f5c1990389) (w 0x185a022c27b008a 0xe741f0461787de 0xc8e19683230742 0x7124fac0d90ac1)) (q (w 0x154c2e84a1580a2 0xfee2a983fa8ba3 0x1442516c4e30fd5 0xdfa522c47308f2) (w 0x137c3f74a5981b6 0x11de1f7847694cf 0x1f3a535c64509e9 0x28343254a7189c2))))) (q (q (q (q (w 0x29e61698826941b 0x1a6240dc0d91035 0xac44134a7d874a 0x129625285ae954f) (w 0xe02456c8ad00a5 0x29c2559c31301be 0x201c0e04abf88ba 0x2b1624e8826900f)) (q (w 0x2aba12cc2590605 0x364459488f911e 0x174c40b827708c2 0x27e2564c2370602) (w 0x225e1f780d9112e 0x236a4fcc0bb04c9 0x10e42df4acb88fe 0xb5c44b83ef10b2))) (q (q (w 0x11ac39a485981b2 0x1da440d8750912f 0xbc434c879f0586 0xb2c1d2839d0646) (w 0x11d4515852b083a 0x24a425c832d0652 0x275422a87b10846 0xc8e23c84730a22)) (q (w 0xfbc34cc8510605 0xa7c1da83230fe6 0x11cc23c89d50a22 0x1ec44948897046e) (w 0x6645648a7c8647 0x107416582f10ed2 0x11d423c8a2b0a56 0x12e444b832d0652)))) (q (q (q (w 0x11543ed89290846 0xca430b87f28653 0x8dc19187ef08fa 0x11543ed88971252) (w 0xc8e3d884610f9e 0xca61f78499108d 0x145a191c4f70645 0xcb621383b50f26)) (q (w 0x209a191c3930645 0x1f0223fc48108fe 0x215a191c3230742 0x8bc0e344818dee) (w 0x2afc3f3417782ee 0x28b227bc3230fd6 0xb4429046178646 0x1d461a2837c8def))) (q (q (w 0x11e428b83d313c1 0xa7c19187eb08e6 0x192c2ee87c10606 0x8dc19187eb09ea) (w 0x1fac53384f70e6a 0x13c2a847698646 0x16d449347c18216 0xed42a08a448f9f)) (q (w 0x13dc28d84b9084e 0x1f6e3f783230846 0x1f6c1f783890f61 0x1fac27a8649109e) (w 0x1da430b879f0646 0x1e7e11b84c88c2f 0xc8c3f584df0c2d 0x1ba606c86e88c2f))))))))) (q (q (q (q (q (q (q (q (w 0x177423984790659 0x13d4324884f0c96 0xcb619187eb0ed2 0x11d423c85430a55) (w 0x108c30b87f30972 0xb2c27b83230ed2 0xee4493432d865a 0x154a1dcc4270852)) (q (w 0xc02239c0cd01ae 0x13d432585dd065a 0x235a196c3230fd6 0x185c3f9847508f2) (w 0x1774180832d07ca 0xc8c3f584f50c96 0xcb627b8735046e 0x10a223ac2851015))) (q (q (w 0x118c5384479924e 0xc8e19187eb065a 0x16ba196c92d09e9 0xec13a44f78ace) (w 0xb442d9456781b2 0x27dc320461785b6 0x1da6417891e8e6b 0xd5c33347b18c82)) (q (w 0x1f9e06f854a8fb7 0x1fae105820f0879 0x1322394c72909e9 0x35c08347ef83d6) (w 0x279c0e041078096 0x206e15786168fe7 0x20322f4c40d0bd1 0xc4c1c048518a6e)))) (q (q (q (w 0x147a44bc4730aa6 0xdf21a5c37d0696 0xbc42ab49299576 0x275602881c6925b) (w 0x7da4f0c22f0b5d 0x1b843ff89e7849a 0x10e413b49f78ede 0x1b2c4258758945b)) (q (w 0xbee42482fa948b 0x299e05a828710ed 0x702538c28704fd 0x8dc4b84a7d8302) (w 0x251e1918946957f 0xa60118029038d 0x96a538c24d14e1 0x10d2564c1750552))) (q (q (w 0x1940234acd8922 0x2b4e149852295a3 0x2b5616782d90b5d 0x132256bc9bb0db9) (w 0xc40c74337866e 0xc6a0c7c4350063 0x9ea19bc927066e 0x96a264c16f02da)) (q (w 0x1b920bac175056a 0x36c1394ad98966 0xac01381c295b7 0xbf2013c70b0aa6) (w 0xc8c0ed402b824e 0x76e19186528387 0x1552327c3230c9d 0xc8c15e45558646))))) (q (q (q (q (w 0x194e19188d8857b 0x227a43dc32310f5 0xc8c4af489f8646 0x24f6191893c91b3) (w 0x253a4aac32312a9 0xc8c281494f8646 0x4619180108a07 0x6a00bc323002d)) (q (w 0xc8c4f8401b8646 0x27c61918a0892bf 0x28da504c3231471 0xc8c55a4a378646) (w 0x2ab61918aac9473 0x4e24ffc32313fd 0xc8c4cf41398646 0x25f60f2897c8647))) (q (q (w 0x79e0e081e70301 0xa024cfc0110c99 0x6540e04ab581ea 0x934143826495bb) (w 0xb4c2d94adf8ec6 0xcfc4b9842c95c3 0x2b8e0a088430a2e 0x1866008801b0c31)) (q (w 0x2b8e16184fb15c5 0x267e00d8017133d 0x2b960b7816b04cd 0x179a573c6390985) (w 0x29ca574c0110036 0x2bae44f8a7385e6 0xd2576c2f30385 0xaa42d9403580b2)))) (q (q (q (w 0x3bc2f54aef8542 0x2bc6257889e8bd7 0x10b2579c4910a25 0x50428b805d00be) (w 0x1b4e17986d295eb 0x198e0ab815d0cc5 0x198c351815f0cc9 0x14d457588428cc7)) (q (w 0x291e43d8a468ccb 0x86e0b6821b04fd 0x90612082470385 0x4ec02e81190385) (w 0x70a123c2bd0282 0x1072173c2ed05ce 0x2bae40688fb069e 0x227c12084af099d))) (q (q (w 0x13ec24585130576 0x6c00b801c8483 0x104c20d801d8022 0x1a9c29a82410cca) (w 0x50411f82bc8483 0x1a1a040c05f0102 0x45c09c491b9236 0x2bc05e862e8273)) (q (w 0xb4c138462f8cf6 0x2ba2254c4a9041a 0x5c30c4ae9802e 0x27443b86c48c33) (w 0x9345504af7811e 0x2b6c10581a29543 0xd1418d4adb8e16 0x10a44bd877508e6)))))) (q (q (q (q (q (w 0x2be618383ef0142 0x4e255ac1ad1569 0x3d431f413981c6 0x2842a9463f81de) (w 0x6409c4afb812a 0x26040c182e68273 0x15340e14981913e 0x12842614afd85ce)) (q (w 0x6bc21e87d895ff 0x1c623ecc4710326 0x5ae0b586eb11aa 0x235607a80ef0f15) (w 0x2c06360809d0d39 0x1b7a30ac615098d 0x2743484b0387e2 0x35c2a84b058d6e))) (q (q (w 0xdfc57c837c960f 0x253a57cc8b9109e 0x27433e4b098d16 0xf944a54b0b8d46) (w 0x2c3e0c1887a961b 0x7d6132889f03e9 0x1f4a0a8cab902a1 0xf044224b1188c6)) (q (w 0x11ac5884b1387de 0x1e2a58ac4e309da 0x25aa071c0e301ce 0x29a2073c1c30c06) (w 0x160c40f496b8ab2 0x102e2058656962f 0x19e258cc4130cad 0x12440e14b1b8476)))) (q (q (q (w 0x2c7e2ee863c963b 0xfea518c4211461 0x278c3024b218082 0x2c8e165827293c7) (w 0x70a592c8e9103d 0x994135824f0306 0xc4c0cf8558964f 0xc444804559912e)) (q (w 0x1eea480c3ed06ae 0x67421e4b2989da 0x13a43ab419d893a 0x2cb6276874a9657) (w 0xc02474c8e90211 0x1bcc1bf4b2f845a 0x2cc625a85308de7 0x136c47086570836))) (q (q (w 0x2cce06c881891c3 0x2bfa58cc41b1631 0x11cc18d4aff845a 0x54c55c8530966b) (w 0x2ce608b878a966f 0xdfc13a83491641 0x298421e43498702 0x29e61668a7894c3)) (q (w 0x2c8607780f50be5 0x20ae1f882d51055 0x153259dc35d0855 0x152c56a454d85d6) (w 0x2cfe1768282967b 0x1d8a5a0c3f112fd 0xc444994b438742 0xd742634b458626))))) (q (q (q (q (w 0x2d2611d8300968f 0x2d225a5c06b00fd 0x185a5a6c35d10a6 0xc4c2a34b4f8aa2) (w 0x8ec5244547833e 0x2061ef80809493 0x23ea570c2cd15c1 0x21525a8c4b305e6)) (q (w 0x21ec5754b538922 0x215428a849107a2 0x2d5e1ff897e96ab 0xd7411d86151199) (w 0x2d661d286948c2b 0x209606b83131049 0x2d125adc0d30209 0x2d761be81a912d2))) (q (q (w 0x2d7e209841b0c31 0x151a5b0c2bd0a29 0x11843b2454781be 0x14ac1a7880c96c7) (w 0x278c1bf434f89f6 0x2d961d7899e93c7 0xbcc44f8b5311b1 0xd5c18c48d9901a)) (q (w 0x6a44bd804b16a7 0x28408488450852 0x205430786050b06 0x1a0a4bdc3ef06fe) (w 0xebc32b4b67874a 0x2dae06986de96d3 0x2db609d81171359 0xda2560cac104e9)))) (q (q (q (w 0xf4428a43b18762 0x2dc617581c296df 0x70a5b9c4f10ea9 0xe843de425384a6) (w 0xb142578aac96eb 0x2da42964b77857a 0x122c556887b095a 0x1c6442a8515091a)) (q (w 0x2ab25b4c53509f6 0xf4428b44cb8996 0x12342654b7989fa 0x2bb61758aec8997) (w 0x10fa5bdc3d710b5 0x12cc15e461d8c3a 0x12cc5564b7d955a 0x2df61628b7c96ff))) (q (q (w 0x18da5c0c4b711f5 0xb9c3274b838326 0x2e1e2a88aee970b 0x2b5e1f283f115ad) (w 0x26ec209841b0bf1 0x2c7627f8b1c9713 0x145c24882e704a5 0x2d5627d8b5484a7)) (q (w 0x2e2e24783df0a21 0x1a525c6c5ad0c2d 0x2d3a5c7c4990892 0x177411b83011382) (w 0x12c4f14b4f8b06 0x2e0c14149e381ae 0x10a423987da9707 0x213c08289c1084e))))))) (q (q (q (q (q (q (w 0x1f6e2eb85db0afa 0xd3c2108b650a29 0xc0c165829f142e 0x2cb25b2c4fb0602) (w 0x422596c4f108c2 0x7940e34b918096 0xc0418185510c2e 0x176c2d380d70206)) (q (w 0x2be404a80a112f6 0x2e4e1f782370a0a 0xdec5a786270875 0x2c7428c4b95819a) (w 0x2e0258ec2bd0a2a 0x6cc59f4b81869e 0x2e661168aee972f 0x2c725cdcab10af1))) (q (q (w 0x16a40144b9d87ae 0xb640d28ad4973f 0x2b125d0c2d5034b 0x17c1a0449b8936) (w 0x2dca562c48f07be 0xec0d24ba3965a 0xc0445f81c70552 0x8dc2ee85a90606)) (q (w 0x214c18141a582f6 0x145c33c829f06ba 0x2c644fe848f158a 0x214e27d83e50836) (w 0x169c40a884f16b9 0x2e0a2d0c3f10b42 0x94c38b82ed08f6 0x22fe1eb84d109b2)))) (q (q (q (w 0x15d21b2c40f06c9 0x93405c4575849a 0x2a861428aa08173 0x22b2204c5370811) (w 0x129c07048ad894e 0x29e25380a681c3 0x86a1fdc30707f5 0x194c073421b82de)) (q (w 0x129e50e8b2681cf 0x132a593c53516ed 0x2b942aa44cb899a 0xc3e182830e8aab) (w 0x11fa2d8c3070b61 0xc1c5a2447f88de 0x11c6238849a968b 0x22f224dcae51279))) (q (q (w 0x2b940fa48bd89aa 0xe0018ada83eb 0x2db2470c4d511c1 0xc1419b4adb82b2) (w 0xcde29e8348860b 0x9921a4c2c310d5 0xb0c06083dd1102 0x2ae05581388a7b)) (q (w 0x238209cc0d314e9 0xaf412948e185e6 0xc164b8830484a7 0x14ec13f80f505ed) (w 0x281c2fa81d1036a 0x230c1268033146e 0xa241618a1d0692 0x2b6451c40338892))))) (q (q (q (q (w 0x205c59142f7901a 0x25c61f28579101a 0xd242fa82e70a75 0x1c8414488c3113a) (w 0xb9c044827c95b3 0x21fc132818b018a 0x226126828911a6 0x227c47a80c70431)) (q (w 0x2260448b23853e 0x1a845a086e315b2 0x237c3fc83a5046e 0x1cf423283a10f92) (w 0x1b8e144836b0e42 0x5ac446810d0435 0x1244508410d84da 0x43451b895510f6))) (q (q (w 0x14cc4a1804505e2 0x116126828904ae 0x115459683790dc6 0x4142b08578821b) (w 0x1a8210dc19901b2 0x1cf43b8821b074a 0x1e4c210421b8fc6 0x23641f28b5f0fb6)) (q (w 0x11943b58237144a 0x14cc3008b410d9a 0x1b8e5a187670dde 0x14cc47c89710209) (w 0x23643ae47db81b2 0x1f2e27687ca8ebb 0xed41e0886f0cf5 0x25c62098aaa9287)))) (q (q (q (w 0x1a1a512c4ed1099 0x1f6c51246e38dc6 0x13b439846e38dc6 0xf9436488d90fb7) (w 0x289637388f91682 0x289456cc3a10e5d 0x14cc37187250d06 0x2cb422a810d0436)) (q (w 0x86e17589f0821b 0x2362086c3a50219 0x236436442eb881a 0xfea371ca7707ca) (w 0x22bc2148a25868a 0x160c44a884f1382 0xfbc32f86590cba 0x2d1403d867496bb))) (q (q (w 0x213c4e088af0eea 0x19745ae8583112a 0x137445e865f0cb2 0x7b40fc8b7906d2) (w 0xde41858a0712c2 0xb2c4ba804307de 0x5b444f88d311d6 0xdac0808013018a)) (q (w 0x6e4005851b0936 0xa2410c824d04fe 0x1b6454a86dc8087 0x10c22d818b05ce) (w 0xb2c44f83bf11a6 0x86413f88eb02da 0x278c37c80c7019a 0xfbc12682891682)))))) (q (q (q (q (q (w 0x1da430788ee8087 0x119427687d10d72 0xfbc3e588b114ce 0xb9c491813483db) (w 0x18bc555853b00ce 0x21dc44e8ac516f2 0x130c33d847b0586 0x183c31a866111de)) (q (w 0x8dc5c787690c2a 0xfbc28d86810d36 0x2d641d2828908b6 0x702021c04303da) (w 0x9fc0b981930152 0x230c161863f11a6 0x4c50c4067849a 0x281c062863f03a2))) (q (q (w 0x934144887f04ca 0x8dc24c80671646 0xe8438187c30daa 0xdac080828908ca) (w 0x19e5ab804316ea 0x227431f82e711d5 0x22438182891186 0x1c0c3e186d5046e)) (q (w 0xe84144845b0202 0x10c1b58b5700ce 0x2cb422a8043107e 0x13b45b14043821a) (w 0x176423d8ae680cf 0x19c16b8b328113 0x6640b3883e8153 0x2a422a83a50d2a)))) (q (q (q (w 0x10e086804300ce 0x1f6a033c47b0c6d 0x227c17388d30316 0x1be4063821911d6) (w 0xa241d0872f07de 0x89456c40a98dce 0x1b24054872501b2 0x2cb40218b6716ae)) (q (w 0x5b444f4043821a 0x43611b888a8153 0x1d4a021c46b0085 0x195a0b3c74d089e) (w 0x145c129848f096a 0x54c0aa81330236 0x13ec47f82f10e32 0xda626a828283db))) (q (q (w 0x2dca202c4050815 0x2b1458d440b8086 0xe9a227cb1910a6 0x14ee021836b06f2) (w 0x20bc29182cb1015 0x23bc422860f018e 0xa1c53386c10782 0x10c3fe83ef0816)) (q (w 0x10c3b687c50a76 0x13b422e87d28a77 0x130a317c0430c2b 0x1b66181865983d6) (w 0x196c2ee8b4f0c72 0x1f7c24c851f0cbe 0x1fa437c80cd0896 0x1fd411b87d30f12))))) (q (q (q (q (w 0x1ce44f187fd0c5e 0x10c34e84ed1622 0xb9c49c8afc8cb7 0x202e0c58acc8f97) (w 0x1f7c24c88bf0f96 0x101416187190896 0x18d436c4853958a 0x10ec31388870bba)) (q (w 0x209411b837b172a 0x7ac5c646d98932 0x263c2618301066a 0x15fc2c086390bb6) (w 0x126436c810511ea 0xfe61fc83fd046e 0xfe41fec44b0fbd 0x1fa458887390cb6))) (q (q (w 0x18bc3fa87fd0f12 0x10c27687d30d3a 0xfe41d1853a87f3 0x18be22887de8a77) (w 0x16fc32dc19907f9 0x1ce416b87c507de 0x1ff427687d308c6 0xfe41d180430a76)) (q (w 0x14ee432827287f3 0x1c645b48af11559 0x1fd22dfc9ef0a6a 0x20fa30ac0430c2a) (w 0x103433246d981b2 0x2d4410d8556904b 0x2152432c53509f6 0x17a41d348959326)))) (q (q (q (w 0x102c1b58379092a 0xe9e1fc80430eda 0x145c18583b10e01 0x1e2c0c581f9036a) (w 0x227c55b80ad04c6 0x25e44a7827d03ea 0x1a741438a6714e2 0x9341d386df01a6)) (q (w 0x1c641b583790eda 0xfe427d840b0086 0x12c44a940ad818e 0xbcc09041f58836) (w 0x124432b80e700e2 0x1534055833f0236 0x113c0a0813b0a2e 0x1b0405a82c302ae))) (q (q (w 0x13ec38c83b50782 0xabc01280008157 0x29040e281c1059a 0x17142d483010606) (w 0x664213861b0bba 0xb340f285c68003 0xc041818a410382 0x186c2ee85c50b52)) (q (w 0x1f7c0008199084e 0x13b43e980ab0896 0x95c3c487e90a0a 0x31c39c82370816) (w 0x1a7406e86df01b6 0xfe405686d901b2 0xc12000c6150086 0x17ec31a836d004e)))))))) (q (q (q (q (q (q (q (w 0x187c44385c50b52 0x1f7c0cc843f0c4e 0x13b43e980ab0896 0x41bd83ed07ce) (w 0x37c36f869d0db2 0x31c05680dd01b2 0x8dc1fc840b0f12 0x630a80430e72)) (q (w 0x172417281cb056d 0xf041db89270b9e 0x9e14984270852 0x72c27684870985) (w 0x125c2e7862905ca 0xf9c47f831b0ade 0xa4c01383e507da 0x176c30d83010352))) (q (q (w 0x16042c188f50c72 0x1a743e281050afe 0x14140a184950bd2 0x102c12b87890fd2) (w 0x8dc1fc84fb0a36 0x9e021876d0c2a 0x2b60218b410d39 0x299c36083c114e9)) (q (w 0x1b7c3b6840b015a 0x10c39c8001004e 0x10c4bf869c815b 0x98c0c5894e8243) (w 0xa1c05c89550d16 0x1c6427687d30242 0x14dc205824d0086 0x12444c5412187f2)))) (q (q (q (w 0xbbc43d889f10aa 0x14dc09083e50a5a 0x9c36f80ad0f8a 0x13ec20587190eda) (w 0x4021873907f2 0x123c47080e6804f 0x63428b897304d2 0x38c1618157016a)) (q (w 0xed41e080ab0d82 0x2114055c4fb0e32 0xfe420584ed0fa6 0x10c47c869d0c2a) (w 0x2b453686de815b 0x10c1bf86050bba 0x702056c615046e 0x39c36987df0332))) (q (q (w 0x77415781e50d82 0x169430d81a9104e 0x15fc2c182cd05a6 0x1fa40828b2511ea) (w 0x2d611b87190f12 0x70401281a9061d 0x1694427836d038a 0x16f42e085c30bf6)) (q (w 0x112c3ef819904ea 0x1a7427687d30156 0xfb41f386df016a 0x1fa405683e507e2) (w 0x8dc1fc84fb0816 0x430a80430e72 0x196c3e940ad804e 0x15e440b84ed04ea))))) (q (q (q (q (w 0x439c883f020a 0x602180ad004e 0x9e44f818311a5 0x1aa2000cb150001) (w 0x1afc35786bd12f6 0x21dc2828af7013a 0x2c4c33d4043811e 0x23c43b80430d42)) (q (w 0x119443b80c7160a 0x23c0b58289127a 0x10e59682570002 0x237a056c7130449) (w 0x2b436240b5844a 0x27405086010d5a 0x1c945c9876a815b 0x38e30087710ece))) (q (q (w 0x15e440b8815066d 0xc6a090c0d90212 0x5ae33389271596 0x2bec2ac804b0241) (w 0x236c2d481e68243 0x2d20f3c5950c36 0x70205ac0e301b2 0x1f8c0cc82750b76)) (q (w 0x9ac0b980b50892 0x1cf43fc823709f2 0xb0c07180d9044a 0x119412b808f015a) (w 0x8dc5c7887c815b 0x1a8416b83ef0d36 0x2b434188b10d0e 0xb5c29d40ad88ca)))) (q (q (q (w 0x1f243e180d9046e 0x2b43488b430e5e 0x4596804308ca 0xedc30784788087) (w 0x2b61bf8845102a 0x2b41f683e702d5 0x2540508121016b 0x2bea071c23701b2)) (q (w 0xdfc0568605140a 0x14447440ad81b2 0x10e1d280428243 0x8a41178ad30b8d) (w 0x6fa0b5c30105fa 0xa0c2a881931092 0x40e063810301ae 0x50446781590cf1))) (q (q (w 0x211430283b50b06 0x23c4b0810306fe 0x5cc39c87890fd2 0x10a425189b4837f) (w 0x160c307851f119e 0x181440a83b7077a 0x40c1f7837f108a 0x254050844b0fbe)) (q (w 0x93416882cb0b4e 0x19740b582d70eda 0xfbc04e8af90bb6 0x2e4c05187550a0a) (w 0x6fc3f487890002 0xb443b686df049a 0x5ac16582d705ba 0x197416189b302e6)))))) (q (q (q (q (q (w 0x2be43aa85db0b4e 0x284051809d012a 0x23c282869d1602 0xfbc39c87e90002) (w 0xb7416f82fa8207 0x20bc01f80e10aa2 0x183c46488450bba 0x23bc1e0829f0c36)) (q (w 0x1b0413280a5012e 0x9b41438a67049a 0x1e243f48001011e 0x262a070c10107de) (w 0x2124180416b8086 0x186c46385dd0546 0x29447783c10aa2 0x11c59c41bf87de))) (q (q (w 0x92c10982110296 0x1ac03c807f00ba 0x19e40ab8ac50cae 0x1fd42a08b4d0dda) (w 0x1b04053801f08ba 0x37c36f816b037e 0x20a441880c70106 0x95c070876d05ae)) (q (w 0xfbc08181011746 0x1e2439c87c50ffa 0x10e00080430fd2 0x11e340809d0d4d) (w 0x19b417a81591311 0x1dac30c8a4b069e 0x7540f981ff146e 0xed423d81d103a6)))) (q (q (q (w 0x21bc42a84211462 0x14cc27d82c30dda 0x246c0238a36814f 0x36445840a7814e) (w 0x29a446083fa81c3 0x40e050809511e2 0x125c08188c10d29 0x226c31185811172)) (q (w 0xf941f685c10b86 0x2e0416586f304e6 0x744070853308aa 0x119405382c31462) (w 0x236c1d4892681c3 0x108428a847b07c2 0x40e29984fb10aa 0x221c0a5c4971181))) (q (q (w 0x2d442e9852b0d2a 0xa7c44f895905e6 0x8dc2a885530206 0x19ec34d867d014a) (w 0x37406f86971286 0x13ec1b5808301b2 0x11c13686010a66 0x1ae407186be8107)) (q (w 0x9b4300809d0d7a 0x37e165826e81bb 0xf942a98a17032e 0x25c11b8845016a) (w 0x1a4c33d869b014a 0x14cc27d86971286 0x20c06e826d0c02 0x20e23280a701c2))))) (q (q (q (q (w 0x109c36683e511b1 0xc042ed884f0eb6 0x186411b834f0596 0x2e2c37686ef0ed6) (w 0x14cc27d886f076a 0x146c0198044814f 0x112019c379014e 0xcc48d40a788aa)) (q (w 0x1b72019cba30002 0x1bcc1f283f111b2 0x17e438a834f0596 0x14cc27d8b8b0dda) (w 0x2b9c2ec40b581b2 0x226c16584970602 0x8dc42283e5142e 0x116c05a80d90a66))) (q (q (w 0x11ec27d886f076a 0x2d629982c310aa 0x29dc33e841b11b1 0xed405a86811556) (w 0x13ec376886f1716 0x236458540b58a66 0x11c29983e507e2 0x1af405686be808f)) (q (w 0x2d4023884d013a 0x116c05386010066 0x41bc8083085e 0x1d72019c0431746) (w 0xe9401940478a66 0x1f6c37188448067 0x364354886f076a 0x29c3418725013a)))) (q (q (q (w 0x2e8c27d800106f2 0xcc37380430a66 0x20e4c58033874a 0x2354298822303d9) (w 0xb0c27d844f01ce 0x1c6443d85770fea 0xef40cd8318813b 0x4e42d08901076e)) (q (w 0x25604a80a101a6 0x1f7c04a809d0dbd 0x1fa400085050896 0x2562bb87f50f12) (w 0x12d419889fd11c1 0xbcc57d85310636 0x93c36f80370386 0xfc41f683e70f16))) (q (q (w 0x2b4435826507ca 0x1fd404a876d051e 0x20c2bb818b031a 0x2c0416189b302e6) (w 0x13ec000808f0d3a 0x1e243f480431746 0x25601987390e32 0x2761ae89071691)) (q (w 0x28620d82f31661 0xc02053c0df0a61 0x186c15785dd15c2 0x15444ca84270d32) (w 0x239458440ad8a96 0x1c64143824d0172 0x2e62258082816b 0x109c3898b9f0c35))))))) (q (q (q (q (q (q (w 0x187401440dd908a 0x37e0cc871306f6 0x1fc02e82170495 0x293c1ae867900f2) (w 0x29c3fa84971572 0x1e2412b80dd01be 0x20ac36f8157024a 0x1ce43ef8199046e)) (q (w 0x1b7c27d844f0fea 0x2e8c05a876d1056 0x2ac3fa8001011e 0x1db441586df0172) (w 0x40478095016a 0x2e8c041845d0fea 0x79a053c0330086 0x2b42a881a906b2))) (q (q (w 0xf0404b80a5046e 0x112c3ef81990a8e 0x2d43b680a70d82 0x20c217845d0fea) (w 0x1fa43c48739012a 0x23c5d182570066 0x2ca4019c0430002 0x11622480448107)) (q (w 0x11c0e0824f1309 0x156c2e083e50b4a 0x11243de819904ee 0x2e2c490834f0596) (w 0x2c1406c82c30dda 0x1c0c27d808f0d22 0x1f0c11b87630a66 0x20c022883d08b6)))) (q (q (q (w 0x1cbc00083791746 0xce02180330f8a 0x128443e40438742 0x11e021898a808b) (w 0x101403888d502a5 0x251436f815b05ce 0x123c1328657051e 0x146426a87fd031a)) (q (w 0x21bc3768b7b138a 0x2e743aa81d10586 0x1a7458080a307ae 0x1c640198001011e) (w 0x20fa041c0470086 0x25608080330846 0x84c29740838106 0x1842478716812f))) (q (q (w 0xb9c0d8885306d2 0x56c161871911aa 0x2b6c10a865680c3 0x3640908679158a) (w 0x70c030876d05ae 0x46c08b81190f16 0x1c640ad813b0282 0x18616183d7046e)) (q (w 0xb7418085fd06fd 0x1b7a051c0d307fe 0x62c0c680a300c2 0x1a7458082c31366) (w 0x1ff40238001011e 0x1fd439c82370a6e 0x10c01980830a7e 0x422000c0951746))))) (q (q (q (q (w 0x205c2be80338ace 0x2021c5d30bae 0x8b42da4001962a 0x227c25340478466) (w 0x6271800080c3 0x17d2041c4d904f9 0x261c0e1409581ea 0x177c18a40a5913e)) (q (w 0x2ae27787d2814f 0x13bc3a240ad8eaa 0x2b205ac0010f32 0x22a2056c0b5073a) (w 0x1142d940b5924e 0x33437c40458c2e 0x37640781048173 0xdfa06fc5df1251))) (q (q (w 0x38e06f80e181ae 0x1f12081c3a10f2d 0x112c0564121872e 0xf341ec8ae8815b) (w 0x1ce41ce872a82af 0x6d407a8ad082b7 0x6fe404810482d7 0x74e1f880d30852)) (q (w 0x1fe20eac47b12b9 0xfbc45e41e795ae 0x1394228875283db 0x8464e1810a83ff) (w 0x144c10ac4910f01 0x31c327827d09aa 0x160c18081050596 0x2664325829f0bba)))) (q (q (q (w 0x7fe0ff823709ea 0x7fc111c4e50e7d 0x13ec37f882c83ff 0xa440ff8a52844b) (w 0x1d120ffc0ad09e6 0xade000826f89ca 0x53a16fc4e50d55 0x31c1f2827d1066)) (q (w 0x160c4278105084e 0x14c20a7c64b0c92 0x229c03589a10886 0x108c0a7828102c6) (w 0x192c2c18105018e 0x1924427842707ca 0xbc45488758829f 0xfbc16f814f0596))) (q (q (w 0x109c1ec83dd079a 0xa441da8509056e 0x192c324884f0bba 0x21220a7c4f309ea) (w 0xc042a882a18542 0x29143f8879105fa 0xbc416584d503da 0xaf42468516856f)) (q (w 0x5b413f42df970a 0x111c3c0416d82de 0x13944b6875285eb 0x85428b829f05ea) (w 0x145a10ac27d09aa 0xadc2a0848d1396 0x2e1410a82cb05e2 0x2d040ff8423029e)))))) (q (q (q (q (q (w 0x41c320882f0bba 0x5b4066810b009e 0x192c2c18105018e 0x2b4279829109ea) (w 0x41c27286ca820f 0x2b452980ad1682 0x1a12083c0ad0446 0x12ec28f414f89ca)) (q (w 0x2b4083814e83ff 0xbf45cc8300820f 0x1394056414f8c2e 0x8561cb8748815b) (w 0x41c00080ad0e8a 0x41e0b68b84815b 0x5b602c80bf0281 0x88e1e583d51549))) (q (q (w 0x249a15bc48f0869 0x2af43fe42fb875a 0x73e0e785cc860b 0xc5622b844d0fa5) (w 0xcde1e683d90cad 0xc5605684ef0629 0x15021b6c2130385 0xe743e243a788a6)) (q (w 0x418a88368763 0xede1cb87a2862b 0x721decac705fd 0x1b1200ec3cd07b2) (w 0xed41ee86b71176 0xf86119861687af 0x16ca1fcc3970e89 0xc0a1ffc2a3055e)))) (q (q (q (w 0x1e021f0c2fd07c2 0x2b618a80ad089a 0xa9e15382b50b65 0xbda15ac8151579) (w 0xbde27d8537081a 0x53c1f081cb15dd 0x53a18ac551029f 0x192a202c3ef01be)) (q (w 0x102e05684f5162e 0x27fc08c813d0859 0x466122823f0386 0x285a09ec81f0159) (w 0x77c181440d92a2 0x10b20efc2a904b6 0x104534443f8662 0x68e2d7859b0346))) (q (q (w 0x6ec21b87e903be 0x176c40a857b0b72 0x2abc16982cd0b02 0x4f42bc881704ea) (w 0x110e056840b01b2 0x269c13a87f10345 0x2abc16982cd01b2 0xb2c22181df081a)) (q (w 0x205c40a85db155e 0x15ec2bc85810b72 0x6ec06c8437027a 0xb54447413d815a) (w 0x102c09e88368347 0x41db413d8002 0x12a449384c4876f 0x9b430083ed07ce))))) (q (q (q (q (w 0x2aec1c1440d8c66 0x201423d840d0852 0x13ec3fa82370606 0x65c2ab85b50bbe) (w 0xb341698ae10ffa 0x2abc4d382750596 0x18e42ed861b1592 0x160c2dc8817102a)) (q (w 0x15ec2bc857f0b02 0x1ce41db87c5020a 0x10dc00087e90f46 0x448b419781b2) (w 0x2b422a8196876f 0x2d920cbc40b027a 0x1d642c085330bb6 0x8dc3a48477020a))) (q (q (w 0x36421b81670732 0x43a2840b0eaa 0x2b409e81970e46 0x4f632a86a0815b) (w 0x59e34284e50d39 0xf745b04197815a 0x65c000883a8817 0x13943e240ad815a)) (q (w 0x13445018444832f 0x1394360440d905e 0x11161cb81968887 0x71a224c09b0885) (w 0x12c18a425984b2 0x1e8a18ac093013e 0x4222844d89ca 0x6ac176840a888b)))) (q (q (q (w 0x6ae40a83ef081a 0x6ac0d981cd0815 0x103638c81ab87ba 0xc540a78b070211) (w 0x24c04f85d30af2 0x103448786de862b 0x1fd439c8315105e 0x13943b687e90f12)) (q (w 0x114404d808f0886 0x111405684590522 0xdf218ac001089a 0xe5c2a0440d860e) (w 0x422683150a36 0x110c29f81968887 0xf41fd4197862a 0x113e272876c8887))) (q (q (w 0xe9e28d8423074d 0xc1628d88150609 0x17dc30383170715 0x109c214804b0a8a) (w 0x15e43078109119e 0xfbc0008505060a 0x146c21185410972 0x73416f43058f12)) (q (w 0xf7438c810703a2 0x1ce418280c716d6 0x26c04784e50d82 0x108c2a08093013e) (w 0x11341d3844f0a36 0xc540cb83a70522 0x17c20cbc0ad0002 0x4ec0a08059022e)))))))))) (q (q (q (w 0x45e00083f880b3 0x49c45d413b832e 0x8dc3248999109e 0x1d4c22c872309ea) (w 0xb7e22f87808283 0x41c0f6848d0a21 0xdfc45d80c7076a 0x192440a882f109e)) (q (w 0xb7c14884f50c82 0x1cfc05686ab0282 0xfbc3aa89450d96 0x41e0cb813b0e92) (w 0xa4427a81ab0c81 0x1d14056808f08b2 0x1b2c39f86eb0002 0x4ec3a48755128a))) (w 0x83c107032e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,93702598165064096694992915),(2,911230263721344437425042890769),(3,1153061705090981983),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9335047913926496059420),(19,626453277218428270220366127266),(20,1333091880732368901),(21,1441203012210237461),(22,130868728892618215167950853),(24,98967322140813),(25,93702081588658444217532423),(26,738676660484841605),(33,11843201538727361036295),(34,1000293939306801620494588444716),(35,1842034377115516977),(44,36558070220434978329843901458767986772),(48,76471347307691621823561876),(51,8744265658176272465958),(57,113260906021007),(58,113260906135695),(64,626459623562386836869090541713),(65,1022421581367271574),(67,1878015339741216787),(68,1445785780098023472),(70,968373436358566035),(74,76773541770015293968515198),(75,9445881514501053227183),(78,508960090381336593),(80,1148555357825917087),(81,572004984653340697),(82,77380587498728999716487330),(83,1824013929413140486),(84,1139514621721690279),(85,136354743648309),(86,9335092931777203462164),(90,1062275868309898563590751469634),(92,423386195406520339),(110,3468379737509561810964),(111,122416357268346466149736454),(112,1540282755445891079),(113,122416357268346466149736473),(115,77075699505508196780597405),(120,9150553421901131186296),(126,963857191877664901),(129,136903425523796),(131,42540427928835113398682929271977459737),(134,572019281995743273),(135,9408911456363406147734),(139,1139534412863168564),(140,2821370976573828403831054920915020569378005137),(144,136353737015392),(154,792719856080396430),(155,995383488579510414),(156,436899747228540953),(158,115461787403787006149845016),(163,10551960978765486694414),(165,1612420065150820393),(166,1720444884026613847),(167,14906410433264648798261),(168,594283460661206683532781674650),(171,9335047913926496157736),(173,92367030485032),(178,163281168023574),(179,136351522684952),(180,131957302001805),(181,1040432129908023431),(182,66498779238544706290983045),(186,11363433064927097757716),(187,1333121018059104264),(190,10920927381589449711621),(191,10773348923201055662084),(192,10773348927599370608644),(199,8707894651362471116941),(200,1026915284316102788),(203,42041865976262375514958585908701863961),(205,10920936384940078211079),(206,1612350795918270511),(208,10846928735012546469894),(209,391846156621307929),(210,8782563164870349599983249622638623),(212,1585329197751640141),(219,153825244086824920865227695141825403731972),(220,1035923583082487942),(222,10330397380201695879190),(223,194065480204308),(225,102266259734690),(230,138003474981012),(231,311992928758686608703401328670),(233,3579060207449779937300),(234,9445872502353861836909),(236,41210692803472468118441934760533229716),(237,65893984233307466405912711),(239,1441321209106374676),(241,61147003104704680988997221355635703874),(243,5192923328737007283673455674515543),(246,945862056898437408332463218775),(250,1148544912465322129),(251,9408663734191356371094),(253,1540281106178498585),(255,14093884491596496093265),(260,1612464595371802671),(262,13503584176538181550119),(264,66522131365896),(266,117110068740148),(268,828762948898250902),(269,42540468506039465743199196474737180831),(273,9335065932723455115348),(274,1153061709319733421),(280,175925887344657),(288,5172640919436952374943939971743772),(291,5131994375935408803559223275454609),(297,5132068668962635871980456785469597),(298,7859137221553789517971),(300,96724986280379141312389128),(311,116560313131092),(325,572010484828921881),(326,788222854261104785),(336,14905446626656480796713),(339,14905446626656480772125),(346,1860056471602651158),(347,1139536614974398628),(350,1139514621251829917),(356,9408969982265559056532),(371,860288145685758111),(373,633902378470199082677146239135),(378,132506654769273),(379,77078356093389130666623135),(381,1010193228122421061514877747227),(383,175930383761439),(388,950348591616016516),(389,15436906723),(390,1459221260487196741),(391,32040223973969267557703684),(396,168797668150216573936684183442075429158916),(397,15053020595190753755202),(399,923326993851793540),(401,77078245444448234050519202),(402,932334193106534532),(404,4685981958111478120535),(405,986377388634980484),(406,66526762426390),(407,119860593524899),(411,9335169515514951745656),(419,196819494248527),(420,1139511872942481555),(421,14094852773211955454031),(422,1612482187558133839),(423,1153061709319626942),(434,140202431144086),(436,1130507972356915350),(438,860289795288826018),(469,9445872508950931800237),(472,123159597482080),(473,75566055071195379098968221),(475,1139547609955565655),(476,1010265462141191375150966882370),(478,69824827326495),(479,279245718563225617),(491,871586563781514671605471174684),(496,14906410433264648798268),(500,122408425186410819356295234),(506,1585320400517718047),(509,3763487110841554223108),(510,136354810757222),(511,1819512527667970077),(512,1616862092798517342),(514,465559449643821040805751047508206167695366),(516,1148557009375469775),(517,77380587633854580723564701),(518,188022797295683),(520,1139531116677685405),(527,1144037465621446814),(528,1148557009912176828),(534,1080994217999302828),(543,1080994217999040589),(545,3763487110841554247684),(546,1139547051609743413),(548,1116978473051824149),(550,136353669611573),(568,279808000370424893023302664236),(569,15089828501747556081668),(570,855784546662424726),(575,279807395833728110513388732462),(576,572008833883758614),(579,13429788191944442740780),(580,1148557009375502556),(585,1135039063399170237),(586,1148518522441425049),(589,9371774752393350267028),(594,119688342114800850189107244),(603,1080995317645164718),(607,12987016794579311231025),(612,104465954168995),(613,9408979020804653506722),(619,124809335447700),(635,1193512179262144556),(641,77075810226508334890238102),(670,1139527816062607517),(674,1751936540138848260),(676,1769950938648330244),(677,1787965337157812228),(679,1751958533056086060),(680,1823994134176776196),(681,1842008532686258180),(682,6789226077373397647508),(683,1148557009375518910),(686,1769972931565568044),(687,1445717610041311280),(688,227052842434582),(691,11437373169105750794247),(692,3350793),(694,3350797),(695,14352044320389790793794),(696,1144031963700273247),(697,1585336894333083677),(698,959367338091946117),(702,3449113),(704,3514649),(705,3547417),(706,3318043),(707,3416349),(708,3547421),(709,3383583),(710,2547999),(711,3547423),(713,3252517),(715,3350821),(716,3186983),(719,3350823),(721,2892073),(722,3481897),(724,3547433),(725,12876304794493026664514),(726,14942340130748496445506),(727,1783483730447679532),(728,32040297760945562395926534),(730,1842030525603495980),(732,3416373),(735,77078356169959117942071416),(738,3547447),(739,307041168527758110209454997532),(743,3350847),(744,269899643983874462136911577092),(750,3547457),(752,3219781),(753,69824827228191),(754,14942367147398458343440),(755,756685010740740136),(757,68915523942520203527618660),(758,436899746759016496),(759,14610298737421724516418),(760,954843394345042004),(761,1134987379439861884),(764,1080983771162443888),(765,3416405),(767,1724948482781536326),(768,1491011),(769,1148555905367113890),(772,20605184100368234344513846969725632540),(773,175925887311889),(774,963850593599782998),(776,2892061),(779,1819524075560099884),(784,176478999076902),(789,307042076661112988414421516332),(791,136355616063590),(795,4169459615997909925926),(796,3481969),(797,136903425654868),(799,8264965591174996852832),(801,3449209),(802,25300549680),(806,810728206269186100),(808,3121473),(809,851279847053607069),(811,1117012568181407864),(812,13577312605485356417069),(817,725163654659670032),(818,631425893485965129097560735903),(831,14942159953224739758086),(836,9445872497405589946516),(844,436900847075950640),(850,1153060607123431581),(856,170430141227039),(867,594282856124500891624589729940),(882,1148557009174143198),(884,11437445244293988294681),(888,1540278906014343187),(891,210015244632123),(892,423386195406536724),(894,1026940575633997924),(896,1148557008368713906),(898,9445872508950931742893),(900,1540282755445891091),(901,1396163716931960851),(902,1148557009912447198),(904,77380587633869427754893516),(909,4685981958111478136912),(911,846777347407683732),(916,8120680508),(922,207266465431607),(929,15302557817),(936,1540282755446349903),(941,1585320401323089951),(948,1860056472676524126),(954,193520556818509),(956,138553766936697),(958,16913301625),(960,15302295673),(963,34156139337704901708029969),(965,1116972980930379896),(967,193528878342238),(969,21476384816),(975,1657386792527724585),(984,1697926886091186270),(992,1002816059063685925770140729350),(997,4503148070054836992469201363058833),(999,2292174757820739162940200808988716),(1004,1612389283255345259),(1011,119989097627488584571437060),(1013,196819494101039),(1015,13577312588992682000429),(1017,732917933985686871804041568292),(1024,314470321470415540720478142508),(1025,1540287703919812687),(1026,626473226892776360600414953525),(1027,402911936794586905668454704529741002719236),(1028,2892057),(1029,1139536614974202029),(1030,1153061709319749822),(1032,3579060201952221798408),(1033,12618009843414641926169),(1034,3383639),(1035,3383607),(1036,279253415144636436),(1037,14905541226988338389021),(1038,3416445),(1039,1261055728110739476),(1040,63473212927221098099327446318045315116),(1041,1657456070417588272),(1042,631425893485978639896442847391),(1043,262470492037476332793191841836),(1046,1153061709319864540),(1047,3383679),(1049,981885336094474395),(1050,8744711522236567945300),(1051,98964100251700),(1052,8053751832),(1056,2629929),(1057,1148557009375428796),(1058,436900847076171798),(1059,572017632325910620),(1061,9408668240540568117398),(1063,3514721),(1064,1148557008301703358),(1066,1153061709319864508),(1067,210015244501047),(1068,4685936918815998140441),(1069,1148557008301686972),(1070,30239791300639),(1071,689132662241525788),(1072,7464798320405253933127126395519024),(1073,9445872513899069612189),(1074,77078356138428422857965727),(1075,226505905651792),(1076,119996218156275477900419097),(1078,959370087072440467),(1080,21476401200),(1081,9445872508949925167261),(1082,10268639318),(1084,7010591510958125162646),(1085,1148522920622260386),(1086,572017632124321840),(1087,1121499673590669445),(1088,120960574709908),(1089,69219120699700039325655188),(1090,14647012062339038109700),(1091,3383655),(1092,950360688727212182),(1093,572019281995743280),(1094,101166009729078),(1095,391847256468676633),(1096,421967749342159459622661945971799740268548),(1097,235851553103942),(1098,9445881522749269713084),(1099,1012738319093439244299231444996),(1100,227055460081734),(1101,1153061709319880926),(1102,8449437548707872874653),(1103,1139514621721690274),(1104,3449129),(1105,3023145),(1106,125358553669716),(1109,138004548853924),(1110,885524789128048197636),(1111,1540300898059345990),(1113,1867862),(1114,572010485298987070),(1115,175930383720496),(1116,3514711),(1120,1612349146650828841),(1122,19948751844240868136501252),(1123,436900847075967036),(1125,725166955677581328),(1126,1585329197751713809),(1127,1261030437330010129),(1128,153941761531924),(1129,846777897297813668),(1130,9150409306713055330424),(1131,1148555359906676799),(1132,633902378470199081027878797471),(1133,4169450602750603296816),(1134,138553766936661),(1137,1396163716931960863),(1138,828761849185280148),(1139,1121499673590669476),(1141,1121500773102297238),(1142,163279154626568),(1144,1261038134985170951),(1145,2629913),(1146,270242367599198228),(1147,279249566853939220),(1149,1153061709319880894),(1150,6715326459403781218327),(1151,9408965508355497320607),(1152,4169428084752130891798),(1153,9371909852130196578344),(1154,1126024165952250003),(1156,436899746759032880),(1157,127008760971375),(1158,66499000599473590939918484),(1159,210015244443679),(1160,116560447381558),(1161,1657454962584436784),(1162,123159530414176),(1164,175930249445405),(1166,792729752423358609),(1167,1720444884228038750),(1168,1008926177124515936),(1170,1720444883154198590),(1171,123314603042287727034376258),(1173,8523224525002509770911),(1174,9408979020804250853535),(1175,75564874335441879278280861),(1176,16913170553),(1177,262470492037476332790507159556),(1178,8855473099851636269140),(1179,1022420481855627428),(1181,792721506018926727),(1183,1135011021691650204),(1184,8449437547608159715461),(1186,69824827088921),(1187,626473526762809314453939830934),(1188,13577375657532561612848),(1189,1148555358832672879),(1190,131951059410985),(1191,77075810226509984157679766),(1193,1071978770997698705),(1194,633902378470018916152197423266),(1195,954848893111279751),(1196,14906410421716219519017),(1197,77380661380303427791585442),(1199,77078356138423475190014114),(1201,64079746868077093224218708),(1202,1139540462862303411),(1203,1261023840260128773),(1204,1585320401255964703),(1205,3800421130838347137049),(1206,175929444237353),(1207,136354744402004),(1208,77077249176143168443449368),(1210,572010485097603134),(1211,1396149973036507155),(1212,824258249356419222),(1214,49187399125023567013976758931119480838),(1216,626455392838612595821153370271),(1217,77078171589914098054824056),(1221,136354743648341),(1222,16644866260),(1223,1657386792661942313),(1224,15301812310),(1226,119687567288493311217205314),(1227,1612358493171146822),(1228,8120664112),(1229,136353871233108),(1230,16644866134),(1231,981897982156111924),(1232,1144034165945630846),(1233,792721505884708997),(1234,990909030104211589),(1235,170432825581590),(1236,69825297104944),(1237,138553767657556),(1238,74959894786179616807723128),(1239,136354743689336),(1240,1720444882952527919),(1241,74960337607122626161082516),(1242,277330608654923736974124138512),(1243,72539681652918763341316112),(1244,1148557009375576286),(1245,9445881522747390484639),(1246,1148557009375445182),(1247,1139542110049312935),(1248,1261054627659587589),(1250,77380587498732848476881044),(1251,210015244607582),(1252,210015244501051),(1254,1720568580225638479),(1255,175930249535519),(1256,68916630846242718391238756),(1257,981902380337037398),(1258,10920688686960572833809),(1259,1265537886321950728),(1260,1771072098453726330888),(1261,12684566576),(1262,7932955736241568268447),(1263,175925082054687),(1264,14610298719827592069161),(1266,66522131382292),(1267,9408663735840623812758),(1268,76471568700152851159310493),(1269,10920936392637465042952),(1270,626472621138346745410595561624),(1271,1148557009375109293),(1272,633901773896662832675353378978),(1273,572008833883791389),(1274,1860034478551121945),(1275,623976489818163862212545265694),(1276,7859159753297432559769),(1277,1589840494832894014),(1279,76473265944715673285705885),(1280,176475777458198),(1284,64382089111547529435299997),(1285,2941239),(1286,207262103035942),(1287,8228216247351033626654),(1288,1148557009912430780),(1289,1771072099553237975048),(1290,10920688686960707051537),(1291,1148557009912316094),(1293,1585335794821480477),(1294,103366442524835),(1295,154487894032464),(1296,49872359509706200636923921),(1297,959366236432547868),(1298,3763500621640436334596),(1299,1010265461698437987236408148034),(1300,1026900988382969981),(1301,77380661420845722727334094),(1302,93695846661227923003334678),(1303,125358553669732),(1305,9445881522748665798861),(1306,9445881521099398045855),(1308,77380587633858430155210914),(1309,8412548563055132721192),(1310,572017632325533727),(1311,423368603623178265),(1312,170431214968879),(1313,1396172513024851975),(1315,631405037375556281070769217698),(1316,1657386792527863825),(1317,508966138031079441),(1318,14093884491596093464607),(1319,4169459609949858037808),(1320,120960977641620),(1321,98967321780264),(1322,1585320400987488287),(1323,227055460081686),(1324,1540282755446136851),(1325,10810269458237556883522),(1326,10478448742390829391892),(1327,227054990180374),(1328,572017632728301606),(1329,8449437547608159789189),(1330,563003285842878486),(1331,1139511323186667673),(1332,1540278906014588953),(1333,8120680496),(1334,175925551824927),(1335,12544222866020157857817),(1337,9445881516150320652447),(1339,436899747228737567),(1340,262470492037476332793527459884),(1341,1148557009174118590),(1342,6004316229888901275515296751599620),(1343,9445881521099398504670),(1344,9445881516149314142367),(1345,9335178530960543547549),(1346,1697904892972556313),(1347,14647165178680061501444),(1348,175926021529617),(1349,226503422304287),(1350,999917328870400135),(1351,238052790689814),(1352,175926021627933),(1353,1153060607593439420),(1355,3375225),(1356,9445818464107209679023),(1357,4685968444013859700798),(1358,923334691372900497),(1359,1148557009039925461),(1360,1040432131384615062),(1361,1540284404713676831),(1362,981901280825409620),(1363,2535563670948496279326199804018734),(1364,1261030437329993745),(1365,981897982155882520),(1366,77380661434355418943291554),(1367,1396163717401862169),(1368,1860034479021023257),(1369,1540287703248461831),(1370,7010591510957722427527),(1372,131957436235919),(1374,1540300898059345942),(1375,202317723689001),(1376,495452587550883862),(1377,950360688592978068),(1378,1139536613564719249),(1383,1116994424628510761),(1384,747684959385428103),(1386,1783483730783207455),(1390,10920936388789107236900),(1391,67706782689426603701436470),(1392,1819512527802261548),(1393,631425893006340754539971584148),(1394,101167217795220),(1396,981897982156013608),(1397,633902378470176560832933511326),(1398,1148522919883980959),(1399,1819512527668027438),(1401,9445872513899338105005),(1402,42041906563379013144303608042341171345),(1407,1657394489444892719),(1408,9150287705672744869909),(1409,9150296695278270144599),(1414,1148555356684542047),(1415,77076068480927015890100386),(1420,9408956492908697215096),(1422,77380587539282836839481501),(1423,3023169),(1424,9297983259302731743356),(1427,77078356138405333248000157),(1429,138550545391668),(1431,175929444253743),(1434,2150158273491163044391430960373764),(1435,5172633491494854327299237135769750),(1437,1585329197751697425),(1438,262463237929012188374643032068),(1439,6752310067929776644246),(1440,436896994691325972),(1442,262474421489161483201370275844),(1443,13577312605487772336145),(1444,175929444253713),(1445,932341890627657873),(1446,508960090515554321),(1448,9445881522747994398879),(1449,11327897825714056946699801665292157669775748677636),(1450,348491518001423304749551679944863062933661),(1453,1261055726500126740),(1463,9445872513898667016349),(1464,9408699760789754757279),(1469,1148557008301424797),(1470,633902378470208070085325897885),(1471,633902378470208066786254225570),(1475,262463237855265752722788368388),(1476,633902378470248610728309416048),(1480,1261030437330010119),(1483,8523220018653901873302),(1485,1265559328208117785),(1488,32040297639329678275895302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150209dc0d71721 0x41c0cb851b022e 0x41e0cb875505ea 0xf7427e83610765) (w 0x409087a28283 0x269c2e188b9157a 0x2af20cbc0d909ca 0x22e410a81ab81b2)) (q (w 0x1d1406c82730b86 0x41c0cb82d70002 0x16942ed8258820f 0x65e084857f0b02) (w 0x41a10ac307115d 0x2dbc552410788aa 0xabc151804484b3 0x1ff2022c3e1046e))) (q (q (w 0x102a16fc10709ca 0x244a17ac4fb16a2 0x2dfc2054305841e 0xc5627d83dd044a) (w 0x110a18bcb2710e5 0xe2e1bf838107da 0xbc41ee888104f9 0x1c942b388c4874f)) (q (w 0x36447e43b38c02 0x5643c3867887f3 0x1f4c23d86c702f6 0x24ac15e82531506) (w 0xf7427d837709b6 0x116439c87f50e32 0x2bbc025855082f7 0xc04181810905b2)))) (q (q (q (w 0x65a221c5dd0b06 0x29541ab83fb0096 0x110c302861b1026 0x8dc0bd86df01a6) (w 0x10dc22c82910e72 0x1fa4049809f011e 0x112427287f50f12 0x5ee22282df015a)) (q (w 0xc0c47882d3170d 0xb7e2ee85830602 0x18140cb84370715 0x116439c823705be) (w 0x1e243f48093013e 0x5ec3b680d90fea 0x5ee22280ad09ca 0x10a43ba803d16a5))) (q (q (w 0x204c0fd875b0212 0x11320cbc0d307e2 0x2a2a0bdc00102f6 0x1db436f8ab1053e) (w 0xc5417a82cb0a2a 0x13ec29a855707ba 0x139438c87fd0d82 0x5ec056809b020e)) (q (w 0xe740bdc001089a 0x12c420d870c85bf 0xc74190841c85eb 0xaf42108258862b) (w 0x13ec37d8b5105ea 0x12343d042598a66 0x2bac30d887b034a 0xed41e887990eb6))))) (q (q (q (q (w 0x2df4508851516aa 0x115c39581030846 0x1e7421b837904da 0x1b4429984fb0df6) (w 0x2b404d86b304b2 0x40bd81070f4e 0xa7c0d141a585be 0x213c0cb41a396f6)) (q (w 0x1b4217ac5811172 0x28921c5c0010d62 0x4244098429007a 0x170c2c088b9109e) (w 0x68c3cb83f10716 0x1b4406981a50ebe 0xb7c3d386b304b2 0x26c08384370002))) (q (q (w 0x5ec0568093013e 0x68e1e982f682f7 0xf94261849711fd 0x49c28b842708f6) (w 0x26644278639053e 0x13d411b86490c8e 0x2b427d84590e46 0x68c3a4892d0ea6)) (q (w 0x1d6400087450dd6 0x68e0bd8755020e 0x267c258841b11fd 0x1d140d183cd07b2) (w 0x5ec3ac84fb0002 0x19fc57041a3820e 0x160c157830111e2 0x8dc32589990bba)))) (q (q (q (w 0x1d3c22c872309ea 0x68c39f80ad0e82 0x68e0bd87530eaa 0x104c20d83d9133d) (w 0x155c53f8a351472 0x69627d86eb0a6a 0x1934335815902d9 0x3bc07a829f119e)) (q (w 0xe9c4cc8583018e 0x13d414882370c96 0x2b404784590e46 0x1aac3aa83dd0ea6) (w 0x41c3ac81a50346 0x9660bd80010e8a 0x19ac0ac844b15e9 0x26642c1829f119e))) (q (q (w 0x1c8c27a82370c96 0x96439f80d908b2 0x1d4c0d186ab07ba 0x1d14056808f034a) (w 0x41c3ac84fb0002 0x45a0d1c17b0eaa 0xa417a411782f6 0x8dc32586490b52)) (q (w 0x1d3c282872309ea 0x2b422c87530e82 0x1b2c08b87490eaa 0x4e2056c17b0346) (w 0x223c39f41a5876a 0x89428a8aad053e 0x12ac29a84fb0dd6 0x1d6405685570596)))))) (q (q (q (q (q (w 0x1d240d2810702f6 0x5ec0d186cb022e 0x5ec0008745073a 0x41e0ac8246815b) (w 0x20e208bc0ad02cd 0x408b816789e6 0xf1441340ad815a 0x8dc11d8668822f)) (q (w 0x69648585248347 0x1c02123c4db04f5 0x89418582c70536 0x9661e683610912) (w 0x1372163c8170d61 0x5bc0b8832f06c2 0x155c12c8aea82df 0xf3425785150816))) (q (q (w 0x5c627d8aeb11f6 0x2aaa042c085147d 0x282c4604259879a 0x1c34165849704ee) (w 0x29fa13bc199142e 0x13943ac42df8806 0xbde27087ba85eb 0x1f5a197c41b14e5)) (q (w 0x13943a4438b89c2 0xf341ec8920874f 0x110e0cc896a883b 0x2552222c4e10fa1) (w 0x2e6c5ad4449850a 0x1c14052444d85aa 0x2a041978b70889f 0x114e20986fc88a3)))) (q (q (q (w 0x10aa22bc3ff12b1 0x8a41804465878a 0x115e22b82d308ef 0x13ec540832f0435) (w 0x26643f583fe8437 0x209c1578230865f 0x1992118c9cd136a 0x114e383821b08a6)) (q (w 0x114c36b82c71515 0xa7c2578aad0eca 0x27bc3838843089e 0x1b5c53b876488a7) (w 0x1bf4256821b155a 0x27bc22983b5079a 0x1c1c51984e50e96 0x15cc118447989c2))) (q (q (w 0x177442784290eea 0x20bc4e4864b0c92 0x80c27a823187de 0x1c1c3e6844f152e) (w 0x12e435286b90efe 0x13d2250c4e50e96 0x109c251c6130c86 0x1f5c1f784a1076a)) (q (w 0x1f0223cc4e108f2 0x11da250c67f0172 0x11e417b447785b6 0x90c0e1447988ba) (w 0x129e04c83188487 0x1d4a254c4b50a5d 0x13e611b84bb89ca 0x26fc03e814903ed))))) (q (q (q (q (w 0x93455689bb00d2 0x2b8416787250d92 0x1c442d68827067e 0xd5c27d882d0776) (w 0x1aa444f82330346 0x1b9c39987370e7a 0x1a9410382270e4e 0x8dc222407d8582)) (q (w 0x10a43ba807d0293 0xbf4324884f084e 0x13d432585dd0606 0x1f623c829f0f02) (w 0x1c44392833114f1 0x1b2411984fb1376 0x1c9c39987370e7a 0xfb41f383f10292))) (q (q (w 0xc0c17e807d07ca 0x11e427a864b0bba 0xb34392407d853e 0x8cc1ac89bb104e) (w 0x1ccc39b873d0d92 0x227a0a4c2070e4e 0x1c543fc85f90952 0xf9c0a4823709f2)) (q (w 0x10ac16583e507da 0x177418182fd084e 0x213c3ad829f0c96 0xd3a0d1c4f50c92) (w 0xf640d142078596 0x11e403e83b5079a 0x12f40a685ac80fb 0x11140d1c30307c2)))) (q (q (q (w 0x17742148775139a 0x854324884f0c96 0x20bc1f789c7102a 0x1f4254c4f50c82) (w 0x1cc203ec479053e 0x13ec1c544f989c2 0x109c1da84fd8a2a 0x144627a8649109e)) (q (w 0x209c28fc20f0985 0x13843bf853b8c56 0x18e455f8505055e 0xa4c11b84f50c8e) (w 0x14fe1ac83e707da 0x1b1442a88230a5d 0xed41ee842b0a7e 0xb2c28883e509fa))) (q (q (w 0x111411b89990602 0x1924427864b0bba 0x13e427a86470c72 0x1142b985ac89fb) (w 0x16744be40458eea 0xfc20280df0b8e 0x11406fc8af06fe 0x215c17c8445123e)) (q (w 0x11dc21489cd0a46 0x16a42ee85050952 0x13e4324884f0c96 0x27244e38815042a) (w 0x190441784fd07de 0x1f623c807d09ea 0x23c1cf8b410d41 0xed428a84d306ee))))))) (q (q (q (q (q (q (w 0x65a17cc3f1084e 0x17e20cbcb410132 0xf341ec88c7040e 0x6f41814207876a) (w 0x19042ee85830ac2 0x6f627a80d90c96 0x2e24575826114a1 0x6f43b5887b12aa)) (q (w 0x894416848f0976 0x1a6c39b871506f2 0x1f414f87f9073e 0xa7c3fc820708f2) (w 0x66456041bd88f2 0x2d4429787dd092e 0x36425d889f05e6 0xfc40f386dd0ed6))) (q (q (w 0xe7c34d81bd07ca 0x11e439b87150ff2 0x15cc4e685ac837b 0x1924417884f0eea) (w 0x13d411786170c82 0x79e1f789990e52 0x13943a986a50d7e 0x1cdc3f28785053e)) (q (w 0x19fa0dec479037a 0x158440f83830082 0x192c3208583102a 0x1ca427a823315c2) (w 0x2ba2103c0d91332 0x104c1da84d7056e 0x2034130825f0d92 0x25542138197069e)))) (q (q (q (w 0x1c942c18815109e 0xb2c32586410c92 0x1aa439484f5040e 0xa7c2828a530d4a) (w 0x1a0c39986e70e4e 0x209c4278464832f 0x8cc0a482cd0c92 0x80c4cc872909ea)) (q (w 0x294c352889f0d52 0xfc436489bb0e4a 0x65c1f283ed07ce 0x1b9c399873d073e) (w 0xa7c03e84790e4e 0x8dc4cc4149837a 0x1f3a103ca53032f 0x272421485730466))) (q (q (w 0x1774417884f0606 0x13d432586410c92 0x1a9444f86a90406 0x1ccc0a483ef040e) (w 0xa7c0cb87270dce 0x23643a94149837a 0x109c36e83e509ca 0x13d4324884f0eb6)) (q (w 0x13ec28a83b50e2a 0x25e425d41bd8ff2 0x1dac48786dd01d2 0x13d4320882f10ae) (w 0xa440f640e987de 0x2af435f80c70d4a 0x70c3b580e90462 0x145424884ff10ae))))) (q (q (q (q (w 0x11dc21383b50a32 0x1c543f2878509e6 0x5240de83ef0e6e 0x192c2ee847900fa) (w 0x213c320882f102a 0x25a074c4f50c92 0xeca04bc24b042e 0x207c08480990122)) (q (w 0x1fc0ae868301b2 0x1ac4dd8725012e 0x1d6c35486c90836 0xed41ee81570cd2) (w 0x215428a80050922 0x160c2e2873d09f6 0x18e4324884f0c96 0x109a04bc4f50c8e))) (q (q (w 0x11ec1da84c3000e 0x1e27d88550a2a 0xfb41f383590a75 0x55e1da84270856) (w 0x130c40f820f039d 0x1464344847b011e 0x10bc28282af02ae 0x1e441498abf0b06)) (q (w 0x65c17c839f0d42 0x177418082cb000e 0x191c31c82370c96 0x55e27a8649109e) (w 0x55c36286a505e9 0x177418082cb000e 0x8dc324884f0c96 0x25c27a86470c72)))) (q (q (q (w 0x3a40a4807d08f2 0x1aa407183fe800f 0x68c57f86a5123e 0xd5c0ff87230d06) (w 0x1dd421484e5073e 0x192c2ee87330e4e 0x18e4320882f102a 0x13d4324884f0c8e)) (q (w 0x252406f407d87de 0xb5c1ab81ff008a 0x65c23b89a90852 0x16a42ee82370a0a) (w 0x18e4324884f0c96 0x272440a82150c8e 0x13d4320882f138e 0x3a4003807d07de))) (q (q (w 0xe9a03ec2f7000f 0x276a04bc6b70d4a 0x1c3e1872f046e 0x940c040df88f2) (w 0x27ac2d781c10b26 0x14aa071c49d0332 0x18e4261849710e2 0x13ec32586470bba)) (q (w 0x1f0c39784f5046e 0x1f2442a847b08f2 0x29aa074c00701be 0x2b7a0a4c2d7046e) (w 0x38425040bb8176 0xc0c26183ff0a3a 0x205431c830108ee 0x190432385dd0b06)))))) (q (q (q (q (q (w 0x2ec34884f50c96 0x1efc3bd847b0292 0xb5c32240e1846e 0x16a43f9415789ea) (w 0x1b5432582e70c7e 0x2ec348894509ea 0x62c0c681570ec6 0x134426a843502e6)) (q (w 0x13943a480e10a26 0x8dc07480df0e06 0x1c39784790f86 0x1e003809700fa) (w 0xc0c17e823315c1 0x266440d830080fb 0xffc1828516812f 0x2ee4cc8301053e))) (q (q (w 0x26408580210251 0x2182010c5890b06 0x2ec14f85ad06b2 0x8402b40df9332) (w 0x1192070c297025a 0x24ec2f340e986b2 0x2b42094c1591346 0x7cc2f3824b0362)) (q (w 0x266414f8a8302da 0x1c9412a8129044e 0x1b2406380d902b2 0xd5c30481fb06fe) (w 0x14143ba84270852 0xf7439987270002 0x150427d87370d52 0x4a6211800709e6)))) (q (q (q (w 0x4b61ee80c115c5 0x2a0a0abc5ab0791 0x11ca0aec3dd0d8e 0x13c4b3416d809e) (w 0x6f641789cc8347 0x7ce324884f0c82 0x1f920ffc9c70fe1 0x11cc1c04207957e)) (q (w 0xade11a89d484ab 0xf7406082c303b1 0x11dc2b9882083b3 0xabc2ee882f109e) (w 0x192c320864903e6 0x79e1f784f503ce 0x10a44e683450bfd 0x20bc1a541f387de))) (q (q (w 0xfbc0f9860f102a 0x5cc15b867283e7 0xb0c0ec89b302b2 0x16a4272874b0182) (w 0x1b5c27984f50c96 0x1a4c0f386b9128a 0x1c29a87d7073e 0x13e43e6877f0846)) (q (w 0x8bc18141d989c2 0x128c3ba41e7855e 0x14d43eb83ef03b2 0x7662708423000e) (w 0x17741da83bb01bd 0x18e4324884f0c96 0x14ea06fc4f50c8e 0xd5c06f842707ce))))) (q (q (q (q (w 0xa7c15782a310c2 0x1f3428281970602 0x13cc2a084fb0efe 0x1f4411b8423000e) (w 0x192c2ee84f909c2 0x191c31c8649109e 0x57215bc1d909ea 0x157205bc0b702be)) (q (w 0x4b42e5874b0552 0x1b5c06c815905ca 0x109c0ab81fb06fe 0x1dfc3e680010a0a) (w 0x57e14986b90a36 0x2bbc0ac812d0e95 0xf9c1f885ad0dae 0x83c05b869302be))) (q (q (w 0x2a0c1ab847b0986 0x65c180829f10c2 0x177411b877f0f9a 0x19cc32088150c96) (w 0x1f443238639000a 0x13ec27a8649109e 0x150427c82b70d72 0x764211800709e6)) (q (w 0xce421540b789c2 0x18e405b83590f3e 0x13d43248647109e 0x13e427081d90fa2) (w 0x12c44b83fa816f 0xe0408281090122 0x68c320881508e6 0xc6c0afc64b0b06)))) (q (q (q (w 0x1fc10b895283b3 0x160c082808f020e 0x109a15bc06b0c96 0x147a179c3e70776) (w 0xa8c2da82f58c56 0x249c1ab8301055e 0x192c2ee8237032e 0x1dd421486470c72)) (q (w 0xbe627a8649109e 0xbd615782f507fd 0xc6c4db8473119d 0x68c3a8834b8fca) (w 0x192c2c187370d36 0x10343ba842905e6 0x19244278641102a 0xe7c05b845d09ea))) (q (q (w 0x1f943c281d8874f 0x10cc4d941d989ea 0x17e4050889f0a2e 0x13941bb875306c2) (w 0x2dc1bd8105011e 0xfc436e869b0e2a 0x1c279854109f6 0x64c4f343b38846)) (q (w 0x125c27284410ea6 0xe043b580c711fe 0x221c40a83b314d2 0xfc436e83e50c82) (w 0x160c279854109f6 0x1a6c0ec83310c96 0xe7c05b845d0e6e 0xe9c1f68423000e)))))))) (q (q (q (q (q (q (q (w 0x13d4324884f05e6 0xf2612687008767 0x26cc3b5836f0862 0x139433f875308ae) (w 0xdec1898105011e 0x150405b85830bba 0x1f9439b878509e6 0x108c003850d0d36)) (q (w 0x55441981f686f7 0x297c22080c70326 0x1dac17888ff092e 0x17e4035837b0886) (w 0x221c32583b3079a 0x1b741f281250c82 0x13cc2a084fb07e2 0x10ac1ad86770662))) (q (q (w 0x1cdc34d81d9078a 0x192442782f307da 0xe7c1d384f508ba 0x7662118007016e) (w 0x11740ec844b0fb9 0xf418c41d9816e 0x11cc08281090706 0x209c39482970042)) (q (w 0x2ec116823307fe 0x1ccc34189270b5a 0x192c2c185dd0a0a 0x3a417986470c72) (w 0xed43208815081a 0x213c2148357084e 0xbe2010c4f50c92 0x14142068021040e)))) (q (q (q (w 0x191c31c8641102a 0x13d4324884f05e6 0x1f439240218972 0x125c11688ff07fe) (w 0x141421581e301be 0x191c31c864b0bba 0x1c9c39985ad09f6 0x13d4324884f01d2)) (q (w 0x209c0708728807b 0x1624116823307fe 0x15bc2b585ad0c96 0x13d4324884f01d2) (w 0x266417a83008177 0x16b401e84250176 0x1c9c39986830d92 0x3a432585dd0a0a))) (q (q (w 0x192442784fb000a 0xf9427a86470c72 0x10ec2258782807b 0x180436788ff092e) (w 0xabc151853b060e 0x81c11b81970602 0xf941f683f1007a 0x3a42a084fb0042)) (q (w 0x141417981d90972 0x10bc211800709e6 0x221c32585dd016e 0x18e4324884f0c82) (w 0x861cf84f50c8e 0xf605b845d0e6d 0x17c14f894d0605 0x17e424783411506))))) (q (q (q (q (w 0x3643b582530142 0xea40fd837f0dba 0x1a6c27d87510c12 0x150435f87150fca) (w 0x4282803d08ba 0x2dc211800709e6 0x841cf864b0bba 0x190440a840d0eea)) (q (w 0x213c2148427076a 0x19a201ec4f50c92 0x190440a86830252 0xd7425c8021073e) (w 0x19244278429007a 0x13dc029405f89ea 0x7140e0802503ca 0x14e22586950872))) (q (q (w 0x79402780290059 0x15742a4830d03d2 0x36417285cb0bc2 0x83c02981fb019a) (w 0xdf423d803f0986 0xa7c149851706fe 0x2afc0cb83010c12 0x146c27d805f046e)) (q (w 0x12e41ae83570a82 0x1dd420683b5007a 0x428284270852 0x10bc211800709e6) (w 0x192c2d485dd016e 0x19244278641102a 0xe7c27a86470c72 0xbc4392402d8042)))) (q (q (q (w 0xadc06380d902a6 0x13d45628ae900d6 0xf940a083dd0dce 0x1cdc002866902b2) (w 0x1aa436484fb0a6a 0x1c1bc86831206 0x192442780b70846 0xe7c27a86470c72)) (q (w 0xf601683f10042 0xd2c11a80291551 0x55c2fb842b06be 0xfe3f287850ade) (w 0x233c33b8159056d 0x14e38a864b0b06 0x3643b580a104a5 0xfc19885f900a6))) (q (q (w 0x1b7427d83dd0282 0x150435f87150d36 0x13cc000850508ba 0x192c2d485830846) (w 0xf9427a8649109e 0xfe1f883e707da 0x70426181990419 0x7ac2e7863105ca)) (q (w 0x249c2d681cb03ca 0x14e1ac82930a76 0x2a0c06384910f95 0x1b3c33788cb0702) (w 0xc1c30086f50d5e 0x13ec430800500a6 0x65c2a08301053e 0xfc25c8237157e)))))) (q (q (q (q (q (w 0xfb41f383f1007a 0x8401683e507de 0x1c2798505073e 0x177405b842f0846) (w 0x190440a864b0b52 0x191c31c8649109e 0x5c184402189ea 0x109c1dd8926805b)) (q (w 0x1cd427a403d8852 0xffc1698b2e807f 0x17e2d6805380fa 0x1f205bc0db0fcd) (w 0x13843b240db87fe 0x4a6074805e81c3 0x72e260833902ad 0x76604f80930aa5))) (q (q (w 0xe0c1a283bb0631 0x7a621484270eea 0x7a44ca835b08c9 0x152c2a4856500aa) (w 0x25c20f4c0230122 0x14d451986650436 0xbcc09442078d02 0xa5e1368601041b)) (q (w 0xb0c0ac888315c5 0xa5c33d82e58182 0x1a6c1ae83570cc2 0x10a421383b5040e) (w 0x213c32585dd0042 0xb1c33e86970c92 0xe7c34284f50c82 0x86c12c420789ca)))) (q (q (q (w 0x1a0429a8a330cca 0x19ec1ee82e48437 0x1a6c00282970cc2 0x81c1f283ed0436) (w 0x8434b867d0d0a 0xb1c32585dd09f6 0x18e4324884f0c82 0x13941cf84f50c8e)) (q (w 0x49c03b8998840f 0x10a42138009118a 0x2054136860114b2 0x13d4324884f0c82) (w 0x13843e640778046 0x14140f487e508be 0x190440a80210376 0x160c0848649109e))) (q (q (w 0x1a9210dc4f50c96 0x1b2c36e86a30a6a 0x1bac20586aa84b3 0x1a9400e8240852f) (w 0x14d45398a81052e 0x220c222401d89f6 0x1d4c35f83dd0586 0x25dc1658259003a)) (q (w 0xb1c300821b0012 0x1dc1f28023011e 0x42432085c50ace 0x13d43258583020a) (w 0x9b4272820701b2 0x7600080210376 0x86e01180911189 0x1574493823310c1))))) (q (q (q (q (w 0xb0c02a85650ad2 0x6ec36586db0d46 0xadc040899e8483 0x19ac1ee814102b2) (w 0x10aa040c6eb0d56 0x18e4324884f0396 0x252c0db81418c8e 0x8cc26341b78d7a)) (q (w 0xc2ae89270872 0x15a40ac85990cea 0x1540ae85650ac6 0x6dc1ee82c31106) (w 0xb2c16682410102 0x1c2c4bb83810416 0x12e4002821b0012 0xf941f683e7003a))) (q (q (w 0x23c2b3802300ee 0x81c06c81050212 0x840dd80010a0a 0x160c2e284fb0c02) (w 0x190416388150c96 0x191c31c8649109e 0xe272826d09ea 0x13d4320882f027a)) (q (w 0x220c1c5401d873e 0x1b1427287590586 0x1fc42b381e907ae 0x4140d58109011e) (w 0x2054427801d01b2 0x190432485c50b06 0x180400184f50c96 0x6ec211850504da)))) (q (q (q (w 0x138434940038042 0xb04523889e803b 0x7202ac24d050a 0x1de1cf802108c6) (w 0xb2040c2850a79 0xa6c20984dd0022 0x12bc0b781c302e2 0xb2c406852b069e)) (q (w 0xa7c1858729120a 0x28cc4218489044a 0x2b421183790a6a 0x10f2016c4fb073e) (w 0x12f4116859f0342 0x190444380df007a 0x213c2148357084e 0x2a7206fc4f50c92))) (q (q (w 0x106c15e899f0232 0x5641d48b37051a 0x103406f86ab0c12 0x1bac21383b50eea) (w 0x14335842906ae 0x1d4c323863909f6 0x1b2c17880d7018e 0x213c3a7837f01a6)) (q (w 0x13d432088150c92 0x1cfc28280010376 0x139439f802d08c6 0xe7c05680030042) (w 0x19244278427076a 0x25a016c07709ea 0xbcc11885ad1362 0x1034417864b0bba))))))) (q (q (q (q (q (q (w 0x213c3ba8641102a 0x25e0f984f50c92 0x1d643d884690ea5 0x13d4010802d09ca) (w 0x4f6272874c805b 0xb61cf80ad005a 0xbc421d84fb1295 0xc1c30087910d9e)) (q (w 0x3a427081e282bb 0x213c1f383ed0282 0x13d432386390c92 0x2ec19783008283) (w 0x1904443864b0bba 0x46205dc5ad09ea 0xa3403f82bd04a6 0x2ec35583dd02b2))) (q (q (w 0x19ac0a0842506b2 0x125c55c8753000a 0x26ec27d85310a6a 0x1d3c37586cb05e2) (w 0x574272873f0eb2 0x191c443884f0c72 0x141427a86410c92 0x1dc00180210002)) (q (w 0xfbc1f2839f015a 0xb41f883e707da 0xb61cf80ad027a 0x117c29a84e108a5) (w 0x8401685351466 0x1dac1788474815b 0x31c06980ad0dba 0xed4320881506fe)))) (q (q (q (w 0x13d4324884f084e 0x1dc0108003005a 0x2ee2318764815b 0x1ab206fc1bb01bd) (w 0xfe433680df05ca 0x13ec3238639000a 0x35c21383b5015a 0x213c320881506fe)) (q (w 0xb400184f50c92 0x253a056c0770042 0xa1410c888d004e 0x20541bf80c7015a) (w 0xc01684f50c82 0x2c3c46940278042 0x154142824d04f6 0x9c38787670fb2))) (q (q (w 0x8427a8641110e 0x382013c02d0006 0x1ab406082c31106 0xed40018771012e) (w 0x7fc324884f084e 0x9c27a8641105e 0xa02056c021005a 0x1ca416588790152)) (q (w 0x1502054c285053e 0x251c28a8517099a 0x2a44698a1d0306 0x37e21184f3050a) (w 0x37c3b8891f0159 0x109c19683b5018e 0x1904324882f109e 0xc010802709ea))))) (q (q (q (q (w 0x138405d4027805a 0x1322056c0210006 0xa7c02a87290596 0x23442814055850a) (w 0x234c50e808f0306 0xa1412680550e3e 0x192c2c180ad0177 0x1dc010802d09ea)) (q (w 0x256077809481c3 0x60c19282e71569 0x1c7c46989a10166 0x37c05483cd07b2) (w 0x1dc41428575012a 0xfbc07085710e42 0xc0108379004e 0xf940ae4003805a))) (q (q (w 0x221c2068aa3042a 0xc27a8641102a 0x2a84063832c8007 0x15442140278fba) (w 0x1aec04b87e280ab 0x7fc19680c71542 0x1904417802700aa 0x19244278427076a)) (q (w 0x160c05d402789ea 0x145202ac4f50c96 0x2a8405487e303da 0x1542a0832d018e) (w 0x109c1da80270972 0x1904324882f109e 0x1dc21184f309ea 0x2b404082850006)))) (q (q (q (w 0x2a82013c021005a 0x1542b887e3012a 0x2b42ba802707de 0xb403b802106f2) (w 0x2ad42f540038006 0x6b44e880608043 0x9e2ba8285034e 0x1ca2016c57106fd)) (q (w 0xc17b405585ae 0xc22e82f680c3 0xe5c3974077872e 0xe7c34840818006) (w 0x66c25040958006 0xc8c0c0809787ca 0xffc2d787630b26 0x130c24b849d01c6))) (q (q (w 0xabc28b847b0922 0x68c181829f0546 0x177438187bf0ef6 0x18e432585a90b06) (w 0x8dc21784f50c8e 0x10cc28b40a989f6 0x2a435b82c313da 0x150427d84e50e92)) (q (w 0xc3e1800709e6 0x57c31640a98202 0x263c2618335090e 0xc0c15786470c72) (w 0x2b632585dd046e 0x164c0c080970a61 0x125c24e83ff0b5e 0xa8c15782cb015a)))))) (q (q (q (q (q (w 0x13940d183030602 0x1adc1a182370a82 0x2a41ee841d0a12 0x160c2d48061085e) (w 0x25427a864b0bba 0x1dec3df80070f86 0x1dc00184f30a0a 0x3d414140078102)) (q (w 0x1e1cb800680ef 0x1c040c3970f79 0x2dc52140078006 0xb3457085af0aa2) (w 0x741cd8060812b 0x2a145168520803b 0x192c2e280d905ae 0x260204bc641105e))) (q (q (w 0x11a400340a985da 0x35c1898382815b 0x41433f80da816f 0x1d9406c8ab30177) (w 0x29422486b90406 0x7f4272874b0d4a 0xf4c54f853710b6 0x1c1c3e687d10fae)) (q (w 0xc27087bb0efe 0x192c2c185dd000e 0x2b427a8641102a 0x8414040ad803a) (w 0x28ec2ba80270152 0x1b5c3b284e50e96 0x251404b84e10e0e 0x6ec00e84f5015a)))) (q (q (q (w 0x1e0038463000e 0x20200ec0330175 0x2752001c003000e 0xb5c55840078472) (w 0x9e11b87928043 0x182019c1b500ed 0x112c0014061872e 0x176c02f400380c2)) (q (w 0x1de1c987ae80c3 0x10b2040c0c31281 0x108421981f90996 0x25e4aa88e71422) (w 0x1fa427183890f39 0x9fa03bc7af00ee 0x11f426140a9849a 0x36e58f84c4815b))) (q (q (w 0x37e3a280010e8d 0x38600180010be1 0x38e4e980011549 0x149208cc4e304dd) (w 0x41209ec3f3093e 0x25aa011c1090046 0x238a0a0c19f0626 0xe401d81470b1a)) (q (w 0xee27587fa8073 0x15020a3c40710a1 0x57628c851709f6 0x1d7a0afc20504e1) (w 0x121a0b7c7610002 0x9920b8c5b50c5a 0x95c14f82b310be 0x400187968337))))) (q (q (q (q (w 0x1d1c00180de8343 0x6ae27186fa81bf 0x1b920dac4df0e39 0x123c36341b7880e) (w 0x72e1ef88430a2e 0x43e0a98353021d 0x78e2978a7b0a85 0x1e2c07083890c19)) (q (w 0x6ac00a8019001e 0x5400c800f0f16 0x64007878b036a 0x118451441ab802a) (w 0x540078019036b 0xe4c30641e98356 0x7b600a800f0032 0x3c000839d0be1))) (q (q (w 0x7b40d580150032 0x3e0d581e90e3a 0x7da00ac23713b1 0x8ec181401981f2) (w 0xe4c271878a8357 0x7a41c485f083d3 0x7b64b48a2683d3 0x2cd20f9c0cd1189)) (q (w 0x13720fec35707ce 0x6d432b41ff849a 0xc7c192832b09be 0xe7432b41b5801e) (w 0x6d42f980e101c6 0xc9419581e913a6 0x1fea070c00f063e 0x1e8c0dac00109d2)))) (q (q (q (w 0x81e3f58208840b 0x826283865112d9 0x142c13242158566 0x186c106421b89aa) (w 0x4142c085830bb6 0x23b40e3420d9202 0x8961e1842a838f 0x1d5a118c2370381)) (q (w 0xf8a06fc0df09be 0x2caa120c31d064e 0x1d6a12cc7470002 0x287a137cab10c1e) (w 0x7b2138c8cf06ba 0x8e450a41ed8b6a 0x6fe0df842a8473 0x14c2146c4a30855))) (q (q (w 0x4643aa415182a2 0x12b420a89b88233 0xd8c0588376852f 0x13d4547864a8163) (w 0xc0c16c8aa68537 0x28ca15bc9cf0602 0x88444d42e58a6a 0xbb627d852d1472)) (q (w 0xb5c54442f58a6a 0xbe64a2879485ef 0x7be14c81ef06d9 0xd0214cc4df0f49) (w 0x33c59e418f831e 0x13a43d140c98192 0x62c1608268819f 0x2394281849a860f))))))))) (q (q (q (q (q (q (q (q (w 0x138c3954309849a 0x2bc05e80e0861b 0x1e8c00087b4815f 0xcf419f818e863f) (w 0xa041268290831f 0x4ec2a543238506 0x94407043258346 0xc9e135818d04ca)) (q (w 0x88a0dac4e30369 0x14cc04b422387a6 0x43e20d810e812f 0x1f2a0b8c46f02e1) (w 0x13ec0e5432b82b2 0xc2657283088397 0x182202cc15900b1 0xb840af432d8666))) (q (q (w 0xb8627981b482bf 0xb7e29c850105bd 0x21ea197c87b12b5 0x440704339801e) (w 0xcfe0e8893e867b 0xd0e3d580010f31 0x1e6a1a5c29304e5 0x2a0a1a9c0010006)) (q (w 0xc39542bd857a 0x144509435b8e76 0x160c30d81bc86bf 0x290404a436d8af2) (w 0x140408d8150812b 0x237423081b48237 0x5441cf87a482a3 0x1f1a1bdc3950f6e)))) (q (q (q (w 0xd5c2f7437d872e 0xe6e4ca803c8707 0xe9e004854b0aa6 0x154433f80cb13c9) (w 0x160c0d185dd08ae 0x4a21d9c4f50c96 0x844026823d027a 0x153c2a8867f0b6e)) (q (w 0x22dc492815f07fe 0x17742e2882f109e 0xa8c15780d50196 0xa6c32586410c92) (w 0xecc16b84f500aa 0x9b4300829b01aa 0x1562748150809b 0x32e082816d0215))) (q (q (w 0xf9c18d89270449 0x10f206ac3b907da 0x20da0afc49d032a 0x29820b6c39304b2) (w 0x36402141958332 0x8960d881c28087 0x6f211ec2490485 0x6f62e985db109e)) (q (w 0x90e15983c70bd9 0x17ba0b6c4f302d9 0x5b408c424990d2 0x5b406f87548233) (w 0x37c1c4811881bf 0x1c240118b4481bf 0x4661f8881301a6 0x1e620b6c2d70329))))) (q (q (q (q (w 0x1f520cac00309c6 0x260a12cc19509be 0xb2406f429b882a 0x1edc0a887a48593) (w 0xc00087a08767 0xb8c1fb84808773 0xee43fb42e381a2 0x3ec07980e08773)) (q (w 0x1a34170868e87af 0xf8e27187a685c3 0x1a7a1f9c9f101bd 0x138c3cb437b86f6) (w 0xfee3ba815687f3 0x1ea21a9c3530f59 0x6543d544058342 0x1036488876e8817))) (q (q (w 0x1a3206dc0db0605 0xe843e3441d874a 0x10ee11d80da8873 0x15221ec7090649) (w 0xac42da40558002 0x111606580d48883 0x2e82224c44b1165 0xf1c10a40418082)) (q (w 0x114e27488a4842b 0x115e1e883df1549 0x119635980bd12c5 0x9a2056c2370159) (w 0x2cba237c2510166 0xdfa23acaef15c2 0x13a421c447987ce 0x11f63d487970002)))) (q (q (q (w 0x5c00d81e901c5 0x38e1ea83d30022 0x1be217bc2f70ce1 0x7c403143d387de) (w 0xcf2031c07f00f2 0x24ca0f8c01b002e 0x344084433d8352 0x12c420a889a8903)) (q (w 0xf9c1dd88448913 0x15e401581048937 0xe4c396449f8ba6 0xe741c987948943) (w 0x12a64fd84268947 0x108428a83af03e1 0x7c21d7c4fb0a66 0x7c21efc3d107be))) (q (q (w 0x2cea210c3cd07b2 0x8c2256caa91012 0xbec25442318332 0x51414a85b51536) (w 0x8cc2ee858f05fe 0x293451e865f045a 0xa5624c82dd07ee 0xbee39684df06b5)) (q (w 0x56e26f84e902b5 0xbee1b5838905f5 0x14aa060c0c101bd 0x37a17fc4af1532) (w 0x4c40a9435b91d6 0x94406f43f782aa 0x186c25f850684a3 0x4142bd8583103a)))))) (q (q (q (q (q (w 0x56c39d44bb91ea 0x12fe43f80de82b7 0x13063f680030f39 0x8627a80210c81) (w 0x37a15fc2bf01bd 0x98c06f41838306 0x99e13380de84c7 0x37a132c26501bd)) (q (w 0x9a406f42898512 0x9ae13580de84d3 0x37a05ec0bd01bd 0x98406f40b38166) (w 0x30e06180de84c3 0x37a0c3c18701bd 0xa1c06f4285850a 0x93612680de850f))) (q (q (w 0x37a12ec25d01bd 0xae406f424f849e 0xaee15d80de8573 0x37a0c4c18901bd) (w 0x63406f418b8316 0xa4612b8290831b 0x37a12fc25f01bd 0xb0406f42c38586)) (q (w 0x132646980de8583 0x37a265c55501bd 0x125406f44d18ca6 0x135647280de892b) (w 0x37a27bc89f01bd 0x86406f44f9929e 0x13f64a080de8433 0x37a281c93701bd)))) (q (q (q (w 0x257c06f408d811a 0x14264f780de8a0f 0x37a285c9b301bd 0x282406f450d938a) (w 0x144e51180de8a23 0x37a28ec86301bd 0x298c06f451f913a 0x148e35280de8a43)) (q (w 0x37a292c9a501bd 0x299c06f452d92f2 0x14ee4fb80de8a5f 0x37a29fc66501bd) (w 0x16fc06f40e781ce 0x14f629e80de8a8f 0x37a175c2eb01bd 0xd2406f4549904a))) (q (q (w 0x153643280de8693 0x37a0bdc25702f5 0x4b406f40a5814a 0x113e22780de825b) (w 0x37a0cdc19b01bd 0x27e406f4097812e 0x7fe0ff80de8a9f 0x37a10dc21b01bd)) (q (w 0x95c018455590da 0xf261e480de8063 0x63a184c30901bd 0xc1c06f418f84ae) (w 0x2be05780de84af 0x37a183c32701bd 0x202c06f40818102 0x2a605480de864f))))) (q (q (q (q (w 0x37a2accac301bd 0x119406f446f88de 0x1e8c22a879a81bf 0xf3c1ed81f088cb) (w 0x36e24b80da879f 0x9a21edc8d50655 0x145a15cc24f0572 0x18dc26e847b06e6)) (q (w 0x16440c0842f0616 0x23c08280cd0a8a 0x1f7c0e0817304d2 0xc7c2d485830f12) (w 0x8dc2ee89190ff6 0x30c3c5437386f2 0x7040b9846f04d2 0x4ec0d183730066))) (q (q (w 0x13ec18f820f0416 0xaac3fd81cf049a 0x2464180829f0546 0x1fd411b896d03ce) (w 0x50c28d83790fd2 0x160c2ee876d05e2 0xa9422043738b52 0x20542be843c854b)) (q (w 0x185a21ec5d30bae 0x17bc21e82fd03ce 0xf141dd83ef0b5a 0x152c33f80b88883) (w 0xb4430b85af0276 0xbf40f384770346 0xfbc22081bd06da 0x15cc3ba88208883)))) (q (q (q (w 0x160c1b6882f0c36 0xdb623b81e70af2 0x1f7a05cc0910171 0x26d4165834d0aae) (w 0x210c14f860b05fa 0xd363c487e90fea 0xa8c28b83050b69 0x25b401e8301053e)) (q (w 0xed41dd834d046e 0x79c21384290eea 0x1ff450d87fb09f6 0xdb444386390c36) (w 0xc942bc857f0b06 0x2e43c487e9087a 0x1dd41dd8382860b 0xdcc30d84270852))) (q (q (w 0x2b542d786df05a6 0x8dc4b683010546 0x79c3c487e90972 0x18941a2889286db) (w 0xed41dd834d0bde 0x109c21487750ff6 0xdb43c487e91436 0x139c3fd4345860a)) (q (w 0x14042078528869b 0x546000815086db 0x21721b9c1991419 0x1e521c1c2370332) (w 0x21d41cf843d89c6 0x45e1dd811688df 0xe2420284df0f8d 0x21ec2954405872e))))))) (q (q (q (q (q (q (w 0x4e609c86de89bb 0xa9a280c0c10d81 0xe243da422b8456 0x14a604883a6854f) (w 0x183c40f81a301d2 0x186c09445458af2 0x21ec01641298bb6 0x222412380f5018e)) (q (w 0x1f7c0c981990eda 0x2054450844b0382 0x8dc4b685d30bae 0x6243c5829f0e72) (w 0x20413284d502e6 0x136c1b183710ab2 0x1ed422e87f5001e 0xb61cb87c50712))) (q (q (w 0x12ec34c848303f9 0xf1c15982150486 0x540ae804f0ff6 0x1fa43c481730866) (w 0x7f63fa82370f8a 0x3640cc85610a89 0x1e240fe84c90eda 0x7f63fa87c50fd2)) (q (w 0x32c1b8c0e90735 0x3342be884f064a 0x25b447a85d70bb6 0x1ce411b81fd053e) (w 0xdac22584630fbe 0x11743fa87e90f12 0xe5c3e283890f6a 0x1b04047839f0d3a)))) (q (q (q (w 0x2cc3c580370182 0xb6016852506ee 0x1b7c3fe88d51095 0xa7c34c83f107de) (w 0x7f6126808104ca 0x1c2c21583591689 0x176c1f38817109e 0x8dc4b686990ba6)) (q (w 0x59411843c78332 0xf1c14f826b02e6 0x110c0cc8a13009e 0x1db41fe80d9046e) (w 0xb41da87e903fa 0x1f1422e87f5046e 0xdd41cf869d072e 0x1ce2016c2a7005a))) (q (q (w 0xb6016816588c6 0x7f6287837504d1 0xdbc0ff86e90ed9 0xed4213861b0b8a) (w 0x12d4038835483ff 0xf941f886df01ce 0x1b7a0ffc7c503fe 0xf941f8835500e2)) (q (w 0xd5420d813880e3 0x16a4003867900da 0x12d403884270c36 0xca43fe81ff0c06) (w 0x9043fa83b50f8a 0xc9404880ca800f 0xf9c4ca831b0afa 0x120c34c83570bae))))) (q (q (q (q (w 0x85415982431232 0x1c1e786c1046e 0x1fa43c4800f0ff6 0x1f7c2318739076a) (w 0x1a74218818b02e6 0x1fd41cb87c5073e 0x112c1c487b508ba 0x1ff41b783c8800f)) (q (w 0x16ba036c7c507de 0xa8c15785a915ba 0x109c18286990c36 0x1b04147823700da) (w 0xe243da800707ba 0x11743fa81730862 0xb43f4839f0d3a 0x1ce41cb87c5076a))) (q (q (w 0x1e22587df08c6 0x124c10a850104d1 0x11ec19d81fd0ff6 0xf9434c406d8fea) (w 0x1b0412082b31456 0x4e63fd87c5076a 0x134415f84b509b9 0x4e406083cf0a16)) (q (w 0xed42a183290ffa 0x1ce411b87c50fbe 0x12d43fe41398fea 0x13dc34c807107de) (w 0x8dc1da850b053e 0x22ac09c83370fea 0x1f1439c824d00da 0xe5c231844b000e)))) (q (q (q (w 0xdd4007839f08ba 0x118c016839f051e 0x160c0944007854e 0x364106406d8b02) (w 0x1a743f487890eda 0x11c40fd81ce80e3 0x11ec2618949093a 0x3a43fd82a302ba)) (q (w 0x246418081e712da 0x205431c85db0c36 0x15e42bf85810b06 0x8dc21187e90f12) (w 0xa8c40341298fea 0x169c0f3896d0302 0xdc209cc2370bb6 0x15442ca8139109e))) (q (q (w 0x41406580cd064a 0xa1439c81290346 0xdc3ef807104da 0x984360878b0896) (w 0x23c06080c30166 0xb43f48789085e 0xe243da839f0d3a 0x1c622e87f5000e)) (q (w 0x33423983250735 0x41209cc0e90346 0x4ec07481390a52 0x10cc13441398346) (w 0x1fec14f815d03fb 0x186c2ee891912da 0x1c41bb84db0846 0x11743fa8237000e)))))) (q (q (q (q (q (w 0x4a42ed802683ff 0x9b40ff81390b02 0x1a743c4836b051e 0x1ed401687e9073e) (w 0x1fd43ef80070712 0xdfa094c73908ba 0x31c46a81ff9606 0x6340e081930646)) (q (w 0xb2c14f826902e6 0xa3c11b830112da 0x16942bc88150e72 0x8362c085db0afe) (w 0xf941f883db0dbd 0x1fec53282b6842b 0x235421986df0a2e 0x1dd416581930646))) (q (q (w 0x16a430783010382 0xdfc30288150bba 0x24044678679042a 0xa3c26987e90f12) (w 0x4a4360820d046e 0xb41c487b50fbe 0x1ce4007839f0d3a 0x62c0b9845d0fea)) (q (w 0xddc26d8269031a 0x89210ac00700e2 0x1b7c1738283125e 0x1e2c10a80c701a6) (w 0x134c134818d0316 0x136c360828f06c6 0x1ed403883770252 0x3c34e80070712)))) (q (q (q (w 0xe9a10ac39f005a 0x111421280290e12 0x213c3cf82090662 0x124c40a88a10c72) (w 0x175c2ec85db08f6 0x25b421a87fb0ba6 0x85414f825f0586 0x1b04106813b046e)) (q (w 0x1fa43c4836b0252 0x1ed41cf869d005a 0x135c22e87f50712 0x1c038837709b6) (w 0x48422584630e72 0x762016c03b000f 0x46201dc0cb0276 0xc4444c407183f6))) (q (q (w 0x5e400a40cb87da 0x27c2318739009e 0x1a74003845d0fea 0x16d401e4015873e) (w 0x466308812a813f 0x1b440f4129884e 0x4ae44081f680db 0x94c55c81b107ee)) (q (w 0x3c46a88ff05e2 0x2c43c584fb08ba 0x130a0bcc02d07ba 0x15c24b812f0456) (w 0x18ac36f856d12a6 0x3a43ad831b0b5a 0x16e431c861b02ea 0x15ec2bf85830b0e))))) (q (q (q (q (w 0x1ce425681050cf2 0x1fa43c4842f08c6 0x126c04d80150a0a 0xed419b83dd0d82) (w 0x1ed40bd87df1202 0x1c090802d0712 0x11743fa839f0d3a 0x21c2c2811480af)) (q (w 0x1ac4166809515c2 0x205c480881900da 0x77c2bc881508f2 0x15ec2dc85810bb6) (w 0x118c148406d820a 0x8741bb8247010f 0x94c17888ff017e 0x1c1cf800f11aa))) (q (q (w 0xb427d80c700ae 0x74c196875a812b 0xdac36080950dbe 0x160c30d89010a0a) (w 0x4142bc881508f2 0x31c036876d0ffa 0x1ed4016817b0fbe 0x1c09080150712)) (q (w 0x1e241cf869d0fd2 0x2a1a08ac45d0fea 0xaac2f7825b12da 0x10bc0ef811501d2) (w 0x240400a87e90f12 0x16e43ef845d0fea 0x186c2c085db0af6 0x15e440a84790b06)))) (q (q (q (w 0x5ec0638121020a 0xe7c34e802d000e 0x205455e83890f6a 0x1ed409081050af2) (w 0x31c1cf869d0712 0x19740a68156822b 0x211430788b90eea 0xfbc24c8a5706fe)) (q (w 0xaa4243412f9202 0x25b411b862d0986 0x1dd423187390076 0x4842828789085e) (w 0xe243da845d0fea 0xe7c34e802d000e 0x18d430785790ba6 0x1f4154847482eb))) (q (q (w 0x1db407f80370aa2 0x5d41f886df012a 0xd8c04980150ba6 0x23c1bb812f0ffa) (w 0x5ec3ef80c700ae 0x48428283890f6a 0x11743fa87890fd2 0x45404d86c106d6)) (q (w 0xb4003839f0d3a 0x19e4577843a80fb 0xaf40838a4108f6 0x7c404a80a10eda) (w 0x249c2a883310dbe 0x225c1898b4507e2 0x205423c838106fe 0x54007807d102e)))))))) (q (q (q (q (q (w 0x1ff41b084d30126 0x15c0478377025e 0x1ed40bd87df018e 0x1fa409085050712) (w 0xdac22e87f50f12 0x1a7408a809b0d82 0x1f60168007073e 0x1db41f880950dbd)) (q (w 0x205c40a8aaf06fe 0x125c29882cb0d82 0x26c09787fd00fa 0x1a74003817b0fbe) (w 0x14141c487b5073e 0x1e243f48121005a 0x134c1b5845d0fea 0x15c08a808f06ee))) (q (q (w 0x2bb436f4095818e 0x201425e849114aa 0x174c30782fd0602 0x125c29882cb012a) (w 0x134c09787fd00fa 0x454047809b06ee 0x3c1b580c700ae 0x48428287e90f12)) (q (w 0x5ec3ef845d0fea 0xe7c34e802d000e 0x19e203ec3890f6a 0xc045a48227135a) (w 0xf74058845d0fea 0x17442624095805a 0xd7411d80491676 0x125c0ac81750cf2)))) (q (q (q (w 0x4240498531166e 0x543c48901020a 0x1f7c22e87f50242 0x1f41c487b502f6) (w 0x1c31a860f0af2 0x254165839f0d3a 0x1262e9802d09f6 0x56457781ab0cf1)) (q (w 0x1db41298b370406 0x35c06680d90aa2 0x13ec04a82cb0092 0x543f48789001e) (w 0x1ed40bd845d0fea 0x1c2e9807d0712 0xb41ee839f0d3a 0x74419586788093))) (q (q (w 0x216458e88cd0eda 0x1243fe854107de 0x1fd40908423001e 0x1ed40bd87df08ba) (w 0xe7c34e80070712 0xb41ee860f00fa 0x125c46b81448093 0x13ec30281750b1e)) (q (w 0xcb43fe8071075a 0x295414a89010eea 0x1b7c06983f10eb6 0x1e241b581250092) (w 0x1fd409085050fd2 0xb40bd87df08ba 0x183c2bc83890f6a 0x1261cf869d000e))))) (q (q (q (w 0x25b40d580d703e5 0x26c15581050216 0x1c3c480490d82 0x1ed41cf869d002a) (w 0x174c22e87f50712 0x296c0bf40498af2 0x16e430d825b01d2 0x15ec2c182370466)) (q (w 0x26c155810511ea 0x2fc10e812a812b 0x3c47f817904a6 0x1ff427d805700fa) (w 0x11e404a86c1056a 0x1f7c4808049102a 0xe243da802d02f6 0x1fa40038121002a))) (q (q (w 0x1fd43c4839f0d3a 0x14c202bc42f08ba 0x8cc154848501b6 0x154c448831b124e) (w 0xb3404982cb033e 0x1b413982751482 0x15c0ff406d9202 0x1ff427d806d0eda)) (q (w 0x1fa43c48479056a 0x11743fa8121002a 0x1ed4016817b0fbe 0x12440a88170712) (w 0x15e1cf869d000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,139102516093015),(2,911230263721344437425042890769),(3,1117018615964434484),(4,207993875794555023565875363844),(7,163),(8,119860593524869),(10,1117018615964434437),(11,119860593524871),(12,9408807852129016660127),(13,119860593524883),(14,3568541228425153693567262598823283845790638102),(16,572023678968455193),(17,153933305790469),(19,175934544945193),(20,1333091880732368901),(21,1441203012210237461),(22,1135043460908884088),(24,92370050850869),(25,8523251546600273862791),(26,738676660484841605),(28,28412966742127634680979463),(29,123622995624126565484666905),(30,1010265461698437987236542169117),(31,69827109306423),(32,32040297675368920990933023),(33,1445703312832929799),(34,479170744320658579344101550848992109469725),(35,1842034377115516977),(36,15201234135353239707768),(38,38387859362265204514856985),(41,14906410425567597223965),(42,712789),(43,9150616506934691299350),(44,4462655056205404788154478449705044),(47,6490650879657268016648745268994077),(48,8681151116851648422435048407883805),(49,7526992243785515253892),(51,8744265658176272465958),(56,6937277362911205783907758458003481),(57,113260906021007),(58,113260906135695),(59,876630),(62,9150616506934691553400),(64,8449568153646620778548),(65,1022421581367271574),(66,3468235600881009205267),(67,1117018614085648437),(68,1445785780098023472),(70,968361341596360756),(75,77078356174431381487894580),(78,508960090381336593),(79,58488323989294119294436845049558171677),(80,1148555357825917087),(81,572004984653340697),(82,77380587498725151291490356),(83,1824013929413140486),(84,828762947891413044),(85,136354743648309),(86,13577366650333441073193),(87,86321663098932),(88,120960574529683),(89,117107988783156),(90,1062275868309898563590751469634),(91,12618036868861837647879),(92,423386195674996755),(93,435607954930828453738943761955108021256198),(94,86321663090740),(96,117108525670452),(97,117107988668468),(100,262463237929012188375112933380),(101,1860043277463117903),(103,136353669947512),(106,1010265462141191375150966825026),(110,3468379737509561810964),(111,7822090597270244720668),(112,9798992004),(113,1139534415615705294),(115,77075441242078467832651828),(116,1585329197751574557),(120,9150553421901131186296),(126,963857191877664901),(129,136903425523796),(131,626464157218677831915835392145),(134,572019281995743273),(135,77076954032733892203765910),(139,2150175606465101724096830399414301),(140,13023815680191956729876),(141,5172608729671458909241187981582493),(144,136353737015392),(148,29319919527904767895617556),(150,77078356079871730688172084),(154,792719856080396430),(155,995383488579510414),(156,3925312289969836740055954034668310404190674969),(157,1261055727171215367),(158,14093884491595690663998),(160,463918594066161671),(163,1148557008301646014),(164,572023680713285673),(165,1612420065150820393),(166,1720444884026613847),(167,14906410433264648798261),(168,8322211925),(171,2515281262251981731506388558430236),(173,16912810024),(174,76473708756679523212951740),(175,1612350795918204969),(178,136354810757160),(179,16710795288),(180,131957302001805),(181,1040432129908023431),(182,572017632728244265),(183,1139528367697477686),(184,37480722248663321169739820),(187,1333121018059104264),(189,9335092916379678318617),(190,10920927381589449711621),(192,10773348927599370608644),(193,95119098552372),(195,92919806599220),(196,125905424130100),(197,125905692565556),(198,125905155432500),(199,8449626711985977663541),(200,1026915284316102788),(202,1139536058171293783),(203,66528037273641),(205,55617155432282650738925620),(206,1612350795918270511),(208,1139533859148005463),(209,1261030437598470149),(210,115460939186863923771719742),(212,1585329197751640141),(218,16643711061),(219,1148557009174143191),(220,1035923583082487942),(222,176480139878479),(223,3579082725447514112020),(225,102266259734690),(227,1771072098453726347272),(229,77078355976275195363303572),(230,138003474981012),(231,311992928758686608703401328670),(233,3579060207449779937300),(234,9445872502353861836909),(237,65893984233307466405912711),(241,77078171666487937311948990),(243,175924880678941),(244,118207298977924),(246,479136350120297424656264737148861141057567),(247,105016045478050),(248,14631420108),(250,1148544912465322129),(251,9408663734191356371094),(253,1540281106178498585),(254,8744788118619034910772),(258,136353669906519),(259,196834057052207),(264,66522131365896),(268,828762948495392820),(269,9482766002593492795444),(273,1139534415615606868),(280,10920981455022487576612),(284,10920981420936486133777),(286,1085469776657268881),(292,46525130010744942251767831227258888217),(294,12282388532),(295,12550823988),(296,12013690932),(297,5132068668962635871980456785469597),(298,123625283020393905364606980),(299,9335083923479846879284),(300,125352446558295),(302,98417364869172),(305,846777896962129972),(306,846777896961998900),(307,828760198978109492),(308,846774597487591476),(309,846777896022474804),(311,29319845718411576177057817),(312,34155733495824480477560849),(315,631425893781112969947026628630),(322,101717107875892),(323,101717107744820),(324,136901614297140),(325,572010484828921881),(326,66526963794000),(328,1116994423688986677),(331,1148557009375387855),(332,138552693170260),(333,9408956492909435781240),(336,14905446626656480796713),(338,1842040974185308206),(347,6490680590218210865775342847918111),(348,842263300809064500),(349,139100906020916),(352,139100905906228),(353,139100905775156),(355,227054990057503),(356,9408969982263881269300),(367,1148550411634614491),(368,963886878691368984),(369,572010482681241625),(370,1148557009375371469),(371,860288145685758111),(373,633902378470199082675871146036),(374,9445881522747390787746),(377,1585320401255981085),(378,9408979020803647176866),(379,96721887637245757793689641),(380,7896161296493316399129),(381,117109263638568),(383,9445881521099398545583),(386,8052730667180552387098780100698137),(387,8449455563653923258420),(388,828762946817654836),(389,15436906723),(390,116559507824680),(391,32040223973969267557703684),(394,1008928926440464542),(395,633902378470253114877692625053),(396,168797668150216573936684183442075429158916),(397,15053020595190753755202),(399,1139547059529613432),(402,983009019209995691254937231378),(403,1139536614974136372),(407,77380661380303427321823394),(411,9335169515514951745656),(412,140200551833772),(414,479136350120297424051801881389138249302020),(415,138551150108828),(417,1139536064413335652),(418,479170746917141256653362786444611273596953),(419,196819494248527),(420,1139511871331786804),(421,1396149423549374486),(422,138555109081189),(423,1153061709319626942),(425,1139537163924217958),(429,1121500773102043188),(431,1771072099553237975057),(434,140202431144086),(436,1130507972356915350),(438,1153061708313092311),(441,1697913688528707625),(445,16912449560),(446,138552760303712),(449,508963386433019935),(453,139653278580857),(461,67798660490777699302040510613112242205),(467,32154296157679423409392996117591471140535823024132),(469,9445872508950931800237),(471,9408979025201760682172),(472,123159597482080),(473,138552828133500),(475,1139547609955565655),(476,1080932088410931287),(478,69824827326495),(479,279245718563225617),(489,4685909891716514758676),(491,118209782145156),(495,139103053660317),(496,14906410433264648798268),(497,139652204839033),(500,122408425186410819356295234),(505,633901773896662832674883518516),(506,1585320400517718047),(507,67102393467518591308046478),(508,123159530381408),(509,479138177808791629520348145696749822427164),(510,136354810757222),(511,1819512527667970077),(512,1616862092798517342),(514,14295179360),(516,1148557009375469775),(517,1139536064412590180),(518,138552693669942),(520,1139531116677685405),(526,136903425425432),(527,1144037465621446814),(528,139103053717710),(534,1080994217999302828),(540,138555176222816),(542,117661972242518),(543,1080994217999040589),(544,21103644608692004916113428338297774105),(546,479164098140114835557433659434000065962004),(548,1892438),(550,391843406231576596),(551,77380587593326032367927348),(552,77380661380295180246335647),(553,15302557821),(555,9335047913376740253780),(562,116556286443604),(567,14362550358),(569,15089828501747556081668),(571,175930383654953),(572,1540284404982276118),(574,1121519466880598112),(575,279807395833728110513388732462),(576,1261038134314082312),(580,9445881522747994726607),(586,1148518520964980788),(589,436899197472710678),(591,15200535985588822810646),(592,136900472651816),(593,16710811732),(594,119688342114800850189107244),(595,168797668150216573936684183444274720972806),(596,4685968444013859799102),(598,34155733486817281222803473),(603,1080995317645164718),(607,1121499673590276148),(608,558512881428783188),(612,846777897297674292),(613,6789226065278165745716),(635,1139514621251829812),(636,77075810226505035684167732),(638,8449437545956878884916),(641,1022420481855488052),(643,77078356138423475189858356),(644,1148557009375043636),(646,77380587498732847335899188),(648,64382089098034530724585524),(649,959348643239198748),(654,9445872513899069415476),(655,8449437548707335872564),(656,8449437545957482864692),(657,1153060607123234868),(662,824254949345116212),(663,1139511321576022068),(669,623971955755936409499168309278),(670,1139527816062410804),(671,631425893485965129096285642804),(675,77078356169959117941571636),(676,631425893485978639895167754292),(677,1787965337157812228),(678,77078356138428421582872628),(679,7859159753297231028276),(680,1823994134176776196),(681,1842008532686258180),(682,959370087072161844),(683,1148557009375518910),(687,1445717610041311280),(697,1585336894333083677),(702,3449113),(704,3514649),(705,3547417),(707,3416349),(709,3383583),(713,3252517),(715,3350821),(721,2892073),(724,3547433),(726,14942340130748496445506),(727,1783483730447679532),(728,32040297760945562395926534),(730,1842030525603495980),(738,3547447),(739,307041168527758110209454997532),(750,3547457),(753,69824827228191),(754,14942367147398458343440),(759,14610298737421724516418),(765,3416405),(768,1491011),(773,175925887311889),(784,176478999076902),(791,136355616063590),(796,3481969),(797,136903425654868),(812,13577312605485356417069),(817,725163654659670032),(831,14942159953224739758086),(844,436900847075950640),(888,1540278906014343187),(891,210015244632123),(900,1540282755445891091),(901,1396163716931960851),(902,1148557009912447198),(909,4685981958111478136912),(916,8120680508),(929,15302557817),(941,1585320401323089951),(948,1860056472676524126),(954,193520556818509),(956,138553766936697),(958,16913301625),(963,34156139337704901708029969),(967,193528878342238),(984,1697926886091186270),(1015,13577312588992682000429),(1024,314470321470415540720478142508),(1025,1540287703919812687),(1030,1153061709319749822),(1032,3579060201952221798408),(1034,3383639),(1035,3383607),(1036,279253415144636436),(1039,1261055728110739476),(1043,262470492037476332793191841836),(1047,3383679),(1049,981885336094474395),(1050,8744711522236567945300),(1052,8053751832),(1056,2629929),(1058,436900847076171798),(1059,572017632325910620),(1061,9408668240540568117398),(1063,3514721),(1066,1153061709319864508),(1069,1148557008301686972),(1071,689132662241525788),(1072,7464798320405253933127126395519024),(1075,226505905651792),(1080,21476401200),(1082,10268639318),(1085,1148522920622260386),(1086,572017632124321840),(1090,14647012062339038109700),(1091,3383655),(1093,572019281995743280),(1098,9445881522749269713084),(1101,1153061709319880926),(1104,3449129),(1105,3023145),(1110,885524789128048197636),(1113,1867862),(1114,572010485298987070),(1115,175930383720496),(1120,1612349146650828841),(1123,436900847075967036),(1126,1585329197751713809),(1127,1261030437330010129),(1133,4169450602750603296816),(1137,1396163716931960863),(1144,1261038134985170951),(1145,2629913),(1146,270242367599198228),(1147,279249566853939220),(1149,1153061709319880894),(1151,9408965508355497320607),(1152,4169428084752130891798),(1154,1126024165952250003),(1156,436899746759032880),(1158,66499000599473590939918484),(1162,123159530414176),(1166,792729752423358609),(1170,1720444883154198590),(1171,123314603042287727034376258),(1176,16913170553),(1178,8855473099851636269140),(1186,69824827088921),(1188,13577375657532561612848),(1193,1071978770997698705),(1195,954848893111279751),(1202,1139540462862303411),(1204,1585320401255964703),(1206,175929444237353),(1207,136354744402004),(1210,572010485097603134),(1211,1396149973036507155),(1221,136354743648341),(1222,16644866260),(1223,1657386792661942313),(1224,15301812310),(1226,119687567288493311217205314),(1227,1612358493171146822),(1228,8120664112),(1229,136353871233108),(1230,16644866134),(1237,138553767657556),(1238,74959894786179616807723128),(1239,136354743689336),(1244,1148557009375576286),(1245,9445881522747390484639),(1246,1148557009375445182),(1248,1261054627659587589),(1259,1265537886321950728),(1262,7932955736241568268447),(1263,175925082054687),(1264,14610298719827592069161),(1266,66522131382292),(1268,76471568700152851159310493),(1269,10920936392637465042952),(1273,572008833883791389),(1274,1860034478551121945),(1279,76473265944715673285705885),(1280,176475777458198),(1287,8228216247351033626654),(1288,1148557009912430780),(1289,1771072099553237975048),(1296,49872359509706200636923921),(1303,125358553669732),(1310,572017632325533727),(1316,1657386792527863825),(1317,508966138031079441),(1319,4169459609949858037808),(1320,120960977641620),(1322,1585320400987488287),(1323,227055460081686),(1326,10478448742390829391892),(1330,563003285842878486),(1333,8120680496),(1334,175925551824927),(1335,12544222866020157857817),(1337,9445881516150320652447),(1342,6004316229888901275515296751599620),(1345,9335178530960543547549),(1348,175926021529617),(1350,999917328870400135),(1352,175926021627933),(1353,1153060607593439420),(1364,1261030437329993745),(1368,1860034479021023257),(1369,1540287703248461831),(1372,131957436235919),(1375,202317723689001),(1378,1139536613564719249),(1383,1116994424628510761),(1386,1783483730783207455),(1398,1148522919883980959),(1401,9445872513899338105005),(1408,9150287705672744869909),(1414,1148555356684542047),(1420,9408956492908697215096),(1423,3023169),(1424,9297983259302731743356),(1427,77078356138405333248000157),(1435,5172633491494854327299237135769750),(1437,1585329197751697425),(1439,6752310067929776644246),(1443,13577312605487772336145),(1444,175929444253713),(1445,932341890627657873),(1446,508960090515554321),(1453,1261055726500126740),(1483,8523220018653901873302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b61e2811901d1 0x4a41dd80cb0635 0x1b04155806d132a 0x1fa43c4808f0262) (w 0x21c13e406d8222 0xe7c1bb84db010f 0x20cc043409585e2 0x1b404a83cd07ba)) (q (w 0xbc455c8b3702aa 0x11743fa84fb11fe 0x1c0bd87df0242 0x11cc024807d005a) (w 0x1b7c06c876d0a96 0x1e2400a80cd01a6 0xe243da805701ae 0x176a036c39f0d3a))) (q (q (w 0x12640a7814d016a 0x1b43fe83ef00fb 0x35c06684730aa2 0x1e24024882f00ae) (w 0x1fd409080150fd2 0x1ed40bd87df08ba 0x1a7401680070712 0x200c18d4049873e)) (q (w 0x34c36f8b190662 0x2dc00a87090aa6 0xb4003817b0fbe 0xe7c34e87e90f12) (w 0xf9409083890f6a 0x1241f2837f0092 0x63a02bc3890f6a 0xd0423182910106)))) (q (q (q (w 0x2c6417883d9091e 0x31c06c86df0eda 0x1ff402b847903f6 0x11743fa87e900fa) (w 0x1c242a88553105e 0x205405b8789002a 0xb4003817b0fbe 0xe243da804907ca)) (q (w 0x15e1cf869d0242 0x2d6c56a80930a95 0xaa45628b190dbe 0xd144b683010d82) (w 0x1fa43c4813b046e 0x1b61f288cd0cf2 0x2b140ab83a903e1 0x1f6282836b024a))) (q (q (w 0x1c00a806d02c9 0x183c2bc85d3005a 0x1ed41cf869d00ae 0x11743fa80490712) (w 0x15040ea40158242 0x1e411380311292 0x1f40ac89ad00d6 0xec01e86c10162)) (q (w 0x1ff420f84630e72 0xed433c8357002a 0x109c3ba88cd0852 0x15c2bc860f0c6a) (w 0x5ec3ef804907ca 0x108c01683890f6a 0x1a743f480070242 0x11741cf87f50f12))))) (q (q (q (q (w 0xb61448096802b 0xc617d839d0e71 0xd641f4403b861a 0xd9c07983848093) (w 0x56c00084a080af 0xc4395803b0e72 0xc61e580e28003 0x265a01dc0030e85)) (q (w 0xde443a406d8802 0x20e271868c80fb 0x21e07d81b1167d 0x1e8a049c4e30ebd) (w 0x119c00040958532 0x26e23088b2812f 0x26c058c43d0f69 0x26c3da8423080a))) (q (q (w 0x2de0c48000816b 0x1b4205fc0ed0a59 0x17ba06dc79707e2 0xa1c27c40e38226) (w 0xcd40b840ff81da 0x44622a87ac8217 0x2252089c4df06f5 0x125c32c411589f6)) (q (w 0xf941f58531104e 0xd644278639084e 0xa34324864706ae 0xc0b7411989ea) (w 0x10540f841298ec2 0xf7422b412b881e 0x4c62348000825f 0x37a0a6c1510981)))) (q (q (q (w 0x14dc17540df8a26 0x55e156819a829f 0x46a0adc45503c5 0x914000411b8826) (w 0x5d60c1800082cb 0x20bcc46b0001 0x118c000417b88be 0x60e22c800082ff)) (q (w 0x20c4c23f0001 0xa140004187830e 0x66e0d38000831f 0x20cfc1af0001) (w 0x6b40004185830a 0x60e48000834f 0x6420d5c1bb0371 0x6ec12541918376))) (q (q (w 0x6be0dd846c835b 0x6c612682870a9d 0x6aa0dcc535062d 0xc346406580ca) (w 0x13640d241bb8d3e 0x31c140827f0596 0x67e417819f14ae 0x39607580e501c1)) (q (w 0x3ae19f81ab04f5 0x52e267814b0261 0x122c08a82ff09ed 0x221c46041a589f6) (w 0x6c0f441c98c82 0xf541e58011002e 0x5e24482ed0023 0x19200dc3ab065d)))))) (q (q (q (q (q (w 0x594100406580d2 0x132202ec18500ba 0xbc459b416582ea 0x3ec05441858832) (w 0x592054c18f034e 0xc6a07dc18f0582 0x7843f74047808e 0x7460d281f082cb)) (q (w 0x420eac4db04d1 0x101c29c82ed0812 0x7661ab83f48023 0x6a0efc23b168d) (w 0x2c9c0f8840f07a2 0x6e29a82970372 0x27a02ec49100b9 0x1e7436880db059e))) (q (q (w 0x1c204fc7970ee6 0x160c52a875b0666 0x213c32088150c96 0x2a3405741b98c92) (w 0x78e131826b09b6 0x1d0a0f4c4fb0a39 0x7541c241f382fe 0x20eac0f712ae)) (q (w 0x1c2000c27903de 0x1e7436880db0eea 0xdb40f840718f2e 0x7be14b8535034a) (w 0x5e2038537002d 0x74629c840903a1 0x17c1ab83ed0851 0x2ea0ffc2f301d2)))) (q (q (q (w 0x24c205dc5af110a 0x153449841ef83de 0x1ca2100c2c70da2 0x1ca104ca6b0542) (w 0x43c0a9836900ca 0x19617880f9030a 0x9f2039cac503e1 0x93414380ed10e2)) (q (w 0x43e10385c681db 0x14c424b84c303d6 0x25b418082cb0526 0x25a41244153846e) (w 0x3820c2c1a903b2 0xb6408c41a9951a 0x177418082cb0526 0xc1a08cc4f50c96))) (q (q (w 0x14dc0f440af815e 0xd60c6803483d3 0x7c2103c4db0351 0x4ac0a9420d921a) (w 0x4ae27d8125158a 0x32408c812713c9 0x13d432585dd0602 0x7040b981d48193)) (q (w 0x64101820b0356 0x3243688a0f039e 0x4ac35981a303ce 0x22cc22486710f36) (w 0x1a34002829f0526 0x93407681970602 0x221c427863909ca 0x191c2ee85830b52))))) (q (q (q (q (w 0x13d432586410c92 0xde43b9879d0a36 0x1e8411b87970ebe 0x138c3d284fb03e6) (w 0x8dc43840ed89be 0x192c2ee8931028e 0x7cc3d080ed09ea 0x10bc45940ed89c6)) (q (w 0x263c0f5835902e2 0xb4c29884970986 0xc0450782cb059a 0x191c2ee863914da) (w 0x13ec4cc84f50c96 0x3b41bc851b0f4a 0x138c3d082370f2e 0x215208cc4df03e6))) (q (q (w 0x1e6c27b819900ce 0x5c11b84970442 0x1e9429b81b7028e 0x3b427187a1001e) (w 0x137c272811903e6 0xabc16c809e802f 0x65c18086d10d66 0x8dc3ca84950a5e)) (q (w 0x1924427864b0bba 0x1e8400b84e509ea 0x22b2033c1f309c6 0x8c44f5870b004a) (w 0x171411b81991566 0x190440a864b0b52 0x4bc106402589ea 0x72c012879b03ea)))) (q (q (q (w 0x198c359885f0586 0x1d7c53681ff0da2 0x13ec002867100ce 0x1e543b9879d0f4a) (w 0x177411b81010f2e 0x18e4324884f0c96 0x5c27284f50c8e 0x137c0f984e30f42)) (q (w 0x19e149810e804b 0x138405080730f31 0x46c03381dd01ce 0x3c21b807102b2) (w 0xb2c3208887102a 0x1433885dd0602 0x1e743b981390d66 0x266432585830f2a))) (q (q (w 0x213c3d284fb09ca 0x13d432386390c92 0x8dc012868d002e 0x138c3cb87a103e6) (w 0x1d6c0fd831880cf 0x4bc02c407196b6 0x1b440b581f501be 0x112c3cc817d00e2)) (q (w 0xd5c1ac80670f36 0xa7c33886b310c2 0x266400281390276 0x1e543b9879d046e) (w 0x192c2d485830f2e 0x19244278641102a 0x1a3427a86470c72 0x7cc3d08017004a))))))) (q (q (q (q (q (q (w 0x138c3d284fb09ca 0xd5c1ac85b0800b 0x2443086f100ce 0x4144788023053e) (w 0x1e7411b899903fe 0x192c2c185dd0ee6 0x191c31c8649109e 0x11e43d284fb09ca)) (q (w 0x2054002875f01b2 0x9434684f50c82 0x1e543cb81f30f42 0x29f2002c4e3002e) (w 0xa4107820b015a 0x11141588597054a 0x8dc180899901aa 0x192c2d485830bba))) (q (q (w 0x191c31c8649109e 0x16c412a402989ea 0x1661ab8359124e 0x9434680290009) (w 0x1dcc3ce879709ca 0x5c3ca81f30f42 0xd3c018400589c6 0xc0414f82cb10b6)) (q (w 0x13d432585dd12da 0x143d282370a6e 0x137c0f984e30f42 0x1acc1658a90800b) (w 0x3c00d8507137a 0x6e3058670802f 0x1d7c00280171261 0x13d432585dd09c6)))) (q (q (q (w 0x14d427281a4802f 0x138c002800f0f4a 0x105420781f109be 0x125c0e44017802e) (w 0x13d400289311372 0xb541b9402583e6 0x146c27a8025141e 0x1e6c00b81f309c6)) (q (w 0xd1c2f2401789c6 0x295454487750412 0x203436880db0596 0x3c29a89bb0a0e) (w 0x1e5c3ce80050972 0x177427187950f36 0x213c32088870c96 0x7cc00b84f50c92))) (q (q (w 0x96271875f1262 0x1234338823d099d 0xba4293887b1512 0xc629a800f0596) (w 0x1394257878f089d 0x1e9429a803111f6 0x17742718005001e 0x13d4324884f0c96)) (q (w 0x9426f83e503e6 0x9627187970ebe 0xa7408a811d03e1 0x13dc5768451049e) (w 0x29cc272850907e6 0x1400784fb0a6a 0x190401282c70da2 0x138c00b879509ea))))) (q (q (q (q (w 0x8f400d40679262 0x4540a5829f0576 0x3c29a848b09ca 0x192c2ee84e303e6) (w 0x24c40028641110e 0x19c209841b03e2 0x190401282c70da2 0x1e6c00b879509ea)) (q (w 0xc444d401789c6 0x24c425585350aae 0x7cc27a864b0bba 0x138c3af8005002e) (w 0x3c0f787948037 0x1400b84ab09c6 0x1904272820109ca 0x138c002800f09ea))) (q (q (w 0x141a00bc01b002e 0x139449881d10806 0x1d7c00b8005001e 0x1144111401b89c6) (w 0x1e5447186d10a92 0x66427285090022 0x1429c81f3001e 0x138c3d2864b0b8a)) (q (w 0xb7c27281d08023 0x3c3d280110f36 0x13d4002801709c6 0xe24008c4df0036) (w 0x2d2458f81de802f 0xbd4172829a8037 0x540554025801e 0x266a00ac4f10f46)))) (q (q (q (w 0xde4251403189e2 0x172018c03109e2 0x1064032405d858a 0x19e427818480cb) (w 0x2062038c35100fd 0xcdc012407381a2 0x3c0e14025852e 0x2ae00784f6813f)) (q (w 0x27fa056c00f0a21 0x3c29f40d1801e 0x3b600782e681ab 0x53a073c00f01cd) (w 0x3c129410f801e 0x29600780a4822b 0xb2083c00f020d 0x3c576402d801e))) (q (q (w 0x46e007823c8233 0x3fa08ec00f08a1 0x3c00040ff801e 0xfbc188806c8003) (w 0x32c1ab8866801f 0x32e2af830280db 0x49e30588f3119d 0x1a82083c3dd020d)) (q (w 0x20e2095c7a7073e 0x152c1cd413982a2 0x3a406b80cd08e6 0x53e43a868e8297) (w 0x109a0a9c39d0029 0x11841a1416b87f6 0x1e94018801509de 0x5404d815102a6)))))) (q (q (q (q (q (w 0x5bc206401589d6 0x54e034809e8063 0x196200ac4e50029 0xd4c3f0416f83c2) (w 0x1b0c00186b4830b 0x6de0cd827a834b 0x70e3b080170ee1 0x7263d480170f91)) (q (w 0x1dba0d0c1a10f8d 0x5c3d541298252 0x5343d741cb8fae 0x41c0c4891c829b) (w 0x443d3410782b2 0x74600883e28313 0x1d7a0ddc1510375 0xb0c54141d585ee))) (q (q (w 0xa8c08b41df802a 0x45e06588db055e 0x1fda0f0c3890f6d 0x61422e84f50f62) (w 0x7841bc83ef0896 0x212c0408b2083df 0x592040c015049a 0xb4c2e3823100b2)) (q (w 0x23c423c81ff02e6 0x9ac180834b0046 0x16a440a884f0c72 0x23c2ee85c50b06) (w 0x192c32086490c8e 0x2b3c14f84f513ca 0x3640bf8197046e 0x1fb43c684f304da)))) (q (q (q (w 0x1fdc0f0839f0d3e 0x14ea02cc01508ba 0x6340e08b210326 0x59600a86e102e6) (w 0x8440d2804f0295 0x9a404780c113ca 0x65c11b829f02ca 0x213c3708081031e)) (q (w 0x192c32481b90b52 0x112c126818509ea 0x11743fb80590252 0x7841bc81ef0ffe) (w 0xe7c3f6878d0d3e 0xf8202cc37d002a 0x5bc0b8408187fe 0x11dc0cb894906b2))) (q (q (w 0x177411b86f7131e 0x18e4320882f0c96 0x61424c84f50c8e 0x11743d9842f0896) (w 0x164001838902fe 0xb4c0d180ba82cb 0xc0435a8293055e 0x8dc29e819711e2)) (q (w 0x17743bb84f3159e 0x1a3c27a864b0b06 0x2ee00a826d0006 0x5fc22e87b3029a) (w 0xe2402c8003073e 0x3040fe81de82e3 0x73a0d2c015049a 0x79c0d180c902be))))) (q (q (q (q (w 0xa7c14981a50d6a 0x1ddc11b81970602 0x221c32585830bba 0x1ee427d84f50c82) (w 0x4a422581850006 0x11743d9816502e2 0x164001868f02fe 0x3261c4814d073e)) (q (w 0xe2406480b50f51 0x16600380590006 0x6fc2c083c500c1 0x162030c0d9103e) (w 0x1a3a02cc39d002a 0xae404f40b588de 0x1c26f80588193 0x1a72003c39d002a))) (q (q (w 0xe5405a40598106 0xfa02cc00700b2 0x16404983e307de 0x1c10280070022) (w 0xa2c3d3403f80b2 0x16604984e30022 0x19c4037811b0269 0x37c0c583bf01a2)) (q (w 0x13fc10d8263011e 0xb0c28c851712ca 0x20e00a8007024a 0x20c026c04d0d65) (w 0x20d43d282d70f3a 0x1b4425c842f09be 0x1c00887a705c6 0x17744a981d48107)))) (q (q (q (w 0x5b427a84970c96 0xb8c36884470f36 0x20c1da88b507ca 0x1e9c16b817b159e) (w 0xfc08080070022 0x344097804c81a3 0x1e7426f87a50106 0x5ec56780110f4e)) (q (w 0x138c01f8101000e 0x6a2041c0070126 0x123c05e81f1082e 0xb0c0ae8a930a1a) (w 0x13400a808d0822 0x1e943ce84230a82 0x1e9c17186d109be 0x5405b80070022))) (q (q (w 0x4dc10b80c881a3 0x5644a9806b1696 0x5405b83df00ba 0x22d433883e5009a) (w 0x1e7406883b5013a 0x137c3d282d70f42 0x443d382e30da2 0x1e9c3d08149000e)) (q (w 0x138c00380110f2a 0xfc02c80830126 0xfdc132404d800e 0x134067405980de) (w 0x11743fa405d800e 0xcf2037c04d00d7 0x213c4bb813d1382 0xdc40b882f0afa)))))))) (q (q (q (q (q (q (q (w 0x2bc2e985d70bb6 0xb5c56788b712ea 0x1c3d18601046e 0xfc080806f0fd2) (w 0xb0c00a804d0eda 0x54026817f0ff6 0xe0c1fe403780ba 0x46402c80e680bb)) (q (w 0x78c0d4818b09b6 0x17436f841901ee 0x2b3c1a480af0016 0x5443fd87b50586) (w 0x1bc3b680070f46 0x1ff401f810102fe 0xde00a804d006e 0xda02cc58100cd))) (q (q (w 0x13400387a309d2 0x2704074830e806f 0x15f4427813d14de 0x175c2ed882f0bf6) (w 0x22dc4ba85d30baa 0x1ea033c23705ae 0x27c2988069042e 0x6a401783270232)) (q (w 0x98c26d8251049e 0x1fec27d826b0a06 0x1e8c0a887b50832 0x81a017c015000e) (w 0x5418382650026 0xa740a981548027 0x4c12e80c50116 0x62c0c6811901e2)))) (q (q (q (w 0x10643fd84fb005e 0x1c3d181510f6a 0x161c52e4013802a 0x1a42ea80c702aa) (w 0x2ac4b688f50232 0x1064009829f0582 0x2b3c11b80670ffa 0x12b433c87e9085e)) (q (w 0x1b041e0805d0dbe 0x5fc08080371602 0x1fec01f876d00de 0x1c3d181510f6a) (w 0x1e8c2748015009a 0x26a009c04d000e 0x168c11c402f82a2 0x5401a40379676))) (q (q (w 0x4e2308012806b 0x99a01fc4e9005d 0x54134404d802a 0x19e00a826a80bb) (w 0x2ca034c0150181 0x54061406f802a 0x22e00a824c8107 0x62a049c0150301)) (q (w 0x540c6409d802a 0x2ce00a82c2815f 0x132205bc0150581 0x541ad40c1802a) (w 0x32600a84ca8187 0x2aa067c015097d 0x5410c40ab802a 0x37e00a84fc81a3))))) (q (q (q (q (w 0xb22046c0150119 0x5428440e7802a 0x3de00a85c681e3 0x2b2004c0150011) (w 0x5428f40ad802a 0x4be00a85208237 0x35209ac0150a45 0x5429640d5802a)) (q (w 0x4f600a8546826f 0x292087c015021d 0x5409640a5802a 0xb600a802c825b) (w 0xc220a4c0150aa9 0x5412b414d802a 0x57e00a83a682a7 0xa1a0b2c0150a79))) (q (q (w 0x54144416d802a 0x2f600a80bc82e3 0x3fa0bdc015030d 0x540c740ff802a) (w 0x5d600a81748303 0x6c205fc015017d 0x5407d4185802a 0x2a600a80a881f7)) (q (w 0x7a2014c0150051 0x4c1fc4015802a 0x4c48a4187800e 0x61c3e2802f000e) (w 0x61e00980070f2e 0xe843d1418b871a 0x63e1c8869c831b 0xb820cbc4390ff5)))) (q (q (q (w 0x1e5401080070746 0x62c0c384e3000e 0x636003818c8043 0x13a41d9802f063d) (w 0x634003818b0347 0x1ed2010c1870042 0x138c3da41118222 0x2c600380b0830f)) (q (w 0x1f120c6c1890f45 0x13a40c641a58392 0x84271818c8353 0x63c0d241b1800e) (w 0x840d887b50026 0x65c00381a8831f 0x840d287fd002a 0x1b7a00ac0130362))) (q (q (w 0x203408782cb00e6 0x13a40cb40738a6e 0x2c043fe801300e6 0x4040038021031a) (w 0x1ff4203818f002a 0x4c0d281b10f6a 0x1c0c681b50042 0x6d40c640158042)) (q (w 0x1f2400287c48043 0x1ce0e881a2800b 0x11f2087c3930029 0x43c00a8013000e) (w 0xc2009c0150742 0x4e00980070316 0x1c00ac45d0f41 0x25240b7810a8063)))))) (q (q (q (q (q (w 0x25b423b86f7098e 0x191c2ee882f0c72 0x8dc217864b0c82 0x13d4085c49902fe) (w 0x1e6c01887a3031a 0x43e1c9844b000e 0x43c28280070129 0x27406040958726)) (q (w 0x138c04a409d8156 0x1444eb8aa8821f 0x21c4f4809e8317 0x21e045808d01c2) (w 0x1f7a035c10f00d5 0x2360bf844b021a 0x1e1c05e80350cf1 0x7740f581e5010e))) (q (q (w 0x1fec1bc807701ee 0xd6092817f0026 0xffc5278049108d 0x1dc01a86c10782) (w 0x1b7c3c4809506f2 0x1f1403e869d147a 0x1f7c24c817f046e 0xb4416d82cb0896)) (q (w 0xd6035810f011a 0xd2024c4990c41 0x64c024896d053e 0x22c04682cb13ba) (w 0x8dc3e28a3d0dbe 0x112c3ef849902fe 0xe34035810f0026 0x2fc04e80fe806b)))) (q (q (q (w 0x7b2024c01302da 0x160c1e081e70c36 0x23c05e81050d82 0x31c1eb80af00ba) (w 0xc0414989df0116 0x176c4b6829f046e 0xde403b878900b2 0x1a740358013012a)) (q (w 0x1fec01a87fd0092 0x2b5203ec17f021e 0x13c0f280930b26 0xa0c0c981c50382) (w 0xc044b682cb00fa 0x10bc02c85db0b4e 0x2541bc80770116 0x5fc0098789046e))) (q (q (w 0x1ff4024869d00d6 0x16608787fb006a 0x1de00981330229 0x58c0a981ad03b5) (w 0x2c18e8077018a 0x15c0aa81ab096e 0x23fc55c821d06ca 0xbc400c841900ca)) (q (w 0x1402c86df01f2 0x5fc225808b000e 0x13ec03584b90026 0x1fec01a87fd0092) (w 0x2ac5794005821e 0x14dc0a382ef0672 0x1fec3fe84fb000a 0x13a40098035021e))))) (q (q (q (q (w 0x46c4ab4005812a 0x2e06880ed0356 0x1072002c3930009 0x54400a401980aa) (w 0x5600280b5000e 0x6340b681570779 0x2d404580070d1a 0x5402a8013000a)) (q (w 0x2d200ac005016a 0x1c20e800500aa 0x178c05a4015802a 0x5fc00a8237000a) (w 0x2d40038020802b 0x2d400c8015000a 0x61a00ac005000e 0x1400a82f9000a))) (q (q (w 0x6600a8945000e 0x1c00c80730319 0x116c3d04019800a 0x6401f8019000e) (w 0x222c05181108043 0x1416e8021046e 0x64279817f002a 0x18142ee82b6806b)) (q (w 0x2994422837f0786 0x1e5c06d890101a6 0x1e740bf82370286 0x34c225879b0ee6) (w 0x141d980150f2a 0x4c01a87a7005a 0xe8400380210032 0x5600c803f0032)))) (q (q (q (w 0x322002c0050161 0x1c061827f0016 0x5c40bf844b0116 0x26c002400b8026) (w 0x6402a80308033 0x8426f810a8043 0x1e6c3d1818d09ea 0x140da844b000e)) (q (w 0x641e98102800b 0x37c04780c7083a 0x2c07a80ef01c2 0x1c00a86d1074a) (w 0x4c00281710116 0xb417880ea8043 0x33c09780210f4e 0x2c07a80ef01c2))) (q (q (w 0x22c00383a50da2 0x5c400a817f0896 0x6402a8013000a 0x1e27087a2800b) (w 0x2e00284df135d 0x382009c0051165 0x13200ac06f0106 0x53200cc08302f6)) (q (w 0x64070806f01e6 0x8604581810152 0x19a018c0051339 0x524070808302f6) (w 0xfe0028452806b 0x143e981950225 0xc1cf869c8093 0xdec0a88007009b))))))) (q (q (q (q (q (q (w 0x2aa024c0130092 0x1df202ac0e5026e 0x143bc40578006 0xd201dc0050076) (w 0x6040cd81a70156 0xec09887f4806b 0x26bc26f803b8026 0x1e8201dc0050076)) (q (w 0xe7401d4059812e 0xec017805900cb 0x16614580128077 0xee01d8065007d) (w 0x4c026c04d06f5 0x5ac19285ee80cb 0x1fea033c77502a2 0x77a035c0050efa))) (q (q (w 0x4d41ee84cd039a 0x1a6416889e080df 0x2ac2208203118e 0x1452039c3ef053e) (w 0x1de0e68517099a 0x8bc15784410d31 0x1cc03b407d87de 0x1e243f483ef060a)) (q (w 0xa8c25240738006 0xed403bc8c70952 0x1f41f7830500e6 0x1ce00187890fd2) (w 0x20e16d82d10b5d 0x1b04182807d00e6 0x1fa43c483ef00de 0x8a443e406f8006)))) (q (q (q (w 0xeec15188010b5e 0x1dc1f783c50882 0x1f4041807d07de 0x1bc03486c1060a) (w 0xc3f4878907de 0x213c492806680df 0x176c0de882f0afa 0x16bc23b85d30bae)) (q (w 0x1f41f780b913e6 0xfbc182807d0106 0x18ba033c7e90f12 0x1ac009800300de) (w 0x1bc00187f480df 0xec009806500d6 0xecc00383428077 0x4c1bc81510076))) (q (q (w 0xe74003c00b000a 0xfc017863a8077 0x1a72003c0070076 0x4a43b6403b8376) (w 0x1be1dc87f480cb 0x4c1bd80030271 0x4c0a8896f00b2 0x1540c24059800a)) (q (w 0x22c00c803b06f6 0xde402c80650302 0x102c3ea403b8026 0x20202ac0050fa6) (w 0x16b41da80a50406 0x174c3078573084e 0x1c6c3b4800f06b2 0x1fa007c0fb07de))))) (q (q (q (q (w 0xed40528213043e 0x233421381610cf2 0x67c13d860f01da 0x1fa4360800f0fbe) (w 0x4d401a80fb0f12 0xec080806b0006 0x12e42a083ef0302 0x194045851b000e)) (q (w 0x3e009837900b2 0xc09a80670d81 0x1504007804d00d6 0x4c28d80070972) (w 0x14009815112de 0xd61ce800f8016 0x3da01dc179001d 0xb444b6804502de))) (q (q (w 0x174c307863505b6 0x8dc036876910fa 0x1dcc23289350076 0x4c1f7802f0f3a) (w 0x13cc22a80070972 0xfa003c035001e 0x1f12003c007006a 0x1f1c00981a1076e)) (q (w 0x1c3dd84e7000e 0xe3c3e94007800a 0x1c1c387aa801f 0x3c0028743000a) (w 0x3e00280070f56 0xde402a83990685 0x1400387d5001e 0x1a01ac4df001f)))) (q (q (q (w 0xd43e98a2f0732 0x3e2708005001e 0xd60bb884103cd 0x15201dc98b0f45) (w 0xe5c003403f89c2 0x114007803a808b 0xe84003400f800a 0x9640e54007801e)) (q (w 0x3e00380050fa6 0x53c3fa80250ff9 0x13840074025800e 0x116276818c8077) (w 0x10840f8841301a9 0xb9429a80f1023a 0x11342e9802a809b 0xae16a826f058e))) (q (q (w 0x4d436f86c10242 0xc7c3fe8535009a 0x2202ac00706f2 0x11342bc80850046) (w 0x3641f8802b058e 0xc640ee843e8013 0x8c23c819d01ee 0x2054443834b020a)) (q (w 0x18f431a85c50b06 0xd745258a490196 0x77c33c847b0476 0x1fa43608069020e) (w 0xde418f87fd09f6 0x2436f80d91202 0x1fec02a806f0282 0x1243b6803102a2)))))) (q (q (q (q (q (w 0x1c002803b0c02 0x19fc1ac80608057 0x57a029c05300be 0x8c02cc0e90122) (w 0x176c2be884f020a 0xac24d80530bae 0x1fa430089010282 0x15403780d902a2)) (q (w 0x12401d876d0ff6 0xde418f81210062 0x8e01d87fb0062 0xae00281590259) (w 0x3e00784e70045 0x8e07080e71209 0x860078021007d 0x60404582ef036d))) (q (q (w 0x8e00a80228063 0x143a184df0041 0x5d400080c08043 0x69c13f827b0672) (w 0x22c00c80ad0046 0x1ff402280310302 0x1f4c21b830b001e 0x600280070042)) (q (w 0x3e00280070715 0x6602b80051321 0x46002800f0022 0x8636f804d0699) (w 0xb1c2bc80390901 0x1f7a004c3f10012 0x600080110306 0x4606c8ab1093d)))) (q (q (q (w 0x17742e285830039 0x129a00ec0d90c36 0xabc47a80238086 0xd5c2da804700be) (w 0xb3400e8429007a 0x36424d801105a6 0x8c0304011878a 0x4421283ed00be)) (q (w 0x4606c849b078a 0x183c00e82d31561 0x8b400e4023884e 0x17a018c42b1212) (w 0x126c01883591402 0xc601183ed01b2 0x2017c453005d 0x1c095400182f2))) (q (q (w 0xde400b80248073 0xee1cf868e804b 0x9401d80031071 0xe0b3803906f6) (w 0x1c012c41d0319 0xe400580028073 0xe743fe400382ce 0xd7a005c007001e)) (q (w 0x62007c001046a 0x240104019800a 0x4c1ce87d30c02 0x1db400280030016) (w 0xe743fa4003873a 0x641d880190006 0xe7409e87fa8007 0x1fd401687f68043))))) (q (q (q (q (w 0xe744d740218042 0x64002800b0042 0x632001c3970006 0xe00380030c76) (w 0x106c08c80b7075d 0x14cc27d870d0a56 0xe600c88388043 0x40400b80bb0ef9)) (q (w 0x13d43238639157e 0x70a01dc001000a 0xec3b181290052 0x13d43238639157e) (w 0x1c0008601002e 0x130c58f805e802f 0x7423f849701d2 0xb2c16982cd0a62))) (q (q (w 0x126c3e982370062 0x8c1f683e501b2 0x400288b30fd2 0x13ec0b286c10022) (w 0x18043f48acf0ff6 0x1400088b30202 0x5c4d74011873a 0x441ce80050006)) (q (w 0xe4001800b002e 0x1c01c80248023 0x641ce87fa802f 0xc040448a10803b) (w 0xd3c05082cb0156 0x125c29984fb046e 0x192010c0010042 0x4c1bc8011073a)))) (q (q (q (w 0x38a008c0190762 0xc940a281d90eea 0x2442c5857d109e 0x23dc2e985d70bb6) (w 0x34c1f882370602 0x10440840238002 0x406980351426 0xffc1ab80a6804b)) (q (w 0x23c47a81d301ba 0x6c5868b4c8053 0x12e421b81ae8037 0xc60028001005a) (w 0x1d6c0ec83ad02d5 0x176c2c5884f028a 0x8dc18080230ba6 0x406983f10006))) (q (q (w 0x1d40d6807a8047 0xc84091828303ae 0x10b400680fd063a 0x5a40fc813f0322) (w 0x2cc1ee81df00ba 0x14000808b00d2 0xd652881f0801b 0x1740ae81f9013d)) (q (w 0x12cc08f80ab053a 0xc541bb815b06c6 0x22c21080350642 0xd627d800d005a) (w 0x16c14181b30359 0x1c4031807901fa 0xc74258815b06a2 0xe600081610116))))))))) (q (q (q (q (w 0x12c01c80290069 0xb6400686c1004a 0xc43ef80230596 0xfc406982710cf2) (w 0xde408082370286 0x1f4c3f487c509f6 0x74008802d0f12 0x2c00c84b90026)) (q (w 0x140008003002e 0x52c02c88f6801b 0xac0be813b0d82 0x19e4450857d109e) (w 0xc0400d85d70bb6 0x1fa427d8003046e 0x1400087890fa6 0x19e423d8a208037))) (q (q (w 0x2cc01581df00ba 0x8e00084fb00d2 0x169c04c884f02bd 0xdc0e2818b078a) (w 0x33406b81f70326 0x22c0018237018e 0x45a012c00100a2 0xfb4105829308fe)) (q (w 0x9c4007812707ce 0xc11b835d004a 0x213c0a5400f8002 0x7040c885a7003e) (w 0x1740ae817303f2 0x7dc5cb81930156 0x22c11b84b9018e 0x7e0028001005a)))) (q (q (q (w 0x5cc2ed802700b9 0x8dc08481c70b02 0x228c26140258002 0x11ec107820b0382) (w 0x1740ae81cf02e6 0x12e414f8293055e 0x9e0038001046e 0x24442780e902bd)) (q (w 0x9c4b688f50bb6 0x7c012804b009e 0x3c33c81f50842 0xc43ef8033002a) (w 0xbc400d80230d82 0x1f4c3c4800d0dbe 0x22c01687c50fd2 0x8dc00e801104da))) (q (q (w 0xc00580130032 0x2e0028001002e 0x140058019135d 0x25b2005c397073a) (w 0xebc4fa829f0ba6 0x66436882770042 0xb43af800901b2 0x62423287a7031a)) (q (w 0x1e5c45980030ee6 0x1400080170016 0x1400589ab000e 0x1c005818d0742) (w 0x2634001c36b0003 0xc000802f000a 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h100 h108 h116 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1128,Z2408,Z3721⟩,⟨(R (R Z405 u68 68) u104 104),(R Z1392 u123 123),Z2766,Z3921⟩,⟨Z565,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z3143 121),Z3999⟩,⟨Z908,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3437,Z4088⟩⟩,⟨⟨(R u1 Z36 1),(R u85 Z1170 85),Z2433,Z3787⟩,⟨Z474,(R u32 Z1501 32),Z2815,Z3939⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4016⟩,⟨Z957,(R u108 (R u100 Z2266 100) 108),Z3508,Z4120⟩⟩,⟨⟨(R u1 Z104 1),Z1215,(R (R Z2619 u52 52) u59 59),Z3858⟩,⟨Z504,Z1544,(R (R Z2880 u52 52) u64 64),Z3958⟩,⟨Z723,(R (R Z1957 u98 98) u104 104),(R Z3315 u96 96),Z4036⟩,⟨(R (R Z1011 u28 28) u52 52),Z2342,Z3577,Z4136⟩⟩,⟨⟨(R Z296 u69 69),Z1326,(R u116 (R u100 Z2687 100) 116),Z3895⟩,⟨Z533,Z1571,(R u58 (R u57 Z2948 57) 58),Z3979⟩,⟨(R Z826 u96 96),(R u121 Z2096 121),Z3341,Z4055⟩,⟨(R u21 Z1078 21),Z2377,Z3633,Z4152⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),Z2416,Z3746⟩,⟨(R u65 Z434 65),Z1424,Z2790,Z3926⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z3187,Z4003⟩,⟨Z924,(R u108 (R u100 Z2251 100) 108),Z3458,Z4097⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1187 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3810⟩,⟨Z484,(R u32 Z1511 32),Z2832,Z3943⟩,⟨(R Z692 u16 16),(R u101 Z1896 101),(R Z3258 u123 123),Z4021⟩,⟨Z968,Z2276,Z3515,Z4124⟩⟩,⟨⟨Z146,Z1224,(R u116 Z2675 116),Z3863⟩,⟨Z513,(R Z1550 u96 96),(R (R Z2885 u52 52) u64 64),Z3963⟩,⟨Z757,(R u37 Z1969 37),Z3319,Z4041⟩,⟨(R Z1036 u68 68),Z2354,Z3604,Z4140⟩⟩,⟨⟨Z334,(R Z1339 u122 122),(R u116 (R u100 Z2692 100) 116),Z3900⟩,⟨Z544,Z1592,(R u58 (R u57 Z2952 57) 58),Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),Z2112,Z3359,Z4060⟩,⟨(R u21 Z1084 21),Z2385,Z3651,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),Z2421,Z3759⟩,⟨Z460,(R Z1446 u96 96),Z2797,Z3931⟩,⟨Z618,Z1782,(R Z3205 u122 122),Z4008⟩,⟨Z932,(R u108 Z2256 108),Z3488,Z4101⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1196 32),(R u116 Z2571 116),Z3824⟩,⟨Z492,(R u32 Z1515 32),Z2849,Z3948⟩,⟨Z698,Z1905,(R Z3263 u123 123),Z4026⟩,⟨Z979,(R u101 Z2307 101),Z3522,Z4128⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R u116 (R u100 Z2679 100) 116),Z3874⟩,⟨Z518,(R u32 Z1557 32),(R u121 Z2939 121),Z3970⟩,⟨Z774,(R u101 Z1999 101),Z3325,Z4045⟩,⟨(R u85 Z1060 85),Z2365,Z3613,Z4144⟩⟩,⟨⟨Z346,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨Z551,Z1598,(R u58 (R u57 Z2956 57) 58),Z3989⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2147 108),Z3412,Z4064⟩,⟨(R u85 Z1105 85),Z2389,Z3666,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1166 85),Z2427,Z3763⟩,⟨Z470,(R u85 Z1475 85),Z2811,Z3935⟩,⟨Z647,(R u37 Z1879 37),(R Z3210 u122 122),Z4012⟩,⟨Z945,(R u108 Z2261 108),Z3498,Z4116⟩⟩,⟨⟨(R u1 Z89 1),Z1201,Z2613,Z3829⟩,⟨Z499,Z1532,Z2859,Z3953⟩,⟨Z719,(R u37 Z1913 37),Z3298,Z4031⟩,⟨Z985,Z2332,Z3564,Z4132⟩⟩,⟨⟨Z284,Z1305,(R u116 (R u100 Z2683 100) 116),Z3883⟩,⟨Z522,(R u32 Z1561 32),(R u121 Z2943 121),Z3974⟩,⟨Z805,Z2025,Z3335,Z4049⟩,⟨(R u85 Z1069 85),Z2372,Z3617,Z4148⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z1384,(R u101 (R u85 Z2746 85) 101),Z3915⟩,⟨Z557,(R u32 Z1608 32),(R u116 (R u108 Z3098 108) 116),Z3995⟩,⟨Z897,Z2170,Z3432,Z4084⟩,⟨(R u85 Z1109 85),Z2394,Z3694,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1129,Z2411,Z3722⟩,⟨(R u1 Z408 1),(R Z1393 u123 123),Z2767,Z3922⟩,⟨Z567,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z3144 121),Z4000⟩,⟨Z920,(R (R Z2195 u44 44) u59 59),Z3439,Z4089⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2435,Z3789⟩,⟨Z475,(R u32 Z1503 32),Z2823,Z3940⟩,⟨(R Z670 u69 69),(R u101 Z1892 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4017⟩,⟨Z959,(R u108 (R u100 Z2267 100) 108),Z3510,Z4121⟩⟩,⟨⟨(R u65 Z126 65),Z1218,(R u116 Z2627 116),Z3860⟩,⟨Z505,Z1545,(R (R Z2881 u52 52) u64 64),Z3959⟩,⟨Z724,Z1958,(R Z3316 u96 96),Z4037⟩,⟨(R (R Z1013 u28 28) u52 52),Z2343,Z3578,Z4137⟩⟩,⟨⟨(R Z298 u69 69),(R Z1336 u122 122),(R u116 (R u100 Z2689 100) 116),Z3896⟩,⟨Z539,Z1572,(R u58 (R u57 Z2949 57) 58),Z3980⟩,⟨(R Z829 u96 96),(R u121 Z2100 121),Z3351,Z4056⟩,⟨(R u21 Z1080 21),Z2379,Z3635,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2417,Z3752⟩,⟨(R u65 Z437 65),Z1434,Z2793,Z3927⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z3188,Z4005⟩,⟨Z927,(R u108 Z2252 108),Z3460,Z4098⟩⟩,⟨⟨(R u1 Z45 1),Z1189,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3816⟩,⟨Z486,(R u32 Z1512 32),Z2837,Z3944⟩,⟨(R Z694 u16 16),(R u101 Z1898 101),(R Z3259 u123 123),Z4023⟩,⟨Z969,(R u37 Z2278 37),Z3517,Z4125⟩⟩,⟨⟨Z149,(R Z1230 u96 96),(R u116 (R u100 Z2676 100) 116),Z3864⟩,⟨Z515,Z1553,(R u116 Z2886 116),Z3964⟩,⟨Z771,(R u37 Z1970 37),Z3321,Z4042⟩,⟨(R u21 Z1044 21),Z2358,Z3608,Z4141⟩⟩,⟨⟨Z335,(R Z1340 u122 122),(R u116 (R u100 Z2693 100) 116),Z3901⟩,⟨Z546,Z1595,(R u58 (R u57 Z2953 57) 58),Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,Z3372,Z4061⟩,⟨(R u21 Z1085 21),Z2386,Z3661,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2424,Z3760⟩,⟨Z462,(R u21 Z1449 21),Z2802,Z3932⟩,⟨Z622,Z1785,(R Z3206 u122 122),Z4009⟩,⟨Z936,(R u108 (R u100 Z2257 100) 108),Z3491,Z4102⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1197 32),(R u116 Z2580 116),Z3825⟩,⟨Z495,(R u32 Z1516 32),Z2850,Z3950⟩,⟨Z701,(R u37 Z1907 37),Z3291,Z4028⟩,⟨Z980,Z2325,Z3524,Z4129⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z1274 121),(R u116 Z2680 116),Z3875⟩,⟨Z519,(R u32 Z1558 32),(R u121 Z2940 121),Z3971⟩,⟨Z775,(R u101 Z2000 101),Z3327,Z4046⟩,⟨(R u85 Z1061 85),Z2367,Z3614,Z4145⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z3910⟩,⟨Z554,Z1599,Z3052,Z3990⟩,⟨Z883,Z2150,Z3417,Z4081⟩,⟨(R u85 Z1106 85),Z2390,Z3668,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),Z2428,Z3764⟩,⟨Z471,(R u85 Z1478 85),Z2812,Z3936⟩,⟨Z648,(R u37 (R Z1888 u5 5) 37),Z3211,Z4013⟩,⟨Z946,(R u108 Z2262 108),Z3501,Z4117⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1202 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3830⟩,⟨Z501,Z1533,Z2862,Z3954⟩,⟨Z720,(R u101 Z1939 101),Z3301,Z4032⟩,⟨Z989,Z2333,Z3572,Z4133⟩⟩,⟨⟨Z285,(R (R Z1309 u25 25) u28 28),(R u116 Z2684 116),Z3884⟩,⟨Z528,(R u32 Z1562 32),(R u121 Z2944 121),Z3975⟩,⟨Z807,Z2026,Z3337,Z4051⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2373,Z3618,Z4149⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z1389 u123 123),Z2753,Z3918⟩,⟨Z558,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u121 Z3132 121),Z3996⟩,⟨Z898,Z2188,Z3433,Z4085⟩,⟨(R u85 Z1110 85),Z2395,Z3708,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1130 21),Z2412,Z3724⟩,⟨(R u1 Z411 1),Z1422,Z2769,Z3923⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z3158,Z4001⟩,⟨Z922,(R (R Z2222 u99 99) u123 123),Z3447,Z4095⟩⟩,⟨⟨(R u1 Z38 1),Z1180,Z2437,Z3791⟩,⟨Z477,(R u32 Z1504 32),Z2824,Z3941⟩,⟨Z671,(R u101 Z1894 101),(R (R Z3236 u59 59) u64 64),Z4018⟩,⟨Z962,(R u108 (R u100 Z2269 100) 108),Z3512,Z4122⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R (R Z2646 u99 99) u123 123),Z3861⟩,⟨Z507,Z1546,(R Z2883 u64 64),Z3960⟩,⟨(R Z747 u16 16),(R u37 Z1959 37),Z3317,Z4039⟩,⟨(R (R Z1014 u28 28) u52 52),Z2344,Z3579,Z4138⟩⟩,⟨⟨Z331,(R Z1337 u122 122),(R u116 (R u100 Z2690 100) 116),Z3897⟩,⟨Z541,Z1579,(R u58 (R u57 Z2950 57) 58),Z3981⟩,⟨Z830,(R u121 Z2102 121),Z3352,Z4057⟩,⟨(R u21 Z1081 21),Z2382,Z3645,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),Z2418,Z3756⟩,⟨Z455,Z1435,Z2794,Z3929⟩,⟨(R u108 Z595 108),(R Z1733 u36 36),Z3200,Z4006⟩,⟨Z929,(R u108 (R u100 Z2254 100) 108),Z3465,Z4099⟩⟩,⟨⟨Z61,(R u32 Z1191 32),Z2537,Z3817⟩,⟨Z488,(R u32 Z1513 32),Z2840,Z3945⟩,⟨(R Z695 u16 16),(R u101 Z1901 101),(R Z3260 u123 123),Z4024⟩,⟨Z970,(R u37 Z2285 37),Z3519,Z4126⟩⟩,⟨⟨Z152,(R u121 Z1265 121),(R u116 Z2677 116),Z3866⟩,⟨Z516,(R u32 Z1554 32),(R u116 Z2896 116),Z3965⟩,⟨Z772,(R u37 Z1972 37),Z3322,Z4043⟩,⟨(R u21 Z1049 21),Z2361,Z3610,Z4142⟩⟩,⟨⟨Z336,Z1341,(R u116 Z2695 116),Z3902⟩,⟨Z548,Z1596,(R u58 (R u57 Z2954 57) 58),Z3985⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2139 u41 41) u44 44),Z3380,Z4062⟩,⟨(R u85 Z1103 85),Z2387,Z3663,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1158 85),Z2425,Z3761⟩,⟨Z463,(R u21 Z1455 21),Z2803,Z3933⟩,⟨(R Z642 u5 5),(R Z1788 u36 36),(R Z3207 u122 122),Z4010⟩,⟨Z943,(R u108 (R u100 Z2258 100) 108),Z3495,Z4114⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),(R u32 Z1199 32),(R (R Z2592 u98 98) u122 122),Z3826⟩,⟨Z497,Z1517,Z2852,Z3951⟩,⟨Z708,(R u37 Z1908 37),Z3292,Z4029⟩,⟨Z982,Z2329,Z3525,Z4130⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1277 121),(R u116 (R u100 Z2681 100) 116),Z3880⟩,⟨Z520,(R u32 Z1559 32),(R u121 Z2941 121),Z3972⟩,⟨Z776,(R (R Z2009 u99 99) u104 104),Z3328,Z4047⟩,⟨(R u85 Z1062 85),Z2369,Z3615,Z4146⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z3912⟩,⟨Z555,(R Z1600 u96 96),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3991⟩,⟨Z894,(R u108 Z2156 108),Z3420,Z4082⟩,⟨(R u85 Z1107 85),Z2391,Z3670,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),Z2430,Z3784⟩,⟨Z472,Z1496,Z2813,Z3937⟩,⟨Z660,(R u101 Z1889 101),Z3231,Z4014⟩,⟨Z954,(R u108 (R u100 Z2263 100) 108),Z3505,Z4118⟩⟩,⟨⟨(R u1 Z92 1),Z1205,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3832⟩,⟨Z502,Z1536,Z2869,Z3955⟩,⟨Z721,(R u101 Z1940 101),Z3302,Z4033⟩,⟨Z995,Z2340,Z3574,Z4134⟩⟩,⟨⟨Z287,Z1322,(R u116 (R u100 Z2685 100) 116),Z3885⟩,⟨Z531,(R u32 Z1563 32),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3977⟩,⟨Z808,Z2031,Z3338,Z4052⟩,⟨Z1076,Z2374,Z3619,Z4150⟩⟩,⟨⟨(R Z403 u104 104),(R Z1390 u123 123),Z2764,Z3919⟩,⟨Z560,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z3137 121),Z3997⟩,⟨Z899,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3434,Z4086⟩,⟨(R u85 Z1111 85),Z2399,Z3716,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1131 21),Z2414,Z3742⟩,⟨(R (R Z429 u25 25) u41 41),Z1423,Z2778,Z3924⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R Z3182 u61 61) u64 64),Z4002⟩,⟨Z923,(R u108 Z2250 108),Z3452,Z4096⟩⟩,⟨⟨(R u1 Z39 1),Z1182,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3792⟩,⟨Z480,Z1506,Z2830,Z3942⟩,⟨Z690,(R u101 Z1895 101),Z3257,Z4020⟩,⟨Z967,(R u108 Z2272 108),Z3514,Z4123⟩⟩,⟨⟨(R (R Z139 u68 68) u99 99),Z1221,(R u116 Z2674 116),Z3862⟩,⟨Z512,(R Z1547 u96 96),(R (R Z2884 u52 52) u64 64),Z3961⟩,⟨(R Z749 u16 16),(R u37 Z1961 37),Z3318,Z4040⟩,⟨(R (R Z1015 u28 28) u52 52),Z2345,Z3602,Z4139⟩⟩,⟨⟨Z333,(R Z1338 u122 122),(R u116 Z2691 116),Z3898⟩,⟨Z543,Z1591,(R u58 (R u57 Z2951 57) 58),Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3353,Z4059⟩,⟨(R u21 Z1083 21),Z2383,Z3649,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1144 21),Z2420,Z3758⟩,⟨Z459,(R Z1445 u96 96),Z2796,Z3930⟩,⟨(R Z612 u68 68),(R Z1735 u36 36),Z3204,Z4007⟩,⟨Z930,(R u108 Z2255 108),Z3467,Z4100⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1193 32),Z2541,Z3823⟩,⟨Z491,(R u32 Z1514 32),Z2841,Z3947⟩,⟨(R Z697 u16 16),(R u101 (R Z1904 u69 69) 101),(R Z3262 u123 123),Z4025⟩,⟨Z971,(R u101 Z2304 101),Z3521,Z4127⟩⟩,⟨⟨Z155,(R u121 Z1268 121),(R u116 Z2678 116),Z3868⟩,⟨Z517,(R u32 Z1556 32),(R Z2909 u104 104),Z3967⟩,⟨Z773,(R u101 Z1998 101),Z3323,Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2362,Z3612,Z4143⟩⟩,⟨⟨Z343,(R (R Z1362 u25 25) u28 28),(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨Z550,Z1597,(R u58 (R u57 Z2955 57) 58),Z3986⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 Z2144 108),Z3403,Z4063⟩,⟨(R u85 Z1104 85),Z2388,Z3665,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),Z2426,Z3762⟩,⟨Z466,(R u21 Z1461 21),Z2806,Z3934⟩,⟨Z645,(R u37 Z1875 37),(R Z3209 u122 122),Z4011⟩,⟨Z944,(R u108 (R u100 Z2260 100) 108),Z3496,Z4115⟩⟩,⟨⟨Z88,(R u32 Z1200 32),Z2594,Z3828⟩,⟨Z498,Z1525,Z2855,Z3952⟩,⟨Z715,(R u37 Z1911 37),Z3293,Z4030⟩,⟨Z983,Z2330,Z3545,Z4131⟩⟩,⟨⟨(R Z270 u5 5),Z1288,(R u116 Z2682 116),Z3881⟩,⟨Z521,(R u32 Z1560 32),(R u121 Z2942 121),Z3973⟩,⟨Z804,Z2019,Z3333,Z4048⟩,⟨(R u85 Z1066 85),Z2371,Z3616,Z4147⟩⟩,⟨⟨Z372,(R (R Z1366 u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),Z3914⟩,⟨Z556,(R Z1603 u96 96),(R u116 (R u108 Z3095 108) 116),Z3992⟩,⟨Z896,(R (R Z2168 u98 98) u122 122),Z3424,Z4083⟩,⟨(R u85 Z1108 85),Z2392,Z3689,Z4163⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2431,Z3786⟩,⟨Z473,Z1500,Z2814,Z3938⟩,⟨(R Z666 u69 69),(R u101 Z1890 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4015⟩,⟨Z956,(R u108 (R u100 Z2264 100) 108),Z3506,Z4119⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3854⟩,⟨Z503,Z1543,Z2875,Z3957⟩,⟨Z722,(R u101 Z1941 101),Z3304,Z4034⟩,⟨(R Z1010 u28 28),Z2341,Z3575,Z4135⟩⟩,⟨⟨Z288,Z1325,(R u116 Z2686 116),Z3886⟩,⟨Z532,Z1569,(R u58 (R u57 Z2947 57) 58),Z3978⟩,⟨Z814,(R Z2034 u36 36),Z3339,Z4054⟩,⟨(R u21 Z1077 21),Z2375,Z3620,Z4151⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z1391 u123 123),Z2765,Z3920⟩,⟨Z562,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z3138 121),Z3998⟩,⟨Z906,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3436,Z4087⟩,⟨(R u85 Z1112 85),Z2401,Z3719,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
