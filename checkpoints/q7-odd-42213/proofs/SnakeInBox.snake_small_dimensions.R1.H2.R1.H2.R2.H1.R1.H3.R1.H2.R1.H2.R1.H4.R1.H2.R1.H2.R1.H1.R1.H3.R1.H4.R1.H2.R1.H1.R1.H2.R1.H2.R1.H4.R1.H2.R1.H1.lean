import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2677524 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 532505) (lf 1958123) (lf 10469859356)) (node (lf 14161207443) (lf 55531042021381) (lf 2007157) (lf 14362894422)) (node (lf 86322065875085) (lf 16174948557) (lf 3178773) (lf 86322065875085)) (node (lf 1532079) (lf 6510338135) (lf 3375473) (lf 1532079))) (node (node (lf 11074183301) (lf 106115557187765) (lf 1957999) (lf 12080021539)) (node (lf 99516071190661) (lf 127008023044231) (lf 16577781975) (lf 15772319828)) (node (lf 18144022470681) (lf 12544308438262509764628) (lf 3326251) (lf 18144022470681)) (node (lf 1433647) (lf 123709890896033) (lf 3219847) (lf 1433647))) (node (node (lf 9731907719) (lf 4228243487) (lf 13577312605488510992464) (lf 15033172008)) (node (lf 10671562903) (lf 1053962173398220994) (lf 14020088513050675216444) (lf 126459138850916)) (node (lf 123708011454623) (lf 1745049) (lf 3162443) (lf 123708011454623)) (node (lf 62125695639569) (lf 9003056068993060733092) (lf 117657408552976) (lf 62125695639569))) (node (node (lf 927837190414786694) (lf 869299194305052832) (lf 13651140117477859147826) (lf 15772057652)) (node (lf 10268876937) (lf 5302181903) (lf 141304157569248) (lf 10268876937)) (node (lf 98967590576260) (lf 53332555702301) (lf 3318163) (lf 98967590576260)) (node (lf 99517816152213) (lf 57731273498665) (lf 10201423896) (lf 99517816152213)))) (node (node (node (lf 1597575) (lf 4228358203) (lf 68727060930661) (lf 10603487262)) (node (lf 46731190542357) (lf 15369543813) (lf 958517) (lf 15302418532)) (node (lf 8117414157133615939732) (lf 16174948497) (lf 3293463) (lf 8117414157133615939732)) (node (lf 4094009381) (lf 6376087639) (lf 3482023) (lf 4094009381))) (node (node (lf 4765048839) (lf 106115557138605) (lf 7449927759) (lf 14362001443)) (node (lf 117110136348821) (lf 1908945) (lf 2056315) (lf 125358687682646)) (node (lf 53330676293663) (lf 47834326425623) (lf 3227961) (lf 53330676293663)) (node (lf 7449600047) (lf 15504023779) (lf 3441021) (lf 7449600047))) (node (node (lf 10268778629) (lf 12953575599) (lf 9445818464107210014928) (lf 1925160)) (node (lf 14429659287) (lf 7315628109) (lf 9445872513900345131196) (lf 138553766936676)) (node (lf 123708011454617) (lf 14832853147) (lf 3342667) (lf 123708011454617)) (node (lf 106114751766673) (lf 61029942616135) (lf 86871619387416) (lf 106114751766673))) (node (node (lf 82209907429036952849072140) (lf 1153027620231053472) (lf 2007251) (lf 13087801408)) (node (lf 10404369013426366930962) (lf 13893165199) (lf 3195139) (lf 10404369013426366930962)) (node (lf 15503581351) (lf 68725718556701) (lf 3473761) (lf 15503581351)) (node (lf 1098977826827436180) (lf 7584161893) (lf 86871887822876) (lf 1098977826827436180)))) (node (node (node (lf 1409359877) (lf 16845889723) (lf 68726792429613) (lf 13087522846)) (node (lf 83417800140907063963435012) (lf 1630279) (lf 7852564565) (lf 16107044931)) (node (lf 34636831121431) (lf 6107619411) (lf 3522845) (lf 34636831121431)) (node (lf 15906250925) (lf 1843297) (lf 3375481) (lf 15906250925))) (node (node (lf 11208351879) (lf 139101174472877) (lf 132507192058031) (lf 1925155)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 1007707) (lf 131955757547606)) (node (lf 53328528744465) (lf 1540282755446259734) (lf 3309887) (lf 53328528744465)) (node (lf 12819226791) (lf 107598678076773038304280644) (lf 3408255) (lf 12819226791))) (node (node (lf 95118293082253) (lf 12819226783) (lf 9445818464106941382832) (lf 12080144436)) (node (lf 14429708439) (lf 15906611405) (lf 9445872510601273245884) (lf 16108052592)) (node (lf 417827) (lf 68725987057755) (lf 3391829) (lf 417827)) (node (lf 11289668610479358230546) (lf 131407277777063) (lf 105563317338136) (lf 11289668610479358230546))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 2023635) (lf 125357211287616)) (node (lf 120409073901723) (lf 53331750412305) (lf 3326211) (lf 120409073901723)) (node (lf 2751782949) (lf 139103322218653) (lf 3391845) (lf 2751782949)) (node (lf 135252682358950) (lf 16175145191) (lf 105563585773596) (lf 135252682358950)))) (node (node (node (lf 10000343173) (lf 68723570860061) (lf 132507057627309) (lf 15771877406)) (node (lf 117110136283283) (lf 12027736546106338197510) (lf 16980549813) (lf 117661971955796)) (node (lf 7010483411371519295630) (lf 12544308438262509879364) (lf 3162411) (lf 7010483411371519295630)) (node (lf 12684992653) (lf 1585320401457348640) (lf 3473785) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 139100905971869) (lf 1974385) (lf 548904)) (node (lf 87421443301523) (lf 1695939) (lf 16846119099) (lf 15033262176)) (node (lf 88521357631641) (lf 1843415) (lf 3227973) (lf 88521357631641)) (node (lf 16040452239) (lf 130307497435301) (lf 85771570872336) (lf 16040452239))) (node (node (lf 96216999387271) (lf 106115691421873) (lf 958547) (lf 123157382692916)) (node (lf 10330320810210796666888) (lf 6376005711) (lf 210014103650366) (lf 10330320810210796666888)) (node (lf 55528894341157) (lf 53332555767885) (lf 3424599) (lf 55528894341157)) (node (lf 1532083) (lf 9076870067985174806694) (lf 117657945423896) (lf 1532083))) (node (node (lf 10134659219) (lf 1630403) (lf 2056371) (lf 138551351017536)) (node (lf 33537051025429) (lf 12396716465226540220432) (lf 3547567) (lf 33537051025429)) (node (lf 10994736881380318609442) (lf 8265136760400524181660) (lf 3178861) (lf 10994736881380318609442)) (node (lf 532533) (lf 909419) (lf 117658213859356) (lf 532533))))) (node (node (node (node (lf 1106053) (lf 335897) (lf 1925347) (lf 15771861020)) (node (lf 1220629) (lf 11953940561512599404548) (lf 1024117) (lf 15033172035)) (node (lf 121506840682645) (lf 14027432081) (lf 3326229) (lf 121506840682645)) (node (lf 1925295) (lf 53332690001951) (lf 3408241) (lf 1925295))) (node (node (lf 13221666949) (lf 106115557187741) (lf 7584211047) (lf 12885426211)) (node (lf 117108257235077) (lf 1630405) (lf 2023655) (lf 131955623329876)) (node (lf 53328528793629) (lf 14832803989) (lf 3211569) (lf 53328528793629)) (node (lf 4228259887) (lf 15101206689) (lf 3375485) (lf 4228259887))) (node (node (lf 10268778631) (lf 11732417495893935505438) (lf 13577312605488510992432) (lf 15301640232)) (node (lf 118208171548823) (lf 5436448837) (lf 14020088509751603462204) (lf 15301697636)) (node (lf 106113677893785) (lf 1843353) (lf 3195211) (lf 106113677893785)) (node (lf 91882494649641645491191848) (lf 9003074083391570215076) (lf 125353990062096) (lf 91882494649641645491191848))) (node (node (lf 927837191354310790) (lf 1153027620231151792) (lf 2023669) (lf 131953475846196)) (node (lf 10805780617) (lf 7449862223) (lf 141303352131776) (lf 10805780617)) (node (lf 125355869642884) (lf 68725987057693) (lf 3375457) (lf 125355869642884)) (node (lf 846776247694688404) (lf 7584161895) (lf 15771828248) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 12819341499) (lf 62129722662957) (lf 10603528222)) (node (lf 46731190509573) (lf 125907840311429) (lf 8389566565) (lf 15435874371)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 3326231) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 6376054863) (lf 3359091) (lf 7315365933))) (node (node (lf 10134560903) (lf 106115557138589) (lf 7449927727) (lf 15033172003)) (node (lf 117110136283269) (lf 1908873) (lf 1024123) (lf 126458199326806)) (node (lf 53328528777241) (lf 1540282755446358086) (lf 3309881) (lf 53328528777241)) (node (lf 11879702695) (lf 1876069) (lf 3539325) (lf 11879702695))) (node (node (lf 10268844169) (lf 12953575583) (lf 9445818464107210014896) (lf 16107044904)) (node (lf 10671546515) (lf 7315496973) (lf 9445872513900345000124) (lf 15772467302)) (node (lf 123708011454609) (lf 14967070875) (lf 3178833) (lf 123708011454609)) (node (lf 132504104607917) (lf 61029808136231) (lf 10200834072) (lf 132504104607917))) (node (node (lf 6493974569610265067656) (lf 1153027620096835744) (lf 2007219) (lf 116561118134336)) (node (lf 87421711769747) (lf 16040714383) (lf 3227907) (lf 87421711769747)) (node (lf 127005338427527) (lf 68725718491165) (lf 3490145) (lf 127005338427527)) (node (lf 9002857884217955877012) (lf 7047258153) (lf 10469269532) (lf 9002857884217955877012)))) (node (node (node (lf 1409392645) (lf 9224227824150620029082) (lf 110016382146554406048989228) (lf 117658348077086)) (node (lf 86321931657363) (lf 56630687948871) (lf 7852433461) (lf 16107724912)) (node (lf 34636696870927) (lf 14698602707) (lf 3522847) (lf 34636696870927)) (node (lf 12684992677) (lf 53332690051153) (lf 3408249) (lf 12684992677))) (node (node (lf 11208417415) (lf 139101174472861) (lf 132507191861423) (lf 16912449571)) (node (lf 47830836371475) (lf 1695949) (lf 1007675) (lf 138552827412566)) (node (lf 53330676293657) (lf 9076798001593970114710) (lf 3350935) (lf 53330676293657)) (node (lf 11745419407) (lf 107598678076773038304280612) (lf 3441023) (lf 11745419407))) (node (node (lf 918828892453707908) (lf 864796144299262110) (lf 9445818463007429755056) (lf 13087703092)) (node (lf 14429642887) (lf 14832738445) (lf 210014909087838) (lf 16913358972)) (node (lf 811043) (lf 68725718605909) (lf 3424597) (lf 811043)) (node (lf 1482931) (lf 9076870068535266394310) (lf 10201096216) (lf 1482931))) (node (node (lf 1204243) (lf 680003) (lf 2023603) (lf 126456722931776)) (node (lf 981886983952621714) (lf 62128917192781) (lf 3350935) (lf 981886983952621714)) (node (lf 3288670247) (lf 139103053717709) (lf 3457381) (lf 3288670247)) (node (lf 135252682358934) (lf 16175145189) (lf 10469531676) (lf 135252682358934)))) (node (node (node (lf 11074084997) (lf 68723839311917) (lf 139104127590573) (lf 131951999451166)) (node (lf 86321931657349) (lf 15503843527) (lf 16443547861) (lf 123159530176596)) (node (lf 8191210140627843104918) (lf 12544200348022960848916) (lf 3195179) (lf 8191210140627843104918)) (node (lf 15906349229) (lf 1585320401457250336) (lf 3506553) (lf 15906349229))) (node (node (lf 13745036271623) (lf 1564735) (lf 62129856946281) (lf 1597480)) (node (lf 10268893331) (lf 1925327) (lf 2072701) (lf 15772418144)) (node (lf 106113677910173) (lf 1761433) (lf 3211591) (lf 106113677910173)) (node (lf 8781505959783715618958) (lf 9003074085041039229124) (lf 86871082516496) (lf 8781505959783715618958))) (node (node (lf 96217938927759) (lf 106115691323553) (lf 1007715) (lf 125356405981236)) (node (lf 88520954929301) (lf 7449747535) (lf 141304224686273) (lf 88520954929301)) (node (lf 99517413499013) (lf 68725987057749) (lf 3490135) (lf 99517413499013)) (node (lf 1466515) (lf 1908841) (lf 123155503644696) (lf 1466515))) (node (node (lf 10403094675) (lf 1728707) (lf 1859763) (lf 14227767363)) (node (lf 85837127537679366701088780) (lf 16174948559) (lf 3383707) (lf 85837127537679366701088780)) (node (lf 1433773) (lf 1826911) (lf 3309933) (lf 1433773)) (node (lf 434217) (lf 876643) (lf 123155772080156) (lf 434217))))) (node (node (node (node (lf 1597573) (lf 1405158271601672216) (lf 2056427) (lf 131951865233436)) (node (lf 46731190509587) (lf 15369609413) (lf 958565) (lf 15033983072)) (node (lf 121506572181645) (lf 123709085556881) (lf 3211543) (lf 121506572181645)) (node (lf 128655344124076) (lf 6510338127) (lf 3441009) (lf 128655344124076))) (node (node (lf 13221798021) (lf 139101174472891) (lf 7584211023) (lf 1597475)) (node (lf 117110136316053) (lf 1712325) (lf 2023639) (lf 138552693194836)) (node (lf 53328528793625) (lf 9003002017000365523092) (lf 3326259) (lf 53328528793625)) (node (lf 7449485359) (lf 17248821409) (lf 3391869) (lf 7449485359))) (node (node (lf 84122371432581) (lf 12953575611) (lf 13577312605488242360368) (lf 15435874344)) (node (lf 10268893319) (lf 7315529805) (lf 141304224653501) (lf 15772450916)) (node (lf 123708011454621) (lf 123159665344664) (lf 3244363) (lf 123708011454621)) (node (lf 106114751783057) (lf 9003074085041038983332) (lf 126453501706256) (lf 106114751783057))) (node (node (lf 82208726765350394861289480) (lf 1153027620231151776) (lf 2056437) (lf 138550545711156)) (node (lf 720660063086346376) (lf 14966989007) (lf 3162371) (lf 720660063086346376)) (node (lf 1368103) (lf 68725718556749) (lf 3408225) (lf 1368103)) (node (lf 1098981675319574692) (lf 62129454243881) (lf 131951596797976) (lf 1098981675319574692)))) (node (node (node (lf 106662426886276) (lf 16845873339) (lf 68727060930637) (lf 98966650126366)) (node (lf 46732801187861) (lf 125908377182341) (lf 8389566549) (lf 1925187)) (node (lf 1302559) (lf 6107603027) (lf 3522841) (lf 1302559)) (node (lf 11879686309) (lf 6376054815) (lf 3506547) (lf 11879686309))) (node (node (lf 11208302727) (lf 139101174472885) (lf 110620845065368920025317422) (lf 15301640227)) (node (lf 7822122132367603810436) (lf 1044949476048404616) (lf 8389615707) (lf 14362173526)) (node (lf 53328528777233) (lf 1540282755446358038) (lf 3178813) (lf 53328528777233)) (node (lf 12819243183) (lf 59930162520133) (lf 3359103) (lf 12819243183))) (node (node (lf 24740957921293) (lf 106115691307167) (lf 8892402629997261095088) (lf 16912449576)) (node (lf 14429642899) (lf 14832738501) (lf 9445872513899808129212) (lf 131956831289446)) (node (lf 8264866511433774596240) (lf 1810525) (lf 3293521) (lf 8264866511433774596240)) (node (lf 132504104607889) (lf 13208364209916567371846) (lf 10200875032) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 1597507) (lf 2056439) (lf 117660629778496)) (node (lf 102815008792731) (lf 1712209) (lf 3293443) (lf 102815008792731)) (node (lf 15503515783) (lf 139103053766869) (lf 3514795) (lf 15503515783)) (node (lf 1098981675319459988) (lf 7584161833) (lf 10469310492) (lf 1098981675319459988)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 139104396091621) (lf 123155906297886)) (node (lf 99516071190675) (lf 56630687883271) (lf 16980549861) (lf 16912449603)) (node (lf 34636696838159) (lf 8043744303020015894674) (lf 3244321) (lf 34636696838159)) (node (lf 11611185293) (lf 53332689952801) (lf 3424633) (lf 11611185293))) (node (node (lf 13355901063) (lf 103915996946589) (lf 1080995317913600174) (lf 12080021544)) (node (lf 47830836371463) (lf 1679555) (lf 16980599003) (lf 125359358771296)) (node (lf 53330676293649) (lf 1761493) (lf 3547567) (lf 53330676293649)) (node (lf 16040452263) (lf 107598678058756990325784612) (lf 3506559) (lf 16040452263))) (node (node (lf 9961593105863934074886) (lf 1581121) (lf 1007733) (lf 116560312827956)) (node (lf 7895918115861830975622) (lf 15906480269) (lf 210014909087806) (lf 138554572243056)) (node (lf 1351717) (lf 51133398294557) (lf 3359063) (lf 1351717)) (node (lf 12550840499) (lf 9076870068535266394278) (lf 13087473688) (lf 12550840499))) (node (node (lf 1543675923) (lf 811075) (lf 2056419) (lf 15772155968)) (node (lf 1286173) (lf 53331750395921) (lf 3416479) (lf 1286173)) (node (lf 7046832169) (lf 139103053717661) (lf 3359079) (lf 7046832169)) (node (lf 135251876954262) (lf 1925227) (lf 13087506460) (lf 135251876954262)))) (node (node (node (lf 10000375941) (lf 68723570745373) (lf 8855504637150434525356) (lf 138549069316126)) (node (lf 99516339658901) (lf 15503909063) (lf 16443547829) (lf 125358553464916)) (node (lf 8191210140627843072142) (lf 12544308438262509879316) (lf 3244331) (lf 8191210140627843072142)) (node (lf 15906218125) (lf 1585320401323032608) (lf 3539321) (lf 15906218125))) (node (node (lf 13745036271621) (lf 4362592287) (lf 62129856946257) (lf 14227767336)) (node (lf 118207768879251) (lf 1794243) (lf 14020088513050675347548) (lf 131956428636256)) (node (lf 106113677910169) (lf 1843413) (lf 3227975) (lf 106113677910169)) (node (lf 1450033) (lf 9003074085041039229092) (lf 9664004112) (lf 1450033))) (node (node (lf 113810124955783) (lf 141300197744817) (lf 1007699) (lf 126455917625396)) (node (lf 10268893333) (lf 6375989319) (lf 141304224555201) (lf 10268893333)) (node (lf 125906229502117) (lf 53332555767837) (lf 3391835) (lf 125906229502117)) (node (lf 1482805) (lf 62129454243941) (lf 125354526933016) (lf 1482805))) (node (node (lf 12013707411) (lf 1613893) (lf 1728691) (lf 14228676692)) (node (lf 85837127663781805736280084) (lf 14027448465) (lf 3326223) (lf 85837127663781805736280084)) (node (lf 1532077) (lf 6510338139) (lf 3211631) (lf 1532077)) (node (lf 434201) (lf 1007723) (lf 125354795368476) (lf 434201))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 1941613) (lf 138548935098396)) (node (lf 46732801122323) (lf 15369674949) (lf 958549) (lf 15301640259)) (node (lf 6936696433977169445004) (lf 16175079633) (lf 3227927) (lf 6936696433977169445004)) (node (lf 1417261) (lf 6510338079) (lf 3457393) (lf 1417261))) (node (node (lf 4764917767) (lf 139100906021045) (lf 7584210991) (lf 14227767331)) (node (lf 99516339626117) (lf 1613961) (lf 25233883240) (lf 123159664394326)) (node (lf 53328528793617) (lf 1761367) (lf 3211577) (lf 53328528793617)) (node (lf 7449468967) (lf 6913040483) (lf 3416479) (lf 7449468967))) (node (node (lf 9731907717) (lf 106115691405471) (lf 141303419314353) (lf 876584)) (node (lf 118207768879239) (lf 7315497029) (lf 9445872513900345131228) (lf 131956697071716)) (node (lf 106113677861009) (lf 104576584825608357357961242) (lf 3293515) (lf 106113677861009)) (node (lf 132504104607919) (lf 1892455) (lf 85772107743256) (lf 132504104607919))) (node (node (lf 82209907429028706310520840) (lf 9445602264933595480224) (lf 2007267) (lf 12885450816)) (node (lf 32437673631771) (lf 16040730831) (lf 3187075) (lf 32437673631771)) (node (lf 11745419399) (lf 51132995575837) (lf 3440993) (lf 11745419399)) (node (lf 1098981675319574676) (lf 7047274537) (lf 138548666662936) (lf 1098981675319574676)))) (node (node (node (lf 1089541) (lf 12819325083) (lf 68727060930605) (lf 105563719991326)) (node (lf 46732801122309) (lf 8412670172895966150788) (lf 8389566517) (lf 1925315)) (node (lf 34636831121435) (lf 5704933395) (lf 3326235) (lf 34636831121435)) (node (lf 11879686285) (lf 1008928926708973774) (lf 3252619) (lf 11879686285))) (node (node (lf 10134610055) (lf 106115557073053) (lf 132507192058063) (lf 15435874339)) (node (lf 1237015) (lf 647245) (lf 8389615675) (lf 15772336214)) (node (lf 53330676293661) (lf 1540278906820018198) (lf 3211583) (lf 53330676293661)) (node (lf 16040468655) (lf 59930430971973) (lf 3383707) (lf 16040468655))) (node (node (lf 86321394720901) (lf 12819325087) (lf 9445818464107209818288) (lf 105565196386356)) (node (lf 10671546503) (lf 13758931085) (lf 9335178535360133824700) (lf 138553901154406)) (node (lf 8265006124671624773776) (lf 53332555817045) (lf 3375445) (lf 8265006124671624773776)) (node (lf 1080961229026328720) (lf 13208364209916567371814) (lf 98966247473176) (lf 1080961229026328720))) (node (node (lf 7674638256168252850312) (lf 565315) (lf 2023651) (lf 123158187999296)) (node (lf 120409073885339) (lf 62128917192783) (lf 3318163) (lf 120409073885339)) (node (lf 126455515504774) (lf 139103322218709) (lf 3539297) (lf 126455515504774)) (node (lf 104465551376534) (lf 15638257893) (lf 98966515908636) (lf 104465551376534)))) (node (node (node (lf 4630683653) (lf 68723570860085) (lf 139104396091565) (lf 125354929586206)) (node (lf 99516339626131) (lf 12027664488512300269574) (lf 16980549845) (lf 16913031292)) (node (lf 86441664369572614550798350) (lf 1744981) (lf 3522857) (lf 86441664369572614550798350)) (node (lf 15906218149) (lf 1585320401457348688) (lf 3449251) (lf 15906218149))) (node (node (lf 13356032135) (lf 139100905971885) (lf 1076488969238724782) (lf 12885426216)) (node (lf 10256524826167014998022) (lf 1925325) (lf 16980598971) (lf 126458870415456)) (node (lf 87045020344130017658339344) (lf 14430150809) (lf 3178821) (lf 87045020344130017658339344)) (node (lf 16040583343) (lf 130307766132901) (lf 83572547584016) (lf 16040583343))) (node (node (lf 87420906365063) (lf 35738356260897) (lf 958563) (lf 117659824472116)) (node (lf 1253401) (lf 5436465223) (lf 210014908956734) (lf 1253401)) (node (lf 55528894308389) (lf 68725718605853) (lf 3408215) (lf 55528894308389)) (node (lf 12148170899) (lf 9076843046387410583718) (lf 116558433779736) (lf 12148170899))) (node (node (lf 3422724115) (lf 1614019) (lf 2056403) (lf 131954281152576)) (node (lf 33537319477275) (lf 62128917192721) (lf 3449251) (lf 33537319477275)) (node (lf 89464347790445215167578120) (lf 9298167940976811344076) (lf 3424615) (lf 89464347790445215167578120)) (node (lf 135252682260630) (lf 893035) (lf 116558702215196) (lf 135252682260630)))) (node (node (node (lf 11074117765) (lf 95507501207548606221221916) (lf 9298240007368015970476) (lf 327715)) (node (lf 117108525703317) (lf 15503777927) (lf 16443416757) (lf 126458065109076)) (node (lf 1318945) (lf 12544308434414017740820) (lf 3309867) (lf 1318945)) (node (lf 8707709976289488437388) (lf 15101304993) (lf 3187075) (lf 8707709976289488437388))) (node (node (lf 84122371432583) (lf 4228341791) (lf 62129722695761) (lf 14362001448)) (node (lf 87421443301511) (lf 1925339) (lf 14020088513050675347516) (lf 138553498501216)) (node (lf 106113677910161) (lf 15101239449) (lf 3342663) (lf 106113677910161)) (node (lf 26941055115281) (lf 8707908163813707907236) (lf 98965710602256) (lf 26941055115281))) (node (node (lf 927828394321764486) (lf 141300197728433) (lf 811091) (lf 12080472116)) (node (lf 10805780629) (lf 7449731143) (lf 141303419248833) (lf 10805780629)) (node (lf 125906229436549) (lf 68725987057741) (lf 3440987) (lf 125906229436549)) (node (lf 33538661834773) (lf 7047274597) (lf 126454038577176) (lf 33538661834773))) (node (node (lf 14161191059) (lf 55531042086981) (lf 9224480056518695862450) (lf 14362001475)) (node (lf 85837127663781805736230924) (lf 123709085573265) (lf 3522833) (lf 85837127663781805736230924)) (node (lf 1925293) (lf 53332690001999) (lf 3342703) (lf 1925293)) (node (lf 532521) (lf 1941739) (lf 126454307012636) (lf 532521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4e149837f0655 0x7be0f7847303ed 0x78e0f1846b03d9 0x7de053815b046a) (w 0x135a1bfc1d303e5 0xc2c19646d78956 0x12f422e83188db3 0x1b7622e84d68db7)) (q (w 0x160c2b8c5a70ae1 0x127424f828e8b07 0x134423284cc851f 0x13361c1833088cb) (w 0x1552268c22b03cd 0x169c2d246df8b5e 0x12f4371c5650dc3 0x119c1e246e58732))) (q (q (w 0x16bc2d643bf877e 0x130426b85a3078b 0x32373c4ab071a 0x79a05cc0b9017e) (w 0x2c426646e988c6 0x91c1268184899b 0x9361a08654848f 0x1bae2d685af0b21)) (q (w 0x1bb62aa85af0a9d 0x1bbe0a4813d0c29 0x16b4378c5af0ac5 0x13ec2c584608de7) (w 0x1bd61a0869a8b17 0xcec35346f78686 0x169c2a846f98686 0x19aa37ec5650df7)))) (q (q (q (w 0x1bc42aa46ff8682 0x15aa380c32b0de3 0x12ac269456b8ada 0x154e2cb85528e07) (w 0xe72382c45d09a5 0x13d62a884f50aca 0x4622a8c505016d 0x2942fb41398272)) (q (w 0x16bc2c047078bde 0x1c2620a84648b03 0x151a277c4ef0a11 0x5e4158851f0ac2) (w 0x1c2e0eb81e68a13 0x132a386c0990019 0xc82387c499045a 0x148218dc31b08b2))) (q (q (w 0x612290c17909e6 0x163c2834711896e 0x27404f86548a0f 0x74c0f3409f8e0e) (w 0x142e279850a8e0f 0x1772389c18d0309 0x79a38ac5e507d2 0x13d419047178472)) (q (w 0x13d61ad85e68643 0x164a38cc5970b29 0x16bc2ba471b8df6 0x1c7625884d68aeb) (w 0x16b228fc51f02f1 0x11ac26345818b02 0x1c7e38d84a68b5b 0x2f4308c6110019))))) (q (q (q (q (w 0x184a05ec0c3018e 0x2e605e86810172 0x2f60e984990e2d 0x30e0a1823304d5) (w 0x1c3238bc5970b51 0x12ac25f470d8156 0x6c40d582608e43 0x1c961a5838e8e47)) (q (w 0xcaa393c4b908fd 0x1e400647298702 0x1cb62cb85588e57 0x428e858f09d5) (w 0x89c11b818489d7 0x1b8e37184c08e5f 0x1ca2398c58f0a89 0x135a399c4fb0aaa))) (q (q (w 0x13cc27847358de6 0x93c0c9818489e3 0x74c1bf81e903ce 0x1cde2b6855a89e7) (w 0x135a385c0970e15 0x61239cc23b0952 0x29c05e473b83b2 0x130412b86d68e7b)) (q (w 0x158c2d185b30732 0x15542ac84fb09ee 0x1234255830b0656 0x12ac25e425786b6) (w 0xd74046831c89ef 0x1c041cc44938926 0x1b8e371839889f7 0xe6a286c4f90a19)))) (q (q (q (w 0x154c2d4470185ee 0xc7437687288e7f 0x6ac13147418616 0xe1c30947438362) (w 0xc4c39347458702 0x1c9e290857e8627 0x7ca3a3c2c70979 0x79239dc1690e76)) (q (w 0x84423f474983a6 0x5a40c2873b03b2 0x13e627c85168e97 0x1d22275c4eb02f1) (w 0x14740bc451782ba 0x12f439f831c8a3b 0x1d3e125837e8e9b 0x6122a2c5450561))) (q (q (w 0x8ac38342218442 0x1d4e0aa81e28ea3 0x15a42c3c5890b0d 0x1d5601081e68ad3) (w 0x42a0c9c19303cd 0x106c1de4757809e 0x4cc09585f08eb3 0x139c27280008267)) (q (w 0x139e125826089cb 0xe623adc30b0e51 0xe0412b475d86ba 0x1d7e1c084fa84af) (w 0x182a3b0c3810c7d 0x48c37147638252 0x10b40a987268ecb 0x77c16d81a908c2)))))) (q (q (q (q (q (w 0xfdc0c5843d042e 0x13041cb84d30dae 0x158c2d9858d097a 0x16bc2cb856d0b46) (w 0x1d042aa85590ab6 0x12ac247830b0eb6 0x1820a9c38106b6 0x8a411041df8366)) (q (w 0x8860408314842f 0x110a18ac12d0dc5 0x135a230c4d30b02 0x1302247c38d047a) (w 0x6340b1455b8e7e 0x79413580a70adb 0x2b40a2822b03ce 0x1d24010807902ba))) (q (q (w 0x74c10b818503ce 0x1a3c110847e8b03 0x88620282bf0806 0x85a2c6c38d0661) (w 0x168e1348265038a 0x132423c818d03c9 0x156c18e47278322 0x156e24684ab06d2)) (q (w 0x74c3a480210dd1 0x16c037473f88c6 0x1d9e21184d28e83 0x16023b4c3690639) (w 0x9240c2476b867a 0x1d563aa87488edb 0xf4622783d108a5 0x1b5a3b7c45b0979)))) (q (q (q (w 0x1b642ac85970b66 0xbfc18282c08ab3 0x84c08080ef00da 0x137c0c681cf030a) (w 0x2b40a2826504c2 0x59c10b874903ce 0x1c001802d0062 0x1bb418e40ef83a6)) (q (w 0x1b4c10b41018db2 0x8bc0c242ff845a 0x58c0f242238446 0x7d2117c17d03aa) (w 0x1422182c035006e 0xf52214c4290856 0x165c2c246ed8752 0xf3c2bb84430b0b))) (q (q (w 0x1dc61d384230812 0x160e1d985830885 0x110a3b9c4230799 0x5c42c147758846) (w 0xe9c3b8848b0812 0x3140b741718846 0x160e0f881f30356 0xf623b8c409097d)) (q (w 0x15ca3bbc4210522 0x6ac13445738b12 0x8a410b82470b13 0x9ac0e482468ef3) (w 0x16c0dd477b84ca 0x85c3bc8247038a 0x79a0ddc77b0452 0xd3404184cb08f2))))) (q (q (q (q (w 0x6123bcc319063e 0x9ac12282490396 0x5a40f8477d84ca 0x130438b85948eff) (w 0x120c2558717894e 0x1e0e19e85d68f03 0xf9c3c0878586d2 0x7c40b487878bbe)) (q (w 0x128c3c3478983a6 0x8ac2e382150f12 0x179c2f182170492 0x1e1e0fd85cf045a) (w 0x1e023c4c6df0b21 0x1bac253478b86d2 0x1d0c1d287228f1b 0x129c3c4832c8e87))) (q (q (w 0xcf42eb87898616 0x2b23c7c0af0906 0x994265814506de 0xe343c785e709ba) (w 0x341f380cf0b92 0x1ba403c85df0bb2 0x11b425184a50e7e 0x1d0c0f881ef08c6)) (q (w 0x173c0e985d50492 0xdc4056474383f6 0x1c26e84cb06de 0x9140c243718006) (w 0x3b4109479182ba 0x17241c6878e8f27 0x61412281ef019e 0x135a3c7c5e302ba)))) (q (q (q (w 0x8ec2e4838d0f1a 0x137c13582630282 0x58c0b8818d0bca 0x120c255878f0bba) (w 0x79c2ec83710bce 0x118c23684a50e92 0x1d0c0fd85cf03a6 0x1daa1b8c3e70006)) (q (w 0x178c0b885e509be 0x5c61f381fb0b9e 0x1374232836f0b01 0x17740b885818bce) (w 0x173c3a4815d032e 0x1d0c2f1818503f6 0x179c2ac85d682e3 0x5c42acc499093e))) (q (q (w 0x34c2e485d9071a 0x8ec1258245015e 0x74c1b881f103ea 0x1b5a0b8c1fb0b9e) (w 0xfac1c683718f1a 0x17742c0876b890a 0x15643a4815d032e 0x17240c285d9071a)) (q (w 0x92c12280af01a6 0x128c0f881f50476 0x74c2f181710bbe 0x5c63a181fb0b9e) (w 0x7bc39f872b0dd1 0x13222c0c1d303e2 0x12141b885e709ba 0x65c1f3838d0bba))))))) (q (q (q (q (q (q (w 0x1d242ef85d902ba 0x118c23684a3094a 0x156403c81e68dd3 0x1724193838d01aa) (w 0x164c25340d5815e 0x156625e85a50b4e 0x16960e585e50812 0x16940cf84070ab1)) (q (w 0x175c255836907d6 0x127c00e85e70bba 0x78c2408499093a 0x7dc0ad85c70e92) (w 0x3542ec80cd001a 0x17240c286e903ea 0x160411d824b048a 0x74c2f185d502e2))) (q (q (w 0x3563a181fb0b9e 0xe340b8c3390bb1 0x1606125819f8b92 0x1374232839f04d5) (w 0x1ba61f583708b4b 0x1d240ae85dd090a 0x179a395c5e3030a 0x6340cb872b0b4a)) (q (w 0x16962f181850e92 0x12742f386e90bb9 0x16042d284810932 0x7ec2e7823b048a) (w 0x78a2c0c7870e86 0x42200cc0190036 0x7dc053818501da 0x12f41a683690b8e)))) (q (q (q (w 0x3426f85e50812 0x17240a080cb04ca 0x16a42aa86d9071a 0x16542c885970b5e) (w 0x178c2ea84ab094e 0xfac19c85d9015e 0x179c2ee85d70066 0x126424e849f06fe)) (q (w 0x7ec2e784630902 0x16043c380d50e86 0x128c03c837e8037 0x4260b7800d0197) (w 0xdfc236833d01dd 0x79c01081090066 0x3542c0801b0e92 0x173c0e987870e86))) (q (q (w 0x17542f185d103f6 0x1c6c18e401b8406 0x105426440d5894e 0x1a7c18586aa81df) (w 0x15560d687128213 0x9ac0f381ed03aa 0x1606243878883db 0x1e222d2c25f0e81)) (q (w 0x11ec0f445af871a 0x6bc134446788ce 0xb5616a8052835f 0x992278c4f10001) (w 0x71c10b46e98476 0x9242c481f08e27 0xfb41f586c68b13 0x1cae0b681f48e37))))) (q (q (q (q (w 0x9ac1348249042d 0x1d0e02b806e8e83 0x1b9a129c20b04a5 0x57c0f4423d847a) (w 0x6d40f846e7893a 0xdfc0d881f48f0f 0x1e260c281b183a6 0xf3a3c7c46d096e)) (q (w 0x128c3bf4795874e 0x1e66251837e8f2f 0x94e1bf81b104a5 0x121c185871f0ed1) (w 0x64e0c981e88f37 0x7ba2c2c5850b29 0x13643cec1650476 0x1d4e10a87528f3f))) (q (q (w 0x94a0d5c1ab03dd 0x74c0f381b109e6 0xdbc0cb846484a7 0x8403c80ad030a) (w 0x7940a282450492 0x8b43a0826303ce 0x1e860e984dd0932 0x854115878b0b8d)) (q (w 0x17240a0824b04c2 0x5c43d1c4830b5e 0xcc38681718bae 0x175410b824903e2) (w 0x1e842f380af03a6 0x1dac2ee470d8bc6 0x914124818502ba 0x7c42e485d90476)))) (q (q (q (w 0x3401980cf01a6 0x175438681e50042 0x178c3d085e703a6 0x1c0b7470d80f2) (w 0xe840fa80ad07a2 0x1324232846d06de 0x6140e081970bca 0x8412282490b6e)) (q (w 0x79413181450296 0x1264116874103ce 0x74c2f181bd09ba 0x16dc0e085e486df) (w 0x984131814b09be 0x33400643a1837a 0x16bc0ad85d901a6 0x9242eb85c9030a))) (q (q (w 0xe8424f824b048a 0x74c2ea81e703c6 0x1e842f38483015e 0x171a3b5c1bd0bc6) (w 0x85411584c10f0a 0x16a4255876b0f0b 0x120c25385950b2e 0x6f42f187a10bce)) (q (w 0x1c3424f81708ed7 0x178c3d085e7015e 0x1e0a0b8c76b037a 0x5c425285d90f46) (w 0x178c3d085e7015e 0x12ac3c24171837a 0x129c2ca85970b52 0x67c1b845958906)))))) (q (q (q (q (q (w 0x16541d0823b0496 0x5c41b785e70906 0x6c0ba82030ba2 0xc2c2ad401b8686) (w 0x7fc00d41718112 0x5d601981f08037 0x1da20cfc5970aed 0x6121b7c4830616)) (q (w 0xdc21d0c231044a 0x6ac13443718906 0xc2c08041ab8492 0x156e12581ee8203) (w 0x14d4289457782ca 0x7ec10185ce8a27 0x6e00d83430b2b 0x14e2247c4ab091d))) (q (q (w 0x14e614182b10e62 0x165e3a087130ef9 0x7b423c83ff0991 0x7b6116826503ce) (w 0x1c3600f819502c5 0x10da0efc03103bd 0x9dc14744378802 0x10d62008434851f)) (q (w 0x107a20ec3ff0839 0x274268441f87fe 0x104e1fb841289a3 0xa0a0a8c15103a1) (w 0x9c414b41d184de 0xa5e13882988507 0x1d6214cc3f90859 0x12343b4442d892a)))) (q (q (q (w 0x1c9e11b87268e27 0x1dea398c4a30e75 0x121c2d7473b827e 0x1d36246874c8b5f) (w 0x6ea214c3f90851 0x128c3a541bb827e 0x13ce0d884f28e97 0x23acc4990ef1)) (q (w 0x13a400044ed89da 0x13a628c81788003 0x5420bcc51b02f1 0x150415841518a4a) (w 0x146e2a182b08a33 0xac2292c5470561 0x15741a342b18a92 0xd1e2af83468a83))) (q (q (w 0x14422a0c5a70a81 0x14d427f45118a6a 0x13a62cf84e889ff 0x228cc59f0a31) (w 0x16840bc40018b42 0x146e2d0851a82f3 0x14f2294c58f0a51 0x15842a645358b1e)) (q (w 0x13b62b084ec8a7b 0x13f2292c5610a49 0x14cc28744fd8a66 0x140e29985028a1f) (w 0x320a8c53302a1 0xae400645338d1e 0x9ee13d800c8573 0x3213bc2770019))))) (q (q (q (q (w 0x9b400645438c4a 0x9e613c800c84db 0x3215ac2b50019 0x18ec00642bd857a) (w 0x1526344800c8a8f 0x322a6c67d0019 0x1a5c006455d8cd2 0x1586349800c8abf)) (q (w 0x322c7c6810019 0x1a14006459f8baa 0x169e329800c8b43 0xb02006c5f50019) (w 0x14160400b8016 0x2600482c0800b 0x7ba160c4990e4d 0x2ec2ae45d58e62))) (q (q (w 0x2ec13b45f5818a 0x122c3b84625818a 0x108c3cf87948c77 0x121c242869c8ca7) (w 0x198c211865c8cd3 0x120c24286c88cfb 0x1214244865a8d03 0x31405d85468d0b)) (q (w 0x1a3e12482688d13 0x8bc0ea802103c9 0xb040d68185045f 0x6b60f6826b04ca) (w 0xb060f1870d0215 0x15c4370876f0765 0x22419046938916 0x65c20e432186ba)))) (q (q (q (w 0x132426581e505a2 0x1c42168c46d08e6 0x1a5e23284cb0322 0x6b611684990359) (w 0x84388c19702c5 0x132c23c81e503ce 0x8bc0f3472788ca 0x7140c2422f83aa)) (q (w 0x8ec13047318392 0x1dae1be871c8ed3 0xbbe17782f30561 0x74c068824b03e5) (w 0x20c18f476f894a 0x1de61a783188ee3 0xe623bdc11f04c9 0xc723c1c34f06fa))) (q (q (w 0x158c37d83c50dba 0x162a3c2c3990aca 0x7240294795875a 0x11c03841c9859e) (w 0x1043a14047809e 0x1dce1d387728e87 0x135a3cfc2f30739 0x10241d8423f847e)) (q (w 0x9bc13a86870d2a 0x1e861ad839c84eb 0x87a3d1c4ab0c75 0x148417747a58a5a) (w 0x1e9e1fe84bc85df 0x12be10c84af0981 0x1ea6245840909ed 0x13560d181a509a9)))))))) (q (q (q (q (q (q (q (w 0x1eae139826f0631 0x68e0d181a509b1 0x69617c85190a95 0x1e9a1fdc3fb0765) (w 0x15cc2cc454b87ee 0xb7417183cc8ae7 0x8b4115860685bb 0x1264116870685c7)) (q (w 0x126411687488f4f 0xff41fc84d28f5b 0xb2616483b087fb 0xfea3d7c29d07a5) (w 0x9413b43fb87ee 0x1ece20b81628f63 0x1400580090a91 0x1ed6252837e8a93))) (q (q (w 0x1b6a3dbc23b09ad 0x104a36dc2c3058a 0x1ee60c585250af6 0xf522bfc57f0531) (w 0x163a3ddc43102d2 0x1abc00580050012 0xb36166810a8f7b 0x1efe11580a90e0d)) (q (w 0x12dc26447c1893e 0xc641d784bc8f87 0x1b8a3e2c6fb0dc2 0x1f261c387c78956) (w 0x14923e5c0090f61 0x15123e6c38506fa 0x1de23e7c38506fa 0x6dc10b4779861a)))) (q (q (q (w 0x4fc39d81bb0b46 0x168e1ad83988377 0x72e0e581c70309 0xc7239dc4ad0979) (w 0xe623e8c3990dfa 0x1bcc26947d38ad6 0x1ecc0f246f38732 0x11b423984c90eaa)) (q (w 0x1f563d5867a8f67 0xa0a16ec2dd0735 0xb5c1e640298052 0x402141c2dd05b6) (w 0x117438b42dd890e 0x1f5e38c84a68e2f 0x15ac2cd47d98ace 0x1f7605281e68fb7))) (q (q (w 0xc2c3efc3410c79 0x193411e82048fc3 0x79c20a852b042a 0x5c04183bb09da) (w 0x187c18c831d04fa 0x11cc23784630c72 0x27405e423d83ba 0xd7432685ed09db)) (q (w 0x190c325823d06b6 0xf6c1ef83e30c7a 0x2d42a984a70682 0x128c32287e10166) (w 0x8f638c80b10b9a 0x173411e84870fbd 0xd8c372452b8162 0x1d842f6864d0256))))) (q (q (q (q (w 0xeec3df8407082a 0x192c10082870c6e 0xf7c1f185cd0c86 0xc9c23784630fc2) (w 0xf6c185863d08ba 0x19123dfc459094e 0x1efe38c87bf0946 0x14ac1e785770c15)) (q (w 0x129c1968457015e 0x1c64396819f0f7e 0x128c32283270ec2 0x15de097875c8a57) (w 0xcb40b280af03dd 0x414029472d879e 0x1bc0c7801d05a6 0xc2c06a401d80da))) (q (q (w 0x4061c6810081ab 0x131a082c49903d9 0x72c34741ed882a 0xb4e3be82250742) (w 0x1902347c4a30e55 0x1efe1a1872b8ec2 0x1f7e1cc86f10659 0x1f8632183e90c95)) (q (w 0x42a169c4db05a5 0x1d841cc409b8136 0x1f9621184d88fc7 0x1b623ecc7d90eb9) (w 0x31c305863f0706 0x1c1a063c0af017e 0x1ecc16847e78106 0x1ece052870685a3)))) (q (q (q (w 0x1f123dfc33b0f7d 0x136c0d647e98956 0xfa432587e90c9a 0x155c24386490b02) (w 0x1fa6321830b065a 0x19043ef80c10ec5 0xd0431e830b0686 0x1d8e057833b0c7e)) (q (w 0x12740af84670781 0x9f42c083db0fd2 0xcb42ab86fb0632 0x1d8c31b830b090e) (w 0x18f407280af0f7e 0x12419d863f0682 0x35c12a820488cf 0xfa4184864a8ec7))) (q (q (w 0x1b9c0868643029e 0x3d43b181d3016e 0x141429385010122 0xf6c00084e5055a) (w 0xc74253827d00ea 0x9c37d87190632 0x13ec2b285670522 0x18e430f87df0732)) (q (w 0x18f4185848701ae 0x77419d863f0682 0x12400783430c82 0x19043b08467023e) (w 0x17b2007c33b0686 0xd6c1ae864d017a 0xd0c320800f08cf 0x18f2007c3410c7a)))))) (q (q (q (q (q (w 0xd0c320834108ce 0x9f417682ac88cf 0x160418c839707b6 0x1b7c1c186fb0ac6) (w 0xd4063860b0aae 0x10c07280af017e 0x74205fc30b090e 0x17b2063c4e50a6e)) (q (w 0x1c1c2688215062a 0x16c218ac7a70c9a 0x8ec36b83710f8a 0x118c24e837f0c86) (w 0x12c25585bd062a 0x1e9c072864d0ec2 0x2fc2a381d70176 0xd0431e830b090e))) (q (q (w 0xd0c320833b0c7e 0x218ac467001e 0x149c18c831d002e 0x2d42b282050df6) (w 0xe0c3ef83990166 0xc5408f813d0c16 0x35c31c861f04aa 0xd0431e830b090e)) (q (w 0x19040ee833b0c7e 0xa5a05ac4670686 0xfa41f181d1055e 0x3d40a783090c96) (w 0x14dc05b8091021a 0xab4282853b0a02 0x1d41ed800109ca 0xc74253827d002e)))) (q (q (q (w 0x9c37d87190632 0x13ec2b285670522 0x18e430f87df0732 0x47c18584870c82) (w 0xd0431e80d701c6 0x94a071c33b0c7e 0x123c11e864d0932 0x5c0008505016e)) (q (w 0x1bec1e28319063a 0x15942b18567004e 0x4d43ef839909f6 0x151c02580730b7a) (w 0x1d8407180bf01ca 0x119c05a86370d12 0x18e430f8649001e 0x18f4185848701ae))) (q (q (w 0x77419d863f0682 0x1f8a007c3430c82 0xc7437d8565025e 0x190404e85ed06ba) (w 0x18fc18584870686 0x20c1a0863d0676 0x72403640b5801e 0x182c156805700de)) (q (w 0x4b409182ed0b7a 0xcac1cc83970522 0x18dc3b080d78bda 0x1bec36f8565016a) (w 0x35418e83db0a9e 0x2542f6854706ba 0x37c07080a1013a 0xd0c320800f0106))))) (q (q (q (q (w 0xd0431e830b090e 0x190a007c33b0c7e 0xcec39540b587d2 0x6cc251816e81bf) (w 0x7bc08c81f301c7 0x17b4091860b0496 0x151c049807b00fa 0xf8c0e5864a80fb)) (q (w 0x88c32280ed04c2 0xc40b3816d0272 0x24e324824b03de 0x73432283e30c95) (w 0xe601c806f02da 0x614398805100e1 0xc402c81ef048a 0x182c09385bd0072))) (q (q (w 0x8c03e80d70126 0xe5c14882ed055a 0x1b7c2b2832b0732 0xc741ed854f0df6) (w 0x20c06e80e101aa 0x18f418584870c92 0xe619d863f0682 0x136429d82df052d)) (q (w 0x158c04783c50002 0x1f7c1cc8785004e 0x92c30581270ebe 0xf1c25181f30476) (w 0x14618586390c3e 0x193402cc2330bd9 0xf7c06a8781011a 0x118c23783c10c86)))) (q (q (q (w 0x9240b0821503e6 0x121c0b7817b0e46 0x19142a381db0c6a 0x13641e484a680fb) (w 0x158c2b383c50e32 0x182c093839909f6 0x1f40f7823b0496 0x12c2de80510c8a)) (q (w 0x1cc0ed82ab054e 0x121c344854701ca 0xe405f86350616 0xd0431e833b0c7e) (w 0x714174806280a3 0xbb40368071055a 0xc641cb804f04fa 0x1bec2b185ed0b7a))) (q (q (w 0x1b7c04683db024e 0x1f7c2c0860b0aae 0x2bc060832d05ba 0x2fc028804901ca) (w 0x18f418584870072 0x18d419d863f0682 0x159437d84928073 0x47c0a183990bda)) (q (w 0xc2c32080df0072 0xd0431e833b0c7e 0x106c26740398c6a 0x191432184790baa) (w 0x2bc1f183e903e6 0x1b7c38c86d9094e 0x121c32485630ace 0x3743ab868880a3))))))) (q (q (q (q (q (q (w 0x192439881d903e6 0x133a039c14304c2 0x1c8c23c81cf0322 0x182c06081ef03e6) (w 0x984028839b024e 0x136c32585bd05ee 0xfa42c0405184ca 0x12540f98643015e)) (q (w 0x192c039805108d6 0x50c119826509b6 0x129c2c2844280a3 0x191420383e30846) (w 0x118c23684a3099e 0x6f4325876100a2 0x121c132826109b6 0x14611981430c7e))) (q (q (w 0xb7c21384b30a11 0xf1419584d909ae 0x1dc408540738dbe 0x10b41dd819504fa) (w 0x1914321841b0752 0x129c1ed83e307d2 0x187c039854f0b22 0xc2c24386470c72)) (q (w 0x2d4253407d830e 0x1cc03e8591092a 0x1d840c382d30c96 0x8ec1248245030a) (w 0x17b40a1823300a2 0xd641ae834f0c9a 0x18dc01c834d06b6 0xc2c007863503f2)))) (q (q (q (w 0xcec31e863f090e 0x18e430f86490682 0x3e1a186410c8e 0x1e1a01cc49f03cd) (w 0x33c3054051836e 0x3c10085cc80fb 0x7f43e086348127 0x5ba05ac00f0b9a)) (q (w 0x2d42f640bf8066 0x2d61ad83630c7a 0x7c403c80330a8d 0x14ac2b340d783e6) (w 0xd341f184230732 0x128c265863f0c8a 0x1dec06b846d094a 0x1d5404986370f4e))) (q (q (w 0x7f431a81d30932 0xe6206fc00f0b9a 0xd34254810b8e6a 0x4940cb84650992) (w 0x924122860b030a 0x4d6324823b0496 0x11b416880ef0c95 0x1e9c09a80d701be)) (q (w 0x1d5404986370f5a 0x7f431a81d30932 0x1cb206fc00f0b9a 0x129c2c886df0aea) (w 0x134c22a845b08ba 0xf8c211852b0b66 0x1294251863f0c8a 0xbba09ac1d301ae))))) (q (q (q (q (w 0x135c1cd84270966 0xf142b584d90ed6 0xfa425385910b36 0x61c0ae8643090a) (w 0x9143058185024a 0x4d411d824b0492 0x1d5406f84db0c96 0x192424c87a70f5a)) (q (w 0x18dc32386390c3e 0x7f431a81d30126 0x1f4a06fc00f0b9a 0x1b5c30585b5024a) (w 0x192a09ac23b0496 0x10fc13085bd039a 0xe641cb811f0262 0x1c642b584bd094e))) (q (q (w 0x16c42d985b50dc2 0x2d409a84830956 0x24c31b80df0c9a 0x138209cc00f0b9a) (w 0x99413085bd039a 0x4d41c8811f0262 0x18dc06f864d016a 0x53e00785cd0126)) (q (w 0xbc420983df0531 0x18f20c8c43b05ea 0xebc1178321093e 0x65600785cd0756) (w 0x1a4041811301f5 0x104c24e82cb0e0e 0x16f40c881950c86 0x18d432481cd0396)))) (q (q (q (w 0x6a400785cd03fa 0x532034c43b0c96 0x1a4130844d0612 0x43407a864b0386) (w 0x90c10f83db0876 0x15f42968579094e 0x13fc38c85230a5e 0x159c0bc84e90a22)) (q (w 0x101c0c582090ade 0x53c37286e30732 0x1b5c26981a90842 0x120c05a81350272) (w 0x187c06f864d0956 0x24c31b83910c8e 0x1a600785cd03fa 0x120c05a812b0dc5))) (q (q (w 0x8ac32685ed0956 0x18d40348215045a 0x18dc00785cd03fa 0x80431b40698126) (w 0x2d600785cd0127 0x37e09f873104c1 0x1d841c3876f0c15 0x1d5406b870681f7)) (q (w 0x3ec31a411383a6 0x173403480b503fa 0x5543494069801e 0x129c041859303c6) (w 0x2d61f4840901aa 0x102424084ab0ab1 0x190c1f484990c9a 0x34c19940fb893a)))))) (q (q (q (q (q (w 0xdc41c6837b0c7e 0x8ec12583050c16 0x29c04b80d70a8e 0xda42f681450582) (w 0x19041f480fb069a 0x11ac234846300d2 0x1264326849d0c86 0x190206bc49f0c7a)) (q (w 0xb7207dc0690672 0x3ec31f80b1071a 0x17b430583690112 0x137c3be81450282) (w 0x190432480d70c96 0x18f424c864d00d2 0x35e00785cd093e 0x5a432283df0f01))) (q (q (w 0x17b4124836903e2 0x35c10a822b042e 0x1264321863d0c9a 0x118c235849d093e) (w 0x39c27540d78c92 0x16f401e803b009a 0x52c06c80ff01fa 0x182c2c480af0242)) (q (w 0xc3c3b784a50f6a 0x2241b787130c7e 0x190432386390c3e 0x68411585ed00d2) (w 0x3c2e6824903a6 0x14442868649042e 0x13042d485530b56 0x8b432684830956)))) (q (q (q (w 0xcf431e403b842a 0xee03486410076 0xf6034833d0c81 0x193401d83690c7a) (w 0xee11585ed045a 0xf8c252877f0c89 0xda40b887810c7e 0x137c325803d0c7a)) (q (w 0x85403486410076 0x8b4326822b0bda 0x3c2e6824903a6 0x1e2201dc649042e) (w 0x119423684b7032e 0x18fa01ec7490996 0x192c05a804d8672 0x5740cb864307a2))) (q (q (w 0x91412d816f030a 0x121c08981b103ea 0xda41d1874903a6 0xec1cf803d0c9a) (w 0x5142f6864901ae 0x40205ac0690c82 0x2d4252863f0162 0x1e401e864d06d2)) (q (w 0x17b4056860b000e 0x19240a28141073e 0x1d5424380690c82 0x18f4383808303a6) (w 0xec06b800f0b9a 0x1d041228554800f 0x1d24324800704ca 0x132003c0d70076))))) (q (q (q (q (w 0x190c1f48371071a 0x92c0c2860b02ba 0xf6324823b0492 0x1e42d7807d0a8d) (w 0xf8c39181ef015e 0x63431f8645030a 0x44c13084a50946 0x1a43208649007a)) (q (w 0x74c3aa87070e92 0x16ba01ec0d70076 0x2b4076860b0162 0x18fc322807b07c6) (w 0x11b425284a30426 0x192c01e82450226 0x137426f83a50c9a 0x74c3838755000e))) (q (q (w 0x1a4320800f0b9a 0xcf431e803b01ae 0x18d2003c0690c82 0x1734003803b83fa) (w 0x8d428b4007801e 0x17340038092807b 0x15cc2534007801e 0x3e34383e904ea)) (q (w 0x9ac132820f0aa9 0xd6c24687aa809b 0x79c0eb87b080d3 0x1f6192807b83c6) (w 0x1c02049c7330b21 0x48c3ef40b5824e 0xa1c34340d78706 0x39e14d83d281b3)))) (q (q (q (w 0x1a0c2f9835d0fa9 0x3ee33d81490286 0x45a026c04d03c5 0xa1c1dd40fd823e) (w 0x9cc138872881ff 0x44e24a81ec8203 0x3ba08bc4150f85 0xf743b940ef892a)) (q (w 0x4d60cd841e8243 0x112a09cc18d0859 0xe620a2c45305ce 0x7fc333414b8706) (w 0x74c37340fb81f6 0x122433d86510146 0x7ec31c40a3890e 0x1a542f980bd0ca2))) (q (q (w 0x19ec3ea806906ba 0x3741a183410d06 0x9cc19785570df6 0x2bc13880c90cfe) (w 0x31405d826d0146 0x1a441f6863880d3 0x1a5422a8415094e 0x16442da86d709ae)) (q (w 0x1ca41c086df0e6e 0x19fa051c27304e2 0x28e05180dd8676 0x28c0a6c3430d05) (w 0x1a434685d50476 0xea41dd83c1032e 0x19fc0a9814c8147 0x1a5433d86510676))))))))) (q (q (q (q (q (q (q (q (w 0x28c24a849b093a 0x28e1f783c704e2 0x9cc1388093094d 0xf9c31c4093890e) (w 0x1a0c33f867b0126 0x1a2c1a1833b0682 0xfac31c40938146 0xcac36f8591094e)) (q (w 0x121413982710702 0x37404986870147 0x28c33f4093829a 0xcfc19b86830147) (w 0x1e9a06cc09301b2 0x1ca406e414f814a 0x9cc13885910dbe 0x10c43c8837e81bb))) (q (q (w 0x7fc34886510cce 0x37425383ed03f6 0x36433d84870d1a 0xa8c04940dd8946) (w 0xea425180dd07a6 0x1a0a06ec0930c4a 0x85a06ec0dd0036 0x199c24e87490362)) (q (w 0x3740fd81ff0ca2 0x24c31284a30d1a 0x37604982890c72 0x24e04982a701c9) (w 0x36433d8487094d 0x20c07d809282a7 0x54c2c986fb063e 0x9bc13983e700d2)))) (q (q (q (w 0x1a606c867b090e 0x24e06e868b0c72 0x18e403483ef0d15 0xcec05140698126) (w 0x1a60a680690d0e 0x24e04a80a10a99 0x1b92051c4a303e1 0x366246835b0956)) (q (w 0x17c206ec02502c1 0x12ac37940fb8472 0x23c278414d86b6 0x2c2cf4087810e) (w 0x23e2f180050012 0x7bc01780c100bd 0x12c072402f83be 0x54e1f3861e80bf))) (q (q (w 0x5c60f380790a85 0x150c0c6c0a10dcd 0x6460e980c50176 0x854192834d0f01) (w 0x65624f80a503ce 0x5c20d0c2030c3d 0xe0c2c041718eaa 0x7260ff86228387)) (q (w 0x74606280bb0a85 0x75e04a80a10a85 0x1e041b1833f0c55 0x18cc2f5878b0c4e) (w 0x79c10a87a70456 0x18bc0a981d308c6 0x172c0e481538946 0x189a0d0c61f0342))))) (q (q (q (q (w 0x187c1f585af0682 0x32431481910c5a 0x2bc2e580c10c12 0x187c10181a10362) (w 0x7260b486ec8343 0x7ba0edc2030b95 0x188c050824903a2 0x187c10181ff0b96)) (q (w 0x75c0ed41d18342 0x187c0d081d102ce 0x7d40b681d68343 0x188c0c882170e0e) (w 0x127410181ff0b96 0xfac317862d0946 0x187c0e9863107ce 0x160431341918342))) (q (q (w 0x1824314849f0706 0x30406280c902e2 0x172c0c881d3015e 0x85c00d862b0406) (w 0x18c430f81ff0c46 0x121c06a41718342 0x17ac313835d01ab 0x13443148083014a)) (q (w 0x74c23184a502a6 0x18ac10185cb0322 0x187c0ff86230036 0xd74091878482a7) (w 0x20c31385eb090e 0x12643d3814f09a2 0x18241c383710c66 0x54c1bf823b0496)))) (q (q (q (w 0x172c315862302e2 0x74c101801b03fe 0xcb20a9c1910c3e 0x57421641718e0a) (w 0x6861d487ae8323 0x78a0cfc19f079d 0xe0426941d18142 0x4940a541d78956)) (q (w 0x18840fd861e8297 0xd643cf415382a6 0x77e0a3826883b7 0x5c20e4c4a30391) (w 0x2bc23d83310eee 0xe0425181ef03e2 0x83e12481ee83db 0x24a034c0690ba5))) (q (q (w 0x127401e4093814a 0x45e24a8116807b 0x1c5a10fc4830e3d 0x1264393423588b2) (w 0x3e340800e847b 0x1b6a03ec49f00f9 0x7fc003426d891a 0x9b61b2826c84e3)) (q (w 0x9ce1f383eb0d81 0x9d61a783590561 0x31a14cc00b0f95 0x14f42bd40c782a6) (w 0x80c0a785dc8537 0xa9e36285488547 0x8de20b823708c9 0xaae25387db0739)))))) (q (q (q (q (q (w 0x31c15883530631 0xc62063c15309e2 0x1b8437d83650e8e 0x13942808090855f) (w 0x133c27042cb82a6 0x16ec09685e885a3 0x48c09385b885cf 0x1bc436c42e785ce)) (q (w 0x1422174c35b072e 0xed41d982c70816 0xe2426942c782a6 0x14fc14b42ef8962) (w 0xc560a98428861f 0x13c2000c1530001 0x54c28f432182a6 0xcce0a98520865f))) (q (q (w 0x13a219cc1530a39 0x54c0bc433d82a6 0xd960a9850882f3 0x21a039c15300e5) (w 0xfbc0d0408782a6 0x21e04382b082a7 0x2c00280090b41 0x105422941a18d76)) (q (w 0x12d41bc4307860e 0x16b21b7c4c908ca 0x1654003439f88f2 0x134c16c84408747) (w 0x161c2c883c5084a 0x42a843a58b32 0xe34058832c8003 0xebe00d86ba8163)))) (q (q (q (w 0x19221dac1fb0c91 0x125426443d187d6 0x1b4a1eec3ff080a 0xffc1a6835b08ca) (w 0x126c1f780fe8817 0x1b5a07fc40307fe 0x129c2c883c50702 0x1322210c4890476)) (q (w 0x10a61ff8405092e 0x682216c0ff0d89 0x178a21dc6af0842 0x10fe24f82030f66) (w 0xc141ec44678c92 0xf66201840102da 0x79c23f807f0a65 0x11a620184050eaa))) (q (q (w 0xe1c235c3af0c91 0xf44125861906e2 0x127424c82a70da6 0xaec15b83d908d2) (w 0x198412c823b057e 0x14d414b43d9876a 0x128c1ec44698a8a 0x2743cd860287b3)) (q (w 0x74c1ec446f8106 0x16021ecc3b50cc2 0xadc1a181a10702 0x119c35082bf0576) (w 0xafc0af82a707c2 0x78c32482bb056e 0x3243de44678142 0x28407280af08ce))))) (q (q (q (q (w 0xafc15d82b70032 0x101424c84c88033 0xf9c32440e587fe 0x29423786a088cf) (w 0x119c357870708df 0x96407286d30676 0x11ee12e83d90d96 0xf7c237816303c5)) (q (w 0x1abc23d849d054e 0xaec15b817f0676 0xf643658019057e 0x96407286d304b6) (w 0x10ec369401984ba 0xadc2148337067e 0x21a12dc2bf0576 0x9fc3ad876b052a))) (q (q (w 0xf7418c8293054e 0x1b4c37d86df078a 0x108406a85930b22 0x8ec34683f5094e) (w 0x684205830b0912 0xd0c15f82b70576 0x1ef2043c25b0d42 0xaec15b80870676)) (q (w 0x1b2c12c825d057e 0x119c00c866107b2 0x23a00cc3d90d96 0x80c32440878406) (w 0xafc00c808f811e 0xeea00cc2b70576 0x100c1ff82870936 0xeec152844884b3)))) (q (q (q (w 0x96e20183ff0802 0x132212ec1fb0cc1 0x12243698661045a 0xa4e1ff84050906) (w 0xc6a12dc3f304b5 0xa1c350835b0fce 0x37425385930df6 0xeec1de848304fa)) (q (w 0x111c12f81a10da6 0x5fc12d84df09b6 0xafc15d840307fe 0x97212dc467056e) (w 0x96e324825b093a 0x74c268837905a1 0x19842f1849d087e 0x97c00d81fb0406))) (q (q (w 0xffc15f82b7080a 0xa56362825b0c92 0xe1c132813f0c31 0x12ac3c084d3042a) (w 0xf141ad813f8846 0x1a8424384a70b22 0x8cc1bc84c6854f 0xa9c36983dd092a)) (q (w 0xafc15b84050722 0x641f283af07fe 0x1b440c1817f039e 0xa5432486c504b6) (w 0xf74116825c854f 0xe4c09f425d8c92 0xf142c384d3088a 0x108c1f285910b32))))))) (q (q (q (q (q (q (w 0x6c324413f8956 0x68409f84a68637 0xa4c12e86d30636 0xadc0de82a70936) (w 0x73c00c82bf0576 0x1b441f2818302fe 0xa5432486c504b6 0x73e2078364827f)) (q (w 0x1ef4324833b010d 0x96e15b82bb057e 0x9760f880bf03e5 0x1eb40f4846f0da5) (w 0x65435041e983a6 0x1cfc10a82ff0f16 0x180c0f48163004a 0x160c231847109a2))) (q (q (w 0x640c1817f03a6 0x4fc1f083ab078e 0x7c209fc25b0c92 0x2fe0e9837f017e) (w 0xaec15b813f010d 0x1982043c649057e 0x21e043813f876a 0x23a0bfc321061d)) (q (w 0x23e15f82bb056e 0x65624283d1094d 0x12740e9822106fd 0x19240fd84a30cc2) (w 0x640ca86c501fe 0x3fe19380870d96 0x10040ca81530d89 0xaec15f87bd0942)))) (q (q (q (w 0x3fc04386cb056e 0x60c17f80e481ff 0x3741dd40e58da6 0x70c35040dd877a) (w 0xf6c1a183410342 0x2bc15f82bb056e 0x30430c80c90d5e 0x21c36584a306fe)) (q (w 0xed4330808f0032 0xf4c148858c82a7 0x304357861902a6 0x128c1bf80af0192) (w 0x1b2c00c84030802 0x164436f808f010e 0x661da866101fe 0x133a043c01b000d))) (q (q (w 0x39426e849906f2 0xafc15b84050da6 0x9c433a40e587fe 0x1b200cc01901ff) (w 0x62c1d9415380a6 0x96436241838312 0xd8c301418987be 0x5860108160832b)) (q (w 0x85411581950f01 0x6862558766832b 0x23a0e1c30b055d 0x134407241e988de) (w 0x12ec24c822d029e 0x1da2072c1d3011e 0x11ac00c8371032a 0x1d9c22d83ce8443))))) (q (q (q (q (w 0x1d7435042598846 0x166c24f86030ad6 0x129c383811f0286 0x120c0f481950442) (w 0xe0404780e50da6 0x39609f80ff08d6 0x96a047c33b011d 0x4f413040e581ca)) (q (w 0x9c16f80c681ff 0x1ca40eb8075002e 0x1b7c1e28319063a 0x15942b186fb0386) (w 0xd6c1c0839705d2 0xbb426d86d30956 0xfac368844d0896 0xffc1fa840107da))) (q (q (w 0x3941ed80190d1a 0x1924185846b090e 0x23c13886750d5e 0x1b2c1f5842c8033) (w 0xf6c00c86a10312 0x111200cc64901ca 0x5ba047c2d705be 0xc62063c0310366)) (q (w 0x12fa072c27f0592 0x8b407d413f8822 0x1874251874e81f7 0x8f20c4c6cf0cf2) (w 0x1a0cac22d09ba 0x12a426941e98406 0x137430a4221899e 0x96e11684e704d6)))) (q (q (q (w 0x187213fc4a90ecd 0x1e9c36442938ab6 0x12ac0e182b0852b 0x4fa0e1c3890716) (w 0x2542d0413f8436 0x128c0fa875502da 0xb02153c1d30e0e 0xade04e82af8456)) (q (w 0xaee11684dd04d5 0xafe33c84ed0be1 0xb7c23442c18c9e 0x65c2f282210ca6) (w 0x1cf411e816309b6 0x12641d580690f5a 0x173c2f385c705c6 0xd3c013834d015e))) (q (q (w 0xada164c35d06b6 0x8f430382b78286 0x74c26842e985c6 0x50c0a385b885ff) (w 0x8ec236825c861f 0x164403984cf054e 0x5ec0c38197018a 0x58c2d084a70d7a)) (q (w 0x8f43aa809509b6 0x126411687ad0f4e 0xd541b383690d7e 0x121c1a682b70bf6) (w 0x176c35c80690616 0x3540bdc1d303d2 0x9fc35e425d8756 0x9fe11687090e1e)))))) (q (q (q (q (q (w 0xc6e12c879d0fc9 0xf1413f84db0d7a 0x1adc25385910aea 0x2542d080c5054e) (w 0xda435f822d0f4e 0x17ec0c68487069a 0x9fe0e9849d09a2 0x19bc12e86b501aa)) (q (w 0x9760f486590bb6 0x882153c2bf0ba1 0x58c234819705be 0x74c30287550ca6) (w 0x181c26d84990f5a 0xb8c16482b705d2 0xd341d58069054e 0xd741ad8359069e))) (q (q (w 0x65e01383fd015e 0xb7c059832104e9 0x8ec12584d90c1a 0x23c23440b3804e) (w 0x6f426d86630ca6 0x50c059826104ca 0x193c33285ef0466 0xa0401381970746)) (q (w 0x161c18f832b07fa 0x1bec36f8575078a 0x164c2c88599015e 0xc2c24384a70b02) (w 0xd641a781e900d2 0x9c412e835d06b6 0x1e3a047c0d50036 0x5b41eb40b38032)))) (q (q (q (w 0xc9c18b8344832f 0xafe15b85fc8443 0x110416f842308d1 0xa4402182ad05da) (w 0x136c20383b70c0a 0x34059870f099e 0x1eb43aa809502ba 0x12640e984ed0f4e)) (q (w 0x127417f86068087 0x9c11082bf0086 0xc7c19583fd04fa 0x1bec36f83c50b0e) (w 0x164c2c88599015e 0xc2c24384a70b02 0xd3c1a681e900d2 0xd6c1ae82e306b2))) (q (q (w 0xd6c04781e9054e 0x6c138825d06ba 0x132c39c82648087 0x12a43db81f28443) (w 0x9143b6427d88da 0x962164c01903e6 0x128c32e877502e6 0x133c203841b0592)) (q (w 0x83a0b9c49504fa 0x133c20d81850e46 0x198c0b9847903b2 0xf142c3822109b6) (w 0x16442cc80af0aea 0x8cc0a184a70b02 0x199432d85ef092a 0xd7402183a30c9e))))) (q (q (q (q (w 0x974243834d06b6 0x64047801b04e2 0x1274383404381aa 0x23e1718607056e) (w 0x176c337827f02f5 0x5ce0f4801b04e2 0xdfa0bdc1490575 0x2bc107c70708c6)) (q (w 0xdc42c082150476 0x19bc3d386bf0f02 0x20c0b9801b04e2 0x8fa0b9c1dd0086) (w 0x12c4158423f8966 0x97626c84d705be 0x5cc00d81fb0cb1 0x22c091800082e7))) (q (q (w 0x603a80690eba 0x173a045c2a70c9d 0x4441cd427d8f4e 0x135a13fc25d05ae) (w 0x9d2153c4b30412 0x9fe1fe835904fe 0x2dc16f850b04e9 0x1a4259823f09a6)) (q (w 0x19a158c02707fa 0x145412181370346 0xe6c27785070a62 0x97416b82e1016e) (w 0xff4034827504fe 0x19e1588359004e 0x9f402f87a70b7d 0x199404785e6826f)))) (q (q (q (w 0x68c0d38176811f 0x15407e81368347 0xa5c1e5817680ab 0x68c1978055037e) (w 0x4da02ac3fd09b2 0x19207ec27d061e 0x44408a832f037e 0x146c29d80550482)) (q (w 0xff405780690a4a 0xb5c1cd4055804e 0x23c07e8055024e 0x143c28580e9016e) (w 0x22c158806709fa 0x1de41a6835906b6 0x5c00980150632 0x20c03a82cb0022))) (q (q (w 0x9c40fd80430002 0xf142b5832b004e 0x144c27f86fb0dbe 0x16442cd80af09f2) (w 0x129c2c0859d0b26 0x1a4185848702e6 0x1eb432c400183d2 0x2008c6bf0cde)) (q (w 0x17401740138702 0x1bbc125811d00ae 0x16841c680c50c2a 0x19bc32c87a7012a) (w 0x7a400985db0d7e 0x6c0fd800106f6 0x1ad432c818d04e2 0x6c0fd81e90bb6)))))))) (q (q (q (q (q (q (q (w 0xbe01880e2802b 0x6c00a81d30cb1 0x56000838103f6 0x612021c01702fd) (w 0x6412340558032 0x19600c85d480bb 0x13ca033c0190e95 0x6410b408b8032)) (q (w 0x2de00c8222811f 0x1552071c0190b2d 0x641d040e98032 0x44600c872e81fb) (w 0x1208ac01904a5 0x640d640058032 0x5ce00c8696826f 0x220bbc0190e61))) (q (q (w 0x6400540098032 0x5fe00c81ba8017 0xb4a0c2c0190395 0x6406f41a38032) (w 0x13600c804c81bf 0x17ea00cc0190531 0x1c1c26882150f16 0x1964337849d03a6)) (q (w 0x7a400d85db0d6a 0x69e009808303f6 0x1bbc2ed81410b91 0x6b63a885fa8283) (w 0x19ba0d3c1a70029 0x41c081bb810e 0x72e00285a6837f 0x7bc0f9802f0239)))) (q (q (q (w 0xbe0e980c10496 0xafc24e82ff0bd2 0x21c2ed4217869a 0x26a10bc141042e) (w 0x1542d38261031e 0x3b40758031016e 0x7bc08d811d0366 0x17bc30680c10496)) (q (w 0xd340a082170b9e 0x26e24e84d08063 0x7a406a879b0061 0x6fc0d3837b03f6) (w 0x54000838d0702 0x1d4c261401584e2 0x5443ca40318d26 0x12bc25581c309ee))) (q (q (w 0x164437d86e10632 0x121c18584a70b26 0x7a403481fb0002 0x162a042c085002a) (w 0x140c1d6809100ee 0xa0425581c309ee 0x164437d86e10632 0x121c18584a70b26)) (q (w 0x7a403481fb0002 0x1de06a8085002a 0x196433782b70bf5 0xcf43d240858bb6) (w 0xda404380848123 0x7ec03b834d06b6 0x1de00a83ab03d2 0x1dc1c080870d71))))) (q (q (q (q (w 0x196203bc2710002 0x352042c6bf0f4e 0x4c33780850106 0x4e03b81fb0036) (w 0x4412d80210ad9 0x31a008c7a7032a 0x624149811d078e 0x179c30e80c10496)) (q (w 0x992008c1410022 0x30412581ab01fa 0x173c332860d09ba 0x6ec0a080110cb2) (w 0x7ec0f48381071a 0x541d5800106f6 0x6009834d00ee 0x2008c00b0abd))) (q (q (w 0x1b84018400184e2 0x4e20484a70b26 0x5600580090395 0x4600280090021) (w 0xc6128824f00a9 0x3203bc0af05b9 0x26002800b0012 0x171c04b80a70b3d)) (q (w 0x21625685408017 0x179a04bc24500a9 0x25a053c5d104fa 0x8042e740978492) (w 0x3562138442818f 0x1a0a0c2ed0735 0x30404540018002 0x6262b4844482a3)))) (q (q (q (w 0x74c0c982c90229 0x2460c58090831f 0x31405641938352 0x113a056c0790006) (w 0x135406a41958866 0x69e20681ce81ab 0x193a0d9c45b058d 0x4420ddc5ef0466)) (q (w 0xc1413c41bf8362 0x72e0de84448387 0x1d320e7c2150ed1 0xc2c25581d7087a) (w 0xf142b2839706b6 0xc2c18e854f0df6 0x114a100c38106b6 0x5641b242178602))) (q (q (w 0x11042b4839a82b3 0x11440db80fc8447 0x47c176826b04d2 0xc6a0dbc7d1072e) (w 0x15d41e2832d015e 0x6c32c42338dbe 0x1e603c81f48483 0x41209cc139012d)) (q (w 0xdba082c143013a 0x91e24a83bb050a 0x4e6132813904d5 0x3f404b81af0391) (w 0x4e61d481390462 0x135c21384250365 0x54a0d7c23f09b2 0x54e1c782e50566)))))) (q (q (q (q (q (w 0x15414f816b07ad 0xea420a824682d7 0xa240af83c08367 0xa140a280188393) (w 0xef41dd84b5030a 0x19041f586b48033 0x91e0fd8006828b 0x30c0a481b30289)) (q (w 0x1f82061c3db04d6 0xfb430241b38e36 0x52409c424f8bda 0x45c23a80188293) (w 0x6620a849501de 0x64128c3eb0bb9 0x18d2129c3db0b9a 0x10a12dc65b07d6))) (q (q (w 0xf1426c875905be 0x158c01380750df6 0xe643af87d10aca 0x121c18583810fbe) (w 0xd34131823b0186 0x8bc11e811f030a 0xc5c12d8499026e 0xf6c03482530032)) (q (w 0x1792013c2470002 0x18d2021c5cd07da 0x1e9a03ac66307da 0x94e3e880c38106) (w 0xe041858139023e 0x9761f680068273 0x121c1ed835d0271 0x416082824f0366)))) (q (q (q (w 0x41412e81490d79 0x10c03a81b307b6 0x9e1238001004e 0x10540c284310895) (w 0x8b412d807501fa 0x41ed8027044a 0x48c1294027848e 0xc2c30d860506ba)) (q (w 0xfb400c86cc820b 0x8b432283db04e6 0x91c00080270cba 0x7540b58560804f) (w 0x4e6268870b08e6 0x1740a4c0c10f31 0x1af41c08139020a 0x7240c884dd090e))) (q (q (w 0x136c0d984950752 0x1d400383ed07b6 0x1b32082c4db048e 0x37209cc64507da) (w 0x414118822d098a 0x10c24a81390752 0x136c00083db0366 0xf1412c4027804e)) (q (w 0x6432140438aea 0x37600083db0c96 0x374082c4db0c95 0x41f383e307be) (w 0x3040d540dd804e 0x1bf40db416b827a 0xc2c1c0835d0926 0x23400083db090e))))) (q (q (q (q (w 0x190c18386408323 0x41ed81850322 0x37402c82250c96 0x41ef83e307ce) (w 0x3741168635004e 0x414013800107ce 0x9c00083e707c6 0x661f98018804f)) (q (w 0x9a01dc2030075 0x45c0c2402783d2 0x9c0fd864e80b3 0x157206ec0270c6e) (w 0x79c0fa809502da 0x6fc25181d30bea 0x128c10185d10bea 0x19c433983a90392))) (q (q (w 0x41ed83eb07ce 0x18dc06e8499004e 0x10bc0734027804e 0x101c254846081bb) (w 0x192073c4650996 0x74c0c641058062 0x64624184f6831b 0x1eea0dbc49d0391)) (q (w 0xfc406e41bf8946 0x2d61c380b481bb 0x69a0e4c26f0a71 0x124407241a787ee) (w 0x4e242801281cb 0xee403e80030e21 0x11e4267847d064a 0x78c24c837503ce)))) (q (q (q (w 0xba001c2390152 0xfa4009402f827a 0x1f607882128027 0x3c630583eb0c2d) (w 0x9cc32183df0c89 0x19041f386b683eb 0x17341f385de8473 0x94612885cc849f)) (q (w 0x94e1f183e70c95 0xcaa12cc271004d 0x2c05e425d8792 0x7e4063400b8b8e) (w 0x198c1f1865c817b 0x6260c4839a818f 0x5ce13381c502e5 0xe2418884b1068d))) (q (q (w 0x5062b1814083f3 0x15fa036c05700d9 0x7741d142698666 0x464392811c84df) (w 0x9ce12386588233 0x5861e181610649 0x89407e81850329 0x1eb43aa8162832b)) (q (w 0x176a13ac22d03a6 0x11e43ee82798406 0x9fe24b822d01de 0x4da140c437089d) (w 0x9e209bc399023e 0xa1632c866f029e 0x8f2144c11f0345 0xd341a083a3045a))))))) (q (q (q (w 0x1742144c2890732 0x80c14482938682 0x129c2cd856b0702 0xa26242800707d6) (w 0x19c412382a30cb5 0x1962144c2890c86 0x80c12385db029e 0x9c414486410cde)) (q (w 0xa5e138866e8513 0x65611681950029 0xe8c14686250591 0x125c118822d02c2) (w 0x2cc0c685f482c3 0x58432785d1046e 0xe7c236847508ee 0x44e20a81130e12))) (q (q (w 0x65411682fb0029 0x1cd200ac247082a 0x47c13183990476 0x12a41c081a3030a) (w 0xd3400a80ef022e 0x80c089837306da 0x174200ac247000e 0x80c00a80ef8dfe)) (w 0x9c41448259000e 0x2b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,139102516584605),(2,119860593524869),(3,40),(4,981897982155915292),(5,9334867736401463705624),(6,702641815212294172),(7,138553766846531),(8,1135026966690889852),(9,6678387956154769383516),(10,77380587593328234007896151),(12,9445872508951535820988),(13,1843241),(14,66800826099900788803485832),(19,139094060081216),(20,1468220762757849127),(23,999905232296337561),(24,12819202207),(28,959370086871089300),(29,1474585),(30,125906229502109),(33,15237519568823500128294),(35,7674638256169058181253),(38,77378373745324965554774164),(40,135255970693295),(42,12483674284),(44,77380587593330981445533873),(46,106115691282591),(47,720660063086346385),(50,127006345101462),(51,73752998410183409520664726),(52,548888),(54,62870046294216368882516103),(57,562165247648998981496703378317034425663532),(58,131953475788852),(59,5571340099208631459860),(60,1107983376009306259),(61,9002898420463094104198),(62,75565944255605904046964895),(66,126035128804232467466305562),(67,225),(69,9076897062090651648148),(71,106115557138606),(72,269902967459890680502558244892),(73,815235655193903188),(75,12953575596),(77,8449478080004806123673),(79,689132662241525788),(81,127006345150630),(83,5608476799326570840088),(86,954848893044170887),(88,1540278906819698713),(89,1139548706582134934),(90,1585329197751197713),(91,106115557081245),(92,689133764974657566),(94,12080840769),(95,1108011964922503342),(97,139101174407189),(99,1080990366486569012),(101,1040435979675148435),(106,115465993126336620609208367),(107,29319845718422569682706454),(108,4612172460519766794272),(110,1108018014988288207),(111,7121298999747663880337),(113,1153054008711487648),(114,881516070503235683983752314957),(115,42540427918928268833368202291731742768),(116,105015844151461),(119,105558753935384),(120,125354929627166),(125,1139514621720789020),(126,139101174472878),(127,7121298999746992791705),(128,188022998622275),(130,127005137035414),(132,1035945576267300947),(133,4501442454832206561312),(136,139100905971886),(138,9076897068139441995924),(140,554661822732114076084791853198),(144,1612350795918647366),(153,864776896871931929),(154,1135039063399170237),(155,7140042082258472779147328055132252),(156,131956831232102),(159,114852565098911131977130029),(160,1855597951952076832),(162,125359358812256),(164,1040435979675230361),(165,12986944727638752878617),(166,4612181467719021535264),(167,1139527816666587289),(168,9076897062090651672724),(169,304930057413638551715733041232734799855748),(172,17614319690372888063741565640496234533),(181,1153027619224281241),(184,14094852763866106617878),(185,5192923329947298464133601450786961),(186,1107989973884395655),(187,106115355779217),(188,1769972931565568044),(189,9335065917328211706009),(191,1153027619626934417),(193,107598678058756990325727277),(194,132504104681649),(196,279807698175895012607363776544),(198,125906229338245),(199,1108019660899664020),(200,208915598770268),(201,2251617368972795316747496375877660),(203,9076843046387410583687),(207,15532653963203970875430),(208,1720443784716410974),(210,277330608654923736974124138512),(211,309519165997544756919495245870),(213,1153027619224289430),(214,73752740007131645353918492),(215,34897321281830441369981017766758135176786583257119),(216,135252078354582),(217,16107995241),(219,1044961022799421573),(221,9334903780586948034588),(223,1085495069049110703),(225,1107994921686679684),(228,32040223973969267557703684),(229,13577600837514064363600),(231,869291495843684413),(232,846776246755074181),(235,1720443784515035223),(237,12987016787981436035104),(239,9445602264932789985425),(241,103366241058964),(244,25),(246,115465034386579482185834583),(247,12752044182),(250,15436906601),(251,99517413433477),(252,1891562427138105370),(256,37783212016542352371523604),(263,855787295441338516),(267,9445818463007429730480),(271,22885146728),(272,7748514370368613309279897415581790),(273,279807698323500492044639010848),(279,1099003666021966005),(281,124825760307802113051385938),(282,563007134200651836),(284,126458870440032),(286,9445872501804106219701),(287,210013029621791),(288,98962489376809),(291,53),(294,98966314844212),(295,126454038601752),(296,125354526973976),(297,16106987623),(299,4612122915425703477313),(300,16979255381),(301,125356406022196),(302,103367253227169749989515346),(308,277332120402588641210264829996),(310,14021056788617746849869),(311,1245237),(312,65),(313,15033860192),(314,9335151504963390578860),(315,108311694327940),(316,123155503644713),(317,116008275722372),(318,9334921779597931872280),(319,42540427911503350009366032462704803881),(320,633898146602645627224366383278),(321,886471457437845056170932953120),(322,76472823191289818662731817),(324,77380587593330433770299479),(327,1103494072113733764),(329,117110873784344),(330,8412584591855373484132),(331,15033958496),(333,2990417),(339,210013029638203),(341,4280113052794351124512),(343,68916889154720539784487060),(346,112709740839044),(347,8412706195644597117081),(348,113809252466820),(350,120406322233476),(352,7084238843221471821852),(358,61964717119179488180207756),(360,636376747059503477259805360316),(362,1067447680156934276),(366,3468402264857574031380),(369,869298644079050780),(371,711654512695975969),(375,210014103625815),(393,74357940935341591244529842),(394,33551491928950896100589612),(412,1783483730447679532),(434,262470492037476332793191841836),(439,5192923329947888899567644306800796),(440,68726456827966),(447,135252682383510),(465,1474712),(466,13909394532861196697679),(479,1062977070777794724),(482,3383679),(509,13134604256868827963428),(510,25636462686),(521,13429734148748914294828),(526,1080994217999302828),(527,1135039063399170220),(538,131957436039342),(539,131407076245678),(583,1720443782971269151),(614,12618009843414641926169),(616,9002880402216092672153),(627,869298093987987615),(630,139100368904345),(634,9297843613625530097688),(637,29319919527919614859722784),(651,1099004215777730733),(652,14352044320389790793794),(658,14942340130748496445506),(660,3252537),(666,3252551),(674,14610298737421724516418),(675,80273342496808),(677,1711436585663029340),(678,954843394345042004),(686,864771401797632064),(687,1134987379439861884),(688,1080944183911415920),(693,3514721),(696,3416421),(698,3383655),(699,12986944728738130567197),(707,3481969),(711,963850593599782998),(719,684627416702812184),(720,1008886589873487968),(721,12987070831177568526368),(722,5213094309532466471032427897823368),(723,810728206269186100),(762,864775251229179968),(776,711649014467035166),(797,14020088513050473963580),(820,15302557813),(830,1080990366486618164),(834,15302295669),(839,127005539614855),(875,210015110283326),(878,210013029818430),(879,3383639),(880,3416445),(881,309521886338924840862301519904),(882,309521886338974382107604516896),(883,1031423832416747653),(884,1153027620096704575),(885,3137913),(889,4501501003276764282912),(890,123155570753620),(891,10268442708),(892,10268442710),(893,3416405),(895,105563384610880),(896,12987016787982039646225),(897,210015110414430),(899,134153036538004),(900,9445872508951536042172),(902,15302172813),(906,1080989265095893016),(908,3449209),(909,131956697014313),(910,210013029883966),(912,1711436585663037500),(923,3514711),(925,14020088509751603462235),(929,7674638256169192398983),(930,117658348167263),(932,134153036538020),(938,1098981675319574661),(942,12986944728738130296861),(943,3579082729299630407712),(946,2535603292888472296343974051045405),(947,1720442135448969310),(949,210013231210558),(951,118210453479583),(960,68726456811580),(961,1585320401255964704),(962,287231409033736142290602426388),(966,25703645288),(969,75564874335441879278280861),(971,127006345150639),(972,127006345175190),(976,12987070831176964505632),(977,1711436585461653564),(979,139101174407316),(980,1711436585461653596),(982,139101174407332),(984,108312969494662),(985,1098995419684708505),(986,118210252152982),(988,2271899778577775274351287710793789),(990,981902380337037398),(992,117110941851805),(995,37783211944483109401493536),(996,37783211944482007742152735),(998,14942340134597927993410),(999,14610298741271156064322),(1000,287231409033736142291944603668),(1003,28253782120),(1004,35062686128492424259174429),(1007,29319919527919614859411478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2677524,get4 s2677524 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2677524 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1904144827f04e5 0x5600a8297002a 0x2d42df817703bd 0x25c0b5856b0c1a) (w 0x89411880fd0b36 0xe8c331864f094e 0x2d612381b30d0a 0x80c05a822d01dd)) (q (w 0x2d600a8259000e 0xe8c2df814702e5 0x15ac12386630e02 0xf1426b823b0b36) (w 0x6cc34284a70b22 0x125c26584a90702 0x44c08f82208227 0x1a142538591078a))) (q (q (w 0x8f424b83810366 0x198a089c015016a 0xec40ab82c300e6 0x45e1e286dd0766) (w 0x45c36382f300e5 0x1324203841d030e 0x1dac36e84a908b6 0xff436f810109ae)) (q (w 0x47c3748381078a 0x15c42b58399072e 0x129c2c985910b36 0x1772080c3810d0a) (w 0x80c2428295014a 0x4b42db4117894e 0x15ac09b41578b8e 0xdcc08081170b36)))) (q (q (q (w 0x125c25d8113069a 0x2d41c080070366 0x8f43274101802a 0x4cc1494113848e) (w 0x44c1a683750732 0x1214253859b0ad6 0x2d41c081010ce2 0x2d613880150366)) (q (w 0x77a07dc0fb0375 0x5a40f64101838a 0x62436f83c50cfa 0x1c0417b81c10ac6) (w 0x25c07e81010b7e 0x91c1d1866300ea 0x8b411880070702 0x3f408085be8227))) (q (q (w 0xe8c07d8097025a 0x8c41168113048e 0x117411940fb802a 0x3ba089c7670203) (w 0x3ec099c2590406 0x53c2f240fb800e 0x96412641378cc6 0x5b40514161829e)) (q (w 0x108c19180e68147 0x98c0de80a30bbe 0x74c2cf815d012e 0x29c04c80ab0f5a) (w 0x4dc1f681610746 0x12ec12380070406 0xe0405a8015092e 0x1ecc2e8401581f6))))) (q (q (q (q (w 0x18dc12382030c9e 0x9c424b80fb002a 0x2d60528150802b 0x190412381ff0509) (w 0xca40b84015802a 0x1b7c21181210466 0x37a073c3c50aea 0xd841cb40fb82fa)) (q (w 0xc1d1412185e6 0x3ec03241518b8e 0x4cc00340658496 0x9c41c8801509b6) (w 0x964123824c81f7 0xe4400a84e3029e 0x1b74039401581f6 0x484051823b0ed6))) (q (q (w 0xf14073856b0bbe 0x16442cd81870b3e 0x54401081e10132 0x17943d6811704ea) (w 0x17742e885e1014e 0x125c25d80150746 0x80c0348271048e 0xab2010c0fb000e)) (q (w 0xdc01680430282 0xbb4111402d82ca 0x7bc0158035055a 0x108c20383b7005a) (w 0x11b40ba80b28057 0x4042b1402d83a6 0x133c1a683990de6 0x54a015c4230056)))) (q (q (q (w 0x33c08e82130696 0x1042e4817700ae 0x47c0ab812304c2 0x177c143802d0056) (w 0x167c0ae80970146 0x2640e987ad0b8e 0x1794001822d0156 0x541d185d1014e)) (q (w 0x125c19384bb0042 0x1c101838101f6 0xe1c8824704e2 0xc1f681370ced) (w 0x9c4003820301f6 0x12142534003848e 0x16441e28112802b 0x9741774021894e))) (q (q (w 0xd042ed402b8622 0x21c00382030006 0xb613c86408007 0x1b9a01ac71d035d) (w 0x80c32340378156 0x106356833b0bc2 0x10e23684730f25 0x1ce32a82590cad)) (q (w 0x2662d98165033d 0x29e31f83eb0d51 0x2ce24384890ca9 0x1a6a067c0010cd9) (w 0x1ca073c2590006 0xc72039c6570006 0x1e3438140fb846a 0x159c22a87d68203)))))) (q (q (q (q (q (w 0xf32089c3990de6 0x1cea014c3cf0052 0xdec0d0411786a2 0x4ce101859e8243) (w 0x10d207dc48701f5 0x4de1eb83d3036a 0x5062a3833b0265 0x5462a285350051)) (q (w 0x2240f3822b0011 0xd0409940098106 0x42a680898a8e 0xae415e81410f7a) (w 0x4ce2a383ed056a 0x86410e80d506c9 0xe9431d836b06ae 0x1b8420484ab0322))) (q (q (w 0x161c2c883c50b26 0x3142c740d58b32 0x29401c41538176 0x11401f858e8073) (w 0x55e1f584a6808b 0x3ca03ec4b900f9 0x8b409a40f38692 0x58620c8216826b)) (q (w 0x18a0b2c3810f8d 0xa0c0a8416b8372 0xc2c3e8415183b6 0x1620b8c35b091a) (w 0xe5a02cc1c701fa 0x15ec28c87cd05e2 0x5aa07ec4130af2 0x432a416b85d6)))) (q (q (q (w 0xcec2e741738cae 0x5de19d865682eb 0x2f20c3c3e70c69 0x61c32e4189849a) (w 0x67e19d83a2832b 0x68e32a80010cae 0x16207dc21f01f5 0x5c0e4405989b6)) (q (w 0xe1c0918112802f 0x48c1c3875c8227 0x6d60438658835f 0x1ca0a8c78302a1) (w 0xfc036419f833e 0x12f40c98702807f 0x164410486e1078a 0x129c1b887810b26))) (q (q (w 0x40bb406d8956 0x6ee1a085ce8327 0x1c20dec19f0cc9 0x90a038c147039a) (w 0x6a415383650436 0x14c425584d70e06 0x120c39041c18a4a 0x31405d854c838b)) (q (w 0x45e24581168393 0x77e251829f032d 0x5741de819b03c9 0x12740e983a903c3) (w 0x1c1a0f3c3ef03cb 0x2043cc41ed8416 0x1fe24e807f03da 0x83410880cb0e0d))))) (q (q (q (q (w 0xea4251807f08fe 0x15203fc49d03a6 0x74c1d4816903c2 0x1e2040c07f093a) (w 0x1e6251808103a6 0x5741de819b03d5 0x14402a40cb893a 0x2041ea80790196)) (q (w 0x74c1d484a300fe 0x4dc0b682b880a3 0x128c0db81c307ae 0x1e602881d30752) (w 0x15742af82570b41 0x1a3a03fc54d0b1e 0x70c03f83d70066 0x74c1d484a3036e))) (q (q (w 0xea40ef403380a2 0x105413b83ba80ff 0xea40db807900fe 0xcc03fc051093a) (w 0x15740ff85468067 0xf5c0b681b70103 0xea425180330522 0x25c051403380a2)) (q (w 0x6dc02881e70abe 0x1da065c3a903a6 0x20c033838d06b6 0x9ec2d0861102ba) (w 0x1d24383854d0b1e 0x6fc1eb808f02da 0x127425180790386 0xea40e981b700a2)))) (q (q (q (w 0xce019807f0196 0xe041ad800905b9 0x2bc2cf80270022 0xad42c782bd0b42) (w 0x5240db82b90a9a 0x95412580a30f32 0x14424e81d30752 0xf5c0b680808013)) (q (w 0xea425181b70386 0xcc004805103a6 0x4cc2b04009810e 0x77c0db80888023) (w 0x2602883a90012 0x9e25182a1032d 0x14113842f083d 0x1ec414581eb077a))) (q (q (w 0x12741d482770046 0xf040af8140800b 0x79402a8313000a 0x128c1eb83d302d2) (w 0x9c028849d03a6 0x2414e83a90012 0x2610185e4800b 0x145a002c3ef0009)) (q (w 0x8e24e8097011e 0x1a3a013c2710ba1 0xd4c0424033818a 0x127c05a4051861a) (w 0x1de104809080cf 0x1e636b81a90e05 0x54a03fc2530271 0x92401140818192))))))) (q (q (q (q (q (q (w 0x6626d80188047 0x55a00ac3e90029 0xfdc03b4089890a 0x2461fc826880ef) (w 0x352032c0c100c9 0xff40e040a387d2 0xd61fd8034816b 0xc6418e854b002d)) (q (w 0x35612e8702802f 0x352015c3890055 0xfac32640d58616 0xf9c31e41378d92) (w 0x1440d341398d3e 0x159403b820901f2 0x1094213810b02ca 0x5341ad81710b46))) (q (q (w 0x17a06cc4ab01b2 0x25c0f840f98182 0x10f416d80908283 0x1c0c1cb83150352) (w 0xc34f415386e2 0xb64381415784b2 0xd8c3b2416985b6 0xe42ff821502db)) (q (w 0x2420cbc1d30f82 0x6a416f818b0412 0x53437287c90216 0xd6c255838101b2) (w 0x171404e805e8123 0x47c09181270bfe 0x42427d40d98d6e 0x1a7c1ad80d90122)))) (q (q (q (w 0x1b3c2558483032e 0x774345832702ae 0x36635b838104aa 0x1b3c06582470cc9) (w 0x19e4326813707ce 0x32e00083db04e2 0x179a084c4550215 0x1aca09bc64d0406)) (q (w 0xd0435280cb0676 0x55e091875c829b 0x29c32b80050d55 0x7120cbc1fb07ce) (w 0x1b842b884110306 0x1e0407b806c8307 0x1c641a881f90732 0x66e1c0859b0ad6))) (q (q (w 0x5d203cc38100f1 0x31c2534125824a 0x96c19d8172818f 0x5d20b9c03b0b9e) (w 0x2443af41758076 0x246185835b024e 0x30409e824b0231 0x16fc03080910c1a)) (q (w 0x195c32783910ca2 0x4140cc806480c3 0x1c403780630182 0xc240a381cd0096) (w 0x3740df817500c2 0x195412084a3078e 0x173c0ff864f0166 0xfbc1d481df0076))))) (q (q (q (q (w 0x1860cf866502e6 0x18603080750345 0x18d4030803b0375 0x19740c381928077) (w 0x31a030c0bd0076 0x19f424181d70dd6 0x186030818880c7 0x12f2032c24d0b9d)) (q (w 0x1d61af8397058a 0x932032c14b00c9 0xc9c039866506b6 0x1940c380008123) (w 0xe8c01d865d0122 0xd0406a865480cb 0x197419380730cca 0xf240eb40918076))) (q (q (w 0x129c04885cf099a 0x159c36f83c50e32 0x199424180650ac6 0x1974193838300e6) (w 0xec0ca40658076 0xd6c092839880e7 0x19432b83350caa 0x1cc2534091870e)) (q (w 0x19432b83350166 0x15ac04881bc80cb 0x129a032c0650b36 0x4f41d14073830e) (w 0x18432780650c1a 0x73418487428123 0xd6c12683a28167 0x66a05ec19f0cca)))) (q (q (q (w 0x1d426080b50056 0x194432f81690956 0x194030803b0cba 0xf1436f85930dc2) (w 0x67c33284830b22 0xe042cd856b072e 0xc34042402b817a 0x10ac05a807701ee)) (q (w 0x1c0c36b81910982 0xe5c13681690956 0xec32e86510732 0x164c37086fb00ca) (w 0x166c2b58591078a 0xcd432a835b0906 0x1994030802b0cae 0x11c2d34085833e))) (q (q (w 0x3ac0e6830900ae 0x4ac09885ef0b7e 0x81c0c28260808f 0xf7c1d38029062a) (w 0x6943e780fd0a6a 0x64426082150316 0x120c1be83850956 0x1bec3d0826d06b6)) (q (w 0xcec2e780470dc2 0x2141bd811b023a 0x195c19a80d10caa 0x194432f86630056) (w 0x1834125803b0cba 0x164c030864f00ca 0x166c2b585910aea 0xa60cf86650122)))))) (q (q (q (q (q (w 0x108c00b845f02a1 0x76c16c837d0f52 0xcd432a835b0f42 0x1bec328865f0cae) (w 0x16442ba85930dc2 0x1994241859b0ad6 0xec32e83e3033e 0x197403181a10052)) (q (w 0x19942c883c50076 0x5e0148439033e 0x199406880630cad 0x183421c803b033e) (w 0x72a015c02900ca 0x6842118267072a 0x1834125839109c2 0xf14030864f00ca))) (q (q (w 0x2442cc85870b22 0xf8c21c819f0cca 0x2dc01d865d0052 0x16fc030864f00b6) (w 0x5c09585ef0262 0x47200bc0650c1a 0x197401580170242 0x194306824b0076)) (q (w 0x16441e280610c9e 0xa40cf86650122 0x173c0318176802f 0x19940148439002e) (w 0x1ca00bc03b033e 0x5c0cf86650906 0x5e0da803b0cba 0x55a014c19d05a9)))) (q (q (q (w 0xb42015c6130e8a 0x23c014801d0166 0x163c0b3803f00ae 0x284231846d008a) (w 0x3e40f7837f012a 0x760bf824b0182 0x184a01dc5a5011d 0xbb42ec85c1003a)) (q (w 0x47c095812d0246 0x15dc1cc83970cda 0x1a9c2fc835d0ad6 0x4f407a801c807f) (w 0x37c0ea807c803b 0x4c1df86a8808b 0x1ac02980a1003e 0x97c09a805b029a))) (q (q (w 0x4f40478229045a 0x92c02286b102fe 0xa9418182a90f7a 0xd7400e830905fa) (w 0x1a64353804b01ea 0x3b406f401d8682 0x7dc027805d020e 0x8ac04e805f0172)) (q (w 0x4f4086801d0bf2 0x8bc0c2401d8686 0x8b40bd801f80b2 0x126400f40458932) (w 0x30c3c2401f845a 0x4f43a2811f0476 0x98c02286a704d6 0x11e26d822d003e))))) (q (q (q (q (w 0x11e023814f0d31 0x11a027c7090479 0x1d1408f823b0212 0x114353826b027a) (w 0x13c1a6801f04c6 0x1e02022c22d09b6 0x2041bf4047832e 0x23c00b4053831a)) (q (w 0x16e116801680af 0xb8a02ec14d026d 0x1a92030c5f706b6 0x1841b1806386ba) (w 0x196115820e80c3 0x1ae35980cb0d49 0x1ce116801f04d5 0x1f7a03bc07900ed))) (q (q (w 0x8ac030816508b2 0xe04193806b042a 0xc12c86a280c3 0xa3c16782cc80d7) (w 0x960f1802500f6 0x159c38c80890c95 0xe0c36a83630732 0x1b1c19d86b100d6)) (q (w 0x1e60a18605023e 0x403dc3410d45 0x5c002807f00fb 0x1ac4252805280ff) (w 0x5c03c802300fe 0x26004864a80a7 0x32a029c6bd00a6 0x1ac4035838302e2)))) (q (q (q (w 0x47c35e808d0676 0x1e603d81430c0a 0x14c03c81fd0bc9 0x8c38d800080a7) (w 0xe413286a30c96 0x1ac27081ab011e 0x1ae0e9833b0d62 0x6cc03e40798012)) (q (w 0x2ec3588011031a 0x1e4004833b018a 0x14e0298247002e 0x3040358247002d) (w 0x14c30d8009027a 0x34c06680108013 0x14e04380088023 0x9240c284190501))) (q (q (w 0x1ae1598245012e 0x14203cc30b01ad 0xe6403a8153021e 0x12ac1c38371054e) (w 0x166c2b58591078a 0x164c37081910316 0x1461ad8487094e 0x13a03dc7c1002d)) (q (w 0x104a027c4db045a 0x1f616282f90536 0x1fe115813b09cd 0x71c0c28043017d) (w 0x10e125822b00fe 0x17b41f3860100d9 0x95400280430bfe 0x1f62021c483002e)))))))) (q (q (q (q (q (q (q (w 0x5342f3407f890e 0x17643b785c8810b 0x1b40008387011b 0xd6c2f0848304aa) (w 0x5c2e387c10bae 0x944002824e811f 0x232047c017011e 0x54a046c3870702)) (q (w 0xf142b5819100ea 0x16442cd819b0dc2 0x129c10e82190b26 0xd8c25584830f02) (w 0x2ce19a85d68123 0x1dbc2e481230fb2 0x93c05bc0910bb2 0x120c0348255000a))) (q (q (w 0x5c046808f0bc2 0x2e412880b68173 0x9542f0808f011a 0x2362418069002e) (w 0x90c0cb83e701b1 0x129c294852f040a 0x1e6438c833902f2 0x159c1fc81a90316)) (q (w 0x1b94371823b0412 0x95408583990de6 0x23e2558483002e 0x17dc0a1809b055d) (w 0xd341ad8363013e 0x2242de409f802e 0x3c438c81270b86 0x8ec26b83710b66)))) (q (q (q (w 0x17c173809b00ca 0x47c3a284ab03a6 0xfac09185fc80cb 0x73c3c040b781e2) (w 0x1a3c21b40b986e2 0x11340dc816b05d6 0x1bc01480b907b6 0xb9c0e6830900e2)) (q (w 0x194050809d01c2 0xd0404f808f023e 0x23419d81d30e8a 0xec07f4029802e) (w 0x4f40e683090096 0x10c09685c48077 0x12e00381f507ce 0x62c0b4812d00f9))) (q (q (w 0x6441cb83ab0086 0x1b841e2856b045e 0x16442cd8215030a 0x129c3c080b90b26) (w 0x118c24180530096 0x10e00b824b06fe 0x23a025c341013d 0x38c01d81490086)) (q (w 0xa4125804b027a 0x74c029808d0676 0xba01dc087002e 0x234014803b06f6) (w 0xa60298087002e 0x1844006835b00f1 0x30405780810392 0x222006c0bb018a))))) (q (q (q (q (w 0x159c34e863d0e32 0xbe3ef83990616 0xee1ad83630bed 0x184c05380510d31) (w 0x127401d86e3005e 0x120c0e980390e0e 0x11a017c7450956 0x10e31f85f906c6)) (q (w 0x10c023c34100c1 0x50c06d802f042a 0x304057833b023e 0x184c0b685f88087) (w 0x1a025c22b042a 0x343c0818d016e 0x12c02383410076 0x12ac24182150456))) (q (q (w 0x11e0608745015e 0xbc13081cd05cd 0x2840e8815b012e 0xe406080af001a) (w 0x1dc36b400d83a6 0x1b842da81910982 0x120c19885570e6e 0x104036402f8956)) (q (w 0xab4148802f014e 0x5bc180804907e2 0x6041bb814102c6 0x41c079834902fa) (w 0x118c0f1834d0e1a 0x134404e82b7004a 0xe400680f50136 0x2ec3a28043008e)))) (q (q (q (w 0xa405780c1018a 0x214241808d0676 0x14c12a81e900d2 0x3600b81d3010e) (w 0x960a280010de9 0x8e4014c0010ded 0x9637c8025000a 0xb2017c2390001)) (q (w 0x5c043800d004a 0x5841f8806a801b 0xc8c1b740258602 0x40c0b18417004a) (w 0x13c3aa801904c6 0x1eb43d38073003e 0x3426d8499045a 0x21c029801703a6))) (q (q (w 0x1a9a00cc247001b 0x9243cb401f81ce 0xb62468200804b 0x1e02020c22b002d) (w 0x5a021c35b00a2 0x27400b40478152 0x12e1bf80168093 0x5a027c0a5002d)) (q (w 0x25400b405183c6 0x186050801680a7 0x5a032c0ab002d 0x127400b406b893e) (w 0x1be0e9801680db 0x5a038c1d5002d 0x57c00b407382ba 0x1e63a4801680ef)))))) (q (q (q (q (q (w 0x5a03ec08b002d 0x45400b408b8222 0x23e0d88016811b 0x5a04ac7b5002d) (w 0x1eb400b40978f4e 0x27e3838016813b 0x5a050c76f002d 0x13400b403d807a)) (q (w 0x2960a78016809b 0x5a049c093002d 0x13b400b40a9831a 0x2be15b80168157) (w 0x5a009c013002d 0x26c00b40b7831e 0x2e60d680168137 0x5a01cc039002d))) (q (q (w 0x8c00b400b8016 0x19e03380168047 0x5a01bc037002d 0xfc00b4005800a) (w 0x1160228016807f 0x56200bc01d002d 0x121c1f4803501ca 0x1b742c985710df6)) (q (w 0x109c21284d708b6 0x762c883c509b2 0x1a9a05dc36901f5 0x96406540bd810e) (w 0x1540ec81f2817f 0x3061ad80bc80ab 0x44a040c0a90101 0x3435583ed0846)))) (q (q (q (w 0x1a9c34c835d000a 0xd04138866d010e 0x17e400b863f0c26 0x19b40a3805f0092) (w 0x130202fc08104e2 0x1acc25581910f72 0xbdc17a86b1008a 0x4b41c2837d073a)) (q (w 0x1ab42fc803f06ba 0x1b8435384870cfe 0x2062cd856b0b26 0x20425383e30019) (w 0x1bc002809b0d56 0x21c34c84870756 0x17041a082710cda 0x7a42ec405f80be))) (q (q (w 0x9e0f480268103 0x8c0f740c38682 0x460088094818b 0x8fa048c3810121) (w 0xcd42ec4095870e 0x91c01140c78006 0x35613780228197 0xd400e81550139)) (q (w 0x15c41e280950ed6 0x1c5400a85930b22 0xe1c2f080690bca 0x21c2ed85dd0922) (w 0x7421c8018803b 0x8ec06580c70bae 0x1a00ec24b0b92 0x1b5c2d987190112))))) (q (q (q (q (w 0x8ec04385db070e 0x742f3824b0b92 0x181a00ec0d50bba 0x29a01ac03b00c6) (w 0x1ea4006406380be 0x129c2c980c10dc2 0x17c354848500c6 0x29e1a08698812b)) (q (w 0xac0534095812a 0x18c253859b0ad6 0xae02f86a9090a 0xac053c0ab0bf1) (w 0x1702015c0950d66 0xd341cb82f7002e 0x129c2cd856b015e 0x17c354848500c6))) (q (q (w 0x25435980450d62 0x29434c402b8056 0xe44015803f014b 0x129c2cd80950d66) (w 0x17c354848500c6 0xac00b87448057 0xaac1ae80a4802f 0x5c2e082f7025a)) (q (w 0x25435980450d62 0x17c354848500c6 0x2f404a86b3014e 0xae0208050802f) (w 0x5a008c0230021 0x12401540178676 0x99403880e88057 0x50c015809b04d6)))) (q (q (q (w 0xfe04b814c8057 0x1a7435180350025 0x6cc00040358d36 0xe40368035008b) (w 0x12ec00b806f013e 0x1c340834035807e 0x50c028802b009a 0xd0c04b803509c2)) (q (w 0xd603580b68057 0xac01cc4390019 0xfe1f680008057 0x1a6c02b8025005d) (w 0xbe037802b002e 0x15c01281390f01 0x53401d806f042a 0x96015804100b6))) (q (q (w 0x1c012803f0019 0x21c1a08017005e 0x1d9c04c80c4804b 0x8422a84570cd2) (w 0x434d8381015a 0x18409983e50846 0x94029804f0092 0x860038343002e)) (q (w 0x32015c3e70001 0xfc003400d8042 0xe400b80870012 0x1a7c03780328013) (w 0x9402780090126 0x4a42f44009801a 0x2413e400d825e 0x8600482c0802f))))))) (q (q (q (q (q (q (w 0x402012c48b027d 0x12140c1402f8906 0x8e011804a8067 0xa601483e7000d) (w 0x22435a81fb0009 0x4033869a8073 0x1ad424783eb0c2a 0x128c00480050cde)) (q (w 0x1c01c8591078a 0x7c35f80290d6e 0x7e00381fb064e 0x1a9a014c0cf0cd5) (w 0x177200fc5db003e 0x175a01cc6710012 0xee0fd82030012 0x342f881230c1d))) (q (q (w 0xc60188054801b 0x1afa01fc4f50bad 0x32401a404181ce 0xd6123804f094a) (w 0x98a025c0650021 0x7426d805900b6 0x12c00b404d848e 0x1741a08027009a)) (q (w 0xc04081e9048e 0x4200bc34100ba 0x46123809d00ee 0x1762025c2470009) (w 0x167a027c24700be 0xdc01180cd01a6 0x1bc25280350ba2 0x91c003804f03fe)))) (q (q (q (w 0xc5c00486fe8047 0x2442e34035848e 0x9c2ef807b07ce 0x1400f80350bc2) (w 0x8c19381ff0036 0x91c00b8069000e 0x24336400583d2 0x11a00bc2470bb2)) (q (w 0x91c035401f848e 0xd6123806c8047 0x1ca01bc24700dd 0x91c03c4047848e) (w 0x14e123807c80a3 0x23a02ac2470115 0x91c01e4057848e 0x16612380a8807b))) (q (q (w 0x4a010c2470041 0x91c05c4013848e 0x2e123800a80b7 0x24202fc2470119) (w 0x91c03d4061848e 0x19612380a080c7 0x22024c2470091 0x91c01c4009848e)) (q (w 0x12c01585de8073 0x242eb402b800e 0x19e13880050cd6 0x124010800d00fd) (w 0x17c1f383870086 0x17d4339860f0cde 0x12c01a800900b2 0x19c0348271000e))))) (q (q (q (q (w 0x860218084801b 0x17942ed804d07ce 0x342e885df0b92 0x1a413880070096) (w 0x126252808700ce 0x176c00883e50041 0x342e885df0b92 0x1a413880070096)) (q (w 0x12421c84a500ce 0x36003804f0036 0x2433983e70051 0x12c00283270056) (w 0x160338271000e 0x85402a80bb0cf1 0xf404180510be2 0xf9c0188053008e))) (q (q (w 0x194068867300ae 0x1402784a5001a 0x1c025803500ce 0x9a002c1e904e2) (w 0x9c4336400d8676 0x80c059400d801a 0x46003800d0012 0x34c04281af0015)) (q (w 0x742e481f30086 0x15ac01b84a500ca 0xe41f580890b36 0x2412a820300d2) (w 0x440038279000a 0x5a005c00d0012 0x2c006825503d2 0xe001805c8017)))) (q (q (q (w 0x1433883eb0051 0x2c19380c303fe 0x4600c800d800e 0x19aa001c0030015) (w 0x2c05f800304e2 0xd9401280ee802f 0x1e8c08b82a700ea 0xf142b581a907f2)) (q (w 0xe941b8802f0dc2 0xfa42c985910b36 0xc5c2558381002a 0x66204848b00d2) (w 0x2d4019845f0161 0x45c153807506ca 0x15ac0d483f90f46 0xbc37086df078a))) (q (q (w 0x16442cd83a506e2 0x3c00a83e90b26 0x122c25584bb0702 0x19c2007c0050812) (w 0x80c00c800503fe 0x5c008800b000e 0x141388670802b 0xfa41388028802f)) (q (w 0x2c1938015002e 0x18c2e340158022 0xe42f083e900c2 0x14004825500d2) (w 0x18c03085fc802f 0x95434386c30366 0x2c00b800f000a 0xc00a80110872)))))) (q (q (q (w 0x2fc01d80068007 0x1e00180150016 0xfc01680830025 0x2412a80390bae) (w 0x1a72004c0050976 0x10e40078005008a 0x5400180070012 0x2a001c00b0022)) (q (w 0x32003c0030082 0x28c2fd801f00b6 0x1ae434183e9094e 0x1c008848b0046) (w 0x1e00280030d6a 0x1a6c00883e90001 0x2c00186b5000e 0x87000a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h60 h63 h64 h81 h84 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677524 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u60 (R u28 Z1413 28) 60),(R u101 (R u85 Z2742 85) 101),Z3955⟩,⟨(R u65 Z447 65),Z1732,Z2946,Z4084⟩,⟨Z702,(R u100 Z2049 100),Z3412,Z702⟩,⟨(R u85 Z1066 85),(R u63 Z2388 63),Z3826,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1527,Z2806,Z3983⟩,⟨Z499,Z1811,(R u121 Z3039 121),Z4119⟩,⟨Z778,(R Z2143 u44 44),Z3525,Z778⟩,⟨Z1129,Z2476,Z3868,Z1129⟩⟩,⟨⟨(R u100 Z174 100),(R u63 Z1573 63),(R Z2880 u64 64),(R Z4025 u84 84)⟩,⟨(R u91 Z544 91),(R u101 (R Z1904 u69 69) 101),(R Z3181 u64 64),Z4141⟩,⟨Z813,(R u108 (R u100 Z2264 100) 108),Z3661,Z813⟩,⟨Z1201,Z2591,Z3908,Z1201⟩⟩,⟨⟨(R Z349 u69 69),(R Z1653 u92 92),(R (R u57 Z2929 57) u59 59),Z4045⟩,⟨(R u108 Z606 108),(R u37 Z1971 37),(R (R Z3311 u124 124) u127 127),(R u108 Z606 108)⟩,⟨(R (R Z930 u81 81) u84 84),Z2344,Z3756,(R (R Z930 u81 81) u84 84)⟩,⟨Z1322,Z2651,Z3934,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1449 21),Z2764,Z3961⟩,⟨Z472,(R u100 Z1754 100),(R u60 (R u57 Z2950 57) 60),Z4088⟩,⟨Z720,(R u100 Z2056 100),Z3428,Z720⟩,⟨(R u21 Z1081 21),(R u63 Z2394 63),Z3830,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1537,(R u63 Z2823 63),Z3997⟩,⟨Z504,(R u108 (R u100 Z1861 100) 108),Z3105,Z4125⟩,⟨Z787,Z2185,Z3583,Z787⟩,⟨(R u21 Z1144 21),(R u121 Z2516 121),Z3876,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z182 100),(R u91 Z1584 91),Z2906,(R Z4029 u84 84)⟩,⟨(R u91 Z548 91),(R u37 Z1913 37),Z3206,Z4146⟩,⟨Z822,(R u101 Z2311 101),Z3670,Z822⟩,⟨Z1222,Z2600,Z3919,Z1222⟩⟩,⟨⟨Z377,(R Z1657 u92 92),(R u121 Z2933 121),Z4066⟩,⟨(R Z643 u5 5),(R u101 Z1997 101),Z3319,(R Z643 u5 5)⟩,⟨(R u91 Z980 91),Z2348,Z3761,(R u91 Z980 91)⟩,⟨(R Z1338 u92 92),(R u60 Z2658 60),Z3940,(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1488 85),Z2771,Z3968⟩,⟨Z480,Z1765,(R u57 Z2954 57),Z4095⟩,⟨Z730,(R u57 Z2076 57),Z3458,Z730⟩,⟨(R u85 Z1106 85),Z2435,Z3858,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1541,Z2839,Z4006⟩,⟨Z519,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3117 57) 63),Z4129⟩,⟨Z795,(R (R Z2195 u44 44) u59 59),Z3611,Z795⟩,⟨(R u85 Z1166 85),Z2562,Z3882,(R u85 Z1166 85)⟩⟩,⟨⟨Z287,(R u91 Z1596 91),Z2910,Z4036⟩,⟨(R u91 Z557 91),(R u101 Z1939 101),Z3210,Z4155⟩,⟨(R u21 (R u1 Z847 1) 21),Z2332,Z3708,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1256 u27 27),Z2627,Z3925,(R Z1256 u27 27)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),Z4071⟩,⟨Z660,Z2020,Z3327,Z660⟩,⟨(R u28 Z991 28),Z2371,Z3776,(R u28 Z991 28)⟩,⟨(R (R u91 Z1389 91) u92 92),(R u100 Z2679 100),Z3946,(R (R u91 Z1389 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1510,Z2795,Z3976⟩,⟨Z495,(R Z1788 u36 36),(R u121 Z2979 121),Z4114⟩,⟨Z771,(R Z2138 u44 44),Z3517,Z771⟩,⟨(R u85 Z1110 85),(R (R Z2458 u44 44) u64 64),Z3862,(R u85 Z1110 85)⟩⟩,⟨⟨Z139,Z1545,Z2859,(R Z4020 u84 84)⟩,⟨Z539,(R u101 Z1894 101),(R u121 Z3150 121),Z4135⟩,⟨Z804,(R u108 (R u100 Z2254 100) 108),Z3635,Z804⟩,⟨(R u85 Z1171 85),Z2586,Z3896,(R u85 Z1171 85)⟩⟩,⟨⟨Z332,Z1634,(R u57 Z2917 57),Z4041⟩,⟨(R Z587 u44 44),(R u37 Z1960 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z587 u44 44)⟩,⟨Z901,Z2340,Z3719,Z901⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2646,Z3930,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),Z4077⟩,⟨Z677,(R Z2034 u36 36),Z3339,Z677⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2377,Z3810,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u60 (R u28 Z1407 28) 60),(R u37 (R u21 Z2716 21) 37),Z3951,(R u60 (R u28 Z1407 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 (R u28 Z1414 28) 60),(R u101 (R u85 Z2745 85) 101),Z3956⟩,⟨Z459,(R Z1735 u36 36),(R u60 (R u57 Z2947 57) 60),Z4085⟩,⟨Z710,(R u100 Z2050 100),Z3420,Z710⟩,⟨(R u85 Z1068 85),Z2389,Z3827,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1529,(R u63 Z2811 63),Z3987⟩,⟨Z500,(R u108 (R u100 Z1846 100) 108),(R u121 (R u91 Z3040 91) 121),Z4120⟩,⟨Z781,(R u108 Z2156 108),Z3546,Z781⟩,⟨(R u21 Z1131 21),(R u108 Z2479 108),Z3873,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1574 u27 27),(R Z2881 u64 64),(R Z4026 u84 84)⟩,⟨Z545,(R u37 Z1906 37),(R Z3184 u64 64),Z4142⟩,⟨Z815,(R u108 (R u100 Z2267 100) 108),Z3663,Z815⟩,⟨Z1204,Z2592,Z3910,Z1204⟩⟩,⟨⟨(R Z352 u69 69),(R Z1654 u92 92),(R u121 Z2930 121),Z4046⟩,⟨(R u108 Z609 108),(R u37 Z1972 37),(R (R Z3315 u124 124) u127 127),(R u108 Z609 108)⟩,⟨(R (R Z932 u81 81) u84 84),Z2345,Z3758,(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1335 u92 92),(R u60 Z2652 60),Z3935,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1475 85),Z2766,(R Z3963 u84 84)⟩,⟨Z477,Z1757,(R u57 Z2951 57),Z4089⟩,⟨Z723,(R u57 Z2067 57),Z3430,Z723⟩,⟨(R u21 Z1085 21),(R u63 Z2399 63),Z3833,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1538,(R u63 Z2824 63),Z3999⟩,⟨Z505,(R u108 (R u100 Z1864 100) 108),(R u63 (R u57 Z3106 57) 63),Z4126⟩,⟨Z790,(R (R Z2191 u44 44) u59 59),Z3586,Z790⟩,⟨(R u85 Z1156 85),Z2541,Z3879,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1585 91),Z2907,(R Z4030 u84 84)⟩,⟨(R u91 Z550 91),(R u37 Z1915 37),Z3207,Z4149⟩,⟨Z823,(R u101 Z2317 101),Z3689,Z823⟩,⟨Z1223,Z2613,Z3920,Z1223⟩⟩,⟨⟨Z400,(R Z1658 u92 92),(R u121 Z2934 121),Z4068⟩,⟨Z645,(R u101 Z2000 101),Z3321,Z645⟩,⟨Z981,Z2349,Z3762,Z981⟩,⟨Z1339,(R u60 Z2662 60),Z3941,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1496,Z2776,Z3971⟩,⟨Z486,Z1782,(R u57 Z2956 57),Z4096⟩,⟨Z738,(R u121 Z2102 121),Z3467,Z738⟩,⟨(R u85 Z1107 85),Z2437,Z3859,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1542,Z2842,Z4013⟩,⟨Z525,(R u101 Z1889 101),(R u63 (R u57 Z3118 57) 63),Z4131⟩,⟨Z796,Z2222,Z3613,Z796⟩,⟨(R u85 Z1167 85),Z2563,Z3883,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1603 u127 127),Z2911,Z4037⟩,⟨(R u91 Z558 91),(R u101 Z1940 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4159⟩,⟨(R u21 (R u1 Z849 1) 21),Z2335,Z3710,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2641,Z3926,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z406,(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),Z4072⟩,⟨(R Z670 u69 69),Z2025,Z3328,(R Z670 u69 69)⟩,⟨(R u28 Z994 28),Z2372,Z3780,(R u28 Z994 28)⟩,⟨(R (R u91 Z1390 91) u92 92),(R u100 Z2685 100),Z3947,(R (R u91 Z1390 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1515,Z2797,Z3977⟩,⟨Z496,(R u100 Z1797 100),(R u121 Z2980 121),Z4115⟩,⟨Z773,(R Z2139 u44 44),Z3519,Z773⟩,⟨(R u85 Z1111 85),(R (R Z2460 u44 44) u64 64),Z3863,(R u85 Z1111 85)⟩⟩,⟨⟨Z146,Z1553,Z2860,(R Z4021 u84 84)⟩,⟨(R u91 Z541 91),(R u101 Z1896 101),Z3158,Z4136⟩,⟨Z806,(R u108 (R u100 Z2258 100) 108),Z3644,Z806⟩,⟨Z1180,Z2588,Z3897,Z1180⟩⟩,⟨⟨Z334,Z1640,(R u57 Z2923 57),Z4042⟩,⟨Z592,(R u37 Z1961 37),Z3305,Z592⟩,⟨Z926,Z2341,Z3722,Z926⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2647,Z3931,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z4081⟩,⟨Z693,(R u100 Z2043 100),Z3341,Z693⟩,⟨(R u85 Z1060 85),Z2382,Z3816,(R u85 Z1060 85)⟩,⟨(R u60 (R u28 Z1409 28) 60),(R u37 (R u21 Z2719 21) 37),Z3952,(R u60 (R u28 Z1409 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u28 (R Z1415 u27 27) 28),(R u101 (R u85 Z2746 85) 101),Z3957⟩,⟨Z466,(R u100 Z1750 100),(R u60 (R u57 Z2948 57) 60),Z4086⟩,⟨Z715,Z2052,Z3424,Z715⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u63 Z2390 63),Z3828,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1530,(R u63 Z2814 63),Z3990⟩,⟨Z501,(R u108 (R u100 Z1855 100) 108),(R u121 (R u91 Z3041 91) 121),Z4122⟩,⟨Z784,Z2168,Z3561,Z784⟩,⟨(R u21 Z1133 21),(R u108 Z2480 108),Z3874,(R u21 Z1133 21)⟩⟩,⟨⟨Z178,(R u91 Z1580 91),(R Z2884 u64 64),(R Z4027 u84 84)⟩,⟨(R u91 Z546 91),(R u37 Z1908 37),Z3199,Z4143⟩,⟨Z819,(R (R u108 Z2272 108) u124 124),Z3665,Z819⟩,⟨Z1216,Z2593,Z3911,Z1216⟩⟩,⟨⟨Z374,(R Z1655 u92 92),(R u121 Z2931 121),Z4048⟩,⟨(R Z612 u92 92),(R u101 Z1986 101),Z3317,(R Z612 u92 92)⟩,⟨Z936,Z2346,Z3759,Z936⟩,⟨(R Z1336 u92 92),Z2654,Z3936,(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1482 85),Z2767,Z3964⟩,⟨Z478,Z1758,(R u57 Z2952 57),Z4092⟩,⟨Z724,(R u57 Z2070 57),Z3439,Z724⟩,⟨(R u85 Z1103 85),(R u63 Z2401 63),Z3840,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z2829,Z4001⟩,⟨Z507,(R u100 Z1867 100),(R u57 Z3111 57),Z4127⟩,⟨Z792,(R (R Z2193 u44 44) u59 59),Z3598,Z792⟩,⟨(R u85 Z1157 85),Z2547,Z3880,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,Z1587,Z2908,(R Z4032 u84 84)⟩,⟨(R u91 Z554 91),(R u101 Z1936 101),Z3208,Z4150⟩,⟨Z825,Z2329,Z3694,Z825⟩,⟨Z1228,(R Z2615 u59 59),(R Z3922 u84 84),Z1228⟩⟩,⟨⟨Z401,Z1659,(R u121 Z2935 121),Z4069⟩,⟨Z647,Z2011,Z3325,Z647⟩,⟨(R u91 Z982 91),Z2361,Z3763,(R u91 Z982 91)⟩,⟨(R Z1340 u92 92),(R u60 Z2665 60),(R Z3943 u84 84),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,Z2790,Z3972⟩,⟨Z488,Z1785,(R u121 Z2977 121),Z4099⟩,⟨Z741,Z2112,Z3471,Z741⟩,⟨(R u85 Z1108 85),Z2444,Z3860,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1543,(R Z2856 u127 127),(R Z4017 u84 84)⟩,⟨Z530,(R u101 Z1890 101),(R u121 Z3137 121),Z4133⟩,⟨Z797,(R u108 (R u100 Z2251 100) 108),Z3620,Z797⟩,⟨(R u85 Z1168 85),Z2565,Z3885,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1606,(R u57 Z2915 57),Z4039⟩,⟨Z560,(R u101 Z1941 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4163⟩,⟨Z883,Z2336,Z3716,Z883⟩,⟨(R u121 Z1268 121),Z2642,Z3927,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z4074⟩,⟨Z671,Z2026,Z3331,Z671⟩,⟨(R u28 Z1007 28),Z2374,Z3784,(R u28 Z1007 28)⟩,⟨(R (R u91 Z1391 91) u92 92),Z2700,Z3948,(R (R u91 Z1391 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1520,Z2802,Z3979⟩,⟨Z497,(R u100 Z1799 100),(R u121 Z2981 121),Z4116⟩,⟨Z775,(R Z2140 u44 44),Z3521,Z775⟩,⟨(R u85 Z1112 85),(R (R Z2461 u44 44) u64 64),Z3864,(R u85 Z1112 85)⟩⟩,⟨⟨Z152,(R u63 Z1563 63),Z2862,(R Z4023 u84 84)⟩,⟨Z542,(R u101 Z1898 101),(R Z3179 u64 64),Z4137⟩,⟨Z809,(R u108 (R u100 Z2260 100) 108),Z3645,Z809⟩,⟨Z1182,Z2589,(R Z3900 u84 84),Z1182⟩⟩,⟨⟨Z344,Z1641,(R u57 Z2924 57),Z4043⟩,⟨(R u108 Z595 108),(R u37 Z1969 37),Z3306,(R u108 Z595 108)⟩,⟨Z927,Z2342,Z3735,Z927⟩,⟨Z1288,Z2648,Z3932,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1712,(R u121 Z2944 121),Z4082⟩,⟨Z694,(R u100 Z2044 100),Z3390,Z694⟩,⟨(R u85 Z1062 85),(R u63 Z2385 63),Z3820,(R u85 Z1062 85)⟩,⟨(R u60 (R u28 Z1410 28) 60),(R u37 (R u21 Z2720 21) 37),Z3953,(R u60 (R u28 Z1410 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z2753,Z3959⟩,⟨Z469,(R u100 Z1752 100),(R u60 (R u57 Z2949 57) 60),Z4087⟩,⟨Z718,(R u100 Z2054 100),Z3425,Z718⟩,⟨Z1076,(R u63 Z2392 63),Z3829,Z1076⟩⟩,⟨⟨(R u1 Z103 1),Z1533,(R u63 Z2815 63),Z3995⟩,⟨Z502,(R u108 (R u100 Z1859 100) 108),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),Z4124⟩,⟨Z786,Z2170,Z3582,Z786⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z3875,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1582,Z2903,(R Z4028 u84 84)⟩,⟨Z547,(R u37 Z1911 37),Z3205,Z4144⟩,⟨Z820,Z2299,Z3668,Z820⟩,⟨Z1217,Z2594,Z3918,Z1217⟩⟩,⟨⟨Z376,Z1656,(R u121 Z2932 121),Z4065⟩,⟨Z621,(R u101 Z1987 101),Z3318,Z621⟩,⟨(R u91 Z979 91),Z2347,Z3760,(R u91 Z979 91)⟩,⟨(R Z1337 u92 92),(R u60 Z2656 60),Z3938,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1487 85),Z2768,Z3966⟩,⟨Z479,Z1763,(R u57 Z2953 57),Z4094⟩,⟨Z727,(R u57 Z2074 57),Z3449,Z727⟩,⟨(R u85 Z1105 85),(R Z2429 u127 127),Z3854,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1540,Z2838,Z4003⟩,⟨Z512,(R u37 Z1873 37),(R u57 Z3112 57),Z4128⟩,⟨Z793,(R (R Z2194 u44 44) u59 59),Z3608,Z793⟩,⟨(R u85 Z1159 85),Z2553,Z3881,(R u85 Z1159 85)⟩⟩,⟨⟨Z284,(R u91 Z1591 91),Z2909,Z4035⟩,⟨(R u91 Z555 91),(R u101 Z1938 101),Z3209,Z4152⟩,⟨Z827,Z2330,Z3707,Z827⟩,⟨(R Z1231 u84 84),(R Z2616 u59 59),Z3923,(R Z1231 u84 84)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),Z4070⟩,⟨Z654,Z2019,Z3326,Z654⟩,⟨(R (R Z985 u81 81) u84 84),Z2367,Z3764,(R (R Z985 u81 81) u84 84)⟩,⟨(R (R u91 Z1388 91) u92 92),(R u100 Z2676 100),Z3944,(R (R u91 Z1388 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1507,Z2794,Z3973⟩,⟨Z491,(R Z1787 u36 36),(R u121 Z2978 121),Z4100⟩,⟨Z748,Z2117,Z3515,Z748⟩,⟨(R u85 Z1109 85),(R (R Z2456 u44 44) u64 64),Z3861,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1544,(R Z2858 u127 127),(R Z4019 u84 84)⟩,⟨(R Z533 u27 27),(R u101 Z1892 101),(R u121 Z3138 121),Z4134⟩,⟨Z798,(R u108 Z2253 108),Z3632,Z798⟩,⟨(R u85 Z1170 85),Z2580,Z3895,(R u85 Z1170 85)⟩⟩,⟨⟨Z331,Z1609,(R u57 Z2916 57),Z4040⟩,⟨Z565,(R u37 Z1959 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z565⟩,⟨Z898,Z2339,Z3718,Z898⟩,⟨(R u121 Z1271 121),Z2644,Z3929,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z4075⟩,⟨Z674,Z2031,Z3333,Z674⟩,⟨Z1012,Z2376,Z3787,Z1012⟩,⟨(R (R u91 Z1392 91) u92 92),(R u37 (R u21 Z2710 21) 37),Z3950,(R (R u91 Z1392 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1521,Z2803,(R Z3981 u84 84)⟩,⟨Z498,(R u100 Z1801 100),(R u121 Z2982 121),Z4117⟩,⟨Z777,(R Z2141 u44 44),Z3524,Z777⟩,⟨Z1128,(R u108 Z2474 108),Z3866,Z1128⟩⟩,⟨⟨Z172,(R u63 Z1569 63),Z2871,(R Z4024 u84 84)⟩,⟨Z543,(R u101 Z1901 101),(R Z3180 u64 64),Z4139⟩,⟨Z811,(R u108 Z2262 108),Z3651,Z811⟩,⟨Z1194,Z2590,Z3901,Z1194⟩⟩,⟨⟨(R Z348 u69 69),Z1647,(R u57 Z2926 57),Z4044⟩,⟨(R u108 Z604 108),(R u37 Z1970 37),Z3310,(R u108 Z604 108)⟩,⟨Z929,Z2343,Z3737,Z929⟩,⟨Z1294,(R u60 Z2649 60),Z3933,Z1294⟩⟩,⟨⟨(R u65 Z441 65),Z1729,(R u121 Z2945 121),Z4083⟩,⟨Z697,Z2046,Z3399,Z697⟩,⟨(R u85 Z1064 85),Z2387,Z3825,(R u85 Z1064 85)⟩,⟨(R u60 (R u28 Z1412 28) 60),(R u101 (R u85 Z2736 85) 101),Z3954,(R u60 (R u28 Z1412 28) 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
