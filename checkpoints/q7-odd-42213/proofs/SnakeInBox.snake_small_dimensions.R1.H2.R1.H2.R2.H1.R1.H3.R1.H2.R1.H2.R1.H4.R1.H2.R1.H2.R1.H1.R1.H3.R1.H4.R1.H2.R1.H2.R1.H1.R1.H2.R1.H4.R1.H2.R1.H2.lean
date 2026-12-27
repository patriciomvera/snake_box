import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 1531287650886656082) (lf 7986798679)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711688375) (lf 16980386011) (lf 3178765)) (node (lf 1279055281669775372) (lf 4362592305) (lf 108203214782563297027211302) (lf 3178833)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 132507191861423) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 103367511432038939215052822) (lf 8389615675)) (node (node (lf 117110136348821) (lf 14362173526) (lf 117110136348821) (lf 117110136348821)) (lf 16845856923) (lf 1008926177527169180) (lf 3490077)) (node (lf 8191075032088930599054) (lf 811075) (lf 7584161895) (lf 3514795)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 1085498367919587536) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 5973401685) (lf 1024121)) (node (node (lf 47832446984199) (lf 136354743648356) (lf 47832446984199) (lf 47832446984199)) (lf 103916399665309) (lf 123710025162911) (lf 3309867)) (node (lf 4362346513) (lf 125908377182341) (lf 136355080093924) (lf 3342701)) (node (lf 1925293) (lf 6510223439) (lf 811059) (lf 98966650126366))) (node (node (node (lf 9961593105863934074886) (lf 136352327729216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685058213) (lf 136904298930391) (lf 14167657960940944228416)) (node (lf 1269787) (lf 35738356211743) (lf 1876069) (lf 3522871)) (node (lf 319523) (lf 963883583311200390) (lf 139104396091621) (lf 3539321)) (node (lf 11611185293) (lf 1008921229322190992) (lf 8121131093) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 14564368595) (lf 16712130775)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 16644571318) (lf 16980336797) (lf 3358995)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 131407143297191) (lf 3391829)) (node (lf 810742502000967812) (lf 7315497029) (lf 1076488969238724782) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 12080472116) (lf 11074183301) (lf 11074183301)) (lf 132503030849681) (lf 119311441649815) (lf 1135045110511911098)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 6510338135) (lf 3178789)) (node (lf 8191210140077751713934) (lf 1859779) (lf 7584161893) (lf 3391845)) (node (lf 819750800901554310) (lf 14027448519) (lf 1085497268139327664) (lf 13087506460))) (node (node (node (lf 42333143965709) (lf 136351656640566) (lf 42333143965709) (lf 42333143965709)) (lf 12148170899) (lf 729175) (lf 991345)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138589) (lf 1843297) (lf 3178801)) (node (lf 106113677910173) (lf 1630279) (lf 876643) (lf 3457393)) (node (lf 1053944579064430754) (lf 7584096337) (lf 2023651) (lf 13087522846))) (node (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 11437260579116744491030) (lf 136354476007636) (lf 3227907)) (node (lf 50029725442067) (lf 4228309039) (lf 107598678076773038304034852) (lf 3211591)) (node (lf 1368227) (lf 12101532535098593296452) (lf 139104396091565) (lf 3416479)) (node (lf 15906218125) (lf 5704933395) (lf 8389566517) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 4362477615) (lf 972894631594852500) (lf 16577650871)) (node (node (lf 12013723795) (lf 14227955796) (lf 12013723795) (lf 12013723795)) (lf 4228341787) (lf 16980385997) (lf 3408153)) (node (lf 17044242358287) (lf 12953559201) (lf 9076843046387410583718) (lf 3539285)) (node (lf 3691372583) (lf 15906513101) (lf 7584194641) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 132504104607889) (lf 9076798002144061571222) (lf 139105067180221)) (node (node (lf 2080563207) (lf 15772418144) (lf 2080563207) (lf 2080563207)) (lf 35738221912093) (lf 6376087639) (lf 3375401)) (node (lf 35736342749213) (lf 6778691653) (lf 8121098345) (lf 3359079)) (node (lf 162730942447652) (lf 14966972615) (lf 958515) (lf 125354795368476))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 8120901717) (lf 925761)) (node (node (lf 118209782145159) (lf 16108052592) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472861) (lf 15101321377) (lf 3424565)) (node (lf 123708011454623) (lf 5839052807) (lf 1925347) (lf 3506547)) (node (lf 4094009381) (lf 132506252353743) (lf 2056403) (lf 125354929586206))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 11437512784544503480342) (lf 1794259) (lf 3326211)) (node (lf 120407194837147) (lf 106115691405471) (lf 1044961022799544484) (lf 3457353)) (node (lf 3557138469) (lf 1477237858288402502) (lf 9298226494919463764140) (lf 3408255)) (node (lf 4228259887) (lf 14698586323) (lf 2023543) (lf 14227767331)))) (node (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 3288702993) (lf 103367511432038939215151174) (lf 16712016089)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 12819325107) (lf 14295867549) (lf 3522841)) (node (lf 122606352326807) (lf 1597507) (lf 62129454243941) (lf 3490135)) (node (lf 6912663591) (lf 1941709) (lf 111225344864161882050265136) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 1777753) (lf 909407)) (node (node (lf 5838659591) (lf 126459138850916) (lf 5838659591) (lf 5838659591)) (lf 68723570745373) (lf 6375989279) (lf 3522857)) (node (lf 6509830175) (lf 55531042021381) (lf 136904835916005) (lf 3539303)) (node (lf 162734700625956) (lf 14966972559) (lf 1007715) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 1387172460931489842) (lf 8120967257) (lf 8389533761)) (node (node (lf 153937533730838) (lf 16913358972) (lf 153937533730838) (lf 153937533730838)) (lf 139100905906333) (lf 1859683) (lf 3359031)) (node (lf 123708011454609) (lf 127008023109831) (lf 68726792429645) (lf 3408249)) (node (lf 12685025453) (lf 123709085556881) (lf 1728691) (lf 131951999451166))) (node (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282290327) (lf 16846151899) (lf 3482023)) (node (lf 1286173) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 6778298373) (lf 1679555) (lf 7449927727) (lf 85771570872336)) (node (lf 11879702695) (lf 8043744303020015894674) (lf 8121147447) (lf 15033172003))))) (node (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 12544308436063486623812) (lf 7986798647)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688373) (lf 15101288605) (lf 3326221)) (node (lf 103914386186381) (lf 4362575921) (lf 131407277777095) (lf 3244369)) (node (lf 125906229502117) (lf 1679437) (lf 131407143362735) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 123157382692916) (lf 10000375941) (lf 10000375941)) (lf 91882494649641645491191824) (lf 103367511432038389123694614) (lf 16980599003)) (node (node (lf 117110136283269) (lf 15772336214) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 1135026967093543068) (lf 3359007)) (node (lf 8191210140627843104918) (lf 1614019) (lf 8121032807) (lf 3539297)) (node (lf 127005875364007) (lf 6376005711) (lf 1085498367919587504) (lf 100066027552796))) (node (node (node (lf 9195012228) (lf 12214689846) (lf 9195012228) (lf 9195012228)) (lf 3691405331) (lf 6510288983) (lf 1024113)) (node (node (lf 84023517546408279781031942) (lf 138553766936676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021045) (lf 123710025097375) (lf 3326251)) (node (lf 6509830161) (lf 954875284410613892) (lf 1925227) (lf 3211631)) (node (lf 1532079) (lf 7583965263) (lf 679987) (lf 100066161770526))) (node (node (node (lf 87420906365063) (lf 138551351017536) (lf 87420906365063) (lf 87420906365063)) (lf 12148056213) (lf 136904298930389) (lf 3162371)) (node (lf 17044376608787) (lf 4362592311) (lf 107598678076773038304280644) (lf 3350935)) (node (lf 417827) (lf 1035941177349128326) (lf 132507057823949) (lf 3187075)) (node (lf 15906218149) (lf 1728595) (lf 8121131061) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 14564368581) (lf 16712130743)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 15101239501) (lf 3391763)) (node (lf 1302559) (lf 12953575601) (lf 9076870068535266394310) (lf 3424597)) (node (lf 1026919682631049378) (lf 12249124497688531337228) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 15772057652) (lf 13221666949) (lf 13221666949)) (lf 106114751766673) (lf 118211661586583) (lf 2072701)) (node (node (lf 2080563219) (lf 125359358771296) (lf 2080563219) (lf 2080563219)) (lf 68723570860061) (lf 53332690001951) (lf 3309861)) (node (lf 1318945) (lf 1613893) (lf 8121032805) (lf 3457381)) (node (lf 1035923583015338118) (lf 14966989007) (lf 974965) (lf 116558702215196))) (node (node (node (lf 9887797121270329483268) (lf 138550679928886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550856883) (lf 8120901719) (lf 991329)) (node (node (lf 100615985488007) (lf 136354877866086) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472885) (lf 6510338129) (lf 3211569)) (node (lf 123705863954589) (lf 5839118407) (lf 1007723) (lf 3482023)) (node (lf 3288703013) (lf 6510223377) (lf 2023635) (lf 116558836432926))) (node (node (node (lf 96217938911367) (lf 14362894422) (lf 96217938911367) (lf 96217938911367)) (lf 11437512784544503578662) (lf 1794139) (lf 3252619)) (node (lf 10404369013426501156891) (lf 4228309023) (lf 130307766132933) (lf 3227975)) (node (lf 1466531) (lf 1477229061658427460) (lf 139104127590605) (lf 3441021)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 7852564565) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 3288719377) (lf 1761367) (lf 2039929)) (node (node (lf 12013756563) (lf 15772319828) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 15101173917) (lf 3424537)) (node (lf 52231030431771) (lf 106115557105825) (lf 9076870068535266164902) (lf 3359063)) (node (lf 3154436103) (lf 1679557) (lf 7584194609) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 864788446912544912) (lf 9076770979996205891734) (lf 16980598973)) (node (node (lf 3691241495) (lf 131956428636256) (lf 3691241495) (lf 3691241495)) (lf 33538661785629) (lf 6376087583) (lf 3408169)) (node (lf 53328528793629) (lf 5704818693) (lf 925801) (lf 3408231)) (node (lf 1333122667527847972) (lf 16040714439) (lf 1007735) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834789) (lf 729173) (lf 794689)) (node (node (lf 819742003734659206) (lf 16643981419) (lf 819742003734659206) (lf 819742003734659206)) (lf 103915996946589) (lf 15101272273) (lf 3473717)) (node (lf 106113677893777) (lf 6912794631) (lf 2056427) (lf 3539315)) (node (lf 7315365933) (lf 123709085573265) (lf 2056371) (lf 126454441230366))) (node (node (node (lf 44533509398541) (lf 15302418532) (lf 44533509398541) (lf 44533509398541)) (lf 12282388647) (lf 2056411) (lf 3350935)) (node (lf 120409073885339) (lf 106115691372719) (lf 1062975421309026468) (lf 3490121)) (node (lf 6778363941) (lf 1477237858288402500) (lf 1957999) (lf 3506559)) (node (lf 7449485359) (lf 14295916691) (lf 991351) (lf 14228414548)))) (node (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 7583703085) (lf 103366625961301253300994070) (lf 136905708339416)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 12819325083) (lf 16980287645) (lf 3293467)) (node (lf 87421577519247) (lf 565315) (lf 7047274597) (lf 3539287)) (node (lf 6912532487) (lf 1679501) (lf 132507192107185) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 3691421747) (lf 53332287348821) (lf 778303)) (node (node (lf 5838921751) (lf 15301697636) (lf 5838921751) (lf 5838921751)) (lf 106115557187765) (lf 123710025195735) (lf 3162411)) (node (lf 2214830097) (lf 97926681115943859833552900) (lf 136905372803303) (lf 3178861)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 1007699) (lf 136349911810076))) (node (node (node (lf 17043571204103) (lf 12885778496) (lf 17043571204103) (lf 17043571204103)) (lf 1387172460461703204) (lf 991321) (lf 8389402689)) (node (node (lf 18791202838) (lf 136355548954736) (lf 18791202838) (lf 18791202838)) (lf 7084401006900703232156) (lf 6913040483) (lf 3408183)) (node (lf 1008911880453079196) (lf 118211393151111) (lf 68726792429613) (lf 3449251)) (node (lf 11879686285) (lf 132505178579089) (lf 1126035161941164210) (lf 136350046027806))) (node (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653868811560468630) (lf 14698569883) (lf 3514795)) (node (lf 33537319477275) (lf 105015642808479) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 55528357404677) (lf 1695939) (lf 110620845065368920025317422) (lf 86871082516496)) (node (lf 12819243183) (lf 1744981) (lf 974951) (lf 15033720928))))) (node (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 1531287650685304900) (lf 7986667575)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 12886393012) (lf 16980336853) (lf 3293455)) (node (lf 10537361549) (lf 4362575905) (lf 128108608413863) (lf 3293521)) (node (lf 125905692565637) (lf 5436448837) (lf 1080995317913796782) (lf 9664225296))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 106114751783057) (lf 119311441748167) (lf 16980598971)) (node (node (lf 810733704834072708) (lf 131955757547606) (lf 810733704834072708) (lf 810733704834072708)) (lf 1548349) (lf 1826911) (lf 3440927)) (node (lf 8191210140627843104910) (lf 1630403) (lf 8121032807) (lf 3342691)) (node (lf 127005338427527) (lf 7449747535) (lf 1085498367919390896) (lf 105563585773596))) (node (node (node (lf 15944059559941) (lf 15772074038) (lf 15944059559941) (lf 15944059559941)) (lf 12282405043) (lf 6510288983) (lf 1024097)) (node (node (lf 100615985488019) (lf 15435915366) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 122610245099679) (lf 3391789)) (node (lf 6510092321) (lf 1026932878448541828) (lf 893035) (lf 3285391)) (node (lf 1925295) (lf 6510223437) (lf 111830139851395718072385586) (lf 105563719991326))) (node (node (node (lf 96217938927759) (lf 14227767363) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 123159866687700) (lf 3187075)) (node (lf 32437673631771) (lf 4362592287) (lf 107598678076773038304280612) (lf 3506497)) (node (lf 811043) (lf 1035945575395639430) (lf 132507057823917) (lf 3219847)) (node (lf 12684992653) (lf 5839167571) (lf 8389566565) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 14564368533) (lf 16577781975)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 4228358203) (lf 16980386005) (lf 3277079)) (node (lf 34636831121431) (lf 12953575585) (lf 9076870068535266394278) (lf 3473749)) (node (lf 1026915284114751620) (lf 14027432133) (lf 7584211053) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 9076798002144061571270) (lf 14020088513050675347516)) (node (node (lf 3691175955) (lf 126458870415456) (lf 3691175955) (lf 3691175955)) (lf 35738221977629) (lf 6510338127) (lf 3211559)) (node (lf 2214846493) (lf 5704884293) (lf 8121032805) (lf 3506533)) (node (lf 3288653861) (lf 16040730831) (lf 958563) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 12885450816) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 6510288981) (lf 991297)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 106115557073053) (lf 12986944728738332016672) (lf 3375413)) (node (lf 106113677910161) (lf 6912860231) (lf 1941739) (lf 3359091)) (node (lf 4094042157) (lf 7583965201) (lf 2023603) (lf 117658348077086))) (node (node (node (lf 113811198828687) (lf 15033172035) (lf 113811198828687) (lf 113811198828687)) (lf 11437512784544503578646) (lf 6376087579) (lf 3260675)) (node (lf 87421711769747) (lf 4228243487) (lf 1062977070778040516) (lf 3375433)) (node (lf 1859747) (lf 1477237857751449668) (lf 139104127590573) (lf 3359103)) (node (lf 1433647) (lf 5839151123) (lf 7852564533) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 16912769148) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 65427317907527) (lf 13872496543863466164312)) (node (node (lf 14161240211) (lf 131955623329876) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 16980385949) (lf 3473689)) (node (lf 86441664369572614550798358) (lf 12953460897) (lf 9076870067985174806694) (lf 3408215)) (node (lf 6912598055) (lf 15906480325) (lf 62129722499121) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 1080969475564880044) (lf 9076798002144061472918) (lf 16980484285)) (node (node (lf 5838725143) (lf 136354475212896) (lf 5838725143) (lf 5838725143)) (lf 68723570810925) (lf 6376054863) (lf 3457321)) (node (lf 2214846481) (lf 6778560517) (lf 991337) (lf 3457383)) (node (lf 162734700544036) (lf 13893165199) (lf 974931) (lf 10469859356))) (node (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136125476) (lf 8120901717) (lf 8389599297)) (node (node (lf 963870385950048390) (lf 16644923512) (lf 963870385950048390) (lf 963870385950048390)) (lf 139100905971885) (lf 15101272225) (lf 3506485)) (node (lf 123705863938193) (lf 56630687883271) (lf 1941613) (lf 3252619)) (node (lf 90673421238059478307602444) (lf 132505178595473) (lf 1859795) (lf 10604077086))) (node (node (node (lf 44533509529617) (lf 15435874371) (lf 44533509529617) (lf 44533509529617)) (lf 12819292327) (lf 1794203) (lf 3416479)) (node (lf 981871590655615122) (lf 106115691372703) (lf 1062977070777794724) (lf 3539273)) (node (lf 3557072901) (lf 12175328519692063703106) (lf 7584211047) (lf 3539327)) (node (lf 7449468943) (lf 14698602707) (lf 8121147495) (lf 14362001443)))) (node (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 4362477585) (lf 103367511432038939215151126) (lf 2056315)) (node (node (lf 117110136283283) (lf 125358687682646) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 16980222109) (lf 3391773)) (node (lf 122606218076303) (lf 581699) (lf 7047274597) (lf 3318163)) (node (lf 56628540203047) (lf 15906480269) (lf 132507057856689) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 5973401685) (lf 8255168575)) (node (node (lf 47832446984211) (lf 15772450916) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187741) (lf 123710025195679) (lf 3195179)) (node (lf 4362346525) (lf 125908377247941) (lf 136905372803301) (lf 3244397)) (node (lf 1433773) (lf 8781650092566125265038) (lf 1007667) (lf 138548935098396))) (node (node (node (lf 25840603766799) (lf 15772155968) (lf 25840603766799) (lf 25840603766799)) (lf 1387172460931489828) (lf 123709622509781) (lf 8120967233)) (node (node (lf 153937533730838) (lf 138554572243056) (lf 153937533730838) (lf 153937533730838)) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3473719)) (node (lf 1335331) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3473785)) (node (lf 15906250925) (lf 132506252353681) (lf 8389599349) (lf 138549069316126))) (node (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953510069) (lf 16846119067) (lf 3547567)) (node (lf 1279039888305635340) (lf 864796144299327662) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 55528894275589) (lf 1794255) (lf 132507192058063) (lf 10939924496)) (node (lf 11879702671) (lf 12544308436063486623812) (lf 974935) (lf 15301640227))))) (node (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 1531287650886656068) (lf 16712130791)) (node (node (lf 10109185075051814371347) (lf 16913031292) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 16644489396) (lf 14698586269) (lf 3457297)) (node (lf 10537312397) (lf 4362477601) (lf 127008828350631) (lf 3375445)) (node (lf 125906229436549) (lf 7315529805) (lf 1080995317913600174) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 132504104607919) (lf 122610110881991) (lf 16846119099)) (node (node (lf 954848892909928580) (lf 136353804124246) (lf 954848892909928580) (lf 954848892909928580)) (lf 33539064504349) (lf 6510338139) (lf 3490079)) (node (lf 8191210140627843072142) (lf 1728707) (lf 860263) (lf 3375461)) (node (lf 127005875298439) (lf 5302181903) (lf 1085498367650955440) (lf 10469531676))) (node (node (node (lf 24740957921293) (lf 131953610063926) (lf 24740957921293) (lf 24740957921293)) (lf 12550840499) (lf 8120901719) (lf 1024065)) (node (node (lf 118208171532435) (lf 15772467302) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138605) (lf 122609976598687) (lf 3440943)) (node (lf 88521357631633) (lf 1026937276495052932) (lf 909419) (lf 3309935)) (node (lf 1532067) (lf 5436448785) (lf 2056439) (lf 10603749406))) (node (node (node (lf 113810124972175) (lf 14228676692) (lf 113810124972175) (lf 113810124972175)) (lf 1499191) (lf 136354006221012) (lf 3195139)) (node (lf 50029859676187) (lf 4228341815) (lf 107598678058756990325784612) (lf 3227973)) (node (lf 1351843) (lf 5436399685) (lf 139104396091597) (lf 3391869)) (node (lf 15906349229) (lf 6107603027) (lf 8389566549) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 16643981347) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 14295802005) (lf 16577781943)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 4094124083) (lf 15101239453) (lf 3375385)) (node (lf 52229017165847) (lf 12953559217) (lf 8781695141208057757862) (lf 3490133)) (node (lf 1368103) (lf 1712333) (lf 7584210993) (lf 125353990062096))) (node (node (node (lf 2617368583) (lf 136351522422836) (lf 2617368583) (lf 2617368583)) (lf 132503030833297) (lf 8191327264458147414166) (lf 16980599021)) (node (node (lf 5838659603) (lf 15033262176) (lf 5838659603) (lf 5838659603)) (lf 68723839311925) (lf 6510338079) (lf 3227943)) (node (lf 18144022470673) (lf 6778626117) (lf 860261) (lf 3539301)) (node (lf 7046750245) (lf 14027448463) (lf 958547) (lf 123155772080156))) (node (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 6863008549520194945170) (lf 6510288981) (lf 925793)) (node (node (lf 118209782210711) (lf 16107044971) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472877) (lf 15101321433) (lf 3391797)) (node (lf 123705863954577) (lf 6912925767) (lf 1958123) (lf 3391859)) (node (lf 7315267629) (lf 101553901350691461298487312) (lf 2056419) (lf 123155906297886))) (node (node (node (lf 927837190414786694) (lf 15033983072) (lf 927837190414786694) (lf 927837190414786694)) (lf 11437512780695877238806) (lf 1827035) (lf 3293443)) (node (lf 102815008792731) (lf 106115691405495) (lf 1062977070778040484) (lf 3408201)) (node (lf 1351717) (lf 1477237858288320580) (lf 9298240007368015970476) (lf 3383707)) (node (lf 3288719399) (lf 14430150867) (lf 7852433461) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 4362477613) (lf 52232641372183) (lf 16712130793)) (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 16980287693) (lf 3490073)) (node (lf 86441664369572614550765582) (lf 869299194305052832) (lf 1908841) (lf 3473751)) (node (lf 3691307015) (lf 13758931085) (lf 7583965233) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 1080961229026328720) (lf 9076798001593970114710) (lf 139105000063164)) (node (node (lf 3691175943) (lf 138553498501216) (lf 3691175943) (lf 3691175943)) (lf 68723570810909) (lf 6376054815) (lf 3506473)) (node (lf 4362346527) (lf 55531042086981) (lf 132506789404901) (lf 3506535)) (node (lf 162734700625958) (lf 16040845519) (lf 974899) (lf 15771861020))) (node (node (node (lf 918828892453707908) (lf 125357211287616) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363716799950764785700) (lf 794713) (lf 8389533793)) (node (node (lf 18790744086) (lf 16912449643) (lf 18790744086) (lf 18790744086)) (lf 139100905971869) (lf 1013431976446263456) (lf 3522869)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 68727060930661) (lf 3375481)) (node (lf 11879686309) (lf 132506252353741) (lf 1859763) (lf 15771877406))) (node (node (node (lf 10035389090458612408334) (lf 15436636262) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 12819292311) (lf 14967070931) (lf 3449251)) (node (lf 981886983818403986) (lf 106115691307167) (lf 1892455) (lf 3162443)) (node (lf 6778429477) (lf 1695949) (lf 7449927759) (lf 3309953)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 8121147479) (lf 14362632278)))) (node (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 7583834161) (lf 103367511405016791359471638) (lf 1024123)) (node (node (lf 99516339626117) (lf 126458199326806) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 1135030266031145164) (lf 3440925)) (node (lf 7010483411371519295630) (lf 680003) (lf 7584161895) (lf 3375457)) (node (lf 56628540137479) (lf 1695823) (lf 132506789224625) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 125356540198966) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 66526426882133) (lf 14093861976347205419070)) (node (node (lf 47832447049751) (lf 131956697071716) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472891) (lf 123710025162959) (lf 3244331)) (node (lf 6509830173) (lf 125907840311429) (lf 131957033582820) (lf 3309933)) (node (lf 1532077) (lf 1712209) (lf 811091) (lf 10940039198))) (node (node (node (lf 43432789811215) (lf 131954281152576) (lf 43432789811215) (lf 43432789811215)) (lf 12148170917) (lf 136903762043093) (lf 7584096321)) (node (node (lf 18791202848) (lf 138555109113976) (lf 18791202848) (lf 18791202848)) (lf 1564735) (lf 15504023779) (lf 3506487)) (node (lf 303139) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3506553)) (node (lf 12684992677) (lf 1080987069898670284) (lf 8121131109) (lf 12080021539))) (node (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711606453) (lf 15101288661) (lf 3383707)) (node (lf 1279055281669775386) (lf 1581121) (lf 108203214782563847118569510) (lf 3391821)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 132507192058031) (lf 98965710602256)) (node (lf 16040468655) (lf 1531272257522516036) (lf 974903) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23861a784430831 0x1ca2471c3e50839 0x16d420d48e58ed2 0x19fc389841b8842) (w 0x1114210c0dd0d1e 0x17bc12c48e78956 0x1dbc38948e98476 0x9ba476c6ed11d7)) (q (w 0x1cd436f84fd0b82 0x1c5c38c86790cf6 0xd3c29381990836 0x1dbc36c46798c0a) (w 0x9b4478c68f11df 0x1d9a479c23b01b2 0x64413547678ed2 0x19ac35f81bb05d2))) (q (q (w 0x23d62ff80010cd2 0x23de05d844101b1 0x107447cc8eb0d1d 0x23f622488fb81ba) (w 0x23fe2db85c30839 0x240605f823b04d9 0x240e1f2843d0801 0x10d23b6c76f0ed9)) (q (w 0x962217c42f0b96 0x170c2d78435855a 0x93412580f6920b 0x20c42b08824920f) (w 0x15844464909905a 0x18da485c8951132 0x5443ee490d8596 0x722487c8b710c6)))) (q (q (q (w 0x1a72488c2f105ee 0x1dbc383469d8ed2 0x54443049138e26 0x171248ac8b50fb6) (w 0x1b423a6c67f0e9a 0x1d2c38b46d18eb6 0x23bc36649178e6a 0x246e2df84e69233)) (q (w 0x1c2a48ec7690e11 0x1304218491f8eb6 0x248e11d825a9243 0x95612e85b104a9) (w 0x1a8212ec5d30c6d 0x1c7437d46a18cf6 0x24960dd83750d82 0x101a493c64511bd))) (q (q (w 0x1c2c1ffc3ff0b5e 0x3f607e869f0cee 0x101e0dd86730d85 0x19de36787690eb1) (w 0x1b3a361c5c109cd 0x220c00a470b8ed2 0x1c8436a48839022 0x96c495c70f1253)) (q (w 0x1d2c386492d8806 0x139c201892f8e56 0x1c3e390870e9263 0x10ba499c5ef1259) (w 0x1dbc39849358982 0x24e62b085a0926f 0x217a49dc6491165 0x194446d493d8c92))))) (q (q (q (q (w 0x25062e18402927f 0x2152360c6c10375 0x1f2400a49438c9a 0x70c12747c98f7e) (w 0x25160b482830352 0x251e2ff82e304e1 0x186a368c6d10ed5 0x10e428289498c0e)) (q (w 0x1136226881e9297 0x1aca4a6c2e304d5 0x2546367894f8ed2 0x1b84211867d0e35) (w 0x255631385da92a7 0x9624abc4a90831 0x1d5433449598b86 0x257600086bf12b7))) (q (q (w 0x13b427881e30add 0xb0c16a81c892bf 0x44ad86f892c3 0x17f44ab495b86ea) (w 0x1c243b486ee92c7 0x259e2b584ee92cb 0x7224b4c23b04d5 0x139a162c2c505b2)) (q (w 0xa6c17e496b82ee 0x19c217ec1270242 0x92404b46718ce6 0x1a043b186f68ce7) (w 0x16fc271468186ea 0x1c24394896d87fa 0x92c2ed47298cea 0x176c23e862892df)))) (q (q (q (w 0x49c047842b128a 0x1c62215c041024a 0x1c6636f847d8e42 0x25c612f82730509) (w 0x176a4b9c5bf0805 0x17bc20049758c46 0x5dc29784e692ef 0x25ee198885692f3)) (q (w 0x16824bec3e50801 0x186a4bfc5a703ba 0x1c6420d498188be 0x240630289009307) (w 0x9ba4c2c1f90351 0x8ec20d87198e32 0x261e2fe84a90176 0x239a4c4c847105a))) (q (q (w 0x1c8437948e7816a 0x26361b886b71317 0x87c29983c9036e 0x1a6633e8698931f) (w 0x15542d1499181be 0x26340da4993841e 0xcc41fe498d8a5e 0x1dae48f876a932b)) (q (w 0x19a633586690001 0x19ae1ff896506d5 0x255a48fc69101bd 0xf942fe84011226) (w 0x6d44a7870892af 0x215c198852f07fe 0x265e2e18400929f 0x7e418b499984b6)))))) (q (q (q (q (q (w 0xe442b8499b8402 0x22fa4cec5a30b4e 0xdba4cfc857131e 0x3bc09149a18a5e) (w 0x12a425787cc9347 0x25561fa8954934b 0x20fa4d3c3311049 0x13c44d349a98662)) (q (w 0x19f435c49ab8656 0x1b8633e86e08d73 0x26b61e4853306e1 0x6ea33ec67d0dad) (w 0x1afc0dd46d792ba 0x25762e0826a8d7f 0x26b41b7852f117d 0x1be637c8374935f))) (q (q (w 0x1d2215dc2bb0391 0x18944b747498e96 0x25fc0fc81c90352 0x1a424d8c1690b4e) (w 0x37c4d9c6cf0ed2 0xb41c98342936b 0x239437749b789da 0x6a2274c4e91373)) (q (w 0xa0c140818b037a 0x26dc4a7818b82d2 0x253e0b783fb031e 0x17ac29784e906dd) (w 0x5bc0c5885712f6 0x62400289448317 0x176c139825f12e2 0x62c2b583810c46)))) (q (q (q (w 0x253c2a6855503c6 0x5a41a483250ca6 0x181c30d84250082 0xd644a585070a0a) (w 0x1bd435c81b48317 0x13a64d7852f04bf 0x217c299825f1359 0x251647286b284bf)) (q (w 0x13a64cf833109d1 0x25324a7c5ef04b5 0xbac479494d8bfe 0x2062479c5ff0166) (w 0x1d2c37849718ca6 0x93a4d7c6950de3 0x26bc06f40938126 0x26ee4b28402936f))) (q (q (w 0xffa4dec13911e5 0x13ba4dfc6750e12 0x2cc13849c18ada 0xe3c4d849c38bfe) (w 0x5dc27449c58082 0x259c4e2882d133e 0x176c2a986230702 0xc94140827f04e6)) (q (w 0x1414303818f0692 0xd644a585070a12 0x267e212861a89d3 0x13a6282860709d2) (w 0x23d24e3c65310bd 0x2dc0b889c982ea 0x253c12c82a7015a 0x1b6436787b904de))))) (q (q (q (q (w 0x49c33f86750292 0x37c3ec868f0d22 0x202c467887d11e6 0x272e11d85ef0bfe) (w 0x4ac09c81270fb1 0x271c141882d1396 0x23cc3e849c7908e 0x19ac4d483311356)) (q (w 0x4a431a899b0256 0x70c1a482830126 0x5a40d482010406 0x25ec33548f38082) (w 0x4fc3d249ab8ca6 0x23cc4d549cb828a 0x15841c086230bb6 0x26c42d183bf0ace))) (q (q (w 0xc942138429138e 0x14240c786070692 0x80410181c506b2 0x1040b481a903f2) (w 0x252c0c5864f09d2 0x3720c5c5050a0e 0x62c30d44e991e2 0x181c4cf85050c0e)) (q (w 0x2474348418b8a0a 0x1994331800091e7 0x199614088628cc7 0x534215499f8ca6) (w 0x26ae4de87dc8857 0x26742b183e10856 0x8040fc85a30b4e 0x20c40de81c30406)))) (q (q (q (w 0x186c21382830352 0x1324303899f1096 0x1424282804102d2 0x23641ac894b0a0e) (w 0x193c46e865310c6 0xf8617589c28403 0x62e322818b0401 0x80633a87090801)) (q (w 0x1ad2215c28310c5 0x267634a86b58e96 0x107a4cfc9871095 0x2ec47b89c791f2) (w 0x107a4e6c3e50c0a 0x194c43147198e32 0x274633e894e939f 0x10044e9c8f301b1))) (q (q (w 0x57c0b1894e93ab 0x276605b80dc93af 0x5bc0bb84f110ad 0x1a4e3ad869293b7) (w 0x26123adc24b0545 0x16dc134498582d2 0xa0441d426984e2 0x2d43e1427190a6)) (q (w 0xb440a4899a93bb 0x277e327882c9337 0x217a4f0c64f1149 0x119430d49e38c9e) (w 0x181c1fd818b13cb 0x217a0c5c5050992 0xd841d4864f0b4e 0xc94428845f13cf))))))) (q (q (q (q (q (q (w 0xc941b049e98082 0x7e432989e893d7 0x181c30d818b0a12 0x10242ed49ed8a0a) (w 0x27c64d9825a93df 0x104c192865313cd 0x279e28485050082 0x206442b817704bd)) (q (w 0x8d40eb89c10cbe 0x141c0c783490b16 0x27b40d4827f1296 0x279c282804102d2) (w 0x26c42e889ee84bf 0x217442f83610752 0x9cc12f865310a2 0x1040b483250352))) (q (q (w 0x186c0c585070a12 0x104c4f685050c0e 0x169c1d4836084bf 0xd244c449e7864a) (w 0x22924c4c41313ce 0x194c42849ef93ce 0x188c4e2838093e7 0x10944c785db112a)) (q (w 0x224c428846506b2 0x63c2648349064a 0x9cc28385090a0a 0x271602081690352) (w 0x263c45284091361 0x214c4f588a30752 0x27b412f89c508be 0x1424020818f0692)))) (q (q (q (w 0x186c0c5894b0a0e 0x27ba12fc5050c0e 0x86c4e444099312 0x6d405680b705ce) (w 0x1adc137826b036e 0x1bcc33f867b0db2 0x14cc2ff89ad0dda 0x193c204467b8476)) (q (w 0x2632204c61b08be 0x168c1df890b02ee 0x109433d88951362 0x20e440f89871112) (w 0x10243f888651122 0xa044c281a9038a 0xd2430d825f0506 0x1040c781690c0e))) (q (q (w 0x252c28385090a0a 0x13c212fc62b0316 0x197c46e44098682 0x19ee322884a8a0f) (w 0x261e28286071301 0x19144f489e70a0d 0x97c0c585090a0a 0x1414303861b0082)) (q (w 0x7e6141898703f2 0x5a40fc827f0351 0x191444c41f98082 0x97c0c581f90a0f) (w 0x5dc29781b483f3 0x19fc36c826e930f 0x97c0c585068db3 0x141e4cf88a88317))))) (q (q (q (q (w 0x9624c4c05100fd 0x24a62d586971252 0x263607f869d0d21 0x258a4cfc9af01b9) (w 0x19d438986cf120a 0x19d634786910cfe 0x19fe04d80ed012d 0x1b3e140898f10c5)) (q (w 0x37a283c18f0a0d 0x49c0a387bd0cea 0x25fc47382330fba 0x218c46e81450b4e) (w 0xa0413a82790d9e 0x20c445485070346 0xea41da83590c8a 0x14141a4818f0762))) (q (q (w 0x7e412f894b0a12 0xc944c0836083f3 0x104303818b03f2 0x1dbc376418b8a0a) (w 0x97e2f7895683f3 0x1c621b0c76f0d61 0x22c09045078c0a 0x1b3e1f784308ceb)) (q (w 0xa86150829f0bb5 0xaea389c20300dd 0xe5427742bb858e 0x273238cc4f1058f) (w 0x1ae40d948e7827a 0x252e1f78410920b 0x1392473c44111cd 0x270a4c7c25b0b82)))) (q (q (q (w 0x26b617180b309d2 0x6dc4d7c99d01bd 0xd6423249b18a66 0x272629981b6938b) (w 0x106a4e6c6431059 0x279e224834f096e 0x211a4f4c5bf09f1 0x39c49249ed8c86)) (q (w 0x190c46f49ef81ca 0x27de32188da93eb 0x181c29c84df0a21 0x25964b2837293f3) (w 0x10b24fdc4bf0859 0x220a4fec3f50976 0x244c20049ff8192 0x179c481491391c6))) (q (q (w 0xb2c46c82ba9403 0x281639087369407 0xaf615e82cd0391 0x215c4bd85eb0805) (w 0x13fc48b841e859b 0x1bce50286f2940f 0x161a502c7690e65 0x26e41b74a098766)) (q (w 0x15dc2bc89249373 0x28362df84fc9417 0x2052507c4df0a19 0x1dac3164a118c86) (w 0x284e390872c8ed7 0x1c2239ac74b0e69 0x10f42014709940a 0x135a502c3e5134e)))))) (q (q (q (q (q (w 0x130426b4a1587a2 0xf4425f84d6942f 0xd861b087309433 0x38c02d805d0dad) (w 0x4bc08a811701ca 0x286e321889481c7 0x229250ec6430fb1 0x190c4684a1f8c86)) (q (w 0x288e49584049443 0x832395c74b0e55 0xd242884a2580ca 0xd2427e4a27831e) (w 0x1b3e22e86ce9453 0x28ae2ee85e11131 0x2362516c5610c6d 0x28be2a9854d0c6e))) (q (q (w 0x2262518c6411151 0x19044254a338c82 0x28de1e68372946b 0x27ba338c6710001) (w 0x4bc07f8101008e 0x1744f782b91473 0x1a9408b811500be 0x144202ec12f0d3e)) (q (w 0x17e26f85370c1a 0x49a34fc64111b1 0x191c43046a580ca 0x28f632088629477) (w 0x211a51fc4db09f5 0x26ec1b74a418ca2 0x87c10e87949487 0x291614b85da8f2b)))) (q (q (q (w 0x291e1a784db09f9 0x291a524c1d70469 0xd3c5034a478c02 0x2372503c5fd0aea) (w 0x2252525c7990442 0x1a5a526c7890442 0x7e41b74a139426 0x10f447141f98e62)) (q (w 0x293e32088308e63 0x294616782bf0391 0xb72529c4df09e5 0x142a16ec1bd0386) (w 0xf944894a5589be 0x295e1a784189227 0x29663c1822110bd 0x230a52dc5cf09e5))) (q (q (w 0xe43894a5d8662 0x93e0b5824e8e27 0x1622314c5530c51 0x153c2c245898a9e) (w 0xd8e19283628b0b 0xd0a1fcc32707f1 0xc8c1a243438646 0xd1e1918346868b)) (q (w 0x6aa0d4c1690351 0xc941b241ab82d2 0x161e2a7858686cb 0x15c22b7c54d0add) (w 0x59c0c645718a9a 0x6260b38188831b 0x24a4c0c6091301 0x153c5044093853e))))) (q (q (q (q (w 0x157e2a2855e853f 0x6822aec5450ab9 0xc6c19d41a182c2 0xd5e18e83568677) (w 0x13722bdc5470af5 0x57c0bf44dd8a92 0x28262f1892282ff 0x291a491c5ef1245)) (q (w 0x18044704a478a36 0x25e62f6897891c3 0x10024f3c0b513cd 0x10ec4ab4a5f8bce) (w 0x298609b89ac92af 0x282a503c51f140d 0x57c47a4a0b8a8e 0x19be337800091eb))) (q (q (w 0x2333c6670001 0x1a2404340018cda 0x21e34580868cdb 0x6ea344c6bb0375) (w 0x1b140ea41bb8d7a 0x7de36381f683ab 0xdd2345c6f706e9 0x1bf41ba46bb8df6)) (q (w 0xe2e37f838a86eb 0x171226ec72509b9 0x1d4c2e246bd8e9e 0x17163a885c48d8b) (w 0x19b2351c76f0d45 0x1da4043466d8ede 0x7563b481d4810f 0x1af21c5c7690715)))) (q (q (q (w 0x1d2c34346bd8ed2 0x1a5e39086968d0f 0x1a22353c7210d4d 0x1d8c34546898ec6) (w 0x199e3b286668d17 0x1aba0ddc7650375 0x1d5437346af8eaa 0x1b9e3aa86ea8d8f)) (q (w 0x1a12000c7450001 0x1c7434d46858e3a 0x1bae38e87048d37 0x1aea337c71d0cdd) (w 0x1b8c34146bb8e3a 0xdee1bd80148d07 0x52193c3270029 0x1fac00a43238646))) (q (q (w 0x1bde43d80148dc7 0x5218cc3190029 0xca400a4325864a 0xde61bc80148653) (w 0x521bfc37f0029 0x219c00a46fb90e6 0x1bfe42780148dfb 0x52382c8870029)) (q (w 0x21ac00a471d90fe 0x1c9641b80148e43 0x523a2c8770029 0x207400a474b90de) (w 0x1d463c380148e9f 0xe0200ac7a90029 0x1fbc1c040138026 0x2600483808ea7)))))))) (q (q (q (q (q (q (q (w 0x1d4a007c00f0701 0x5ac04943819012 0x1b8e0ae86e28127 0xc6237bc8070ded) (w 0x5b419443198fda 0x13760b284dc8653 0x1bf237dc7ff0df5 0x1fa437f46fd8fe6)) (q (w 0x1c1640a87048dff 0x1c8238ec80d0e39 0x1f9439247218fee 0x1d1640187448e4b) (w 0x1d3a3a5c7fb0e95 0x1df43a8474f8fc2 0x563cf80148ea3 0x263a12fc43b04bd))) (q (q (w 0x8f436b475382ee 0x95412c8175047e 0x3c00988828eab 0x13923b1c8d50012) (w 0x183c288476591ca 0x1dbe17589008ed3 0x223233bc67704b1 0x24923bec5e10bbe)) (q (w 0x139c2a281cf0712 0xd44334478789ca 0x1ea620e841b07da 0xcbc02483c70715) (w 0x177c461438b8ab2 0x113c44b43c78bba 0x1fae05484328ab3 0x1fbe1f483e712b5)))) (q (q (q (w 0xffa3ffc3c906e5 0x962404c0df11e6 0x2076385891d1282 0x1b5e0ca819b0dad) (w 0x20de11582250391 0x1e1a427c0ad0cd1 0x13ea3c3c5c10482 0x219e26d85750332)) (q (w 0x25a435c199147d 0x3b412483f7018e 0x434640978132 0x2b413640018186) (w 0x64420386710482 0x6dc0bc8173032e 0x90c13640c38372 0x2122346c0ad01db))) (q (q (w 0x16d4136486f84fa 0x247447784010b86 0x2cc06c86910d1e 0x21de2e1826c90e7) (w 0x136c43dc19909f9 0x221e171884c90ff 0x1d8a433c5ff10cd 0x1bfa4a0c4c7098a)) (q (w 0x263e004800f0026 0x9ba51fc33106e5 0x2dc4274a63832e 0x2996059826c909f) (w 0x21c4442855709c5 0x1d8a533c31b0642 0x3344414a69890e 0x3444ff4a6b818e))))) (q (q (q (q (w 0xc7c18d83fc81a3 0x1a2c39d855e93ff 0x15140e7838714db 0x29b62a28a6c94df) (w 0x1b2611186890d91 0x157a345c68b0e01 0xbec5124701839e 0xc7418d89a0944b)) (q (w 0x7c40f7826894e3 0x5840af81b494e7 0x29de01984fc94eb 0x29e616582c90f79) (w 0x185253bc03114ed 0x1a643b04a7b8b6a 0x29fe30a80dd14fb 0x199a540c4db09c5))) (q (q (w 0x1d02541c0b7015a 0x1c062a28701080e 0x9043658a8304dd 0x1392111c6c90446) (w 0xb419146cb89b2 0x2a161e583729507 0x10020c6c5690319 0x3c37d4085810a)) (q (w 0x6e2543c0090026 0x1ad40db4a8982f2 0x26740dc4a8b8d2a 0x262c3af4a8d81be) (w 0xb2c40a8a02951f 0x2a0e0b38a829407 0x9ea548c0a9085d 0x21744c74a93819e)))) (q (q (q (w 0xe141c38728931f 0x15142a484e2952b 0x2a66059826e952f 0xf54090810500fd) (w 0x334031800f098e 0x19c1ea807e820b 0x15f41ac83bc9537 0x2a76263806707aa)) (q (w 0x2a7e3bc849b0f31 0x2a8635d873f0ab9 0x2a8e028856903d5 0x2a962bf81a30a19) (w 0x4c004800f0e41 0x27c0844aa79146 0x2aae0cd84fc9553 0x10bc1f183491485))) (q (q (w 0x11a42f583310862 0xf9c1fe4aad912e 0x12742448762955f 0x192c32988609563) (w 0x2ad6301886a9567 0x6d255bc361036d 0x136c0cc84e7128a 0xcd4197895a9573)) (q (w 0x37c34a86f106e6 0x234c40780ad016e 0x256e460852f1102 0x29cc0d685b10f0d) (w 0x2394477826904da 0x256c06e86910d1e 0x115c440880f0c76 0x129c43785ff0a5e)))))) (q (q (q (q (q (w 0x192c4608ab3095a 0x10b424b8468835b 0x15042be85030ec6 0x16942e385d10c46) (w 0x24442b486370b52 0xf2c3cb814d062e 0x132410781ad077e 0xb2c45388d51022)) (q (w 0x236c559864511be 0x12bc3ed84a50c9e 0xcbc1ba41ad8c96 0x1ad437880c306e6) (w 0x374347869511de 0x234c407863b12b6 0x230429784571102 0x132c2ff84a7095a))) (q (q (w 0x192c559886f035a 0x6b60cc81b48187 0x115c26689910e45 0x1a143a3857a8997) (w 0x6442de80610c7e 0xf84136802f0332 0x1a8c477876d022e 0xbac05980dd0d1e)) (q (w 0xcc4404402f8bfe 0x1d8c24b889700c3 0x169431185410afa 0x24442b486370b52) (w 0xbc3ed814d062e 0xf2c1e087970462 0x9f442484cb077e 0x191446f82cb0186)))) (q (q (q (w 0x230446a881108ae 0x2acc327864b11b6 0x8c40a68316805f 0x132e1a4842e8187) (w 0x140e06e88f107c1 0x140a342c57d0ec5 0x1a5c06b45038166 0xf843b6c6df0e8f)) (q (w 0x126453447878166 0xdec026807e92b7 0x121c082806707aa 0x2354408895b0932) (w 0x1fa4adc231012e 0x11d408d849f071e 0x29ac04f804d0212 0x2304264862b155a))) (q (q (w 0x2ac446f411b8592 0x8c43068a9d0236 0x24dc514449f92b6 0xffc5358707085e) (w 0x46c2e68265013e 0xcc426484690592 0x46e46084db112e 0x237c18b8aa31221)) (q (w 0x66455c816f0236 0x2354408849f1196 0x14bc11882c90bfe 0x256c44b83310bd6) (w 0x2aa4021411b9182 0x1fc0418063023a 0x46c4a0805307b6 0x1e5c11882c908ae))))) (q (q (q (q (w 0x1eec43087db10de 0x4fc0a281390286 0x229c46d802f0256 0xd12017c64f0c96) (w 0x476208811b8726 0x18da24fc005013a 0x284c06f495b8c4a 0x1ad418081b69427)) (q (w 0x15a431b43018d2a 0x34a514c1c912c2 0x127c218842d007e 0x29a630483ef08be) (w 0x1bc4208832b06dd 0x37419286950146 0x10b405480cd0692 0xfbc22f849f0862))) (q (q (w 0x64c0db4a738c12 0x2aa613f88329547 0xd12556c02f0ca6 0x194c4194abb8012) (w 0x10441c98aba957b 0x2b063708738957f 0x2b0e06e88f104d1 0x129e25684a70df1)) (q (w 0x21442978a7314d1 0xbc32988570fd2 0x2682256caad04ce 0x2532534c70d0de2) (w 0x2022539c6b111de 0x12b4562c65312f6 0x1fae1a487ea895b 0x13142638497131d)))) (q (q (q (w 0x21640cc85030f8a 0x19144c088630a76 0x2ab4017865310a2 0x131c4c744ad895a) (w 0x2b142564aad898a 0x66455b84fc895b 0x2b1628e84db0c06 0x372256c4570959)) (q (w 0x2b1e0db899d933a 0x278a564c65f1129 0x12b62568acb8ca6 0x2b3611682270391) (w 0x10da374c6e906ad 0x2252567c0a90692 0x191446e4ad18c9e 0x22fa56ac64f15a7))) (q (q (w 0xa0c2564ad78c9e 0xea403d44ad805e 0x10b4026802100ce 0x121c5568345131e) (w 0x117c05084110726 0x1f143c1860907de 0x51409582831396 0x88a1a2c1430272)) (q (w 0x24dc0db886b03e6 0x1bd437686e10d72 0x1c2443542238332 0xef43f7857307fa) (w 0x26841e2834906a6 0x5e40b98223147e 0xf5454e88591572 0x2ab44c7839f00ce))))))) (q (q (q (q (q (q (w 0x19144318489093a 0x21343f389cb0bfe 0x1e0c09c87c510b6 0xcc42978143028a) (w 0x278c2c584570bd6 0x215c428827f1066 0x12b41418345028a 0x180c43d4223805e)) (q (w 0x12b604e8324868b 0x6a2384c0f10211 0x21ae288850b040a 0x2372556c64510c5) (w 0x217a55cc65f0cb6 0x2ae655c88630cae 0x211a56cc0a904d1 0xc9a56dc8330cbe))) (q (q (w 0x19403f4add87ee 0x194c4294adf8452 0x103c13242238446 0x2b8605987cc881f) (w 0xbe01782830445 0x9ba571c3ad0b0d 0x1afc337884f033e 0xe8427c4ae58d82)) (q (w 0x6c03f43a5874a 0xb841344ae78102 0x180c5724ae98166 0x224004832495cb) (w 0xfc208848b08fe 0x20400d805695d7 0x81c037401b80fe 0x15a103c1230242)))) (q (q (q (w 0x76c011839b020e 0xdba011c07b0102 0x155427141db8662 0x1a040254aed89b6) (w 0x10c41d883628d03 0x2bbe30483f70866 0x13ba506ca0d11c1 0x1432578c5650306)) (q (w 0x26520c5c50b0316 0x137c27749958bd6 0x2bd6475841c95e7 0x2bde29c84df09d9) (w 0x169257cc3ef0865 0x2bf62aa8afb877e 0x62a57fc33107fd 0x2c06303853909be))) (q (q (w 0x1ea405780b90ce1 0x13f2581c6f906ea 0x17f44894917922e 0x2bfe2298afe960b) (w 0x1392503c3e5140d 0x9aa28cc4db0a32 0x107a583c16102c6 0xefc1b54b098176)) (q (w 0x1d5a1b5c31b063a 0x137c2ed4b0b91de 0x2c3e09f8808961b 0x2132588c6471099) (w 0x21ec43a4b138ca6 0xda41e4887d0a76 0xc8418d831d0a2e 0x2c221b4c7350de2))))) (q (q (q (q (w 0x181418f831d0882 0x2c5649582588793 0x21ca58bc6411109 0x192c4364b19825a) (w 0x4c00483189637 0x21e41c783d10633 0x2c7e2468864963b 0x2c862ee85e1110a)) (q (w 0x2c8e26b83af024d 0xdba592c61f0e99 0x2c9e18d831d0a6a 0x2c5a594c60d0865) (w 0x78c0c44b17891a 0xc8418e887a9657 0xc8418d896a90f7 0x2416482872e92d7))) (q (q (w 0x1cba596c3d309ad 0x2cc612d8b2f8cfa 0x10ca599c8f901b1 0x10c259ac4310762) (w 0x108a59bc60908be 0x2ec09f84451666 0x2482599c31f063a 0x8ec532492188c2)) (q (w 0x17bc51182589673 0xffa511c31b063e 0x239c3d34b3b889e 0x2cf61c9841091cf) (w 0x2cfe301852710f5 0x22125a0c1451099 0x17945334b438c8e 0x14ec30d4b4590e2)))) (q (q (q (w 0xa0c5884b478c0e 0x2d2629c89489623 0xc7c18e80bb0845 0x2d361758b389697) (w 0xc7c11d85e90b89 0x171630f85ff0642 0x25ae4b581771661 0x21f453384531371)) (q (w 0x138418d831d0a76 0x299e28b88850bca 0xf743e3814f09ad 0x874370878515d2) (w 0x664562853f0e72 0x145c18e84f710f6 0xfc2184b3190e2 0x19444264b4f885a))) (q (q (w 0xfbc22f8b4e96a3 0x182430d4b538c12 0x2d5e35386de96ab 0x2d6630484610c35) (w 0x13c25adc56109dd 0x23b45844b5d8686 0xc74299844906de 0x23b6302831b063e)) (q (w 0x1c5448e843913fd 0x221c13649ff8792 0x16c42f7881b0506 0xf2438d86e113fe) (w 0x21a430288650176 0x3741418b40910f 0x2ccc24d87a69683 0x2d0440d85c5110a)))))) (q (q (q (q (q (w 0x2ec38d847d0d32 0x118c43684a912c6 0x181418f831d110e 0x100a443c8690872) (w 0x258e18d831f0bde 0x2c4e40d82831625 0x2132599c8ed10f9 0xc74141849511ce)) (q (w 0x111458448e7963e 0x2c7e302831f063a 0x2d0611d85e904b1 0x18525afc35b086d) (w 0x17445a74b618a6a 0x2d5c1364b638b8e 0x8ec12c4115822a 0x18545478b2696af))) (q (q (w 0x1d645b04b278a6a 0x2c760078b1c96cb 0x18525b3c6e107c1 0x17e430a4b698a5a) (w 0xc66007831896d7 0x20d459085f9164d 0x2c9e2b0895a9643 0x2c761e888791639)) (q (w 0xc625b4c5f916d1 0x1154432431990f2 0x15ba58bcb21162e 0x10fc30a4b2183d2) (w 0x28b44384b6d8bc2 0xc7c58a840296df 0x12fc18c4b158636 0xadc5114b718976)))) (q (q (q (w 0x124424988850f4e 0x2fc4a9876e9447 0x122c51188648edf 0x3724a9c8350476) (w 0x2cfc43a4a2388a6 0x196443e4b738a76 0x186c141884d16e6 0x24dc1e488690c12)) (q (w 0x179c202870711d6 0x122c2488865110a 0xc6c18f89531036 0x101658b8881106a) (w 0x254e18d845307fd 0x288a43dc60310f5 0x1a641ac842f0152 0xf2443489530e22))) (q (q (w 0x1204246831910ca 0x21d44758659110a 0x4f449b851710f6 0x21921e4c283109a) (w 0x1e9c24a848f14ce 0x23b44348b710792 0x21ec43a853910e2 0x25aa1e4c9370a2e)) (q (w 0xf2440d823b0bda 0x21ec43a853910e2 0x101458b8881106a 0x21a21e4c517126e) (w 0x66428047a7887a 0x17c430388750aea 0x186c280c321063a 0x220441a89370792))))) (q (q (q (q (w 0x252444043c9962e 0x140441a487b962e 0x140658b88810c36 0x6644a9c0bb04dd) (w 0x8ec28087390dc2 0x182443488350c06 0x21d458b88810c36 0xa0c5a8450190f6)) (q (w 0x2204280887b9036 0x285c4344501962e 0xbac3e380bb02a2 0x664426896904de) (w 0x1ce4370823b0ca2 0x140428b857509f2 0xc8441a8603063a 0x21ee58b888110f6))) (q (q (w 0x127c0a780d3166d 0x21943c28b5307de 0x135c1b68453079a 0x23b44348b7114e2) (w 0x14e443889791036 0x140428b887b10ea 0xc741e486ed0e4e 0x220441a83210636)) (q (w 0x1f1a1e4c405162e 0xc7425e849f8ede 0x127a280c4a5063e 0xc7428083190986) (w 0x2dc443484a5063e 0x1c6c3708946893f 0x21340cc80bb1696 0x21a424f881b0506)))) (q (q (q (w 0x127e30184a516e2 0x1406301853d1661 0x2d6443488e71685 0x1406141884d0a02) (w 0x1f1c54c80b30ed9 0x180c142819902a2 0x20d440d823b0256 0x21d424f84d70a02)) (q (w 0x10141e4887d168e 0xf2641a8b171102 0x11fc43284530cd5 0xf241df831b063a) (w 0x21d44fc8b44880b 0x24dc0db8b3f031e 0x1bbc37686b911ca 0x14cc110836d0dea))) (q (q (w 0xf4c1d4887d0f0a 0xc6c18e8319163a 0xf24202862b077e 0x101641a8b171102) (w 0x17544ca842d0f4d 0x21d44fc851510e2 0x24dc0db8b3f031e 0x1bbc37686b9123a)) (q (w 0x1e14110836d0dea 0xf4c1d683a910fa 0x12044328319163a 0xc6c18f831d091a) (w 0x20d430d8517077e 0x220420288850792 0x2adc59f436d962e 0x21f43c285330442))))))))) (q (q (q (q (q (q (q (q (w 0x120418c8b1d07a6 0xdb430388750332 0x220441a8405110a 0x21f21b6c3c9162e) (w 0x145c5b984e30b1a 0x181c586861b10e2 0x16c42de88750c7e 0x9a413681990472)) (q (w 0x1b8447287350ee6 0x1c6c38a871708fa 0x1f1c05f82eb0846 0x181423b8479097a) (w 0x2dc41d588690632 0xc7c18e836d094a 0x220441a83210636 0xf241c783c9162e))) (q (q (w 0x206c58888848633 0x2c2438a891d12c6 0x21a4302831d063e 0x118c432883508c2) (w 0x2c5c44083190872 0x173c0eb89c086db 0x258459386370392 0x14f42d085a903fe)) (q (w 0x21e43f6836b0ac2 0x27fc2f588711666 0x1bc44b1881b06da 0x2c2438a8717123a) (w 0x118c43488650c0a 0x220418c843908c2 0x20d418f831d162e 0xc64327886c8633)))) (q (q (q (w 0xdb6157825686d7 0x21d430388870c35 0x1c5c39a8369167e 0x20d42098605163e) (w 0xda618c886d08ae 0x22121e4c8f301b5 0x171430e8a7116de 0x1c3c152874d0de2)) (q (w 0x258c58a87070e1a 0xc8418f823b0bde 0xdac43e8b130bfe 0xda4434898110ca) (w 0xc644368457106a 0x145c0fc8b7286d3 0x20d418d831d06d2 0x21b422b836b10fa))) (q (q (w 0xc6458d41f98632 0x10b20fcc1f91102 0xfd4218431986c6 0x13c459584ec86d3) (w 0x1016308827a86d7 0x237a211c1e10311 0x11de46d88610cb2 0x28b42d1822714a1)) (q (w 0x23fc137449f8ac2 0x2400986fc8a03 0x2b722c6c893001e 0x1834217843106be) (w 0x19ae0ff85868b8b 0x2492376c60f12dd 0x186a3b7c2e705d2 0xe4c1a1477388c6))))) (q (q (q (q (w 0x1e9e277802d0f0b 0x137c2b087c789da 0x20d629d86070ee6 0x77c438c02d0311) (w 0x21ee277887589da 0x9b2443c2d70f49 0x19d2473c5b10b56 0xa6c07b46758112)) (q (w 0x23b62f186148537 0x18144a3c8ff04d9 0x25ae47588ef0176 0x18da4b7c12d01b1) (w 0x298a4bcc5cf05a2 0x306360866f0182 0xdb24ffc5ff0fc5 0xdb62f4815f02c6))) (q (q (w 0x13ea511c6530ff1 0x19044074a6386c2 0x57c19884e694cf 0x192c4074a7182ca) (w 0x9fc326880e956f 0x2c462f9861495bb 0x204a589c64b0ff1 0x29f406f4b158c82)) (q (w 0x283e0d18a0e962f 0x2b7656e827d0fcd 0x1b8a58dcb0b04dd 0x1b8e004800f0026) (w 0x18543b086b914e9 0x116c56e87e30bf2 0x2c7e24687f0963b 0x2c7629a8b1d0bc2)))) (q (q (q (w 0x13b424881870685 0x137c2b0877309de 0x200440587fd0c0e 0x145c29385330a5e) (w 0x6d2595cb1d101e 0x58c4a64a7394e6 0x2cc60da86b111de 0x1f8c0af81611656)) (q (w 0xa0c3f34b2b95ba 0x2c7658e880f1656 0x29ca274c4e904dd 0x58c0b088010a4e) (w 0x1f8c14187e702be 0x1a5c06f4a7395ba 0x2702599c6df1657 0x2ccc4a64b3f8306))) (q (q (w 0x1f9c0a2816302c2 0x1f8c58e87f90506 0x181c30d843915ba 0x1ad40da4a7394e6) (w 0x58405d826f0dba 0x29cc28b815f02c6 0x2cce56e87e30c0a 0x88c29e865f1015)) (q (w 0x29cc59982830fce 0x2c4a111cb1d0ff2 0x88e111880f163a 0x27fa32fc5af0839) (w 0x145c59849ff95ba 0x57c0b084610c36 0x1f9c3048add0fc6 0x196c3fc4a738506)))))) (q (q (q (q (q (w 0x204c14187e714e6 0xe541a14a738446 0x15d45318a74963b 0x5940b085391002) (w 0xf9435e4b318a2e 0x1af60b281630bce 0x181c400852714e9 0x187c35e87f10ee6)) (q (w 0x1ad436d82231026 0x1fd405d826f0dba 0x2b743f189ff14e6 0x29d235ec16302c2) (w 0x1ad435e8b338a2e 0x58405d826f0dba 0x27fc56e87e302c6 0x1f9a35eca730fea))) (q (q (w 0x1af43fc82830ca6 0x203c1118b148d7b 0x2a421b42238d7a 0x27fe09d80de8d7b) (w 0x1434539c3b313d5 0x2c562f4825a95bb 0x57c0b182230fbe 0xa045334b438e16)) (q (w 0x1fe45998772968b 0x1954407860b0cb6 0x1acc3f88b450fce 0x254c3f1465b9686) (w 0x1b6c0b181610cb6 0x5844a9465b9686 0x248c48c895382c6 0x246611187df02be)))) (q (q (q (w 0x88c3ef86cd13ad 0x17a40b28163164a 0x196c11187df07ca 0x196e16f8b0682cb) (w 0xf9411189770fbd 0x1f7a583c80f087e 0x19f4592c22313ae 0x1ff2583cb070e22)) (q (w 0xc1c0d84b4394e2 0x1a5c14087e701be 0x275c36986d50d6a 0x2c1c22089190fc6) (w 0x88c3ef815f02c2 0x5944098b1f060f 0x2c1e24d879c9233 0x12a420e85af04b5))) (q (q (w 0x88c3ef815f02c6 0x1b7c385847d088a 0x1f8c4a980bb0db6 0x254e48c87f90502) (w 0x254c3f389191445 0x254e2058af69233 0xc1c3f8848d1625 0x246440781651026)) (q (w 0xc1e3078a0e82cb 0x59248cc92b0801 0x14bc53841658bfa 0x1fe40a280de941f) (w 0x5943fa843908c2 0x145c29e8b429447 0x1cac34b8a230c36 0x1fd430486d30daa))))) (q (q (q (q (w 0x88c3ef85ef02ca 0x275e11187df13ae 0x288e36986b514e9 0x95c40982ad160d) (w 0x1ff42f68a2306da 0x58c4c085170a7a 0x1fc411187df02be 0xdb60b287f513ae)) (q (w 0xaf42ff865b062d 0x20043ce8b010afe 0x149c095813f041e 0x29d43fe80df0362) (w 0x10e423087f9141e 0x1fd4402815d02c2 0x1b3447785ef02ca 0x1a5c369872b0d6a))) (q (q (w 0xa043f189230daa 0x1f7c1b687e702be 0x1fd4304861b0446 0x1ae4599416182ca) (w 0x14f43fe8a0f0e5e 0x88c3ef85ef02c2 0x17b4511825a82c3 0x260428b853d0ffa)) (q (w 0x57c0b181610fe2 0x5943fa82230fbe 0x17b459887fc82c3 0x58c4c0825b0b56) (w 0x202c0b287f502be 0x288c11187df02c2 0x5960b0880b0a66 0x584405853314e9)))) (q (q (q (w 0x1fc20b0c6d30d6a 0x5840b281b1964a 0x59640286e282c3 0x6c21b6c161156d) (w 0xeb42c441b1891a 0x285a2d5c5a30b52 0x17cc407465b87ba 0x6c43fc46e382c2)) (q (w 0xb41a141b186da 0x13bc276849d0f3b 0x159c1eb85a88fc7 0x15a42c081c88fe3) (w 0x5941e885a90b4e 0x202c3f38acd0fe2 0x20140ae86490c9a 0x188c3128161101e))) (q (q (w 0x1fd622a8b1e8fe3 0xdb43fc8161101e 0x283e09580de93af 0x20043fe857d093d) (w 0x12040b285230a56 0x193440587e70922 0x1fc44eb88ed0c92 0x5742f9836d0ff2)) (q (w 0x96c3858759100a 0x58c0b0880f0bc6 0x5760af82230fbe 0x13f20afc5f311d9) (w 0xf7426b41638996 0x18543fa87f882cb 0x6c4385875906da 0x58440785e30dc6))))))) (q (q (q (q (q (q (w 0x57428b82230fbe 0x584533415d9026 0x18a42ed415d82ba 0x586150809301e2) (w 0x2c820d8c32109b9 0xfbc59b4223873a 0x62e303818a8643 0x2da21b6c5f716d9)) (q (w 0x1824490449f8bbe 0x13763038b0c8997 0x2c3a371c52110cd 0x165453747df889e) (w 0x1f9e22b8a848b2b 0x2c223f8c00b15dd 0x17bc40e47f58c0a 0x1ff62978a3e8ff3))) (q (q (w 0x2a52394c5eb0e51 0x10f450348018bd6 0x1d4e2f68752900b 0x412280c6050a01) (w 0x17242894105828e 0x147455a450f8a1e 0x1ff622987fc8a27 0x136c0bb85ed09cd)) (q (w 0x178c33b88ec9017 0x1acc385825a8cef 0x203e0bb823b0bda 0x5dc0cc851d036a) (w 0x20760d8874c9027 0xff2433c17d04b5 0xf9421e833112ca 0x100449582549243)))) (q (q (q (w 0x1e924ebc637054a 0x15f40c54a07892a 0x28b42e787e29447 0xb5c01787e38ac2) (w 0x28fe24a88550936 0x247416682d70fc5 0x181405d88e30e2a 0x20cc51f84a907ca)) (q (w 0x126c428844f04fe 0x19e23f1c49510aa 0xbc2548a3f8176 0x1f8c29d853d10b2) (w 0x214413f8833089e 0x1f8e24a849b10aa 0x157c1e786eb0e7d 0x139c271838702e6))) (q (q (w 0x1bc4395813b0ffa 0x114c57f870d1012 0xe7c25084c90bd6 0x162c315837706fa) (w 0x136c28b87e30f4a 0x21444bd853b10b2 0x3f2375c53d10ae 0x21544e587e70096)) (q (w 0x198c341849101d2 0x11ac39d8741131e 0x5e40b98a6d0abe 0x138c1c383a106a6) (w 0x1cac3fe89a109ce 0x114c57f870d0de2 0x162c315884d0dd6 0x136c28b87e30f4a))))) (q (q (q (q (w 0x17ac4bd853b10b2 0x57429e885710a2 0xbc24688548097 0x3f605d8aa881d3) (w 0x21544e584a90842 0x3a41a787e3091a 0x14ec42c853d0096 0x14f402580e90892)) (q (w 0x125c242898e8097 0x14040c7850f0afa 0xd2434788ef11d6 0x19e421080dd10b2) (w 0x111425487e31396 0x214c05d848d10aa 0x12c13f88331302 0x23bc475850081d3))) (q (q (w 0x36c47c87f4870f 0x2022235c0bb069e 0xf9423545018256 0x2144220827f1066) (w 0x20d4166468381d2 0x119406d8691123a 0x1a0c42c86070c36 0x104c1f280bb0882)) (q (w 0x9fc07488511066 0x98451642cd8096 0xcac27684f50b9e 0x215401785610fbe) (w 0x2144166885316b2 0x12c3f187a501d2 0xfb4057841e8097 0x3a6300834f0892)))) (q (q (q (w 0xdc4272820f15f9 0x1ad4378872b0372 0x96c59784e6859b 0x23e447146838bda) (w 0xa3c13546eb81b2 0x257427d428f851a 0x1f8e0f981f10e7f 0x20d62fb86011195)) (q (w 0x22b227cc34f09f1 0x13e24aec83d0a26 0x2ec06d4a6789b6 0x192432088dc94db) (w 0x29c645e8a8694df 0x29d6300834f083d 0x5fa256c0a30959 0xe1c3ab417f8396))) (q (q (w 0x2a1e22580bb093e 0x233254ac6451151 0x190445b4aa98c8a 0x240098750956b) (w 0x1d4a55bc793001e 0x53c0904aef91ca 0x2c1e11e825895fb 0x2c261ec83d30011)) (q (w 0x2c3605a813701b9 0x27ba071c15d01c5 0x57402e49ef82ba 0x28e60ae8a3880bb) (w 0x1d52505c15d1415 0x57436b475582ba 0x198e0ae86628daf 0x1fba333c15d0ccd)))))) (q (q (q (q (q (w 0x57433847ef82ba 0x19a60ae86688ce3 0x1b02337c15d0cdd 0x57420346c182ba) (w 0x1afe0ae86be880f 0x6ea344c15d0d11 0x5743d441bb82ba 0x60ae80008f53)) (q (w 0x1b22492c15d1249 0x57438046c982ba 0x213e0ae884e8e03 0x2c0a572c15d15c9) (w 0x5743b74b0382ba 0x3060ae80c08edf 0x1baa0aec1771139 0x22ca587c6050176))) (q (q (w 0x1d2a589c6510ca6 0x22c40098009001e 0x2c863388374963f 0x16a2592c153062d) (w 0x5dc12d4b318ac2 0x116c22988969667 0x2d0e2f98676966f 0x3da4dcc9b909c5)) (q (w 0x10ba5a2c09508f6 0x1baa5a5c5c506c6 0xb6a5a8c137016a 0x10d25b4c1bd0386) (w 0x114444444358bde 0xcb45904b6d888e 0x2dc632188d896df 0x8ec30280bb04d9)))) (q (q (q (w 0x12dc05a841c96e7 0x24744cc4b758bfa 0x26663b087590cfa 0x1a7a5bbc1771622) (w 0x1a7e2a685530c6e 0x154c31b4b7991aa 0x1e742774b7b8a9a 0x2dfe0c7850c96fb)) (q (w 0x6e201bc03713d5 0x1042854b8182ee 0x15442a78b838a1a 0x2e1e0cc8968970b) (w 0x37a5c4c64f163d 0x6644e14b8b826a 0x2dc65bd8b709387 0x13b4277828310e1))) (q (q (w 0x15442a681c10a7a 0x2364486882a971b 0x15342a985dd0bc6 0x2de61878b78921b) (w 0x1a6406d4b8d971a 0x2d4c1f78318971f 0x2e3451043198c12 0xc3c5bd4a21917a)) (q (w 0x2a1a510ca2111b2 0x6640db4a878332 0x1a7e187869e971b 0x6640bb880f0365) (w 0xa0c422882b0367 0x288428e820f0502 0x241648284e4901f 0x1a7e34f880f11a9))))) (q (q (q (q (w 0x71446c8a0316f5 0xfbc30885da901f 0x26122a9c5510aa6 0xc3c5b84a038502) (w 0x1a7c463853b11a2 0x14345c28a029443 0x181c2a8854f1442 0xe1a34fc69f118e)) (q (w 0x123c3db4a038176 0x2352510c0dd0276 0x1a7c5bc4b718c96 0x2de601583428d3f) (w 0x2e46277887109d9 0x2e4e2a8854d0382 0x16825cac03d0351 0x62c4588b9787ba))) (q (q (w 0x2e662a8854d0a9e 0x2e6e01f803b05f9 0x8d42a6854f172d 0x1a7c0e281c10466) (w 0x2e5c32e88b0972f 0x8cc11a8b9911aa 0x71434f885d0382 0x2e6632688d4972f)) (q (w 0x70411a8b970a76 0x2e5e34f885d038a 0x28be15282af145d 0x2e7634f865310b9) (w 0x21dc3fa4b9f9162 0x2e8623089ea90ef 0x2e8e0e881d309c9 0x6ca5d2c6531161)))) (q (q (q (w 0xf745d241b38a3a 0x8cc2a6854f0b42 0x21740e281c1046a 0x8fc36b4ba58d3e) (w 0x19a42534ba7847a 0x2ea6198880a894f 0x1082506c34f1419 0x2c0a5d5c137016a)) (q (w 0xfac19a832f0aee 0x24dc20c84e714ce 0x1acc358871711ca 0x17b40bb81b9059a) (w 0x150c2a7827f1056 0x17ec28b820f10f2 0xd3c29e88bd09b6 0x71434f81c1046a))) (q (q (w 0xb365cb88c7174a 0x2e5c463820f1589 0x135c0a787d68a87 0x112416684a5096e) (w 0x8cc30c8543108a 0xd3c29e88bd0b3e 0x71434f81c1046a 0x2e7c5cb88c7174a)) (q (w 0x154c11c8256859b 0x23945d48893145e 0x21140dc86b30e16 0x83c0d985ed02ee) (w 0x22f428b8b97118e 0x217416688a30a7a 0x71434f81c1046a 0x2a449a41b3974a)))))))) (q (q (q (q (q (q (q (w 0x23bc4e182690fae 0x2b140db83490d62 0x9fc422819905c6 0x22c423081b31056) (w 0x22f416688a3173a 0x7140e082350a7a 0x231c34f885d041e 0x6ce5d28517172e)) (q (w 0x2e6211ac65111a1 0x6ce34f885d0366 0xb3647589371419 0x153c0d985a30469) (w 0x8d6140885d0a9a 0x181c2868b850351 0x24dc37188c70a87 0x22f40bb82550d9a))) (q (q (w 0x714407882b1726 0x6cc2d188d10aa2 0x8d4422854d0a9e 0x154e46c8b7b054a) (w 0x154c2cfc65110b9 0x153c0d985a311a2 0x153c2a145538a9a 0x144a0e2c551038a)) (q (w 0x24142c78727126e 0x5dc2ab84db0a32 0x6642908b93117a 0x20ac2f481c5118e) (w 0x21720e2c8450506 0x8d42a981c50cb2 0x153c0d985a311a2 0x23ac53a41c58a9a)))) (q (q (q (w 0x66405d8804846b 0x13fc3f5826e8a33 0x114c3fc45438332 0x20ac40988448aa7) (w 0x2bfa2c7c2830502 0x95c44986d50e1e 0x8ec5bd82a5091a 0x17b40bb8281108a)) (q (w 0x100234fc2831056 0x24dc387854307c6 0x1b3436a88a311de 0x17bc22988e90a32) (w 0x2dec152848d1126 0x71430b86190a2e 0xa04422823b0bfe 0x150e2ba82831056))) (q (q (w 0x231a371c03b06c5 0x14f445e853b0b1e 0x20222c7c1c511a2 0x1c9e198871788a6) (w 0x1edc246813d1126 0x191c45888d9092a 0x22f42c7885d0ca6 0x163e0e288d10a7a)) (q (w 0x71429c869f1179 0x190c46c864f1162 0x150c46341c58b1e 0x190c45888d9038a) (w 0x163a0e2c58f0c9e 0x18520e2c1c50b3e 0x7145b845438ebe 0x1174217458f9162))))) (q (q (q (q (w 0x2cc45187d70982 0x1a6451080a90176 0x22f43fe88930ec2 0x1d7c4c583710692) (w 0x116c48685f30c2a 0x145c1df81c511aa 0x16941ee87930b46 0x167e0d9854d0a9e)) (q (w 0x20ac34fc641101d 0x183c28a818f130e 0xd242c7859f108a 0x1d7c35c898b06e2) (w 0x22f422d86150ec2 0x24342f985510a6e 0x145c42e81c511aa 0x153c2d283bf0b46))) (q (q (w 0x167e0d9854d11a2 0x6640da816f09e5 0x1ae446385510a82 0x262c1b9832b0ec2) (w 0x24342f986150ebe 0xefc0e288d508b6 0x153c2d285a30a2e 0x1afa3dbc1b30a9a)) (q (w 0x1a7c46a47eb909e 0xa40c4469f838a 0x11741f784f30822 0x7062a8854d0382) (w 0x8fc18b82a504b1 0x4d43eb800105ea 0xccc06d80df0256 0x228c2a081c11126)))) (q (q (q (w 0xdcc1a9834f0656 0x1a6433e898b06e2 0x20ac47687610ebe 0x116c3db88450d3e) (w 0x231c2c783dd0f26 0x243428b83bf0b3e 0x15342a785a30b4a 0x21742f981b310f2)) (q (w 0x6ce0e288d511a2 0x1cea0e0ca8f06e1 0x1b5c27e454d8d12 0x5cc10b81b88a9f) (w 0x163e34583ce8aa3 0xfcc12680c50cfd 0x5e419c84e6849b 0x6cc0e28b9889cf))) (q (q (w 0x1afc0cb86688367 0x235432481b28b3f 0x23fc12d41b3838a 0x2bc05c8670838b) (w 0x1a2e0b887548cff 0x13ea34fc3dd0b49 0x841a1473b8b72 0x1ede198891a8f27)) (q (w 0x10023ebc0b901b5 0xf943ac891d0bc2 0x221a1b6c36d087e 0x7bc0d048058596) (w 0x263a0d0c1b50372 0x25f2407c4830926 0xd40da482b923a 0x211a01ac0b9083e)))))) (q (q (q (q (q (w 0x55c3e748458c92 0x87c0db485d8292 0x2e340bf81b490f3 0x5fc0db48878332) (w 0xab412a417f836a 0x904360489382ee 0xccc1a58b209147 0x22f60d385109163)) (q (w 0x152e2a585490e99 0x28f2356c6ad0341 0x84c35f48c78c9a 0x5c40e6825491a3) (w 0x9540e9855e91ab 0x23d20e9c1770ea6 0x13ca2afc23b02e2 0x85435f48d98ada))) (q (q (w 0x864468421b8436 0x22ac24a87b091a3 0x2416503885491eb 0x1e6a486c4950f45) (w 0x1ed248dc7dd092a 0x22c249ac8af092a 0x1ee2458c32d06a2 0x942114a07892a)) (q (w 0x94e129874c804b 0x108e0b882b304a9 0x9b40cc863d1039 0xd441b7463d84de) (w 0x1d360cc84fe86a3 0x13b240ec5cf09d9 0x2f40764a0d8a6e 0x3b62b68188817b)))) (q (q (q (w 0x20b4506c4df1419 0x288641288271212 0x24420e4c1b30391 0x6cc16249118366) (w 0x257e0d9895e858b 0xaf215dc1b30575 0x6cc52842bd8366 0x25860d98960945f)) (q (w 0x20da004c1b30011 0x6cc00748378366 0x4e0d98012801f 0x412514c1b31451) (w 0x6cc55f41058366 0x29460d98aba947b 0x2baa533c1b31599 0x6cc5844a8f8366))) (q (q (w 0x2aee0e586c88367 0x1c9255fc0090e9d 0x1c12566c0090026 0x3c3a24aeb8026) (w 0x592581c0090026 0x5443cd416582b2 0x2afa42ec85d0f5e 0x2c260098abf801e)) (q (w 0x2bae004800f15d5 0x1f12590c0b512dd 0x1f0a0a5c14b02ae 0x4b453f4b7182a2) (w 0x7225bdc5f7016a 0x525c2c2fb05f2 0x2e4e0048013001e 0x722566c00f1599))))) (q (q (q (q (w 0x2dc441e4b9785de 0x2e6616f812696e3 0x208a5cbc2f3172d 0xccc5b74b9d8c96) (w 0x2e144d181c896df 0x2e9632487d8973f 0x1afa40ec5611039 0x299c18b4bad85ce)) (q (w 0x25dc15b876a975f 0x32c06288828ed7 0x32e56e8510818b 0x143256ec64711bd) (w 0x120c3b14bb18afe 0x135c24983d11767 0x100c47988f6976b 0x245c3fa4bb787ca))) (q (q (w 0x2ee605d80d8922f 0x16925ddc4c30ec5 0x1ca438a4bbd8b02 0x20ae41586da977f) (w 0x24c20fdc1fb024d 0x259c1a14bc18bd6 0x2f165c7871a9787 0x13c4277802b1639)) (q (w 0x120c2498012978f 0x1e8416888189793 0x2f3628788ca9797 0x2f3e38d86e111cd) (w 0x2f4634788ef11cd 0x257a5e9c4b516dd 0x1bc41b84bd58686 0x4f424a87a097af)))) (q (q (q (w 0x1d963b2869097b3 0x2eca5edc65110c1 0x11bc2504bb38926 0x16462c884e28943) (w 0x2f7645b86431165 0x2afe2418bc9157d 0x2c225efc6511059 0x10625f0c4810922)) (q (w 0x94c3834be38692 0x94e2f784031262 0x2f9636a870f12f9 0x15725f3c18f04dd) (w 0xf5c1a1454d8a9a 0x2fae17d827a97d3 0x2ed65da84c31765 0x2dca4c8c9910e21))) (q (q (w 0x190c42f4bed9056 0x18144204bef8c8e 0x194446e4bf18c02 0x191c322885497e7) (w 0x2fde32988b697eb 0x80200cc0190805 0x4f406f42018bde 0x2fee5b78a4297f3)) (q (w 0x1d8a5fec0af07ca 0x236a5ffc4810922 0x246421a4c018c9e 0x10d62f784950f76) (w 0x2d462fe84b716a1 0x2432601c16f129d 0x19c40d8490d827a 0x106410087148363))))))) (q (q (q (q (q (q (w 0x244e2f789128403 0x5d42af4c058c0a 0x5dc198892c8abf 0x1c3c2004c078bde) (w 0x302e48881229813 0x142c0c783490a0d 0x14f445c4c0d8a1a 0x14f44234c0f8a76)) (q (w 0x29cc4354c11907e 0x12a405d8b049827 0x50c06e4c158bde 0x2d409c86ea982f) (w 0x20b460a88469833 0x2ec6024c1b8c9e 0xa0429d8c1a980b 0xfec232861b0506))) (q (q (w 0x2c1260dc4c90826 0x74a60ec5ef0952 0x1c44386867d0e56 0xce433f874112fa) (w 0x136c0bb8931066e 0x307432785ef07ca 0x307e0a180de983b 0x193c60e8c1113c9)) (q (w 0x1324315841307f6 0x244418b4c1d83f2 0x305460e88409843 0x205a60ac2811836) (w 0x12a41418827147e 0x305660d8c150502 0x24c660385c11261 0x306e41f89a902ee)))) (q (q (q (w 0x30762f783e5180a 0x2bdc27784910f39 0x308e26f879d8ac2 0x104c1fd8465183a) (w 0x17bc5f64c258a76 0x8ec1f28c0697db 0x1a3c203863c980f 0x18f649180db02e2)) (q (w 0xba4603882b17ca 0x2ec11d8bed05ce 0x306c2f785fd07ca 0x308c60dc5ef07ca) (w 0x104c1fd8c2508ca 0x308e29d861b0a76 0x2ec612cbc511c5 0xd240c789f8984f))) (q (q (w 0x1ad420c81b51853 0x30ae36686d311d6 0x6840dc86af0435 0x1abe48e89028343) (w 0x253c11e81a10d66 0x13dc2f783e51856 0x30ae61280b9184e 0x1c1c43588eb17c5)) (q (w 0xcac1a184030006 0x30ac0b784f112ce 0x307426f8c27108e 0x17bc2fe83e507f6) (w 0xba431e49679846 0x2fb44158be505ce 0x17f41f280bb0476 0x1abc348463d8bde))))) (q (q (q (q (w 0x17bc5f1c0db0d5f 0x2e420b8bfc97db 0x259c25a84b117da 0x30724b3c1f90bde) (w 0x259e4b385391836 0x17bc0bb83311261 0x259e14089669263 0x18f62fe863d184d)) (q (w 0xd3c2fe83e50401 0x2f165e28a748403 0x2ff625a84b116dd 0x2e40578a430402) (w 0x210460dc34f178a 0x17bc1f289310c7a 0x30924b3c1f912ce 0x30762fe80b5096e))) (q (q (w 0x259a5b7c31b16dd 0xa0c41149678502 0x2ec1e48a049847 0xa0c2f584e1102e) (w 0xe45cc8268984f 0x27e4435818f007a 0x23bc475841f0692 0x1f04252868f02a2)) (q (w 0x137c60e8c2501b6 0x205c41280bb0a72 0x309c14185fd07ca 0x209c23588169733) (w 0x308c5cc828308d7 0x3054140896707ca 0x13bc167887092cf 0x1584438ca2d09da)))) (q (q (q (w 0x308e1a7825e982b 0x1cb2613cc070c79 0x275c2aa84e51812 0x210441f817709b6) (w 0x1cb62f783e5184e 0x2d425b812d0dd5 0xf9460d46eb8bfa 0x18f442081f90bde)) (q (w 0x181c2e3872d09c2 0x135a396c9670c16 0xf942354c098256 0x259c30586070506) (w 0x1cac3a9446b8e5a 0x1cb6388870d0cfa 0x1d523a9c4ab1831 0xa0440b49678846))) (q (q (w 0x20ac1374c1b8506 0x309e05d85ef0476 0x74a615c5ef1609 0xcdc33f87410c9e) (w 0x9542e0825309ce 0x1c3433e872b129e 0x17bc31583e50e22 0x12a461581770bfa)) (q (w 0x17bc426861d12fa 0x94e396840083a7 0xf940e989d70aaa 0x74e23581770bde) (w 0x216219bc53913c9 0xfec4ab8337069e 0x215c26485ef0826 0x24c20e9c46b03a6)))))) (q (q (q (q (q (w 0xf24200433787ca 0x276c11f894e8793 0x100c20f832b1162 0x2474475853909be) (w 0x2f14348868f10b2 0x2f9458284b101b6 0x17f42f7884d07ca 0x9d4093461d90ae)) (q (w 0x1e0c42c806713f2 0x4ac09d8349069e 0x1a6447580df0832 0x263c38887070986) (w 0x124448284810802 0x17f42f7885507ca 0x1874054863d1066 0xcdc42b8c1d0f8a))) (q (q (w 0x2fea0e9c46b03a6 0x74c25a84b1082e 0xcdc30e80b9015e 0x11ac2f7884d07ca) (w 0x20cc5f389f883a7 0x23ac20f827f0692 0x2f14347885911de 0x16c42f5885701b6)) (q (w 0x74c40c83e517c6 0x206407e85fd08d6 0x217a07ec46b03a6 0x309c40c804b0a32) (w 0x182c42c88330332 0x11ac07e85f10c0e 0x2ec140884281fb 0x152c34780da83a7)))) (q (q (q (w 0x17bc14088430476 0xa0c41485fd07ca 0x3f40e9c85b03a6 0xcde2af825a81fb) (w 0x132420983fb13c9 0x209a235c0fd0a2e 0x211a28cc8231732 0x20fc26f85330f3a)) (q (w 0xfec31e883d1082 0xa0c28c852f0a2e 0x149c07e846b0502 0x26cc06d451981fa) (w 0x2f940d789228a97 0x6be2f78605184e 0x145c299879d10bd 0x14bc42b83fb09be))) (q (q (w 0x146407e846b10aa 0x11ac293885888d7 0x209a235c0fd0a32 0x181c4208283180e) (w 0x3f428e846b0c16 0xa0c31e88268a33 0x17c630586071082 0x171c41f8c15108d)) (q (w 0x1876141860b0b92 0x2094416890910e1 0x18ac290861d035e 0x17c42e485c70a2e) (w 0x11ac07e85190506 0xa14025885e835f 0x181c42c80fd0a42 0x3f6235860b035e))))) (q (q (q (q (w 0x3f20d7c04b1031 0x125445a40fd83a6 0x11ae24a87ba83a7 0x137c2b085370f8d) (w 0x9b431d88e28a33 0x187648c82588be3 0x3b627680ed09e1 0x230233fc51911b5)) (q (w 0xf4288472d8a5e 0x1d0629688aa807b 0x28e23c2c78509d9 0x1eea3cec1010092) (w 0x1adc077869713fe 0xa8c60e81b90fb6 0x8c4312824b0f2e 0x2044107830b14ce))) (q (q (w 0x22d43a987da90e3 0x74a3a9c1570292 0x7fc18341d38c9e 0x1c4434c8c1e91c7) (w 0x24540a689770f2e 0x1d4c3dd86eb0fb6 0x2302375c5fd07ca 0x299c4388b2702ee)) (q (w 0x1d4e143882f1022 0x1f6c17a83171802 0x20ba438c2871832 0x27fc3cb49139226) (w 0x130c34c812700ce 0x10043b187bb0e22 0x236c240849103a6 0x1f6c17a83170ea6)))) (w 0x22d448980a9016a 0x17bc30083e510e2 0x3f441782870dd6 0x3a7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,102762974708232082422013957),(13,515044718053547161499015979150),(17,7674566192526900969608),(18,12080947341),(23,125356473065558),(26,6937316980619277227876193929560071),(27,117661570228361),(30,74357498236005667501695111),(37,9335174030108285902912),(46,571695147764778931615472001036682401071121),(47,8892371100950437871782),(48,55531243479072),(66,12544308436063486140435),(67,15384953880132746133523),(73,100067639189659),(75,968373436358566035),(94,11437512798288868728851),(96,3456776136663468947104060695799192578456436740),(97,8892199942722308792465),(98,9150409306713055330424),(101,74357498236005668575559814),(104,9150553435095270719608),(113,389300641935207681905832873525591345864708),(116,188023401275411),(118,76473118411324069168709764),(126,9335173945988599160896),(130,4888600521324470866560491344502919),(138,2393557084698662332589892580884502),(141,15302434948),(142,8412688192243149996164),(165,1013398437381013534),(174,1026938368556441637),(175,1693419987324829749),(176,5111776354931606614421562975297691),(177,59487456041162078251922751362305900582),(178,8892344075504450019473),(191,89471284018450945624293380),(196,98967590576260),(197,9187550532977523703905),(198,9335137999114659471492),(208,6003873049170144543384569752354822),(212,100067236438150),(213,126455515504774),(214,1333122671218974756),(215,9335174030108284944436),(216,30831298194880434066735108),(217,1013429776952729733),(221,1769972931565568044),(224,1697914240029556806),(226,6937346690575388232314000783998998),(228,102266259734690),(233,2821306996841895823709287700856643745208770624),(234,126034501461787381667758092),(237,12101532542245955870790),(251,126941269622481847775969294),(252,1491011),(253,67101913924231918769062030),(256,3800452665933491249205),(259,549707643026093256057979797638),(269,1783487581959700529),(273,138554573168781),(282,15237474524030059560982),(294,959367336615452819),(295,837769598330101906),(297,287234733948715498042481590325),(298,169328817643556),(302,139104060145843),(303,436896998315573301),(308,1396149973036613654),(312,1121513960731312182),(327,11437512783995016241190),(333,981889732597473426),(335,131957435981998),(336,1108009767241474203),(349,869298644079460514),(350,869298643609600157),(354,1139514621251829917),(355,8560320698774472663204),(358,1022574139598789430053159231526),(366,1135011022027219100),(382,549703412597448901392638066830),(384,1265568674258346022),(387,8781695141208258961583),(396,75264118773202451481403598),(400,1121518367436087446),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(411,422001312612823391217029673264424748728326),(413,11953940565911115702276),(417,116561924366468),(418,13208337187768711561271),(419,125358554259588),(424,12101532535099063042055),(427,12027736550504854511622),(432,2941225),(433,126457663250566),(434,126458200121478),(436,9076798003793396162710),(437,8560320698773868544132),(438,66527433515093),(442,15053020595190753755202),(444,923326993851793540),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,124825059259460919339827222),(453,15385147562957692182545),(466,108203214755541699263078479),(483,138553766912117),(484,522465940991524886),(496,170427993604127),(508,981902380739747986),(511,186922882998340),(514,7932955736241568268438),(515,1842030525603495980),(516,8560320698775009263749),(519,7859200287893102149796),(525,12617996333166656798742),(528,3468384250458057998358),(529,169328347815965),(533,1135044007442743360),(535,999917878962077846),(538,42041865961388958794867407805078741042),(550,954862083559333940),(565,1139547060267057180),(571,1135043461646909560),(574,3514711),(591,1693419987123503159),(592,1008928926306238620),(595,262472608284849956897687650308),(598,7859209291242790887558),(613,9187491976835109216406),(622,9224493560170953719986),(627,107598678058756990325923845),(628,35666558553314003381387286),(636,108203214782563847118798935),(640,88516592312388),(641,396347006328766495),(643,217903744076384856869003640854),(647,1071984270166769830),(649,1612349146651205687),(652,1139543212379906260),(673,15790957927529259532376),(677,20737359894),(678,277331515939669825596911108140),(679,3991994021428548795083832731528633394548326404),(680,1333122671084838957),(681,1878047778421571637),(684,1117009263874285657),(686,13429734148748914294828),(687,6287809440369762425722977250328582),(695,1135039063399170220),(696,1135037413527748780),(701,13503521126143398363182),(706,131957436235950),(707,131957436039342),(708,131407076245678),(710,981901280825409620),(711,2271892347914856037619194541916176),(712,881448370989392170525762658372),(714,37480722203630075017445425),(719,2150098843603716468584701136879620),(725,8892393620598848618670),(738,69823657410009289765077124),(760,6937351642939786918208831448563734),(782,35062095778632271277760562),(788,138555311210682),(798,32040223964967016709152821),(813,72846082639510304825008273),(815,103367511535625029246705686),(817,1751936540138848260),(818,1135044007576961088),(819,1769950938648330244),(820,1787965337157812228),(821,131957436039345),(822,15237379927543069720595),(823,1823994134176776196),(824,1842008532686258180),(825,7748447747163028619411),(826,8191075032088595030158),(827,36574359943366671774162994),(828,3800452665933491003414),(829,138550679707702),(830,3547445),(831,76473708716143277469794416),(832,2150158270771006118234128973406212),(833,31435797993673398306619428),(834,74962293223237856001622136),(835,3481873),(836,1751958533056086060),(837,6247269392052798159050050571116550),(838,1396180759832092691),(841,3449113),(843,3514649),(844,3547417),(845,3318043),(846,3416349),(847,8892402629996791070865),(848,3514653),(849,3383583),(850,67102393539577835217404049),(851,3514655),(854,118485651263155735139483654),(855,154489169043541),(858,3481897),(860,3547433),(861,14942340130748496445506),(862,9076798001593970114583),(863,1783483730447679532),(864,1819512527466643500),(865,107598678058756988312379428),(866,130568490055422470280331314),(867,3252549),(868,277330607695589446404865884176),(869,107602773289988398068310052),(871,9076811516241478590614),(872,3121461),(875,262474420603587145679784525828),(876,15237542059880044871702),(880,3547447),(881,126457663250575),(883,3252551),(884,14462706768234515324934),(885,5030515475224470276356145624383541),(886,9224412492627606724791),(888,3481929),(889,2941257),(891,80273342496875),(892,14610298737421724516418),(893,1026900988382969956),(894,954843394345042004),(895,864771401797632064),(896,307042983687456031321362907180),(898,1134987379439861884),(900,66195625320336024197562508),(901,3416373),(903,3514709),(905,113260906021007),(907,5704810528),(908,1044961022799618212),(910,1080944183911415920),(912,963850593599782998),(914,819735405523927094),(915,6778691616),(916,126034501659974905216278596),(917,3481957),(918,136354743648361),(920,12618104422856248696854),(922,3481959),(925,108203399286036679835312166),(927,7261870196599025378302320429162534),(928,1026943868463816800),(930,1035908187637710950),(931,28789964822),(932,3481969),(933,1008886589873487968),(934,108203214782563847118569527),(935,810728206269186100),(936,657604719426961424),(938,6247269392052798159050050571173894),(941,9224227824150620070042),(945,1117012568181407864),(946,84931318958998741278539812),(947,3416445),(948,8560329705973257527462),(949,2535603292888878097688151082835997),(950,20871118870),(951,262470492037476332793527459884),(953,1121531562716569813),(958,125358553636981),(962,8707908163813708038276),(963,30239120162847),(969,116561924366473),(970,131951059542065),(974,47189743978921096183509525336506474513),(979,8707908163813708038341),(980,8052963399303364421297108204830724),(987,107598678058756989453492260),(995,1062977070778040532),(996,711649014467035166),(1003,153937534181383),(1007,53332018757661),(1009,7261870196598804012843447135625254),(1011,1477237858892283921),(1013,262463237744594295481530769412),(1015,262468981064678267941168398340),(1016,9187514495383337353363),(1018,12617969311018801217591),(1020,15384980920974782726197),(1022,180326685646928),(1023,12101573076292473651268),(1024,126034354072504369630814285),(1026,1139514621720789020),(1028,48384216432672),(1029,13134550211474074665013),(1031,1013423178742210624),(1033,56631627276341),(1038,9335183037310225391812),(1045,1400683261692928085),(1050,136354877857879),(1051,869296994543485073),(1058,131953610137654),(1063,1787965339640979460),(1070,869283245211238428),(1075,11363716822490753155077),(1077,74357498236005667501949062),(1079,1116998822607650870),(1080,189339731520952303316669742326832795769367251215114325),(1081,35062095778621275825766431),(1082,71335183677961894706446501),(1083,6937351642939786918200585581158422),(1084,1333127619088490534),(1085,8707908163813707849908),(1087,108203214755541699464314935),(1089,1116972980930379896),(1091,732948758679163683742513790980),(1097,1387164214929825821),(1105,14905446623357811671084),(1112,262470492369558261266127536146),(1118,74357498236005667501957255),(1123,16913006713),(1128,1783483730447704081),(1130,169328347848749),(1132,9335083949869669654692),(1136,12618036870511575359570),(1137,8560329707621518287023),(1138,3416421),(1139,1396180210076278806),(1140,1387155418501275701),(1141,3383639),(1142,13872496543862660726837),(1143,3383607),(1144,2547993),(1145,2793753),(1146,1139536056761974812),(1147,1261055730124251168),(1148,2810137),(1149,35666780062882019517136918),(1150,4353854987594686005270),(1151,12617996333166656643094),(1152,11437373172956055117855),(1153,186924762062933),(1154,1139516265283977244),(1155,981885336094474395),(1156,8744567407048492089396),(1157,8744711522236567945300),(1158,9335065911273112125473),(1159,9297884160865784561694),(1160,869299742987010207),(1162,9150310206077084893214),(1163,19608222563471558921442954922405847078),(1165,1013396785898700828),(1166,3416405),(1167,27918008352),(1168,4280113054993038876752),(1169,1387155418165714980),(1170,262470492037476332793191841836),(1171,138555109081185),(1172,1265576920259928114),(1173,2793781),(1174,287228688618555570705461035044),(1175,2924885),(1176,3837377679278167703605),(1177,26599504347346928864215076),(1178,139095402348572),(1179,3383655),(1180,9335137999664684245200),(1181,131956428709984),(1182,131954281226304),(1183,136355548954689),(1184,9150589481488032718968),(1185,123158188204128),(1186,2924841),(1187,6937351642940008283642415571984406),(1188,136904768807128),(1189,972895731307806868),(1190,1396151622304153638),(1191,1387155418031472676),(1192,2531625),(1193,9187541525228378857685),(1194,9076816018191838306482),(1196,1387172462475051061),(1197,139104060145851),(1198,108207347366689597001867360),(1199,76171182117838041390874820),(1200,1139514621721690274),(1201,1531272257522393141),(1202,1535784653444218948),(1203,6247269392052798159050050571051014),(1204,11437512784544503603238),(1205,15237433991633413062711),(1206,7221379653189542463486212681932868),(1207,1261056276255973398),(1208,105565196656692),(1209,12544308442111001927748),(1210,9335160511064878760114),(1211,1531272257522516021),(1212,1139540463332106397),(1213,1026926273861558336),(1215,1085498367650955437),(1216,136904768676053),(1217,11474298200596664598550),(1218,100067437764742),(1219,162734499340326),(1220,62870636653085369849487502),(1221,3514697),(1222,1265544482787663898),(1223,981897982156210240),(1224,22884843552),(1225,1085498367650144305),(1226,1531279404549447762),(1227,1531287650886656051),(1228,13909367497517993205796),(1229,9334921792243591536797),(1230,163283382566934),(1231,180875568611350),(1232,1477236209020878916),(1233,67102393593621030745907350),(1234,117658348167263),(1235,1026919676791791668),(1236,1026920776303419446),(1237,76168156365348616238719029),(1238,3246919721187780329503),(1239,19932053536),(1240,508955139626024992),(1241,2531609),(1242,20737359904),(1243,22079537184),(1244,287234733948715503540240957508),(1245,12138480066441876488260),(1246,436897546057981983),(1247,229254080667716),(1248,9335097462319832473764),(1249,1396172513494884383),(1250,8523404687681584226503),(1251,84931392655893696445202454),(1252,162735304605734),(1253,105563586043937),(1254,131953475952692),(1255,138551351017569),(1256,1950105371452784676),(1257,187472638378006),(1258,4280040988602571948054),(1259,5132068671074418705647828017258532),(1260,1261056277866610695),(1262,819741999438938135),(1263,131953475723316),(1264,131955757424726),(1265,131954281029696),(1266,9187586561774072807636),(1267,188023401275423),(1268,108203214782563847118676038),(1269,117661570228358),(1270,131953610170422),(1271,2150128559605231334346751075393563),(1272,1265575270522699812),(1273,116561118240852),(1274,138555109081201),(1275,136355548995704),(1276,1121523316177813670),(1277,74357239914028594649227462),(1278,9076811514592278274246),(1279,153937533706257),(1280,186925366042709),(1281,15237433991633413005350),(1282,102767107193252801845829684),(1283,1139542662220480540),(1284,1387175209375014948),(1285,33551491928950896100589612),(1286,1085497268072390852),(1287,18791800920),(1288,16912769137),(1289,23958585376),(1290,8892344075504450134176),(1291,8302007728900270194847),(1292,8892344072205848141984),(1293,131955623436372),(1294,131951999557662),(1295,131955757654102),(1296,59244006547491298290204724),(1297,75264524646616316440600673),(1298,71937838568131166416920721),(1299,9076843046387409543207),(1300,76473782548131927001776290),(1301,138552693170293),(1302,1139548160853319868),(1303,1139516821281816738),(1304,138552827387990),(1305,138552693170260),(1306,138550679904310),(1307,12101573076291869507601),(1309,136352327770232),(1310,68916815471344631917691028),(1311,463922444571959351),(1312,131953609678902),(1313,35062686087955079609499716),(1314,9076816013242291151026),(1315,1612345298226176038),(1316,1080969475564880037),(1317,1135039057157390385),(1318,1080980468465827889),(1319,138550545686580),(1320,1026940575633998021),(1321,1062976521021980836),(1322,9076870068535266418886),(1323,103367511472574634463518802),(1324,1080969473349386289),(1325,1130533264211607716),(1326,1135032458745126981),(1327,1531292598688981074),(1328,396352505027805215),(1329,89767096033440752204529702),(1330,11437512784544503578655),(1331,1085473625552068770),(1332,1535783004176695364),(1333,9150553421901131186296),(1334,153937534181431),(1335,16913399929),(1336,1026940575633997924),(1337,131406002446470),(1338,12618036865563303231510),(1339,108203214755541699262603271),(1340,869298644079050780),(1341,13872496542763149099091),(1342,3088665),(1343,36574359997418665274507286),(1344,107598678076773038438522948),(1345,108312969494662),(1346,12101532540046932475921),(1347,4464575992130976800823),(1348,1333122671084699653),(1349,154488363417638),(1350,468422742979674144),(1351,4564077015301645584507787325751447),(1352,999917878962077719),(1353,74356870862035935812698271),(1354,138552827191382),(1355,13134604256868827963460),(1356,11437512780695877238815),(1357,72845418376549429549342860),(1358,8892371093253319286929),(1359,959345893788844048),(1360,2271899778577775274351287710793772),(1361,1333122667527921671),(1362,74357830281905344559374511),(1363,981902380337037398),(1364,138553900974177),(1365,108203214755541699262988295),(1366,138551350796352),(1367,12544308437712955416644),(1368,1139547058992291960),(1369,16644571233),(1370,138553498476640),(1371,981897982155816976),(1372,138554572800097),(1373,277330607695589446404865826832),(1374,105565330874422),(1375,8301962686854803464244),(1376,2941239),(1377,3246906210388898218006),(1378,463926291654434864),(1379,3837319110489624805398),(1380,1080980465311711297),(1381,16107700321),(1382,981897982156128310),(1383,9076798001593969074199),(1384,131955623206996),(1385,138554572144737),(1386,16913399905),(1387,131956696973409),(1388,1396198901773951014),(1389,1080969475899793462),(1390,138555109081153),(1391,72845455265533977341075596),(1392,963857187447693335),(1393,131957436063918),(1394,421967749342159459622661963987299036446724),(1395,7674638256168252850309),(1396,1396151622304055327),(1397,1135026966690889852),(1398,107603142224867673168977988),(1399,15385971725539604209717),(1400,8892375604550803300525),(1401,1062977070912282788),(1402,124825944730198607066185750),(1403,1121526065091354820),(1404,9076770979996407218326),(1405,1085498367919128657),(1406,68010268423848631332905102),(1407,22817841237),(1408,1121527164602982497),(1409,1035947774888738918),(1410,4280068011849939591190),(1411,1387172460931538997),(1412,981897982156111924),(1413,3088695),(1414,1261056280014364703),(1415,3468384250459064819744),(1416,1693419988130267224),(1417,16107962433),(1418,1387177408264028196),(1419,25300762656),(1420,35062095778621275825758237),(1421,13909376486572957155350),(1422,130306356584580),(1423,1008926177124515936),(1424,1261056280014086173),(1425,557140121031335525053537443990),(1426,7121298999746992775313),(1427,1139543212245352635),(1428,8523368657784919343254),(1429,28790423584),(1430,8302034751047723122833),(1431,2924853),(1432,9335137996365947863216),(1433,1387172463682953266),(1434,9076770979996205965462),(1435,16644735065),(1436,11437512784544503603231),(1437,186923486978116),(1438,972894631594926228),(1439,9335097462319832539309),(1440,1387177408733831221),(1441,4464580488581496610866),(1442,116010960257179),(1443,136905372786904),(1444,136904701681880),(1445,549710667369995814319500083332),(1446,1396180759362314271),(1447,9076798002144061571207),(1448,396364601669197855),(1449,1121518367436087431),(1450,136904768684247),(1451,1387172460931506229),(1452,136904768757975),(1453,9335137996365948010660),(1454,70126147164364328817426564),(1455,74357129229057803783684231),(1456,1693419988264583256),(1457,1130525566757953671),(1458,1873563973359403096),(1459,238047958712351),(1460,864795044384989340),(1461,13872496542763149099063),(1462,117661972242521),(1463,32039855016569794759639046),(1464,7121262956101197283358),(1465,1396163717401862197),(1466,1540279456911474719),(1467,36574286156397525640847413),(1468,116561924366485),(1469,36574286156390378747715613),(1470,71335183677961896250147013),(1471,9076870068535266394151),(1472,1333122671084740656),(1473,9076870068535266394247),(1474,860288145685758111),(1475,11437512807084961751093),(1476,1008926177124515953),(1477,153937533722641),(1478,1333122671218974768),(1479,29058859030),(1480,8707908163813707776172),(1481,981897982155915292),(1482,100067236438167),(1483,869299743725289634),(1485,549705528586604144961552375943),(1486,123157382897716),(1487,4503148070659668846165739286274198),(1488,9187491977934352736390),(1489,107598678058756990325727277),(1490,131951999524894),(1491,262474420603564631530274086916),(1492,13134550211474074804277),(1493,3468384250458058268703),(1494,14610298722576773791788),(1495,72844901930781155439952032),(1496,74357830281905344559308966),(1497,1117016416471720056),(1498,614091105568188096418153734264),(1499,35062095787641120336830496),(1500,1261056280014282784),(1501,74961702855362755492569208),(1502,8892393607403165581487),(1503,103669373997104265484214340),(1504,257522057164262568514707554340),(1505,626467786025566783427304521860),(1506,463919145969926166),(1507,8560320698774942154901),(1508,123708883837075),(1509,9334903780586948034588),(1510,74962182511230070920511590),(1511,1544798997779505174),(1512,1265575820882534422),(1513,2150170653798582344832527269773318),(1514,623994323909329235074583462020),(1515,1914087022143340614),(1516,9335065910173600481313),(1517,136352327729265),(1518,138554573062240),(1519,131953475461172),(1520,1139534414608760884),(1523,11437733491712570310678),(1524,8892344070006422151300),(1525,74355690216367624021074070),(1526,396364601669099542),(1527,16107700349),(1528,126456051982423),(1529,138554572243009),(1530,15033958525),(1531,138553498501185),(1532,153937534001181),(1534,262472003526832778452882571270),(1535,1139547060267761784),(1536,136355548954721),(1537,1387199400644091954),(1538,3468384250459064819765),(1540,1013431976446263329),(1541,549703714459914880380212297878),(1542,334877398289169073948072713057441455423510),(1543,1121528814003601508),(1544,9187527987483609169974),(1545,609138741206458775317889073286),(1547,1261061227883446289),(1549,136902150111284),(1550,48384350789663),(1551,153938138169361),(1552,58337607564905675761123487),(1553,463924093772275765),(1554,4353854988144777797654),(1556,1121523316176773159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc23a9c12b062d 0x24c2489c0bb016a 0x7b44b349198a5e 0x1c6c1528a2f0cfa) (w 0x20442fe841903a6 0x22d45da87bb0172 0x2f1429385ef04be 0x230428c88cb069e)) (q (w 0x234c44083e51232 0x20bc3758c1d0fb6 0x3f420983fb08ce 0x290c05c80af17fa) (w 0x232c1a78bc50a4e 0x220446983fb0a32 0x20bc48c88c10bde 0x2c8a0e9c0fd07ca))) (q (q (w 0x1c3c481425f8986 0x1eec0f689670daa 0x234c15282d1145e 0x24c62f788111102) (w 0x21c445a825f17fd 0x309405480b91262 0x17f420983fb08ce 0x18f442482f50dd6)) (q (w 0x1f6c46983e51232 0x236c299882f183a 0x36a0e9c0fd03a6 0x97c34c88718152) (w 0x124448187630e22 0x119c25488b50902 0x30743ed841307f6 0x18f442482f503a6)))) (q (q (q (w 0x1bac60e87db1232 0x20bc2f788d307ca 0x14d41b641d381fa 0x17c20e9c1d306db) (w 0x23bc47584010b62 0x36c348868f123a 0x17c605d85fd07ca 0x21ba31ecb2714cd)) (q (w 0xdb407e81d30be2 0x4a6054812883a7 0x3f40e9836d10c1 0x74e2e78a2281fb) (w 0x1eca2f8c65301f9 0x1682375c8ad092a 0x75c2d449318b02 0x137c3d38af692af))) (q (q (w 0x21ec51647a78a7a 0x14f42b085c70b92 0x25f609e87ae90f7 0x13ba4edc0030311) (w 0x13ba4abcb9112ae 0x2792511cb9103ae 0x63c28749e58c16 0x24661f289189473)) (q (w 0x173c3128aa50391 0x240c09e89909647 0x246407e88f51733 0x2e45e94bb58bde) (w 0x17f41f2841f0832 0x17c45da4bd39162 0x1a645ec80de976b 0x17ac07e8a050e22))))) (q (q (q (q (w 0x17c45da8823104a 0x28b42e787c6940b 0x1ea3e3c53d0ac2 0x9c01080090776) (w 0x8cc0b784f50686 0x16842d489d703b2 0x125426984d516d2 0x104c4f284910902)) (q (w 0x158407e82ff07ca 0x18cc43d853d0c36 0xa142f783fb0f8e 0x49a119c0fd05fe) (w 0x76405487c1170a 0x16a45e28c1d0776 0x134c26a84cf0b42 0x104c1fd89e517c2))) (q (q (w 0xa143f0861b07ca 0x1e9c3e38233104e 0x28142b0853d10f6 0x8ce07e82ff07f6) (w 0x8cc2f8c5f11169 0x1d542bc84f8940b 0x145c29b83511196 0x5bc27984ef0656)) (q (w 0x24dc378842304aa 0x1c44383870d0cfa 0x17043dd82ad0802 0x173c21a84950bfa) (w 0x220446983e5145a 0x23042b080fd0bde 0x14dc57943519232 0x149c1a7854e89f3)))) (q (q (q (w 0x5d449b84f91196 0x275c383816f02e2 0x10042e0823f047a 0x234c1f284350c66) (w 0x158407e85ef1102 0x20bc1a889191182 0x8ce1198a050bfa 0x22fa1a8cb1301f9)) (q (w 0x50454644358ca2 0x1acc38a80348a9f 0x18ce0018c12806b 0x295a040c1550101) (w 0xa4c16d41558c02 0xb6e0d18bea8527 0x1c0b38bc301d9 0x275e1a180ec9233))) (q (q (w 0x12541a84a058006 0x295e35780de86a3 0x19442f78b990f71 0x3aa1a8c35101fa) (w 0xcac07640eb88da 0x2bce4b5868e88db 0x8cc07e835117bd 0xd460b882568467)) (q (w 0xfe216dc60f05b5 0xa8c04ac09508f6 0x202a23dc24b0dda 0x178c5b5480b8a3a) (w 0x2f630280bc96d7 0x2a925abc5e316ad 0xc7c3f74aa58c1e 0x73e0e787008fdf)))))) (q (q (q (q (q (w 0x2e32380c5ed10cd 0x117c18c48678a4a 0x2e362978ba88633 0x2e1a5b0c5e316c1) (w 0x18ac5104b878c06 0x1d36301874c9443 0x2482273c5eb09cd 0x110458749218bd6)) (q (w 0x26662f78998961f 0x22c2166c6010599 0x17a43b548b1863a 0x6760ce87e28ed7) (w 0x2f123f1c441176d 0x18140604b998892 0x676301819c8183 0x2e625bdc44b16f5))) (q (q (w 0x25244204b998176 0x26544708c0f04fe 0x1a44347891d11d6 0xf94254814501be) (w 0x2ea413f883c9753 0x3f420983fb08ca 0x1a6448680de9753 0x243641f89950e22)) (q (w 0x15843e3826109f1 0x290a486c3fb121a 0x290e41f89a90bd6 0x4f45dac32b1011) (w 0x125413087a309ea 0x290c2b087c70a7a 0x2434420834f0a4e 0xf941fd8ba904fe)))) (q (q (q (w 0x63c166490d81fa 0x243413f8a40859b 0x27e4462490d81fa 0x100c1a488b11176) (w 0x2f447387f5031e 0x23bc475899504d2 0x1a4434784b1123a 0x2ec5368b99184a)) (q (w 0x3f41f2890d05c6 0x149c46448b18bfa 0x22c411948c58a66 0x24360a080de9163) (w 0x8ca458c4411161 0x174c13d42338882 0x12f45dd4a418b8e 0x2e6632988b49487))) (q (q (w 0x7222f8c8b10be1 0x25845918b8508f6 0x137c30782db167e 0x232c29b82db848a) (w 0x2ede09e846a9753 0x1c4434c8bbb81be 0x17c407e83e5132a 0x2a45d44bc39162)) (q (w 0xfec209841d02aa 0xdba5d4c81107ca 0xd3c29380e917a6 0x14dc06282da81d3) (w 0x3a446584f9030e 0x23ac3788ba90962 0x2d4434786950fb6 0x234c1fd84131776))))) (q (q (q (q (w 0x8cc07e88111102 0x15842f888490bfa 0x24fc4588bc31182 0x2e7a074c8b101fa) (w 0x2c3a119cb850d4a 0x3f432988b5176e 0x1f8a16dc8b101d2 0x23ac473868d17a6)) (q (w 0x12c447b868f11de 0x234c16d8bb70176 0x3a417185fd1102 0x3a62f888b101fa) (w 0x36216dcac109f9 0x1b6434745f1827a 0x1b660ba825a8d4b 0x722074c44101d1))) (q (q (w 0x170428347e38b02 0x22c605d8605122e 0xbf247bc6510dfd 0xac418441fb83f6) (w 0x245e29288ac8563 0x3a421f864d01f9 0x137c43a84f881d3 0x10fe00987c881fb)) (q (w 0x1eaa3e4c52f1049 0x126c3d74875892a 0x23ea560c48d127f 0x2bba47dc3ed015e) (w 0x1dcc4594aef8e16 0x1192587c8db112a 0x2d465a3856112a6 0x15845a887730f4d)))) (q (q (q (w 0x272a3d3c5390c0e 0xa0441c4b518936 0x121419e8684973f 0x15842768a230b46) (w 0x712342c4df0a6e 0x1a44347870b11d6 0x2ea624688b4838b 0x1bf25dbc065145d)) (q (w 0x1c006879f0936 0x8f412d4bbb8022 0x14b457741a18342 0x19f435c81a09787) (w 0x130c03381268343 0x1204248858c978b 0x121424b876297a7 0xf345eb869497b3))) (q (q (w 0x125c5c94bd7921a 0x123443a4be3890a 0xa9c15986c097cb 0x1c0419a86c297d7) (w 0x17b4599417d82fa 0x16bc1f683368d87 0x7e425482e7083a 0x1814137819704ce)) (q (w 0x23ac5b983378476 0x1a44347870b11de 0x1c0622288d30176 0x14cc1b7800308d9) (w 0x14341a483b313d6 0x14e43d389f9161e 0x11b630388ab09be 0x1e92587c2310b4d))))))) (q (q (q (q (q (q (w 0x4c191414b8296 0xd0419e8381001e 0x1ab633386ac9667 0x3025fdc12b01b9) (w 0x4ec3bf40c182e2 0x301e34780dc97fb 0x99c0fc823b0181 0x277605d89dc8183)) (q (w 0x303e24284971611 0x3056013802100f5 0x3066174819112d1 0x95203dc06300f5) (w 0x1c2c361495192a2 0x18d41898bbc984b 0x192c6004313945e 0x8ec0cc84e89803))) (q (q (w 0x309436d44e98176 0x1692615c23b184f 0x2c6c4764c2d8756 0x2c6e11d85250332) (w 0x2bee31a8afb0999 0x1c2c475865f04b1 0x4fc06c86910d1e 0x49a32fc23b0176)) (q (w 0x160403685a50756 0xa1a617cbd90c6a 0x30ce1338c3184a2 0x107447f85af04b1) (w 0x1a44347870b11d6 0x30de05a896f186b 0x1c7c28b82cd0419 0xc4c57d85a3075e)))) (q (q (q (w 0x28bc5ec86350b02 0xb3640882bf14ce 0x25bc34788eb13cd 0x1f6c24d87bb016a) (w 0x9e410643139196 0xb340368581185e 0x299c51782f517b2 0x362166c811057e)) (q (w 0x16bc470471f986a 0x1a3c38588eb12ce 0x238609f80df0d22 0xb443dd813f0599) (w 0x279e1e584cc859b 0x307c57dc6990e46 0x126c3dd813f185f 0xbd416680c30f2e))) (q (q (w 0x232c61988490626 0xb362548c01088a 0x12a42fe8c370fb5 0xc4e16887bb054a) (w 0x1b543cb8697183d 0x5dc0d18255144a 0x1a1432f88c11092 0x3f2512c57f04a2)) (q (w 0xc4a07ec5610a6e 0x28bc3dd8a67144a 0x17f415282d1057e 0x712189c4a91022) (w 0x230459085ed02ee 0x7161288685016a 0x15ec3a184230375 0xe9c2dd863f03ea))))) (q (q (q (q (w 0x1dd408b841b083a 0x39438586a708fa 0x45436d86df0dc2 0x8ec17580bf1202) (w 0x126c0e287ba822b 0x36208bc4a90fb6 0x1e5a0ddc0bb0e02 0x212417a80c3185e)) (q (w 0x126c3dd813f0376 0x12a41668313022e 0x2acc3258c01088a 0x6ee09f84e8822f) (w 0xbac05f89831201 0x12a40998114838b 0x1b844758946822b 0x17dc30a87610eae))) (q (q (w 0xb3620784f283eb 0x301a189c1990a05 0x12ac1d3c2eb12d6 0x2d424d87bb0266) (w 0x111455987db10de 0x4ce08b864b105e 0x37434c87230999 0x1e5a207c0bb077e)) (q (w 0x244406180dd15f6 0x4fc40885a50ad2 0xd2451c83868957 0x18dc210868f0b3a) (w 0x299c3cb8625182e 0x15f420784ab0462 0x212405d8a3f1196 0x2f64254813f04fa)))) (q (q (q (w 0x4cc6008ab30596 0x2044417849b0f76 0x45e22281170c96 0x1eca099c65f0f35) (w 0x4cc05f86790cbe 0x2d409c871e8267 0x4ce5f881330f86 0x1c7c06c85b71251)) (q (w 0x12ae33e86c2881f 0x4563d888bb0229 0x6ec3cd81390625 0x26cc36144e98c0a) (w 0xe9a2cec96f0af7 0x37232fc0bb0272 0x1e6c2bdc13f0af6 0x8ec20989a50cbe))) (q (q (w 0x4543e8465f8176 0x126c30284e90cbe 0x23ac47f41158b16 0x2c8405a868f0b3a) (w 0x167614087a289d3 0xa043e144e989d2 0x13a620989a509d2 0x13a432fc281107d)) (q (w 0x28b208ac49b022a 0x4cc27682a50b9e 0x186c14087a70816 0x158429e887b0936) (w 0x45620989a5022a 0x62c39585550d95 0x95c2bf86d30b46 0x17b41528a2f061e)))))) (q (q (q (q (q (w 0x204c3d841338a76 0x1eca0ddc6050376 0x1d9212bc8b90af6 0x2a7c0c58c1709b2) (w 0x24445f180c30afa 0x14ec31585550ad2 0x2f8a274c52f0f3e 0x4cc274863703a6)) (q (w 0x5dc2bd879f0a5e 0x25aa099c53b0bda 0x1c2c47788eb066e 0x3640e9c6910d1e) (w 0x22ec3d884a9027e 0x2ec0dd82570266 0x952099c49b0476 0x7bc36441bb936a))) (q (q (w 0x23540da89e7047a 0x1c2c35a87230d86 0x2a3434886950d32 0x12a4297825781be) (w 0xa040bb813f1086 0x167432f82ff0b16 0x22099c49b0266 0x6242d485a3075a)) (q (w 0x173c51682cf061e 0x186c20584ed09ea 0x14f443d8485092e 0x4cc08a42cf8ac2) (w 0x2d41d34115859e 0x45c22281391836 0x28bc06141338952 0x279c287877f0afe)))) (q (q (q (w 0xe1c39182df031e 0xd24347869912d6 0x1e8409f842101ba 0x28fc413853b0936) (w 0x1f0460d87e10176 0x111408a84a90266 0x194c42b4115822e 0xcde32988588267)) (q (w 0xe1e29e887b0c35 0x4541d3c2670509 0x291c1b0898689d3 0x1c2c472817c8af7) (w 0x37c5f586910cde 0x1e944e588e111f6 0x216c28e85ed0c02 0x15ec0ca819b109a))) (q (q (w 0x111432984a90936 0x12a44e5840e8a3b 0xc0d5827b0152 0x2da40ef82930312) (w 0x173c2eb8a2d054a 0x186c20584ed09ea 0x4cc2b0853d0936 0x182c22284f70a3a)) (q (w 0x45408b84e9157a 0x147615681ba89d3 0x2d44297817704ad 0x4cc32984a910b6) (w 0x104c27483370f4e 0x4542c58117088a 0x13b208ac11512e2 0x267c1b841338816))))) (q (q (q (q (w 0x2d1c2b0895284af 0x9bc2df82da866f 0x2f9c28842db8a0e 0x12a40e98a6c89d3) (w 0x141e46781d38176 0x217c2838281108d 0x2c4c08b84450c9e 0x4544ef84c9022a)) (q (w 0x3741808ac2822b 0x22c42e182da8603 0x141e141804a85b7 0x193c283828310bd) (w 0x45608a81170ca6 0x185208bc6530095 0x9543858759088e 0x1e322bdc5e3054a))) (q (q (w 0xbd434c80c313fe 0x2dec30a87cf0ec2 0x1ebc2bd82870896 0x1d042f181770936) (w 0x45441188b51156 0x9522bdc48d0bfa 0x70430a459d965e 0x16941df8447069e)) (q (w 0x121424b8b1f0b02 0xc3c51788ad122e 0x178c3fd856101fa 0xbd43a941c19046) (w 0xa1c5bd87cf01be 0x14d430a87610d32 0x17f40e0863d088e 0x178c24d87af0ff6)))) (q (q (q (w 0x16920e0c823116a 0x299c5de4287876e 0x70215fc2bf145e 0x70608a857b091a) (w 0x70408a89431169 0x18e454341c1891a 0x15ee41e88ad12ba 0x1f3c3c689110185)) (q (w 0x175e3fd812d0276 0x9f441e80bb01ba 0x1a64165849b0f5e 0x215422586150ec2) (w 0x1d0445585df0c9a 0x37231cc5f7022a 0xf543c686798276 0x15ec05d857d0b4a))) (q (q (w 0x8b42b4827d107a 0x1d5c34c89370c72 0x2c7c22586150ec2 0x126c3d78485092e) (w 0x22ac2ef87410bee 0x22d40e0864d10aa 0xd3c12b457b822a 0x2ec29b83bf115a)) (q (w 0x160441e85a30b4a 0x1fec2eb81c904fa 0x125c58f82cd0306 0x14d42e785d30c46) (w 0x28b431e8b27088e 0x126c3d787fb0596 0xf543c644478ac2 0x15ec22389428baf)))))))) (q (q (q (q (q (q (q (w 0x7060e08115116a 0x2fc25b82eb03e9 0x70624681c0817f 0x7d62428497163d) (w 0xb6a0e2c4b70389 0x24ec45a42db8176 0xb6a0e0c1c1022a 0xd3c16d44478332)) (q (w 0x193449e42db8332 0x23e04780f68af7 0x29231cc6491019 0x12340e046858112) (w 0x1a9e140883c8383 0x1b2e4b5868f1619 0x5dc380c9f114d9 0x208c38fc5ed0476))) (q (q (w 0x22ac22485070e57 0x4540e088550d4e 0xcbc3b7826c8e83 0x1fd44d085c307d6) (w 0x15f42a8850f0692 0x23ac35a86f10a76 0x1a3c34a88ad11de 0xc0406e818f0332)) (q (w 0xe7c457886d0382 0x45405d84490c0a 0x126c3d781f5027a 0x5dc28e4551822a) (w 0x9fc4114743827a 0x154441e84490e86 0x1ebc45581c10e82 0x1caa2a8c1150936)))) (q (q (q (w 0x70422488ab0506 0x4540e086a7022a 0x1d0658988548e57 0x154608a85510e56) (w 0xb3e42a8507059d 0x4f427a816f0a39 0x21ec30d84390816 0xb3c29e85611046)) (q (w 0x2d1a283c49b0f5e 0xc040cc88ad12a6 0x20f4224813d0176 0x126c3d7850704fe) (w 0x7042a882cf0ac2 0x11b445642cf822a 0x1bc4137818f0332 0x104c347869511de))) (q (q (w 0x8ec302861301d2 0x112405d8a6d1046 0x154427081c10d4e 0x18042234301822a) (w 0x7041418300888f 0xb3c589811510aa 0x664615826e859f 0x11b629782ce8603)) (q (w 0x14cc45683371165 0x45423688ab0a4e 0x215a08ac2cf0382 0x123408a41c18ca2) (w 0xb3e1a78446822b 0x22342978443111e 0x2d1a19bc11501d2 0xcdc5cf444388ca))))) (q (q (q (q (w 0x192c44b84130886 0x2b4407481151116 0x27cc07481151116 0xcde07481151116) (w 0x135a223c27d103d 0x119c5e983d10986 0xcdc05f87cb02a2 0x225c5b6852b0efa)) (q (w 0x454074888d0826 0x225c5bd8be4817f 0x952236c0e9022a 0x54417a8317054a) (w 0x6e4107846d0f96 0x1d8433e86b902ee 0x45444b85f70c2a 0x2fc41c844701d2))) (q (q (w 0xcdc446877d0a56 0x3a444b841316da 0x193442840bf822a 0x3a444b80bf08db) (w 0x192444a40bf822a 0x3a444b80bf0a0f 0x15a42d240bf822a 0xb3e22482ce8aa3)) (q (w 0x454074871f1119 0xa0c40f471f8892 0x1c7e08a80e90e3e 0x99c395c2510509) (w 0x223429782ce8ea7 0x1b2a3b2c0e9022a 0x21da3cfc2e3096e 0x143c47788eb0692)))) (q (q (q (w 0x2b0c06e818f0d1e 0x2f4a3d3c0bb0c0a 0x4f443a486f8afa 0x2d1c43784390f4e) (w 0x22543b2888f0a76 0x1c7c428865105c6 0xcdc08a80e9017e 0x45405f8b9f0e3f)) (q (w 0x12dc5d5476581d2 0x21443a18be490df 0x223419b84490eca 0x225219bc0e9022a) (w 0x9fc40f47658ca2 0x45438f8839066e 0x214205fc0bf01d2 0x149c16743378ca2))) (q (q (w 0x104c221888f0e3f 0x14f44f2883901d2 0x192c44b80bf0826 0x2b4407481151116) (w 0x110e07481151116 0x104c5b685f705b5 0x2f4a16dc1150a6a 0xbd406d80a904be)) (q (w 0x1d843e5869902a2 0x110c2f18b6116f6 0x14d42098b6d0bee 0x119c223811501d2) (w 0x146444782db1072 0x2fc20984950f56 0x3a408a88970886 0x45407488970a0e)))))) (q (q (q (q (q (w 0x3a408a889708da 0x2f4c1e882be85b7 0xafe3f985610f8e 0xafc44a8533059d) (w 0x3a405f844305b6 0xddc1a14447822a 0x814001858701da 0x181c4fc850b10d6)) (q (w 0x23a076c4df0a72 0x49409383e30542 0x133c1d983b5181a 0x110c240849517a6) (w 0x10e426f85390c0e 0x8ec05f82db1692 0x23e0748115103e 0x124457b81850685))) (q (q (w 0x23c488856d1382 0xd240e287cb02a2 0x10e440f80bb01da 0x14e426f8b490506) (w 0x1fcc1338447111e 0x2fc22182db057e 0x3a45cf811501d2 0x1f2a047c2db022a)) (q (w 0x10e426a812510de 0x21ec14982950c36 0x223c4b081c9069e 0x15f40ff83bb076e) (w 0xf442d485a103b2 0x14f43e3849517a6 0x110c05f87f30ac2 0x3a4047885105b6)))) (q (q (q (w 0x23c4288765022a 0x1eca047c0e9022a 0x79400d40bf827e 0x8a40e440ed80fe) (w 0xc7418f8418822b 0x7664028bca838b 0x8a61a4841709d1 0xf7c1c8838d09d9)) (q (w 0xafe1a7836e8527 0x49216dc44b1771 0x8840dc431d876a 0xe46177875a863f) (w 0xd060c3834109e5 0xcc434185c31781 0x2a021efc1770a5e 0x4c37b4417925e))) (q (q (w 0x10b2221c00f0012 0x2242223c3ef08ba 0x235c457846d891a 0x13a6320864b08aa) (w 0x235c457845308d9 0xa0442d86470ca6 0x24d2236c4e911a6 0x233c29e88bb0e86)) (q (w 0x186c414885b0ca2 0x1324230827f0502 0x216a274c46d0c22 0x22bc32986838502) (w 0x191c34144e989d2 0x1852274c4e911ae 0x2edc06146f7962e 0x1e4426082f5024e))))) (q (q (q (q (w 0x1ed4096813b0faa 0x36c09580a9092a 0x2d843b0869901be 0x233c403827d1052) (w 0x192446b885b115e 0x17cc320864d0c96 0x11b623684e911a6 0x2a5a274c0cf1789)) (q (w 0x15f452a475b8662 0x210c23688a08f23 0x20164ac840088db 0x15722cfc1910b3d) (w 0x16fc20c43898712 0xd8a1d1c3a50746 0xe962188433098e 0x143428580410351))) (q (q (w 0x964368862c8833 0x2d322aec2b70bd2 0x179c30e46d18bfe 0x5d4199892c8c3b) (w 0x21d632888a490df 0x229243bc0b314fd 0x193442948b18c92 0x2386047888891ab)) (q (w 0x262c06e8acf06e1 0x23ee3b0875f0d32 0x176a47fc13b0ded 0x1bda480c16b02da) (w 0x1e8409689178be6 0x14d437b49298f82 0x207c0748820925b 0x24d611089b0925f)))) (q (q (q (w 0x6e249ec48d0fe5 0x7be0bb898703de 0x1e243e582f51789 0x4ac09d812d0152) (w 0x2f945e986f701b6 0x178c30a87610d32 0x207c2f9845b0a6a 0x251c1408896928f)) (q (w 0x2cda4a3c48d04fa 0xcc4540495387f6 0x25761d985a492b3 0x11544c1c281114d) (w 0x17cc5b0499f81d2 0x3a441086970ebe 0x22741188b30934b 0x145c298852d114a))) (q (q (w 0xc3c4ad88369383 0x9f44d280de861f 0x3a414088a7133e 0x265c33b495b928e) (w 0x24741878317054a 0x17bc3fb86150eb2 0x3a409d878b0256 0x27041ee88a4861f)) (q (w 0x229c2f9830f0a62 0x1e2c3e682f50502 0x12543d6813b025a 0x3a413e8821133e) (w 0x2272187c95b128e 0x14c429688a50ac2 0x22742b088b08a5b 0x9f441087591786))))))) (q (q (q (q (q (q (w 0x251c074830f0aaa 0x20844cf852d02be 0xc3c4a380e904fa 0xc3e4a380e91306) (w 0x2dbc49282131545 0xf9c12c82a7065a 0x108c20085c307d2 0x1a54385891d0d6a)) (q (w 0x4ec06f88090d22 0x12545ff87bb073e 0x9f441785ef1102 0x99c4a380e908da) (w 0x1982109c2810f2e 0x2fac0c981b7042a 0x1fbc12c86bb0eee 0x1ad420085c307ce))) (q (q (w 0xccc196870b123a 0x37c40486910d2a 0xbd427441938bde 0x64c09687db042b) (w 0x12545ff87bb073e 0x84c0ac827d105e 0x11b417f862b0992 0x2204133894701d2)) (q (w 0xa044a9830f0502 0x14cc33f4193928e 0x251c1fd85271196 0x64c39682810326) (w 0x8543e841938502 0x4ac09d812d0f1e 0x17843d885f30dee 0x24743ac8b108427)))) (q (q (q (w 0x269a10ac5e107fe 0x8562f0821516ee 0x9f422a85350426 0x12540c9830f128e) (w 0x29c413e82148427 0x115424084910426 0x84e0c98535128e 0x33c09d8bc50efd)) (q (w 0x24a437b815105ea 0x2f843d085f30a6a 0x64c22a85e1061e 0x8564a3827d092a) (w 0x24743ae8a7b0801 0x13a62f086b30d6a 0x4b409a88370ef1 0x9ec00089010496))) (q (q (w 0x6dc0c780311482 0x1a6413386f701b6 0xc5c10786150ec2 0xf8c1f48677054a) (w 0x5d44b184010b86 0x18543ac8999123a 0x115427485e10be6 0x18545c7876089d3)) (q (w 0x178405485f30a5b 0x11542f089168a63 0x1f4a330c9470326 0x2e5c53b856d14a6) (w 0xbd413387bf0002 0x2e4c1cf8b6e8003 0x1984000812d0162 0x21419585bf07ce))))) (q (q (q (q (w 0x5d44b183ff0802 0x266448e893702de 0x185429687590eae 0x120429884e90be6) (w 0xc3c308826708da 0x12440c984550bc2 0x251c0748213092a 0x4ac48b4001842a)) (q (w 0x178422a85350002 0x1632000c9470326 0x1452042caa701d2 0x64e306842d0baa) (w 0xd8a109cb0b12d1 0x2cb210ac3a9001e 0x1304069430f897e 0x145617589c289d3))) (q (q (w 0x207a274c4e90865 0x1bda298c5e10bc6 0x115430a466188aa 0x19fe00180d28cef) (w 0x1392396c08f124d 0x11642ac417b82f6 0x137c29c850a89cb 0xad41a845598c0e)) (q (w 0x17342ec842c86a3 0xc94193842c8b9b 0x76e22881da8ebb 0x1bfa3bbc6470dfd) (w 0x3a441c47798c9a 0x14e427849179076 0x23c32388989253 0x5524a3c28110a2)))) (q (q (q (w 0xdca4adc3eb0962 0x260e40f89a70f92 0x265e1ef85bf1329 0x267e0b4816d0a21) (w 0xe021b5c53d06d5 0x443bb49a58906 0x20523bbc00d000e 0x158427c49c1811e)) (q (w 0x269624989a493cb 0x5b40b4800d0195 0x3400387788197 0x158427949e78022) (w 0x13fa4f8c16d02ce 0x67e301819f06a6 0x18524f9c3e90801 0xea41b145258a4a))) (q (q (w 0x28e63258882944b 0x1c660b681670e31 0xc64480837d0c51 0x28fe1f781c70c12) (w 0x265a520c6530dfd 0x24ac491499788a6 0x2842495c177132e 0x1c9449586fd091a)) (q (w 0x1bec14182810e9e 0x1fec00680070022 0x12ec3144a478c9e 0xfbc48081c7147e) (w 0x1c8449e89018c12 0x1d14392851f059e 0xfec2318b490502 0x1c523864f0ff6)))))) (q (q (q (q (q (w 0xe02167c011001a 0x24f624084bf0922 0x289451fc151142d 0x294e218842d01a6) (w 0xa34056819d15c9 0x9bc4e488e90846 0x1ae433e8937170e 0x100438887070dc2)) (q (w 0xf8c24a886f002a 0x185c0cc893d14a6 0x180c11d85ef0c32 0x1c943a789190e42) (w 0x5b4000828301d2 0x193c3fd88070fda 0x291c3a284530a3e 0x1fcc008800d000e))) (q (q (w 0x2e820b6ca11059e 0x27e45a480cb06b2 0x291c0b686070a72 0x193c3fd8169001a) (w 0x34003801111ee 0xa3605480d682db 0x2a42e084c102c5 0x220c2c5863882c7)) (q (w 0x34008800702da 0xb3e1758a6482db 0x185e245847f0701 0x18e627984910685) (w 0x184406782f504f5 0x1fb606782328e9f 0x201e30484610859 0x161a47bc6491105)))) (q (q (q (w 0x816288850b040a 0x1c1248cc45f0821 0x2c7c000893d8c86 0xdec328898f0c9e) (w 0x28460b6837906fe 0x13a6403846109d1 0x18240b68327064a 0xdfc1bd8b891422)) (q (w 0x23de47b816d06f2 0x23dc553808f1279 0x5b41bf837906f6 0x29b44798994927b) (w 0x2d3a508c43d07ca 0x23c56e4a478976 0x23c46f4a5390c2 0x299629988da94ab))) (q (q (w 0x187253dc5d50315 0x1edc1fe461d856e 0xff62f5891d11ca 0x16aa3dbc3590f21) (w 0x75e0de81d703c6 0x1c0228ec13d0a39 0xabc0dd47018476 0xebc03c42af828a)) (q (w 0x13b203cc1530106 0xfbc48c43af8ac6 0xb401489189503 0x122c10a402987de) (w 0x2cca48cc4d708fe 0x1714219846f0762 0x10b21d8c60d07de 0x18342858a87876e))))) (q (q (q (q (w 0xecc1db842e952f 0xf601e886a953f 0x224cec99d130d 0x27ea243c499090e) (w 0x1bda4fdc60d06b2 0x116c4764aa388b6 0x2b9615b8254959f 0xcea57dc5350371)) (q (w 0x12ec1b4433b870a 0x24a626f892886d3 0x1daa586c45701b9 0xafa2dec5bd0b86) (w 0x289c20d42bf8892 0x106e05d88eb1406 0x20c2513c6471031 0x23bc56c4b11811e))) (q (q (w 0x2b661a486b1085e 0x206258bc4891611 0x2c444104b2197be 0x2cbe1ed8ade965b) (w 0x17ac28d841715fd 0x15542b08909134e 0x162220bc82d1062 0x31c3ae451b96d2)) (q (w 0x28822e2c5c5019a 0x264459d8aff0656 0x242609f84571062 0x146a4c8c4571321) (w 0x168c2d48c1b075a 0x2a3435a820f035a 0x13d406f816f0d2a 0xcac4d387c70a7a)))) (q (q (q (w 0x149c20b89911676 0x20c42c5890909ee 0x1e841fd813f08ae 0xc052441793be) (w 0x2cd43f88363147a 0xfbc22f86090866 0x33c0ad80228a37 0x205c60d8685003a)) (q (w 0x6641da877f1502 0x13f41b183cb0656 0xfc512837106de 0x145c22b84c90692) (w 0x209426d85fb16aa 0x1bc43478937104e 0x146c0548b0d0d2a 0x277c5a38387090a))) (q (q (w 0x207c22f87a1027e 0x20c45888821082e 0x34c140897082b7 0x4723f8c0050006) (w 0x131c60746858d0a 0x56c21686850fe2 0x2d1c1c384850a36 0x207c22f83ef13be)) (q (w 0x20843048831082e 0x126c226415b9622 0x138c4a281b6870f 0x155426c820f031e) (w 0x16840c585a70a1e 0x127458b44178a76 0xefc4c1444d8afa 0x1ca41a486ef082e))))))))) (q (q (q (q (q (q (q (q (w 0x13644bc85551372 0x1f244d3818b0bd6 0x1f1c226881f104a 0x7641c3849b0a76) (w 0x194c40c815b01f2 0x277a20bc9df1062 0x20c40ad82d10f8e 0x25c40ad88310936)) (q (w 0x1ca44c981b6889b 0x1f2637a86ef0d72 0x2a141df8b0f0efd 0x1f2440f89a71306) (w 0x66429385130ae6 0x144e412881f134e 0x25644c183c10b29 0x23944c581b7155e))) (q (q (w 0x1ccc39b86b9123a 0x18640cc85130e72 0x56c1c3881b1836 0x277c20b88270a4e) (w 0x207c2f589a71062 0x2084226882508be 0x144e32988191622 0x149c27e86f31341)) (q (w 0x26fc377459589b6 0x1f023e4c3870de7 0x138c488872f16ce 0x138e3f085550ad2) (w 0x16942e88a871611 0xc5c27186370912 0xefc3bf81530462 0xd243e48983150a)))) (q (q (q (w 0x6644d385eb0b2a 0x126c24e8c1b103e 0x144c329881903b2 0x113441284db13be) (w 0x105c41385fb0a4e 0x18240ad80f9070e 0x54e4188b111042 0x1f020adca1917c1)) (q (w 0x99c14281510a06 0xf5c58441d98256 0x2f84418438787a2 0x14fc280815a882f) (w 0x24bc30484610c36 0x20c41fd8453134e 0x54c41184e109ee 0x56c246881e82b7))) (q (q (w 0x56e41881531046 0x208a226c12d0a05 0x24d220bc153082e 0x12543bf87a10276) (w 0x6640ec8417061e 0x186c29e882d1836 0x2094596860908c2 0x20c40a9882302b6)) (q (w 0x118430d853d1642 0x56c4128b2d0c12 0x207c22981531046 0x54c4118831091a) (w 0x1e841878bfc82b7 0x2024095849517c2 0x123440f8453134e 0x23c41084611692))))) (q (q (q (q (w 0x54c411815b104e 0x124c55f41539062 0x14f4412415b9432 0x7660a985e50c36) (w 0x35a20bca2702a5 0x28fc3e0812d0166 0x138e3048369070e 0x4ec3e0865b0efd)) (q (w 0x2a406b812b025a 0x55c0ad44e389c6 0x1406175887282b7 0x1f0440f812d08a6) (w 0xe1c5848a3f0916 0xe1e50c815b0f42 0xd241df845306e1 0x11fc40384d7103e))) (q (q (w 0x7641c384bb07ea 0x145441341d98c12 0x7640a887c1168e 0x1a54378868f11de) (w 0x306c0ad87a109c6 0x190c0a9415b882e 0x7640ad882c83b3 0x1184304861b0a2e)) (q (w 0x209c38f8c1a82b7 0x1b3a0adc15b1042 0x54a1c3c611019e 0xaf418b44178c8a) (w 0x144e04a82a089c7 0x208228ac2410b3d 0x65c352465b8892 0x16d42e189d9016e)))) (q (q (q (w 0x1cbe29e861a8b6b 0x261220bc417105d 0x106285850d0082 0x56c3bfc461168d) (w 0x273441784171046 0x20ba3d0c82f02a6 0x29b20ecc82d03b2 0x29b23e0ca0111e6)) (q (w 0x1f0460d46af8d5e 0x196c29d8773103e 0x181c3d0882103b2 0x54c20b882302b6) (w 0x28bc31e415b905e 0x3bc08441d9844e 0x10c423c85da882f 0x176a046c089011a))) (q (q (w 0x104423983b10122 0x137c30683ef011a 0x24630687b6811b 0xec659985631419) (w 0x10da10ac215085d 0x48a239c0cf0c22 0x2dba23cc0cf0292 0x289a31ec353069a)) (q (w 0xfbc216415b82b6 0xc6232dc60908be 0x20ba25dc37d0976 0x19407647a18c9a) (w 0x2c92076c225029a 0x14dc04847b78462 0x1f060a387ec8123 0x2ca202bc1e500ad)))))) (q (q (q (q (q (w 0x8c434f41e586be 0x54c309815a8d3f 0xc84044832482b7 0x20ba3e4c65b16a6) (w 0x161a3f0c15b173a 0xe5c1a147ed8412 0x155c4b64027804e 0xe5e472891d0662)) (q (w 0x47a1d1c3a10745 0x92c077827b0e26 0x2ac05886688fe3 0x19ce13c86728157) (w 0x68c183820904f5 0x29cc3b442098c1e 0x206e1fb800b09be 0x9842788b1d09dd))) (q (q (w 0x174400284df08f6 0x14321f9c3f707e6 0x183c1f982751036 0x3244f5427589be) (w 0x143413d83b30193 0x176c14e800b0ed2 0x183c26f824504ea 0x2741318bc687e7)) (q (w 0x9d415083f30ce6 0x11da13ac4df0c1e 0x9f413f82a194de 0x60c59f84ef0aca) (w 0x4426f81a30392 0x15943f643f384ea 0x9ec0e4826309de 0x4412280890412)))) (q (q (q (w 0x14343b483b304ea 0x11de30784df07e6 0x60c27781e704c9 0x724064820883cf) (w 0x14341d9847703ce 0x4413a83f30ed2 0x91426f860f0016 0x7241fc8a448193)) (q (w 0x2f1c2b2837d04ca 0xc0c384ef13d6 0x161c2b0878484eb 0x143401f835d0412) (w 0x91430781a70ed2 0x3a4390435d89be 0xd76064835d0dfa 0x59c0b689e51019))) (q (q (w 0x11de320888287e7 0xfcc40a447b8e0a 0x160c4f5876887e7 0x9944b081a3060e) (w 0xd740018187178e 0x7221aec24509be 0x79c132856f0586 0x13c42778bc7067e)) (q (w 0x69c192818704ea 0x1434285830702d2 0x32412284df0c1e 0x60c5e381e682d3) (w 0xfe20f3c24509be 0x9ec14e85db08e2 0x183c0d38769007e 0x9d6064824509be))))) (q (q (q (q (w 0x19ce382827f08ed 0x7241ae80c904ea 0x11c4004427583ce 0x15bc14b857d0bb6) (w 0x13bc5e3833f04ca 0x72413a818709e2 0x5a412284df0c1e 0x27aa13ac1e706ba)) (q (w 0x160c1048769007e 0x91426f82750346 0x1904408416982d2 0x5a413ac3f304fe) (w 0x2ccc1d7800e82d3 0x9ec14e85db07e2 0x91428489eb007e 0x137c5528af10392))) (q (q (w 0x15f430781690196 0x69c0c3847a84f7 0x13c42048322853b 0x158413f829c86bb) (w 0x9ec28881a706ba 0x5a406584df0192 0xd7454184ed0c1e 0x137c13d8511034e)) (q (w 0x183c0b480cb0192 0xc940c3835c84f7 0x137c286850b034e 0x183c0b480cb0192) (w 0xebe49e871c853b 0xa7a1f8c35d030e 0x69c3b4803f0412 0x32412284df07e2)))) (q (q (q (w 0xa7430781690196 0x826322874a82d3 0x5a614e827b02d1 0x61c0c18b230ce5) (w 0x176c064835d07e2 0x137c122816907de 0x22f213ac2750c1e 0x15ba13dc60f06be)) (q (w 0x13bc00482c30afa 0xac541833f04ca 0x19ca015c4df0646 0x61c47b871d0ac2) (w 0x255401584f109da 0x267c0d181e70392 0x91430785110a16 0x5a413d82750192))) (q (q (w 0x18c42b7402b89be 0x7242ed81a31762 0x994004895507ea 0x13c42778bc7067e) (w 0x183c0f38325030e 0x9ec13a80c9048a 0x5a4015835909be 0x59c38c8b5c8057)) (q (w 0x9ec13a802b000e 0x2032015c4df02d2 0x9f42bd40c982da 0xac29b853911b6) (w 0x5b61fa897482d3 0x2020f3c57b17b5 0x9f40f3408187b2 0x5a401585370a72))))))) (q (q (q (q (q (q (w 0x3c425e8afc8057 0x60c16a826482d3 0x112422d88a683cf 0x18a41be858684eb) (w 0xcfe43c88a4853b 0x23621aec1370f35 0x1e5452c43f18306 0x14d453243f3836e)) (q (w 0x225c07488a688f7 0x18c60ac830e8a13 0xb6e3b0869905b5 0x19ce23f848b0ec5) (w 0x322092c0ef0249 0x12345e9471993e2 0x7d624681f48e3b 0x2f121c3c4c1070d))) (q (q (w 0x17ac3ad4769829e 0x1e1629b87908eb7 0x2a4a3c8c3f5148d 0x14ac0ed47958c22) (w 0x14962fa852483b7 0xd4233bc5e10ced 0xd6454b43518bd2 0x171630685c48f37)) (q (w 0x36a15fc527057d 0xbd423c480d88a6 0x8ce0a3823288f3 0xe8a40dc6031635) (w 0x149c0d643a38c02 0xff619883fc835b 0x153a0e2c1c50f51 0x17b40be454f843a)))) (q (q (q (w 0x19862f0866082fb 0x1aba31cc48d0c71 0x4bc3ce46af8882 0x8a620a8228825f) (w 0xe4220ac4411055 0x3ce31382bd01e6 0xeba1c8c5bd0c39 0xf4453845bd8012)) (q (w 0x3a4446479d87ae 0xdb442947a9913a 0x962411c86110a2 0x28b2412c5e9056e) (w 0x2d62413c56114b6 0xe3c50b482b8a7a 0x21e632c8832905b 0x1b5245ec65110b1))) (q (q (w 0x6644e447478e8e 0x2d2446e8a4b119a 0x11840bb88c31056 0x23ce1c784d691b3) (w 0x1fd247bcbd110e5 0x8a6475841b0452 0x1ef220dc4cb0fb9 0x11243654909891e)) (q (w 0x2d1c5f942e185c2 0x24be5a388dc8d97 0x1ef249ac52f1701 0x1b2c466493d8926) (w 0x4f449e8aea928b 0x1f7406e84bd0986 0x11244b582e10d1e 0xb8625282e30176))))) (q (q (q (q (w 0x251225ec13d0f79 0x69417e493d8e3e 0x21ac01e89f900c6 0x4ac0a083490f32) (w 0x1a5c23e80dd0fea 0x181c05d82ff04ce 0x2e6a17ec53909be 0x237406e8bb10256)) (q (w 0x27ac38d86510d32 0x14341a483b30fea 0x1b7c134818f13f2 0x104c26f853905fa) (w 0x2ec17182ff04ce 0xbf63cf87dd0c0e 0x233417e8a111185 0x118c44c871f07ca))) (q (q (w 0xb86170893d0872 0x24ca17ec48b15d5 0xbf223ec3df0b82 0x2cc20d471b88fe) (w 0x12ec575441b8152 0x23745a3848b1432 0xb84454479f88c6 0x196a3cfc6510f3e)) (q (w 0x1cd427e834909a2 0x66426d82690dba 0x2d1c29e88cd1186 0x2604328851711ba) (w 0xb8445483ef0836 0x1e7c23185ff05c6 0x1e7e23f8aea8837 0x4ac21780a91585)))) (q (q (q (w 0xd243ee8a170982 0xdcc2ca8a61077e 0x145c4618a5d0332 0x2d1c5ac882b119a) (w 0xb8c2ff846108a6 0x106c44c82e11152 0x106e4c5865111ba 0xb8445484610d95)) (q (w 0x9ac0b187dc8b2b 0x66429389c304d2 0x1b7c39b8595119a 0x11842ff82e30836) (w 0x8520b1c2e11152 0x243c2608a3f105a 0x2a405983690fba 0xbf210ac8630992))) (q (q (w 0x236444c86310976 0x1ad434b81ad101a 0x85413786dd0dbe 0x118414188310476) (w 0x218c38f88a90c12 0x66430184f702c6 0xb861418152842b 0x6ca17ec4490e01)) (q (w 0x13042e28a3f08fe 0xbf445486d10fba 0x23bc35a81b91496 0x2d1c36186cd0da6) (w 0x24ac0bb85ed1132 0xb84461823b0a5e 0x58c43188151692 0x8a220dc215119a)))))) (q (q (q (q (q (w 0x1054347853909be 0x24ac2f7880d1186 0xf9405d86070476 0x118c454889905c2) (w 0x233420d843908c2 0x58e0b18863042a 0x212c0a9c27f02a5 0x23e4406421582c6)) (q (w 0xafa114c3e514ea 0x2dba20ac3e51376 0x80420dc4b1096a 0x105411480b9015e) (w 0x235c46685ef0403 0x226423088a90872 0x204575459588c6 0xfc28681690cd6))) (q (q (w 0x2e8401b81a70076 0x58c425860b040a 0x8542ca84df0a72 0x158c4ab403788c2) (w 0xdc1ee848315d6 0x165426f853904a2 0x9e41194037842a 0x182c2be897f0a1a)) (q (w 0xd0a01dc3d30986 0x19c01d895f182a 0x1f7401b837707a6 0x4f409b87990f7a) (w 0x58c42588150282 0x165426f853908c6 0x212a01bc12b042a 0xdc52b403b8cca)))) (q (q (q (w 0x22a421c81630076 0x226410a85ef08c2 0x5dc23e403788c6 0x85401b88c314ba) (w 0x118c454889907ca 0x274201bc43908c2 0x265c1ef87110b82 0x206229803f82ee)) (q (w 0x230c0b1884b02a6 0x20c43a1890882a7 0x226433288c304fe 0x5a60b1884b02a6) (w 0x146c44980a90e8d 0x123c41888c30f7a 0x23745a3827f0976 0x22a41c387dd026e))) (q (q (w 0x226433281690892 0x58c425803702a6 0x58c42586650ca2 0x212c328866482a7) (w 0x27ac102416982c6 0x5a439788dc842b 0x212c305803702a6 0x193c45b403782c6)) (q (w 0xdb446f4153806e 0x2fdc0b4c03702c7 0x2f521efc42b0467 0x81443583770006) (w 0x12a445b442b89be 0x10ec4188c0502d2 0x58c1ef8169116e 0x5a4140884a82d3))))) (q (q (q (q (w 0x58e119886302c6 0x1852119c5af15e9 0x23ac3af841d0b5e 0xe6e1cd807e87bf) (w 0x10041f383e916dd 0x4f4404441d87fe 0x12543d6443b8662 0x114c06f813d08fb)) (q (w 0x204410802f1136 0x191c454869909c2 0x12ee4df87588953 0xcc4254871107fd) (w 0xa0c45344a988a6 0x1d6413e883b093e 0x12a44298aff123a 0x12a6040882108a6))) (q (q (w 0x7a60f4839d0ae1 0x265208ac22f0229 0x10bc1f1834914d2 0x24c2ed439d8862) (w 0x14d41b84093812a 0x146e0008a4e812b 0x7aa2b8c15b0f41 0x146c4174595804e)) (q (w 0x2e742b8881902b6 0x36a28dc15b105e 0x171620e8571816e 0x1d843ac8699123a) (w 0x2f841cf85350c2a 0x205c3f085f91052 0x14c440f845b0a36 0x20bc527815b105e)))) (q (q (q (w 0x1234527451b82b6 0x1f840ad882f0a36 0x146e09a8a7e82b7 0x2a9a298c3b50dc5) (w 0x28c2332c4910902 0x226a365c89b091a 0x116436546e38c96 0x56a22cc4551112)) (q (w 0x84c5b542bb8576 0x1b2e24688888427 0xa945ab870b16c9 0x1c06000883b0bc6) (w 0x14d444f81990425 0x123418b851905be 0x441d87f703b2 0x12ac3b047018e02))) (q (q (w 0x8ec380889d093e 0x227224fc0011076 0x1234254c8890952 0x16941db84d68957) (w 0x188c248808507a2 0x15840ec8a2d08ce 0x56c165848d0956 0x214c44d88a9093e)) (q (w 0x17cc326864b0c82 0x184c3fb84591162 0x178422a850088b3 0x11640a887cd0256) (w 0x1b8c36580011076 0x86402381d488ab 0x23942ad8ba302e6 0x75622a8a30808f)))))))) (q (q (q (q (q (q (w 0xb2c0ad421991aa 0x1d7c47386148597 0x17e4347869711de 0x2bc222cc63b08ab) (w 0x1a3a24fc4df0a6e 0x112c06e8a7f0466 0x1b2e22c80dc8467 0x29c2371c64710ad)) (q (w 0x492380c4c7098a 0x8ae41b822b1222 0x58a121c2430a29 0x226228ac0e90c8a) (w 0x56a39bc8a902c6 0x126c55447a18506 0x1fd6047884a8fc3 0x205e11d8c27170d))) (q (q (w 0x244417b85650b55 0x166c51145ab8616 0x20944d989fe9033 0x2086304872e903f) (w 0x1b42414c4411609 0x226a417c68f11de 0x180c18048318c8a 0x157c50443018476)) (q (w 0x2b405b86e10cfa 0x84c40d876105ce 0x84e0cc85f911da 0xee609183b9023d) (w 0x2213ec27d02b5 0x190439b481b8926 0x2356514815a9163 0x14dc2b081d90b51)))) (q (q (q (w 0x239e3258ab491b3 0x227247cc08f1135 0xf40f24909811e 0x161c20c403d86be) (w 0x20ea49ec1bd1257 0x25165a4845f011e 0x70c0b6c24f02d9 0x21ac4e2829f159a)) (q (w 0x137c4eb80050006 0x6f45c84959922e 0x25641bb856b0b0e 0x181c141851909be) (w 0x14e426f818b0992 0x2b6a0c5cb49128a 0x62e4a2818b0a32 0x20f42318461122d))) (q (q (w 0x169a0c5cb490316 0x191c41940418082 0x25660c5884b128b 0x1dac56684830f45) (w 0x1042aa83990afa 0x10e426f84d312ae 0x25b60168be88ed7 0x2564141876b1835)) (q (w 0x212c29c86070c3e 0x118441d83e50316 0x2d2441e84631072 0x13bc0c38b908ed7) (w 0xddc4af856f0686 0x142c0de81a513d6 0x69626f84190a1a 0x68243cc28310f1))))) (q (q (q (q (w 0x1c4448e85b7006a 0xcac0b784031266 0xd61f284ed09de 0x8451b80830f01) (w 0xd0c378832b03ba 0xe64386895f0ade 0x56c01a89030446 0x212c41c85e71086)) (q (w 0x134c43c88470a66 0x10e426f84f709aa 0x1dac423883b1096 0x2d2441e846308c2) (w 0x161a01ac5390316 0xd0c1bb838d0b52 0x288c5c8802d037a 0x62c33d402d89da))) (q (q (w 0x14644f14035806a 0x218c047827108be 0x2d2401a82810c8a 0x15bc5c840838ca6) (w 0x68613c8a9e8317 0x3f601580fd0f8d 0x6241bb80030429 0x2bdc494895f03c6)) (q (w 0x77629c84df0c0e 0x8565a4846117b9 0x14cc03e8bd70f19 0x2154445829308a6) (w 0xc1c10584811166 0xfd437681c911c6 0x137c2b580090c46 0xa401282810192)))) (q (q (q (w 0x2bdc0f18189003e 0xd2429c89290056 0x153a014c21506b2 0x22cc42a878d0a66) (w 0x1f40d0843908c2 0x29241028ae30776 0xa4288850b0346 0x940f18189003e)) (q (w 0x181c57b892902de 0x14e4140802b09be 0x1fe418280de803f 0x9637a86ef0d32) (w 0x63c4e489bf0d65 0x941b783490a22 0x2154445821f0a66 0x10e4230845f1166))) (q (q (w 0x2d2429c84df0c0e 0xac0ad801f0656 0x7e01a80830502 0xfe431482730bb5) (w 0xd0c0c58005037e 0x2e840ee837706fa 0x69c285802b08c6 0x137c30385390a1a)) (q (w 0x22da012cb4917ba 0x9cc26e4029806e 0x6fc002829d07f2 0xddc1be818b17aa) (w 0x181c28882050346 0x118c015853909be 0x2e441ca818a80fb 0x77403e829f037a)))))) (q (q (q (q (q (w 0x2f74015853909be 0x20c00f8b49004a 0x30a41b74025806a 0x154c35986ef067e) (w 0x226a03ec8a50a66 0xab423e418b81d2 0x1f6444832b00fa 0x24a40b7851d08f9)) (q (w 0x214c44d846300fa 0x2d2421c8025011e 0xa04015815b003e 0x3f200fc0350106) (w 0x137c2b08b470266 0x191c42a40258a72 0xa4140846300fb 0x307442940fd804a))) (q (q (w 0x4ce32388510f8a 0x203c267831d0f09 0xe443d2814b01de 0x56c428885307ca) (w 0x2e14323810b0872 0x72403e84610266 0x24a42aa856502ce 0xa04015860715ee)) (q (w 0xa426f8539154a 0x4ce07e8439004a 0x52e277896d12ad 0x686313847109b9) (w 0x128c37682970211 0x144c26a81a107f2 0x2de41a1824b000a 0x52c2b285630392)))) (q (q (q (w 0x181c23080270196 0x137c29c8aa50056 0x3f4099807d004a 0x2d2401280290502) (w 0x7e0418035003e 0x20f2012c6591095 0x2bba01ac02f091a 0x37c54686910b26)) (q (w 0x20f43d18457027e 0x56c24681770936 0x211c294808f006a 0x27b4425801f107e) (w 0x1ff42df8590806b 0x247447286f10806 0x4f406f86910d2a 0x17ac29484950f46))) (q (q (w 0x306c419883f08a6 0x20f4012883f0102 0x306c419815b005e 0x211c41f89a90102) (w 0x9601a8839003e 0x155c2f5852904a5 0x3a432c81628107 0x11040418c1b1066)) (q (w 0x94074816307ca 0x7c41f80351072 0x3340f24025908e 0x20e32c8856806b) (w 0x32e44e80811111 0x56c19b80810381 0x215c040885081fb 0x7c13f80fc8213))))) (q (q (q (q (w 0x190c01b80250002 0x3f63218037091a 0x22fc040848d1129 0x191c42f413382b6) (w 0x9fc09980370502 0x3f6012801f01fa 0x22cc099c2811595 0x1ec20a5c0fd004a)) (q (w 0x20446141a18102 0x6fe327814a834f 0x56a0e0c9b50d85 0x23c45b41dd805e) (w 0xa043288854840b 0x9407e814b037e 0x8bc0338988804b 0x52e323802881fb))) (q (q (w 0x20444541bf811e 0x6fc44d8981042b 0x9429d828110aa 0x87e00f88ab107a) (w 0x87c125c27f02b5 0x120c40d421f907a 0x9ce4a3888884a7 0x227213cc6470211)) (q (w 0x2040ad42978102 0x20fc4a2829d8506 0x245c01b8839003e 0x181c012853b0ee6) (w 0x9429d8b59043e 0x9e40ad4305843e 0x14ec3b9828104fe 0x9e600f8607004a)))) (q (w 0x56c183c08f0195 0xc7413c8036863b 0x181c3b9801f16b2 0xc14012853b04fe) (w 0x21f843e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103321989303),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,102762974708232082422013957),(13,515044718053547161499015979150),(15,136904701681718),(17,7674566192526900969608),(18,136905305677878),(19,14228693133),(20,138555176222816),(21,127008962437301),(22,591806673962089733298031329445),(23,125356473065558),(26,8523368657784919023751),(27,138555177050236),(29,1135044003617046582),(30,4990047236500344324700459672977543),(31,55531243479093),(32,609139345890734017866203005110),(35,8458074324795254058363747674857489),(37,9335174030108285902912),(43,918838238302544004),(46,571695147764778931615472001036682401071121),(47,8892371100950437871782),(48,55531243479072),(60,62569032400989367489888392),(61,62870046294216368882516103),(62,123158188236896),(64,6778691637),(65,1026926276546273380),(66,9335034403677772824780),(67,15384953880132746133523),(70,4685803661178187157829537433280644),(71,2072663),(72,1085494519158989007),(73,619044376919488645341228990619),(74,1477247204137238598),(75,968373436358566035),(85,1787965338030366724),(94,1396163717401862163),(95,1035913683048079393),(96,51509734987502575441508606129532452868),(97,8892199942722308792465),(98,9150409306713055330424),(100,1966243),(101,1026938377012428853),(104,9150553435095270719608),(113,389300641935207681905832873525591345864708),(116,16979255381),(117,10404391531424638009371),(118,515044718680813029445344657553),(121,66195809909387146512580765),(126,596749970715904510441353879697),(130,4888600521324470866560491344502919),(132,1026937276158443573),(138,1085469776657268881),(139,9335174030108285902945),(141,15302434948),(142,8412688192243149996164),(146,67102393593621030745907342),(148,8191210140077751648279),(151,5760466794301891623963565037428753),(153,136905305284705),(165,138555175993409),(169,138555176222833),(170,12618036868861905264722),(173,1474612),(174,1026938368556441637),(175,1693419987324829749),(176,5111776354931606614421562975297691),(177,138546787311701),(178,8892344075504450019473),(180,1134975281657454647),(182,5132058764535590474860924780314770),(189,881448370804924729788666847237),(190,13135468946347813937157),(191,89471284018450945624293380),(196,98967590576260),(197,1139533865389129813),(198,9335137999114659471492),(201,71939609662750368669941926),(206,108210298305266000844955695),(207,13208364209916567019527),(208,1026906482652127260),(210,41875671934270506810973523433720807606),(211,1135032458745126965),(212,100067236438150),(213,126455515504774),(214,162734633574436),(215,9335174030108284944436),(216,30831298194880434066735108),(217,1013429776952729733),(221,396349756114501664),(223,136895640821825),(224,454911944433221664),(226,983027758704023977209119293444),(228,102266259734690),(231,37480832969660160073408558),(233,3911146641174630424629),(234,117660697174102),(235,1085495068981567653),(236,9335137994714264248482),(237,1477247205009694790),(238,125350835830836),(242,8523368657784918950023),(243,9335083925129450070164),(244,138554371768461),(247,1333122671084740655),(250,139102516789344),(251,126941269622481847775969294),(252,1491011),(253,549703412597462412191520178318),(256,35062759942487018461372469),(258,123153624596567),(259,549707643026093256057979797638),(260,1008886589873487997),(265,299613529878668500674864930869),(266,1008922871542317109),(268,14362288214),(269,1783487581959700529),(271,136904700592182),(273,138554573168781),(276,463919145969950742),(277,4503172830366779974592985813885070),(281,36574359943369972120813590),(282,15237474524030059560982),(289,32038969437731422795522052),(293,16711606324),(294,959367336615452819),(295,837769598330101906),(297,123708883837061),(298,169328817643556),(299,3837319128083958333462),(302,139104060145843),(303,68010047279112320812572822),(308,1396149973036613654),(312,1121513960731312182),(313,1121513969188003924),(314,16644751449),(317,8560329705974398378119),(318,12953509940),(323,8892393615649570152624),(326,18791718944),(327,11437512783995016241190),(329,72544109497576526230200526),(331,1026938368556703797),(333,981889732597473426),(334,136902150496341),(335,131957435981998),(336,138555110064320),(343,4612122915974116974628),(344,96716463925149484414402589),(349,869298643609600052),(350,869298643609600157),(351,180326819881028),(354,1139514621251829917),(355,8560320698774472663204),(357,139101174472756),(358,584376917884760118676226982052),(359,1396180759362289695),(365,1697923585811079200),(366,1135011022027219100),(368,136902150684724),(382,522465389222207524),(384,463926290647785494),(387,1139536064413335605),(391,8302007728900203085969),(393,463919143822032927),(396,9187514498681872752846),(399,1333127619088252945),(400,1121518367436087446),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(413,11953940565911451246596),(416,8707894651364685815941),(417,116561924366468),(418,13208337187768711561271),(419,125358554259588),(424,1387177408264028205),(427,12027736550504854511622),(430,711654507393851420),(432,2941225),(433,126457663250566),(434,126458200121478),(436,9076811514592278274198),(437,75264524633102766765932676),(438,8120885333),(442,15053020595190753755202),(444,923326993851793540),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,1013428127954034847),(452,13429734148748914237484),(453,15385147562957692182545),(456,37782916756040584928862237),(459,1032479775976023695467471372373),(461,7674768869354546274446),(462,4990022473165680667870224917897284),(465,886468435123296014099766976591),(466,609136020532996765649718132870),(467,12886376503),(471,131951194325124),(472,72846304058987637320040653),(476,7637807818416556556438),(483,138553766912117),(484,522465940991524886),(495,8681893885409724608926462415396886),(496,170427993604127),(504,9335083949869669720237),(505,10921553461109404270630),(508,981902380739747986),(510,15385052987366256058404),(511,186922882998340),(514,7932955736241568268438),(515,1842030525603495980),(516,8560320698775009263749),(519,28413003779746914973777942),(522,4280108544246585925700),(523,56826413324834500674486412),(524,74357719601440902302056622),(525,32040039493021579400593414),(526,102762974789298525183787014),(528,3468384250458057998358),(529,169328347815965),(533,5111776359163658860515331640180918),(535,999917878962077846),(538,131956696973377),(541,454911946580828189),(543,65894058146376852752597022),(545,119860593524843),(547,9076811516241478590662),(550,396347006328758301),(554,84931503408416281153953814),(556,84931503408420131189481494),(565,1139547060267057180),(566,7181353014),(569,8191322758108935544991),(571,1116972980930379901),(572,67103315957858958371430554),(573,16644964457),(579,117111814070405),(591,1085494519158710445),(592,1008928926306238620),(595,262472608284849956897687650308),(596,125358688600150),(597,1139536065151549526),(598,7859209291242790887558),(605,207263848112196),(606,1134992876326363169),(613,9187491976835109216406),(622,9224493560170953719986),(625,58337681351883070110957725),(626,136353669718105),(627,13134550210374361849861),(628,5050929125818604741797487737716870),(636,1085497268072390820),(640,4280040988600760008735),(641,396347006328766495),(643,131955623403604),(644,1139547059529613432),(647,1071984270166769830),(650,6510272597),(652,1139543212379906260),(653,299617157098853705928696578065),(654,396352504893571101),(658,1693419988130259032),(662,4464643554372395663382),(664,15436669071),(673,15790957927529259532376),(677,20737359894),(678,277331515939669825596911108140),(680,9335137999663073198253),(684,1121527164602982598),(686,4612235516959112183837),(687,6287809440369762425722977250328582),(696,153937533919239),(701,16107700345),(706,131957436235950),(707,131957436039342),(708,131407076245678),(710,981901280825409620),(711,2271892347914856037619194541916176),(714,71334445664062866655125668),(718,196266852524068),(719,262463237744594294381683556356),(725,596757225119624645330263621791),(730,396362400632406023),(734,8855419053362740609158),(738,841883855801553666018967666743),(742,999917878962077875),(747,8892339564757392293904),(760,1261056278537674774),(779,123709354000547),(782,37782178872765186451062813),(792,8302007728900203356305),(793,609138741206458775317889073285),(796,76473265985276660791148676),(798,32040334654437557770166290),(813,1121518367436087494),(815,1121521664493649974),(816,545000433077887008),(817,1751936540138848260),(818,1139534415145844822),(819,1769950938648330244),(820,1787965337157812228),(821,131957436039345),(822,15237379927543069720595),(823,1823994134176776196),(824,1842008532686258180),(825,1117016416941883512),(826,8191075032088595030158),(827,1693419988264484949),(828,1261056276121698321),(830,3547445),(831,819742003734659205),(832,2150158270771006118234128973406212),(833,136901479456832),(834,564565947767651425617968291972),(835,3481873),(836,1751958533056086060),(837,6247269392052798159050050571116550),(838,1396180759832092691),(841,3449113),(843,3514649),(844,3547417),(845,3318043),(846,3416349),(847,8892402629996791210129),(848,3514653),(849,3383583),(850,10367601624420723245078),(851,1121519465470361654),(854,6003850765039109418190511309635588),(855,63777513578551),(858,3481897),(860,3547433),(861,14942340130748496445506),(862,9076798001593970114583),(863,1783483730447679532),(864,1819512527466643500),(865,169331569106994),(866,130568490055422470280331314),(867,3252549),(868,277330607695589446404865884176),(869,36573843394000210924666902),(871,9076811516241478590614),(872,170427993727007),(875,262474420603587145679784525828),(876,1387172460461703173),(880,3547447),(881,125357211492452),(883,3252551),(884,14462706768234515324934),(885,1139537156407820316),(888,3481929),(889,180875569045572),(891,4464643554372395663392),(892,14610298737421724516418),(893,1026900988382969956),(894,954843394345042004),(895,864771401797632064),(896,8412719718539650654308),(898,1134987379439861884),(900,66195625320336024197562508),(901,3416373),(903,3514709),(905,113260906021007),(907,5704810528),(908,139103590449315),(909,1135030815451365500),(910,139103322095700),(911,6912925751),(912,963850593599782998),(914,819735405523927094),(915,6778691616),(916,126034501659974905216278596),(917,12886392885),(918,136347495702615),(919,1121531563320582360),(920,12618104422856248696854),(922,3481959),(923,138552828133500),(925,108203399286036679835312166),(927,7261870196599025378302320429162534),(928,131956429291616),(929,454911945238552605),(930,1035908187637710950),(931,20736901142),(932,3481969),(933,1008886589873487968),(934,13208364209916567142455),(935,7932969247040450379935),(936,657604719426961424),(937,12885352501),(938,6247269392052798159050050571173894),(941,1603340298196131925),(942,609133602681357510002217107588),(945,1117012568181407864),(946,131955623100481),(947,3416445),(948,8301967182756440096913),(950,20871118870),(951,262470492037476332793527459884),(953,1121531562716569813),(955,12886237309),(956,864771401797632121),(958,125358553636981),(959,1121528813870391511),(962,9076883578784258318534),(963,30239120162847),(968,9076811514592278274183),(969,116561924366473),(970,7932955736241568268447),(973,70126220951342823417462991),(974,8892357587952733921380),(975,9298172440177586831484),(976,16711688244),(979,589329584920170785998054547488),(980,1139536064413335652),(987,8892199942722308776081),(992,549710363957796167558068674705),(995,9335174030110769184956),(996,75263823593770421912248452),(1003,153937534181383),(1007,53332018757661),(1008,1035945022820499553),(1009,8892407117650882560162),(1011,1477237858892283921),(1013,262463237744594295481530769412),(1014,131957436039359),(1015,32039670540121858879045636),(1016,40877939517238254298639882952757133456),(1018,100063880339510),(1022,180326685646928),(1023,12101573076292473651268),(1024,126034354072504369630814285),(1026,102770058384058825925165109),(1027,9187491980683735875782),(1028,48384216432672),(1029,1603338098971279413),(1030,18791178262),(1031,1013423178742210624),(1033,56631627276341),(1035,463926291117563957),(1036,72846599220409663741132977),(1038,9335183037310225391812),(1039,4612082364335010324497),(1040,1121528813736100055),(1041,1117010369560707136),(1042,1387177408264028189),(1043,9335137994714465665188),(1044,522469239660650518),(1045,1121528813736173783),(1046,8302007728900068868255),(1047,154485075124255),(1048,123159664631894),(1050,136354877857879),(1051,869296994543485073),(1058,131953610137654),(1063,1787965339640979460),(1070,869283245211238428),(1075,1333132017067810864),(1077,74357498236005667501949062),(1079,35062095778632270807973893),(1080,18791719000),(1081,35062095778621275825766431),(1082,131955757334593),(1083,299617157098853705930307272735),(1085,9335174033410109513908),(1087,108203214755541699464314935),(1089,1116972980930379896),(1091,732948758679163683742513790980),(1097,1387164214929825821),(1105,14905446623357811671084),(1112,138552828133497),(1118,126456723021926),(1122,16108011625),(1123,16913006713),(1128,1783483730447704081),(1130,76473782548131926531915828),(1132,76473450461726245268234402),(1136,139102583947348),(1138,3416421),(1139,16913268857),(1140,1387155418501275701),(1141,3383639),(1142,13872496543862660726837),(1143,3383607),(1144,2547993),(1145,1013431976446238880),(1146,1139536056761974812),(1147,695748901582640982281389596694),(1148,139103255052384),(1149,7647077554179324191300080666017824),(1150,4353854987594686005270),(1151,36574359997418665274482705),(1152,76171514150221969146683555),(1154,1139516265283977244),(1155,981885336094474395),(1156,139103523487844),(1157,8744711522236567945300),(1158,153937534001169),(1159,9297884160865784561694),(1160,869299742987010207),(1161,7121262956101197553687),(1162,9150310206077084893214),(1163,1139528367697477686),(1164,69521536662592225671700640),(1165,1013396785898700828),(1166,3416405),(1167,27918008352),(1168,468429892422901840),(1169,1387155418165714980),(1170,262470492037476332793191841836),(1171,138555109081185),(1172,1121523316177797284),(1173,609139043437913678974645878958),(1174,545000433883217952),(1175,9298280536464918806640),(1176,8892393620597372477615),(1178,162734499340336),(1179,3383655),(1180,9335137999664684245200),(1181,131956428709984),(1182,609139043437913678974645878957),(1183,1139533865322020892),(1184,9150589481488032718968),(1185,123158188204128),(1186,105565331103798),(1188,136904768807128),(1189,972895731307806868),(1190,1396151622304153638),(1191,1387155418031472676),(1192,163281503690788),(1193,16643727445),(1194,9076816018191838306482),(1197,1540287703517167703),(1198,8892393607403165769904),(1200,1139514621721690274),(1201,1531272257522393141),(1202,1535784653444218948),(1203,6247269392052798159050050571051014),(1204,11437512784544503603238),(1205,15237433991633413062711),(1207,1261056276255973398),(1209,12544308442111001927748),(1211,1531272257522516021),(1212,1139540463332106397),(1213,1026926273861558336),(1214,1008892084880941089),(1216,136904768676053),(1219,162734499340326),(1220,62870636653085369849487502),(1221,3514697),(1222,1265544482787663898),(1223,981897982156210240),(1226,1531279404549447762),(1228,1697905443734986788),(1229,9334921792243591536797),(1230,3726638648796146565142),(1233,67102393593621030745907350),(1234,123708883886237),(1236,1026920776303419446),(1237,76168156365348616238719029),(1238,3246919721187780329503),(1239,19932053536),(1240,508955139626024992),(1242,20737359904),(1243,22079537184),(1246,436897546057981983),(1248,10939760727),(1249,1396172513494884383),(1250,8523404687681584226503),(1251,84931392655893696445202454),(1252,162735304605734),(1253,105563586043937),(1255,138551351017569),(1257,187472638378006),(1258,4280040988602571948054),(1259,626467786025566783427774414980),(1261,98967590576263),(1262,100066162040855),(1264,131955757424726),(1267,12886237305),(1268,108203214782563847118676038),(1270,131953610170422),(1271,2150128559605231334346751075393563),(1273,1531287650886656019),(1274,138555109081201),(1275,136355548995704),(1276,1121523316177813670),(1277,8523409190731657134287),(1278,9076811514592278274246),(1279,153937533706257),(1280,186925366042709),(1281,15237433991633413005350),(1282,626467786025566783427774414983),(1283,1139542662220480540),(1285,33551491928950896100589612),(1286,1085497268072390852),(1287,18791800920),(1288,55531176370231),(1289,23958585376),(1290,8892344075504450134176),(1291,8302007728900270194847),(1292,8892344072205848141984),(1293,131955623436372),(1294,131951999557662),(1295,131955757654102),(1298,126457864577158),(1301,138552693170293),(1302,1139548160853319868),(1303,1139516821281816738),(1305,138552693170260),(1306,138550679904310),(1307,12101573076291869507601),(1308,1116972980930379873),(1309,136352327770232),(1311,8302007728900270465183),(1312,864771401797632097),(1313,9150598493085333971064),(1318,1080980468465827889),(1320,1026940575633998021),(1321,136352327729239),(1322,136347764326487),(1325,1130533264211607716),(1326,1135032458745126981),(1327,1531292598688981074),(1328,396352505027805215),(1329,89767096033440752204529702),(1331,1085473625552068770),(1333,9150553421901131186296),(1334,153937534181431),(1335,16913399929),(1336,1026940575633997924),(1339,108203214755541699262603271),(1340,869298644079050780),(1341,9187550532977523581025),(1342,3088665),(1344,1121514519011033236),(1345,108312969494662),(1348,1333122671084699653),(1349,154488363417638),(1350,468422742979674144),(1351,4564077015301645584507787325751447),(1352,999917878962077719),(1354,138552827191382),(1356,11437512780695877238815),(1357,72845418376549429549342860),(1358,8892371093253319286929),(1359,1076479072627450006),(1360,2271899778577775274351287710793772),(1361,545000433883349024),(1362,8892375605650314944687),(1363,981902380337037398),(1364,138553900974177),(1365,108203214755541699262988295),(1366,138551350796352),(1368,1139547058992291960),(1369,16644571233),(1371,981897982155816976),(1372,138554572800097),(1373,277330607695589446404865826832),(1374,105565330874422),(1376,139102515888156),(1377,3246906210388898218006),(1378,463926291654434864),(1379,3837319110489624805398),(1380,1080980465311711297),(1381,16107700321),(1383,1693419988264484917),(1384,131955623206996),(1385,138554572144737),(1386,16913399905),(1387,131956696973409),(1388,735403486688466248008510922790),(1390,138555109081153),(1391,72845455265533977341075596),(1392,963857187447693335),(1394,1387177408263913501),(1395,7674638256168252850309),(1396,1396151622304055327),(1397,1135026966690889852),(1398,107603142224867673168977988),(1399,1878060425221546037),(1401,10367493556174091436087),(1403,1121526065091354820),(1404,9076770979996407218326),(1405,162735841476644),(1406,68010268423848631332905102),(1407,22817841237),(1408,1121527164602982497),(1409,1035947774888738918),(1411,1387172460931538997),(1413,3088695),(1414,153938137710614),(1417,16107962433),(1418,1387177408264028196),(1420,35062095778621275825758237),(1423,1008926177124515936),(1427,1139543212245352635),(1429,28790423584),(1431,72845344585069535083765900),(1433,1031444175731146949),(1434,9076770979996205965462),(1435,16644735065),(1436,11437512784544503603231),(1437,186923486978116),(1438,972894631594926228),(1440,1387177408733831221),(1441,4464580488581496610866),(1442,116010960257179),(1443,136905372786904),(1444,136904701681880),(1445,549710667369995814319500083332),(1449,1121518367436087431),(1450,136904768684247),(1451,1387175209710575669),(1452,136904768757975),(1453,9335137996365948010660),(1455,74357129229057803783684231),(1456,1693419988264353845),(1457,1130525566757953671),(1461,13872496536165005320245),(1464,7121262956101197283358),(1465,1396163717401862197),(1466,1540279456911474719),(1468,116561924366485),(1470,71335183677961896250147013),(1471,9076870068535266394151),(1473,9076870068535266394247),(1474,860288145685758111),(1475,1396172513494884405),(1477,153937533722641),(1478,1603338098971418677),(1479,29058859030),(1480,8707908163813707776172),(1481,981897982155915292),(1482,100067236438167),(1483,869299743725289634),(1484,136354475212865),(1487,1121512868400496694),(1490,131951999524894),(1491,262474420603564631530274086916),(1492,1139547059461750880),(1494,14610298722576773791788),(1495,72844901930781155439952032),(1496,74357830281905344559308966),(1497,1117016416471720056),(1498,108307801612320),(1501,139099160346652),(1503,103669373997104265484214340),(1507,8560320698774942154901),(1508,123708883837075),(1510,74962182511230070920511590),(1511,1544798997779505174),(1512,1265575820882534422),(1514,623994323909329235074583462020),(1516,1139547059462455416),(1518,138554573062240),(1522,139103321096220),(1526,396364601669099542),(1527,16107700349),(1530,15033958525),(1532,153937534001181),(1533,153942433136662),(1535,1139547060267761784),(1536,16644964449),(1537,1387199400644091954),(1540,1013431976446263329),(1541,549703714459914880380212297878),(1544,9187527987483609169974),(1545,609138741206458775317889073286),(1548,1396180759362314287),(1552,58337607564905675761123487),(1553,463924093772275765),(1554,229254952820786),(1558,8892402629996657107120),(1560,16644489269),(1561,16643448885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4213cc647006d 0x191410f43058102 0xcde329821e863b 0x2af219fc31d0fe9) (w 0x7c10f883f053a 0xcfc41d845f1072 0x42219fc025168e 0xa045a3845f066e)) (q (w 0x9419f827f02b6 0x12742c6401f803e 0x194c13840258912 0x7c4e7821f011e) (w 0xc7410f833f0502 0x15f41ac850e803f 0x58c2f386ae843f 0xdac5ea427f81d2))) (q (q (w 0xcde001831d8686 0x28120b6c00502d9 0xa7c2c3886b06ee 0x1124536429f89be) (w 0xe5648e841c867f 0x99c30384d30081 0x2d2429c84df003e 0x62e0c5888a8083)) (q (w 0x7e4136824304d1 0x10f45df424384ce 0xe6642b897b0e62 0x10f61ac84c70cb5) (w 0xa7a238c0a91669 0x7c13386070b06 0xb1c494429f8a72 0x11f6171801e858f)))) (q (q (q (w 0x14461298bc90649 0x19ac2c3820b00fd 0x14a605d8ae08a27 0x215445986590051) (w 0x6fc44d45339572 0xa45a38bee8a9f 0x16f22a9c48d0992 0xa0c2a9456f801e)) (q (w 0x161e017889a8aa7 0x23c017c02f0e81 0x2d2414185530a66 0xa2299c15b168e) (w 0xbc0ad45538c86 0x2652017c5390826 0x217c45f814513a6 0x3a40b483e50cae))) (q (q (w 0x2142222c4450176 0x1cda222c4451592 0x62c45988550cb2 0x7c0178587088a) (w 0xbe29c853302b6 0x1a442528bfb09ad 0x24843948399077e 0x181419885570cb2)) (q (w 0x145c04184490176 0x3a400f8169005e 0x284445f40838a72 0x20e00f85390106) (w 0x225432c808f0051 0x1324299808310a2 0x4c2b74083805e 0x1ee424a827882d3))))) (q (q (q (q (w 0x10d422986510876 0x28da13cc5390eca 0x1ca21ccc453136e 0x1e9424a80370aae) (w 0x28dc37783990276 0x114c42b885f0f06 0x10d6187880e8733 0x1204187882d131d)) (q (w 0x1a44438444590c6 0x13042228397073a 0x114c303812d0f8a 0x1e921cbc12b0bd6) (w 0x217c0958397086a 0x145c29c839910ae 0xe66229891e872f 0x247429c8aff10ad))) (q (q (w 0x25ec42983970732 0x14cc041827910a2 0x2f52017c02f0a72 0x20e26f81a50c66) (w 0x56c141802f1291 0x137c163402f968e 0x1af456141a58a72 0x143c285818f0baa)) (q (w 0xb1e2be871c84f3 0x222c23081bf1111 0x7a0dfc02f10a2 0xe5e0df85e70d5e) (w 0xe6642a846110a5 0xe5e01783970c8e 0x9e21cec5190951 0x2a74263878d0282)))) (q (q (q (w 0x87c0c78a610f9e 0x122458f89c50afa 0x22ac21d87af093a 0x11f41ce84610a32) (w 0xe5c014808f0096 0x56c00f86070a76 0x12e0df802f0872 0x12c01784611625)) (q (w 0x9e601783991136 0xe6413c846110e9 0xa213cc04b005e 0x6fc13c80e917de) (w 0x117c2a7404b8096 0xbc025846310aa 0x2ab2017c15b0506 0x45c01787a10ca6))) (q (q (w 0x2b2c3d0802f02b6 0x275a017c7a1005e 0xb7c094404b82da 0x1b444b4826f0f9a) (w 0x70208bc5ff0476 0x126c3d68129827e 0x227421c801f0476 0x1324232802f011e)) (q (w 0x226c23180ca82db 0x5b6017808f02da 0xed41d98b7f022d 0x137c5be8af6822f) (w 0xa7c28541bf8a72 0x1b34477811704f3 0x7c303816f1246 0x23c444853909be)))))) (q (q (q (q (q (w 0x1f3208bc02f04a2 0x1b4412782990772 0xfe406a86e109ba 0xffc00280030e22) (w 0x45c494832b0686 0x133c0df862f0126 0x124426a85190cca 0x181c44484650902)) (q (w 0x944047801f04ce 0x5b426f8439005e 0x27e44ed81a88127 0x2a9c2b683b30b06) (w 0x121424b8af71252 0x2c0400f82670816 0x23c04984631136 0x24e0b6802f04a2))) (q (q (w 0x356244849d02d1 0x45e049845f0a31 0x2e42025c04b02d1 0x181c025856b127a) (w 0xbc128801f04ce 0x14e426f809308be 0x181c495404b822e 0x14e426f801f04ce)) (q (w 0x12e08b804b0386 0x45c02589c504f1 0x94430384df0a72 0x24c22f8461005e) (w 0x1184568888a8097 0x1aca08bc09308be 0x8ec4c3816d984a 0x12c446802f003e)))) (q (q (q (w 0x1eaa0d4c09308be 0x63c10f80250252 0x223408b853b0352 0x7c017823b1116) (w 0x24c22f84610872 0xa9c2af40258096 0x25dc1f485b511d2 0x1c2c48e88ef04b6)) (q (w 0x22ec06f86910d1e 0x99c0fc813f0102 0x10da08bc5ef0476 0x29ec380899b172a) (w 0x29c44e2821f0afa 0x1ec43e8849d0912 0x118400f82670c0e 0x14ec025809308be))) (q (q (w 0x7c08b89bd0102 0xbc012804b0872 0x4a604088aa822f 0x24c230802f022e) (w 0x99c14280250096 0x45e0178251003e 0xbc3278081117d 0x45c012804b0353)) (q (w 0x1b7c34b80da822f 0x9408b8128837f 0x12c0498461005e 0x945a38ad0804b) (w 0x9441d3801e8097 0x126c0254093805e 0x4fc32787b88097 0x5a208bc025168e))))) (q (q (q (q (w 0x10f40e1c485092e 0x8ec22b81c0843f 0x12c08b802f003e 0x45e318871c8097) (w 0x45c3c4816d063d 0x252428b809302ee 0x8ec44488951116 0x2d1c017808f003e)) (q (w 0x1f3a049c04b004a 0x1b3447786d1043e 0x8ec246889b0d86 0x2d1c017808f003e) (w 0x12e0258093004a 0x2d24049c48d1155 0x2d2456b4117804a 0x45e08b8025168e))) (q (q (w 0x12c08b8b491119 0x945a4404b804a 0xfec183802e822f 0x23c4406416d8096) (w 0x167c427826f043f 0x8ec13381f90d7e 0x945a381a8849f 0xf2208bc1170096)) (q (w 0xf8c21780a908a6 0x5a44fd8359097e 0x1b420d4c4810bde 0x6a213cc0b3043e) (w 0x2d240b681290922 0x12c0128b47005e 0x194c0144025822e 0x209208bc8630097)))) (q (q (q (w 0xbc00f823b136a 0x24a452e416d827e 0x248c0b787df0656 0x5b444c8b2b0daa) (w 0x9400f813f08ae 0x18c42c641a9805e 0x1e242308369105a 0x214444588890f96)) (q (w 0x4a426583048507 0x15742aa8af7052e 0xffc2dd83e30656 0x4ac09e82830c3a) (w 0x36c06f80a90166 0x1c3c34b8607103e 0x6a401488250daa 0x7c017823b004a))) (q (q (w 0x286a142c4530507 0x10e41428297968e 0x940d480290506 0x122c5998a508353) (w 0x111c3678a8f08fe 0x27ec5a380c90c0e 0x1b4450e428387de 0xbc00f82830982)) (q (w 0x1b344778a1f168e 0xbc00f823b104a 0x154a141c1a9168e 0x2d1c4594285804a) (w 0x940148283050a 0x118c22f889a8507 0x5b2141c1a90506 0xa0c01288a908ae))))))) (q (q (q (q (q (q (w 0x1914327892e82db 0x6a4141816d08be 0x10f4069416d804a 0x140018487166a) (w 0x117c00f82670c0e 0x20bc06c41a987de 0x7943ee80a90272 0x47404d8705006a)) (q (w 0x9422b801f005e 0x2d240d483ef08be 0x69c01741e588be 0x9444c8b49004a) (w 0x69e0d388988507 0xa160f2802f004a 0x109c3f681610245 0x10ac4e284250852))) (q (q (w 0x181c0a4829989be 0xbc128801f04ce 0x162c4d58539004a 0x9422b84c9003e) (w 0x2c040f28283005e 0xb427c4283850a 0x52418b89110aca 0xaf44de88190fba)) (q (w 0x7c14188dd0afe 0x115c40a802f04a2 0x14e426f802503ca 0x1ef44e782851602) (w 0xa4c28941e5804a 0x79632281e48507 0x23604684990025 0xbc128802d09dd)))) (q (q (q (w 0x1eda016c53909be 0x15fc2b282bd1222 0x88c1ac8282850b 0x99c30382850856) (w 0x14e426f8025003e 0x3082111c02d0292 0xa0e2bf8565057a 0x29c20f2c16d03c9)) (q (w 0x20b450b842f0752 0x2a405987d10982 0x27ec1f183c8850b 0x20b436887d08527) (w 0x1a3c477829314e2 0x7c0408285101a 0x11842418453005e 0x17a409481a102ae))) (q (q (w 0x4a601780250052 0x81c17b82230831 0x7c13386070246 0x1b120d0c53909be) (w 0xa0a0d8c86f0362 0x181c01682990b36 0xbc128801f04ce 0x81e5a48539004a)) (q (w 0x2e0c1ac84270341 0xf8c0b082070ab2 0x1f3c2ff861f0362 0x2a405980ad016e) (w 0x19f434b880d141e 0x7e430384f70daa 0x7c11d825104ce 0xfec01280290bd2))))) (q (q (q (q (w 0x14e426f84e108a6 0xbc3d78b490ff6 0x52438441618252 0x68413c87ce8343) (w 0xc4358359163e 0x24a40d28027063a 0x23a40b782a5178e 0x181c3d781611246)) (q (w 0x94128801f04ce 0x14e426f802f07f6 0x11845a441618252 0x4a609481610343) (w 0xf43cd808d0e95 0x1ebc22f83ef0352 0x14e40d087fb1116 0x7c133860709be))) (q (q (w 0x1b443e7403d8252 0x1d2c366803511de 0x6a408e809b0d86 0x1ebc455845f07de) (w 0x7c017823b1116 0xa5a01ac03d0252 0x1ee201ec48f08c2 0xf45a3808d8c86)) (q (w 0xa4094803508c2 0x1dfc5f74035804a 0xf601a80250052 0x9404dcbf50051) (w 0x5b40f28035007a 0xd424787ac806b 0xd4254803d82da 0x99c24980828253)))) (q (q (q (w 0xd43d68025003e 0x4a429c803d02da 0x158c19b40838c0e 0x20c020802d1826) (w 0xf409484df0a72 0x94400f82670c0e 0xb601a8025005e 0xb444d80251529)) (q (w 0x123c3d2402d806a 0x19b408980ea806b 0x5d406081c507da 0x1afc360869b05fa) (w 0x6445b988eb0892 0x2ec30288ef04de 0x152c412403d8476 0x9432181528083))) (q (q (w 0x235c22b81d28107 0xb4012802f0052 0x3063228025803e 0x22441f28b8f0d89) (w 0x233c457853b0ee6 0x181411d86070a92 0x17a4041801f0176 0xb4224802f004a)) (q (w 0xb419f801e8107 0x17a41a8803c81d7 0x2dcc173823b104a 0x1a44347870b11de) (w 0x20c00f802f01d6 0xb4012861f0182 0x191c2468028803f 0x2fd443140258992)))))) (q (q (q (q (q (w 0xbe30489fc805b 0xef457381ff0b09 0x454573403d80ce 0x306164815a8107) (w 0x118400f89190cb5 0x44e2fc887681d7 0x4562fc80b30a35 0x2832050c0a102b5)) (q (w 0x56a094c5611666 0xb4c0ad41538492 0x5b60c0815a82c3 0x2920c0c26502b5) (w 0x27c0ad40a584a2 0x26604c815a813f 0x56a04ec09d02b5 0x98c0ad40a38146))) (q (q (w 0x696122815a8343 0x56a0d4c24702b5 0xb0c0ad41b18582 0x60e0c1815a838b) (w 0x6220c3c18702b5 0x9840ad418984a2 0x79616b815a83a7 0x56a0ffc2d502b5)) (q (w 0x94416e420792c2 0x25e04b815a8447 0x56a122ca7902b5 0x94443d4247895a) (w 0x986166815a8493 0xdaa131c34102b5 0x944342426584a2 0x79e0f3815a84a3)))) (q (q (q (w 0x56a141c3f102b5 0x127c0ad402b8056 0xa1610c88a682b7 0xa4e44b801f111d) (w 0x1fc0f081530301 0x2bf418589110536 0x9520f0c76900ce 0x7b4345429782e2)) (q (w 0x23a4138429984aa 0x278214dc2ff0f42 0x1b0c44e84f50a7a 0x9540b786350476) (w 0x23a4444848d1136 0xa44364429f854a 0x25a40db87ff0fce 0x23bc35a86f101fe))) (q (q (w 0x1a4434786950d3a 0xcac293845701be 0x123444d813f053e 0x28bc47481ed1112) (w 0x180c3fb88a1054a 0x108c00f889f0332 0x1e8417f82710f5a 0x924205861a8523)) (q (w 0x1ffa124c7c70a7a 0xa7e09f8457136e 0x1e2c26181b30079 0x4b409d83650f9a) (w 0x114c40480030256 0x123424088890686 0x229414f889b0cca 0x7c44f85270492))))) (q (q (q (q (w 0xf61c9832b0f42 0x8ec1378c190fd5 0x9262df84fa8367 0x1b0c44e803d0f59) (w 0x1e8417f82710476 0x3ec043403d8522 0x86c427866901ae 0x13ec2df89c9033e)) (q (w 0x209c45285210aea 0x21a4450816f02ea 0x9c40cc86030476 0xa9c00f889f05fe) (w 0x1cd435a86db0f42 0x6b436f86970dba 0x1b0c44e801f113e 0x1e8417f82710476))) (q (q (w 0x6d2043c6dd0d6a 0x3ee290857514c6 0x209c29e81d70311 0x96c2d680fb114a) (w 0x664301801702ea 0x1b0c44e801f113e 0x1e8417f82710476 0x14f440e8a2c802f)) (q (w 0xa9c04381b281f7 0x66430188691142 0x9c4211801f113e 0x21e00b87a105fe) (w 0x2224246864f1135 0x3ec452808711d2 0x1b0c44e8291007a 0x9c43d0823b0f5a)))) (q (q (q (w 0xa3c0d9403d85fe 0x3ee1248400810f 0x1b6c36e891d0e6a 0x22942908575010e) (w 0x5c0b7815d104e 0xa6c2f7892303a2 0x126c44d8889089e 0x1e8443488a1092a)) (q (w 0xbfc13881990c06 0x5e168801f113e 0x2222043c49b1111 0x125424d889b1676) (w 0x57636d891d0656 0x1b6c0ae870b0079 0x248c043803c82bb 0x21e17f82710f42))) (q (q (w 0x67e36986b50359 0xbfc1388087810e 0x157a0dac01f113e 0x2dc0da81d185ce) (w 0x5744b4826f015a 0x1e8411d88691142 0xbfc13881990c06 0xf20aec01f113e)) (q (w 0x57436d870b002e 0x2dc2af8086802f 0x25a413782e7015a 0x8ec43488a1002e) (w 0x9c40cc86030f42 0x5e00f889f05fe 0x9c400f819f113d 0xe3427a403d85fe)))))))) (q (q (q (q (q (q (q (w 0x74401e40878b52 0x25a413780ad016e 0x21a445086cd11de 0x66430187a10476) (w 0x7c44f82ff04e2 0x22840f88bac807b 0x5c454803d06a2 0xbfc13887a10476)) (q (w 0x21e2b1808682bb 0xc5c0cfc2a50c59 0x159427d89110b72 0x169c2d485730aaa) (w 0x66430187f7077e 0x7c44f85270bd2 0xf441287ad0292 0x1e8411d80171152))) (q (q (w 0x229429e82ff04e2 0x1b7439a86db0ece 0xa94310862c836b 0x24440f983170d7e) (w 0x13d426c856509f6 0xdcc195838909e2 0x1d9c3788735036a 0x5745c386db0dba)) (q (w 0x5bc0ba884f0e7a 0x180c43487f71142 0x149c1a885e90332 0x14a40a4801f113e) (w 0x22a401e88250f5a 0x9c43d0823b002e 0x10e429e84e105fe 0x96c10788a50e5e)))) (q (q (q (w 0x22a411d803d0bd2 0xbfc13887a1002e 0x8ec01e8b1482bb 0xbfc13880171152) (w 0x23bc4b481d10f42 0x22840ae81b70d62 0x1e840cc860310d2 0x2b400f889f0a4e)) (q (w 0x57617f8271016e 0x8ec4b481d104b5 0x2dc05681990c06 0xc5c2aa819e836b) (w 0x6dc0b7820f09de 0x1b743b386b5035a 0x16ac30f81b50db6 0x228429e815d0b92))) (q (q (w 0x17a40cc88690fee 0x7c44f8527114a 0x20943d685290292 0x8ec00b88a9007a) (w 0x57617f82710f42 0x226a0cfc8131139 0x1eb406d8457091e 0x1a5c4068889104a)) (q (w 0x180c11d826f0dbe 0xf40cf815d0332 0xbfc13880171152 0xf63d0801f113e) (w 0x22a20aec1bf04dd 0x67e01e80170c86 0x5c44b482e70365 0x1ad40d6817182ea))))) (q (q (q (q (w 0x6ce36686d311de 0x6d60078009087d 0x74614980e9113d 0x6c60d481b10301) (w 0x1cea076c0ed0575 0x254c06f41f18b66 0x86e59b80da83e7 0x23bc4e142498142)) (q (w 0x9c625f867284b7 0xa3e237838f0ec5 0xd12148c6471199 0xa6e49b826b0b82) (w 0xa7e3b087570dc2 0x223c05983010f41 0x23c458642bd803e 0x2cc11d813904de))) (q (q (w 0x223441587a11116 0x223c3018199057a 0x2de40c042bd803e 0x28b441383930ba6) (w 0xe1c42542c18596 0x226445b87dd1152 0xb2659a81f48587 0x5a20b1c0e902c5)) (q (w 0xa7a166c4910902 0x107214fc1990c06 0x296c31b42d3869a 0x1c2c48e880485ab) (w 0x67c42942d78bde 0xbde329889a85bb 0xbf60cf81d5114d 0x229a182c08f0431)))) (q (q (q (w 0x300445a4307811e 0x2774294883a863b 0xcde39688a6863f 0xd060c781991799) (w 0x1eea103c931040d 0x1941cd4365891e 0x53415d80ed044a 0x6560ca8966844b)) (q (w 0x8e033801d0045 0x6020b6c16d0301 0x1e441b143698306 0xbe3048461005e) (w 0xd8e25984b906e9 0xba1b5c64702c5 0x76a017c01f06fa 0x14020edc3730742))) (q (q (w 0x4b449643878bc2 0x1bda1c4c5f30bc2 0xe7c0b4438d825a 0xe5e2488481083a) (w 0xe6e30980011861 0x12043b48443072d 0x6dc11b80310922 0xc5c093820f03fa)) (q (w 0xb2c06480a91222 0x15b40c182d48193 0x22ec2b8839683fb 0xb2c06481fd1352) (w 0x419584c10736 0x36c19885350bc2 0x1a6437b812b174a 0x14d430a87610d72)))))) (q (q (q (q (q (w 0x221a064c5f30bc2 0x198c3e986a90426 0xf742b880ad11b2 0x1f0c3df87d50fa2) (w 0x8de06d80010ef6 0xb2c38c81fd1221 0x29c41cf85c483fb 0x12040fe89a91176)) (q (w 0x419580c30922 0xc5a16ac2cb0662 0x1c641cbc1d903fa 0xcac16582d50f1e) (w 0x32411b839b0662 0x4ec3b086990d72 0xccc37b86150256 0x178418d85350662))) (q (q (w 0xe5a064c3890be6 0x3a40ea42378596 0x16002867e8637 0x67a17ec08f05f9) (w 0x67e24685090e3e 0xb7c054815104bd 0x1b445c3826f0f96 0x29344e486b111de)) (q (w 0x664301823b112a 0xf8c05483c88713 0x28fc1d48807085e 0x114c2f78461097e) (w 0x26c409d891a872f 0xe6e3bd87d90442 0xe6c059821f1531 0x8ec1c48453072e)))) (q (q (q (w 0x66423086310c06 0xe260b88922843f 0x1234315882b043d 0x67e0cf82671862) (w 0x23041cb82790fa1 0x12340cf87a9111a 0x9e41cb87d2833f 0x30cc074801f113e)) (q (w 0x67e246819f0526 0x67c2468081112d 0x2041808292843f 0x9e6059819f091a) (w 0x118405482df04bd 0x5444708301102e 0x20413c82930f96 0x67e246819f043e))) (q (q (w 0x67e0cf86131865 0x24b210fc6131861 0xd0c38c42798276 0x67c1664301800e) (w 0x1d8c00f8b02859b 0x23021cdc481072f 0x12441cd439d96b2 0x67c29a839b8a4e)) (q (w 0xed60cf8bfe874f 0x67c2c6808114e1 0x1204415848d0922 0x2cda17ec2fd076a) (w 0x12042c643b58c26 0xfb63ad88ba8793 0xcac19888270df5 0xffc0048013001e))))) (q (q (q (q (w 0x248c152816f0902 0x1d8433e819f11d2 0x17e430a8759123a 0xf2417e83a70bc6) (w 0xbf40cf83b50922 0xb36166819f891a 0x225210dc7a10435 0x544324831703b2)) (q (w 0xbac30a87cb0efa 0x1a5c22a875f05be 0x17e459b87f30436 0xb2c3d088970a6a) (w 0x61c1a1421b859a 0x225411bc2c1046e 0x1fcc30a86490efa 0x154448842fd8a6a))) (q (q (w 0x83c4478317058e 0x14d43f981b9035a 0x17e417e87610d72 0x12442c683d1166e) (w 0x1f2c24082cb02a2 0x1e8444b821b0166 0xb1c2a04343859a 0xc2c2b485a90b4a)) (q (w 0x167c0db42c79222 0xc5c5d7820f0516 0xd0c0bc8173058e 0x7e41e88237111a) (w 0x14d43f9889104ce 0x1ae4240858d015a 0xb2c24882fd0ec2 0x86c05987cb02a2)))) (q (q (q (w 0x1e8444b8b370bf2 0xbc407b4173859a 0x1da40f086750242 0x225c0b9850681ef) (w 0x48624682cd0f42 0xe1a0b9c0611181 0x2ffc5c981b5025a 0xb343d08953097e)) (q (w 0x124424a84810242 0xe040698b4a8437 0xa2e00780090026 0x29c0b581670301) (w 0x28b42a0416786f6 0x10c454f85c70b4e 0x28b40c6863682d7 0x18bc4ae842c831b))) (q (q (w 0x60418a818d0b8e 0x54e0a983f70596 0x224165831502d5 0x1e841fb89fb02a6) (w 0xa2c50c83d1059a 0x99c24084910436 0x17340c681808113 0x29c0b38b6306b6)) (q (w 0xfec16682cb0112 0x86c14584950242 0x22613384810922 0x169c2d285610a81) (w 0x10bc54f8359062a 0xf4450c8089000a 0x1e84133821b0516 0x2262488481059a))))))) (q (q (q (q (q (q (w 0x17fc55b85e104f1 0x28641ee8bff1726 0x254c0448151147e 0x120409082cd0f42) (w 0x14b2044c491092a 0x254c0a9c5f90bc2 0x6640c988ca82cf 0x4ec1108ac7031e)) (q (w 0x59c3dd88db0f2e 0xea423d842f0152 0x1e844a98a3f075a 0x12fc24a8121059a) (w 0x120404481690c62 0x23dc33c41678922 0x1f6c3cb812d05d6 0x54c0b5c9530f76))) (q (q (w 0x254c1d4842f0152 0x17e42f086f682a7 0x2cc0b5418d92a6 0x135c095818d0fb6) (w 0x1e84090847b02a6 0x18c425f8495059a 0x1244240808902d2 0x4ec235408982ce)) (q (w 0x54e3d0895302e6 0x2a40c38a6b02d5 0x1744317843709e6 0x15cc1de41678b9e) (w 0x88403b859900b2 0x18dc46d8555079a 0x171c0b34059945a 0x1e5c3dd813b00b2)))) (q (q (q (w 0x236c0b7882680b3 0xdc446583cd035a 0xcac02c834906b2 0x133c2698bff07fe) (w 0x1a1c35a86f10e92 0x37c3488695123a 0xb2c24a87bb0276 0x1e5c0a9808912a6)) (q (w 0x16616681210f42 0xe7446580910735 0x145c23d85270a5e 0x6c03481c882a7) (w 0x1654141401b86ee 0x189441b801b0306 0x6e16586370b9e 0x4b44398bd101b5))) (q (q (w 0xb7c48887db0166 0x8c07a40699022 0x8e1be808b014e 0x4b43ed8a6b03c1) (w 0x6040b78187151a 0x20dc0d482a30046 0x15b40348317041e 0x12543dd801b0c5e)) (q (w 0xb2c1be84bf07a6 0x2044090895307f6 0x1e840a9805902b2 0xb343d08bff059a) (w 0x19c05480f68037 0x4b434c87db01b6 0x2ffc1ff87bb0e22 0x125424084cf09a6))))) (q (q (q (q (w 0x6c460833102e6 0x20440a9805902b2 0xb343d089530596 0x171200dc0890242) (w 0x178416687a112a6 0x1d6448e87610d32 0x17e429a81210cee 0xffa011c39f0036)) (q (w 0x247401187b50192 0x254c29a86770eb2 0x125400d85f90f42 0xffa011c2cd0242) (w 0x1a6448e8ab705aa 0x1d843ac813b036a 0x14d433b86f7071a 0x12040118b9302d2))) (q (q (w 0x1e844a984950922 0x6c2f085f9059a 0x1e84284401b8242 0x4841fd801b0636) (w 0xc14284401b859a 0x7c38f81d08047 0x16624685090952 0xf545734069860a)) (q (w 0x744a5408b80ce 0x20e41b6883a803b 0x16c42e189d4814f 0x13bc2e786368193) (w 0x1d4a07ac5610a7a 0xf4410340f785fe 0x158407a853d0cca 0x184c07b80590fee)))) (q (q (q (w 0x184c29e805881eb 0x16630980588243 0x75c49c8b270fc5 0x3dc07a83d1040e) (w 0x1fdc02c85610cca 0x7c00d88530242 0x1eb43488bf880b3 0x1f1c152849505ae)) (q (w 0x186c44484390196 0x214c305824b0ee6 0x16602c883b0002 0xbdc02c853d0955) (w 0x32e4d781ac80b3 0x214a07ac1d30f8d 0xf62c58059007a 0x16600d80011075))) (q (q (w 0x5c429803d10e9 0xf616b8758802f 0x19da090c0170509 0x54e29185f9053e) (w 0x59e0bb89511269 0x2c7a0b4c5650b49 0x7aa0b5c4c7098a 0x4f41ae4173845a)) (q (w 0x51409b87ce831b 0x25f20dac0cf0327 0x193445a41d1828a 0x75e0a2878c83a7) (w 0x1ea0f0c1370fb5 0x4f43dd405380a6 0x7ae125864d00f7 0x19344084207892a)))))) (q (q (q (q (q (w 0x8bc54d8bb28437 0x20a110cb8500a2 0x1da403380c5024a 0xf742498bb31486) (w 0x4ac32687970442 0x86c0a081eb0496 0xbfc10382a10496 0x51412581d30496)) (q (w 0x31432681e0818b 0x2c2c56740c58496 0x192c3a541259672 0xebc415847683a7) (w 0x20ac480834683c3 0x7c23b41eb803e 0x81e191871f1006 0x1a7c0b283b70c2d))) (q (q (w 0x81e103872082cb 0xebc5ad81e10e09 0x2a8a0f0ca830652 0x1d142fa85170bba) (w 0x20ac44181e10a6e 0x18e440a421b875e 0x1d4400a813b0436 0x2a0c1948165091e)) (q (w 0x11741d781e109d6 0x220c19189e70646 0x1c920b2c3af1056 0x19da10dc0010036) (w 0x17d40b286fd0976 0x145c29b874508b6 0xebc415888303c2 0x7ac23b41658656)))) (q (q (q (w 0x7861d783230c56 0x20520f5c64d1105 0x5941a381e1091a 0xa0440841658646) (w 0xc8c10387e50c82 0x1ddc0b2821b0e0a 0x59439089c10646 0x7860e981658646)) (q (w 0x2d6c38281650411 0xebc1948a830236 0x59608d83af0a7a 0x5960b281e11105) (w 0xfec22b87431775 0x1fa4246874b03ba 0x59438c86fb0826 0x81e047872083c3))) (q (q (w 0x125400a41e183c2 0x2040ee874b0876 0x59438c86fb08a6 0x78437e81630fd2) (w 0x150c44141e18e0a 0x70454086970b6e 0x5942f680a501be 0x23c39081dd01f2)) (q (w 0x59438c86fb08ae 0x14bc10d874b027e 0x2eec0b287190df6 0x8260f087050fe6) (w 0x824325829d1021 0x1d2c0b287190df6 0x78638281e10436 0x74e382821b03a5))))) (q (q (q (q (w 0x81a104c49b0e09 0x74c3b181651502 0x7841bc837b06fe 0x2943d042078e0a) (w 0x74c3b18209040e 0x7841bc837f06f6 0x81e32e888283a7 0x292104c08f0e09)) (q (w 0x774110c4110936 0x81c4c0845f0a7a 0x1d2c1d781e1064e 0x5940e986ff091a) (w 0x74e10487210e0a 0x192c3a5821b0ef1 0x20437d42078e0a 0xebc103876304ca))) (q (q (w 0x74c37e81650652 0x7841bd837906fe 0x774274874a840f 0xc9c19286090496) (w 0xde4382837f010a 0x1bf40b181e106f6 0x5a104c20703a6 0x440f0422f811e)) (q (w 0x9e6325872c83c3 0xa3a141ca0102c5 0x13040b542858756 0x5060a081d682d7) (w 0x3ca0ebc01f0631 0xddc1d840f3838e 0xa2e4d28510838f 0x2520f7c52f03dd)))) (q (q (q (w 0x1c041409588b6 0xa3e2a2854c8107 0x2a82114c4490451 0x17bc414429f8a8a) (w 0x8ae0a4822a8543 0x892151c4531219 0x30407642258182 0xb1e17c87f081db)) (q (w 0x11a119c5f70465 0x116c08a40478bca 0x76e29581da822b 0x28e211bc301046d) (w 0x6c3bc42cd8412 0x220c38282cd0e96 0x8240f542cd8412 0x7ac13e86fe83d7))) (q (q (w 0x7ae10382cd0e4a 0x9f40698119046d 0x11a42e384330eba 0xc94165821b145a) (w 0xdec1bf8085064e 0x14f40f0837903a6 0xca40b2856109da 0x1de41d782070e0a)) (q (w 0x1584276853d1106 0x1c141948165075e 0x34e320808583d6 0xebc29e81199106) (w 0x7ae322808483a7 0x78c0c487a11481 0x20ac27684f1163e 0x59419480d31106))))))))) (q (q (q (q (q (q (q (q (w 0xdec1bf8379075e 0x116c292418983a6 0x1bfc323808483a7 0x1bec132811883c7) (w 0x5941d782078102 0x123c05242098652 0x59422d88831502 0x1d2a10dc2090dfa)) (q (w 0x1c9210dc21b08ae 0xabc37f82811026 0x1d2c13286fb02ee 0x2a043a280a5091e) (w 0x5941d78085003e 0x86c10486fd0652 0x1c7c39242098232 0x46400f82810e8a))) (q (q (w 0x147210dc2090e42 0x14f437d81770892 0x220c20885cb0c36 0x21405280150caa) (w 0x8243908165075e 0x56247821b0dfe 0x5600a84630231 0x1d2a042c20f1269)) (q (w 0x1bf200ac01503d6 0x5941d78015040e 0x1e840f140158652 0x34c052c0151106) (w 0x4660f485a481a7 0x19e42d382310f31 0x2bac3de83d10afa 0x218c245847f091e)))) (q (q (q (w 0x2f3a0b2c48f097a 0x16bc05d8b7505d6 0x8c408c8a9a83c7 0x2bac29b87990afa) (w 0x122c23f81650cf2 0x596095848f0f7a 0x5941e883d70f3d 0x23343ee8863116e)) (q (w 0x8ca0b2c45b1466 0x7a605d844b0d96 0x58c25b845902c9 0x2ec01488df0896) (w 0x1a5c1ef41eb9152 0x592103c5f70d1e 0x18540f1864d0c96 0x1c7c22585f702c6))) (q (q (w 0x78e454864911ba 0x9e4454816302c9 0x1d5c4b582eb05c6 0x1c7c32488dd03c6) (w 0x22a422582070c26 0x112c10380da82cb 0x193448741e39152 0x81e01b88df0992)) (q (w 0x230a104c13b0cc1 0x1c4c01f81ab0f0a 0x1d3c09382030072 0x231c53782f504fa) (w 0x81c308803711be 0x132420982c3019e 0x1f7442584c10bb2 0x1fc033871a807f))))) (q (q (q (q (w 0x19ba03fc737029e 0xb5c48f420793e6 0x8ce17f8ab28437 0x4c00780090149) (w 0x184c4798a19005e 0xcf427a423788c2 0x18c0d542658ac6 0xabe2608c0a80c7)) (q (w 0x1ab2161c36d1465 0x36c11f8ba70062 0x1a640bb86c302fa 0x261c3ac88e50cfa) (w 0x3fa0bec7610d72 0x2ba2098c13113de 0xb360cc80b30eda 0x22d216ac7a110a9))) (q (q (w 0x20f216ac2d508b6 0x7c45682811026 0xbc6455845b116a 0x131c31f82eb0f9d) (w 0x7c41a4865b094a 0x1b8439a87750e9a 0x2cd4054826f0dba 0x20f40e181990476)) (q (w 0x147c2ba8bdd0502 0x17ec178872f1166 0x7c30483ef115a 0x116c22488b51136) (w 0x10e4229888b05aa 0xedc61641f190aa 0x7c417f8bf484df 0xbc658981f085ab)))) (q (q (q (w 0x6b412081790fd5 0x1b8435c894d04d2 0xd1410882170e72 0x149c17184db158a) (w 0x14f413242f78332 0x2be41a482f71156 0xb343e7816b019a 0x1f2405080a503a2)) (q (w 0x21b40d080a3013a 0x7c421c88af0ff6 0x226c30484531116 0x22d400f88ad0892) (w 0x1cbc455409d88b6 0x112444d84390c12 0x12050c45b116a 0xd2457c842d02d6))) (q (q (w 0x28427082f7023a 0x92c41e809d167a 0x7c421c88af10da 0x112444d83ef0c12) (w 0x7c45684531116 0x276178845b116a 0x272050cbf5116d 0x14a051c1f101ee)) (q (w 0xe94190816b07b6 0x64c0a081d1036a 0x7c0f884390256 0xfbc22d88b50c12) (w 0x112444d84531116 0x882029c0a3107a 0xfbc00580030236 0xb22001cb550a7a)))))) (q (q (q (q (q (w 0x1b5434b80d70152 0x22ac24d87af1126 0xb5445b8b550a7a 0x7c404e843900a6) (w 0x114c44583ef0c12 0x116c45a84491136 0x72005c1f11626 0x222c00180430042)) (q (w 0x22d445b809d08a6 0x10e43268bf51626 0x23e400581f105fe 0xe0f882ff0142) (w 0x2c1a005c58b1625 0x271c3eb401d8552 0x8630080b906aa 0x222c24d896f0f5d))) (q (q (w 0x44a021c0030bc2 0xc24d87af025a 0x14c200888a80a7 0x1b8448e826d0b86) (w 0x10c30a87610eb2 0xc17580b308aa 0x23fc3c640438bf2 0x1fec2b489110186)) (q (w 0x17e424d87af0596 0x257421b40538006 0x19e447d80a9077e 0x30c5d7878d0256) (w 0x126c3d783ef0006 0x7d42e387610d32 0xb2c31b862514ce 0xea44ae409d8ff6)))) (q (q (q (w 0x10340b6874a8147 0x10dc21680cd018e 0x299c04e89110146 0x171c2e9862503ea) (w 0x1fec30a80530c6e 0xfbc16585f90006 0x31c0c4405391f2 0x173c21b8263019a)) (q (w 0x28b40fa80a30b8e 0x177c455856103b2 0x1f3c16587fb00a6 0x14e47c83ef0086) (w 0x23e4029849702d5 0x2eba029c0430f9e 0x22ac0fe8aa30256 0xe4c31b862515fe))) (q (q (w 0x178416587fb0ace 0x2c7c53380a2813b 0x17443118625085a 0x2963fd86370b8e) (w 0x158445583310e51 0x2740b580a50aaa 0x11a433b8759123a 0x10c3e780531116)) (q (w 0x23e400186130596 0x1b0c45540438bf2 0x14a04ec56100a7 0x5bc1ff832b104e) (w 0x8ec4748923054a 0x1d843ac891d0cfa 0x14e021800302be 0x1e343a5814d0115))))) (q (q (q (q (w 0x10dc4ff80cd018e 0x18940b58a670146 0x18dc24b81f50b8e 0x126c3d783ef0006) (w 0x2d5c152809d0ff6 0x1b443e780531116 0x1d8437086990cfa 0xc021815f0476)) (q (w 0x10e47c893b0a6a 0x259c06d8031036d 0x7b4211823d0d92 0x30c1528a2f04b2) (w 0x1ae433e89ff0f1a 0x1ebc0af87610d32 0x22bc43682f50936 0xbfc2c580030ff6))) (q (q (w 0xa1c21b40318bc6 0x178c0968aa280a7 0x24fc2f980310f9e 0x209c4554031907a) (w 0xffc0b7832b0662 0x1d6448e80031332 0xc4445800302be 0x22e29a893b0086)) (q (w 0x22c152803d02bd 0x14d400180311116 0x20f413e80431276 0xc64a188e70086) (w 0xf6003800d03c1 0x18da021c0a300a5 0x192c01840538596 0x1b840cc873e8063)))) (q (q (q (w 0x22e3ab89370ec2 0x24007801301a5 0x3e24884810013 0x20e2009c5bf14ed) (w 0x276428801b0002 0x15ec00d80011089 0x1d6433b40a58062 0x1004009841c818f)) (q (w 0x1a6448e893701b6 0x74c3b087590eae 0x4e29184510bc2 0x2bfc063c91d018d) (w 0x216c009885881ef 0xe7c2f9864d013a 0x2102089c031001e 0x6c000846d0026))) (q (q (w 0x17cc007839f0226 0xc4326809d011e 0x2bfc29580c68027 0x20fa063c8570be6) (w 0x429a85f301ee 0x4c28c80c70036 0x294018864d013a 0x1e62009c031091a)) (q (w 0x4c46340a587ba 0x1f742fa8124818f 0x203207bc8cd1096 0x233444c852514fa) (w 0x1c7c42541138bc6 0x1c7c423411b919a 0x49605d81e2823b 0x138a0a6c01314dd))))))) (q (q (q (q (q (q (w 0x3400a415f82ae 0x22c20b6c011000e 0x4c51941898026 0x2334109884a8343) (w 0x14d4009864111ae 0x6d60d0845103f2 0x1e6207bc64101ed 0x27fc3ee82a50186)) (q (w 0x1ef4368823b1686 0x53406380131096 0x18543b086990dc2 0x19042f985350bc6) (w 0x74e0da8031091e 0x74a0f0c48b0011 0x286400441d388b6 0x11740a8882d08fe))) (q (q (w 0x14d400980f683c7 0x8645b98a3481ef 0x1d8437080f703c6 0x4c018845b11da) (w 0x14d42f9814d018e 0x28d207bc2df036a 0x3dc0e941b58026 0x1f7408a879881ef)) (q (w 0x1e641ee8224822b 0x1f7418b82450412 0x219c1f0820f121e 0x132401e88cd0332) (w 0x6840a682ff0062 0x18543b086b90dc2 0x17cc22d80131456 0x31c07b8535036a)))) (q (q (q (w 0x74e1a6834481ef 0x19ba07bc64101ed 0x170c12086c10032 0x9a401985790396) (w 0x54c045886704d6 0x235c4668199035a 0x1a343ac891d0d72 0x116c30a87610dc2)) (q (w 0x3dc16f86410be6 0x4c51581a103f2 0x19e200cc1b50a6a 0xce17580b308aa) (w 0x78c3de844d0fb9 0x46c0cc8219091e 0x5340098031119a 0x31c00c81b508b6))) (q (q (w 0xa9414c40198c82 0x1ef411887b702be 0x2c409a812d0f32 0x194031408b82da) (w 0x11cc2ec803f0e9e 0x1f7426081270a62 0x2a8c054812b0116 0x53406380130226)) (q (w 0x104c23685e30a6a 0xc400c82670312 0x24744b187610cfa 0x11442f98b610eb2) (w 0x162201fc6410342 0xf7434f89890776 0x4d409687990f7a 0x230c2b28aa3061a))))) (q (q (q (q (w 0xc446687dd171a 0x23942f185350026 0x6842288b610eb2 0xbd45cb82f30be6) (w 0x6401f82ef14ce 0x19040b6814d018e 0x286423f81e0807f 0x4ac551406388ba)) (q (w 0x5d419d40f78bc6 0x1b1c03a8afb126a 0xe8c37c858f01be 0x256c15f8095070a) (w 0x3dc0318219069e 0x1ae447589371316 0x1d843ab875f0d32 0x235c466845b11da))) (q (q (w 0x4c01884c9110a 0x14d42f9814d0b16 0xfe320803f07f6 0x31c01f827d0031) (w 0x11fc26180088033 0x2562498008807f 0x30c089c2a505ad 0x1f74260812700de)) (q (w 0x2a446b88850116 0x4d405285a880df 0x2e5c3ee8a670aca 0x9ec03782f505de) (w 0x19f4406821f154a 0x2443b087590d32 0x2d84551853709be 0x68429a80f7034e)))) (q (q (q (w 0x53406380310312 0x116c0b685e30032 0xb6a037c0130be6 0x13240928b6b03d6) (w 0x53406382ff0062 0x4c22d801909ee 0x2d406d408b8432 0x2d843b086990432)) (q (w 0x17cc07b806308b6 0x14d4018814d00de 0x1ac1298014814b 0x15fc0d1820d00da) (w 0xbd40b6824d02be 0x9942048056802b 0xf7403f853709be 0x9543cc88c302de))) (q (q (w 0x1ef44ff842302fa 0x221418b82a5002a 0x19f434c806311ae 0x5642582f50ec2) (w 0x137c27c859b0a19 0x230c0b7818f0a6e 0x83c0428afb036e 0x183c05287dd002a)) (q (w 0x1d8404586b91096 0x14d407b8b6100c6 0x4c01885f300de 0x116c00c814d018e) (w 0x5e43f740158c82 0x100c1fe81db1002 0x116c52e87fd0ae2 0x230c1e388d70a6a)))))) (q (q (q (q (q (w 0x7ac0b24057923a 0x132410c80bb03d2 0x6427b814d05fe 0x4c06385350062) (w 0x1d6402b81a080d7 0x1d7c4c587610d32 0x1ac0318a2b0c2a 0x17cc0a6827d036a)) (q (w 0x116c01885350026 0xa2a02bc0c7002a 0xf840c7805f06be 0x91418b89110fba) (w 0x2440ad803d0f7a 0x158c23a84a280bf 0xf743ee82af0b52 0x36c3cc812d0152))) (q (q (w 0x17c07c82090dee 0x6402b853702b6 0x1d8434c86e10342 0x1ac0318a2b0c2a) (w 0x53401e827d036a 0xc429a80130be6 0x66063801508b6 0x3bc12480a9055d)) (q (w 0x5bc10487bd0362 0x299c57d8799022a 0x641078231045a 0x18543b086990d72) (w 0x1ac0318a2b0342 0x534309827d036a 0x5429a803108b6 0x4c2f9803d018e)))) (q (q (q (w 0x31c00a827c8033 0x5401981b4802b 0x56448787bd0f32 0x4c264801902ae) (w 0xc4063845b05fe 0x34a009c6410a6a 0x1e0088007001a 0xda2006c2030355)) (q (w 0x6a44aa401182c2 0x3601c800c802b 0x662b2805102e5 0x2d7a018c23b06a1) (w 0x12140044033819a 0x1600282508073 0x2201ec0b312dd 0x47c2638103165e))) (q (q (w 0xb6417d80650f82 0x12240a380cf058a 0x3bc1dc4057800e 0x122424e8baf0012) (w 0x17e003814905a2 0x19604881c70ec5 0x1ae0bb859d1015 0x22b2036c53d1301)) (q (w 0xf64004406f892a 0x126c428407f87a6 0x6642fd81b2810b 0x29615a82968117) (w 0x2122063ca131015 0xdca07bc01b0002 0x3dc4fa41038666 0x30c208fc861022b))))) (q (q (q (q (w 0x7da078c0f108f2 0x3042092ca0b05da 0x430d809d053a 0x162c23086090036) (w 0xfa41f3863c8003 0x54e09f821a829b 0x56606182f51861 0x21240cc81710195)) (q (w 0x28c46584730bf6 0x125c5ec80651282 0x234c2b081d9090a 0x37c34788ef1102) (w 0x2122032c00707de 0x8e411d818f0e9e 0x19446081c1130e 0x19606f86950d6a))) (q (q (w 0x4040ba80e70d01 0x108c34e81bb01fe 0x58606f86910e16 0x7240c2804f02e5) (w 0x2f64021858101a2 0xfbc2b085a5164e 0x13e00382310c22 0x2bbc0f781cf1269)) (q (w 0xa9c02788c10a5e 0xf2c3cb8161054a 0x21241df83c50782 0x1f6c25789bd099a) (w 0x162c44088d300ca 0x1c8c34a86b50d22 0x18ac09f80df0d32 0x170c6018826809f)))) (q (q (q (w 0x1004460832b054a 0x17bc04087df05ae 0x2474385804f112e 0x249c09f80df0d22) (w 0x22d418e87bb10c2 0x22d422b88b50466 0x4444688076809f 0x39402280d70156)) (q (w 0x249c24d804e80cb 0x9bc2164077916a 0x2ac42e385d10146 0xb442b081d9145a) (w 0x230449380ab800e 0x1dc44b84690102 0x22d4027831d10c2 0x19ca027c8b50466))) (q (q (w 0x2d0203bc45d0c62 0x40a068c2b70e8e 0x1b6a072c3330de6 0x2e2c3cb4103872a) (w 0x236c08f804e8223 0x11cc2828794823f 0x1764006840482c3 0x722006c53108e6)) (q (w 0x1c4884165800e 0x5d600382c482db 0x28ba0bcc0070575 0x1c46a417d800e) (w 0x6860038a66830b 0x2e5a0d1c007048d 0x1c5c241a7800e 0x6c600381d88357)))))))) (q (q (q (q (q (w 0x8aa0d9c0070b55 0x1c11241b5800e 0x3b600380ec838f 0x342003c00702bd) (w 0x12e4071415f8166 0x124147829f05da 0x7431680e7008a 0x1a8c07f8101014a)) (q (w 0x1a3c34e870b0ece 0xadc2f480d70d22 0x9c436740458c3e 0x234c27080450152) (w 0x162c07b88df1102 0x78c3ed8c310c22 0x1eec03b87970256 0x218408f806302ae))) (q (q (w 0x1cc0324045809e 0x1a5c35080ff0202 0x2b9436986d50d0e 0x12615b817702ce) (w 0x1eec02480451181 0x1f6c09581570f2e 0x234c0f1806300ee 0x47c07b88df1102)) (q (w 0x21a022c04f10c2 0x594004816103be 0x11d44838b45001a 0x48c0938223052a) (w 0x130417a81590ed2 0x4b43cb87db0462 0x7cc4ff80a90256 0xadc16b8691101a)))) (q (q (q (w 0x47c07b88df01f2 0x2cdc618804f10c2 0x11444b80811182 0x1d8c048800c8093) (w 0x33c0788493024e 0x30c408f84c105ea 0x11444b80811182 0x218402487bb02ae)) (q (w 0x28c5d94065809e 0x9dc0d384370aca 0x1ce0ab8611062e 0x232c02d819b0249) (w 0xe7c04887ef124a 0x68411380f30ec6 0x234c2498073041e 0x16e1f383e31102))) (q (q (w 0xa9402d84bf1765 0xb5c052801d0802 0xccc196870b123a 0x44440486910d26) (w 0x237c2f48071026a 0x2cdc618811f01ee 0x11444b80811182 0x13c43080490f76)) (q (w 0x6202dc0650fb6 0x1edc4a781a702de 0xb5c20082a50b86 0x1d5200cc70b123a) (w 0x19f431f80a50af2 0x107446587110bf6 0x2204469839f0122 0x5a2038c61f0bd2))))) (q (q (q (q (w 0x1edc31f81a70ae6 0x1c446582a50bf6 0x43c0868bb30122 0x1dc440681f30162) (w 0xf7411880190d22 0x17a430f805b0f2e 0x218408f80f711be 0x230459b8c31009e)) (q (w 0x1eec02288970102 0x6603287db0092 0x13a022c8df0c8e 0xb5c3484049892a) (w 0x16e44b8b3703e6 0x16c022848d009d 0x643dd807b055a 0x6600c8add0092))) (q (q (w 0x1161f78b350385 0x13b2006c00d024d 0x1444bc80790f26 0x6d418b816d0ada) (w 0x35424e84c700ce 0x117c41f87810c32 0x32024c28105a2 0x2dc081400d819e)) (q (w 0xd4c253404f82e2 0x10041b884cd07d2 0x1a6448e86f10e46 0x37c19686910d2a) (w 0x572028c0e51012 0x664491839f009e 0x13e06a823b0116 0x50c3ec87b90092)))) (q (q (q (w 0x10e40958139027e 0x17ec467887d0bde 0x126040801f1192 0x100420e85bf1555) (w 0x1a3c1e0891d126e 0x37c02883670d22 0x2b4a028c5fb1012 0x1440a2885f0092)) (q (w 0x193c464887d119e 0x117c21c8ad10bde 0xffa024c01f118a 0x27a4200406592ca) (w 0x1a44347891d126e 0x1c640480df06ce 0x1bc4200814d06e1 0x1943488695123a))) (q (w 0x17ec0cc838880e7 0xdc203cc67d0dc2 0x1e437a871105a6 0x1cc140883d0ae2) (w 0x7c45688af10da 0xd844e440878bde 0x10741b3819b09fe 0x52c3c307fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626472924403017501420973203520),(1,15033172057),(2,4624924244112600487670695349903413),(3,8301904132362797957277),(4,14631420108),(5,15033311297),(6,69521425950588290358050975),(7,16980385998),(8,8449410521610939695156),(9,121),(10,9076816018191838306356),(11,139104932773974),(12,136353871233077),(13,139103321989175),(14,1387177412491960373),(15,2040039),(16,463919145969926151),(17,139104865665236),(18,136904298897473),(19,14228693133),(20,138555176222816),(21,127008962437172),(22,138553499058240),(23,136904298946775),(24,1387177408398270509),(25,74357129229057803783757959),(26,1013427027032145948),(27,138555177050236),(28,139102516789452),(29,1135044003617046582),(30,1261056277866602525),(31,1013432526000717983),(32,4612082364335010324502),(33,4990069520931802880668626459164822),(34,76473634969692232654430358),(35,1032479775533247791200620224529),(36,9187559531929366437941),(37,138555176222785),(39,2821370964774860957175527552814045696419618869),(40,2353021988747794045953250544861216),(41,1139548160517480500),(43,626470505591985433147398660241),(44,1139534415145738326),(45,9150539889655664779296),(46,571695147764778931615472001036682401071121),(47,76473450290568015662784662),(48,55531243479072),(49,1085491219684565152),(50,468422745463062596),(52,1139536065151549495),(53,463926291520258101),(54,1121528813736091861),(55,1139537160098857056),(56,2393611568569308744338331975426080),(57,695757364838330713357800874064),(59,74961702819331208956223608),(60,130870131146944729879863349),(61,1116978477548445729),(62,123158188236896),(63,123709689569425),(64,6778691637),(65,72845455315073572302602373),(66,1139516269377781824),(67,5050874646781373937493158088278069),(68,9335065929974877265975),(69,11400565275742282637365),(70,131951865339932),(71,2072663),(72,1085494519158989007),(73,1139536064345309280),(74,123709689544861),(75,968361341596360756),(76,86321663205428),(77,1135044010328981600),(78,1139534415010627648),(79,86321663090740),(80,138553499058272),(81,1085497266461532336),(82,3791287316303490740561168629418172292432273456),(83,963886880704634934),(85,5132063720829588379337901256974456),(94,1396163717401862163),(95,1035913683048079393),(96,106115556941876),(97,8892199942722308792465),(98,100609676443681),(99,3800484191129607512096),(100,396363499875598358),(101,463919143822065696),(104,4611933745546099138582),(105,9798992004),(116,16979255381),(117,9187491980683735900320),(118,62871669760841433184608308),(122,76473745654667421162971188),(123,1139547060267655288),(125,59489849122829139059260204343345455142),(126,596749970715904510441353879697),(130,4888600521324470866560491344502919),(132,1026937276158443573),(137,1878104954368598069),(138,1117016415599001713),(139,138555176779900),(140,76171219038347235610198157),(141,1135033562149388375),(142,1080963973644083287),(144,16980295766),(148,76473450461726245939486926),(151,5760466794301891623963565037428753),(152,386578382675346380550185570967940657045533),(153,136905305284705),(160,123154966519841),(165,138555175993409),(169,3579064713800132763677),(170,12618036868861905264722),(173,1085494519158644788),(174,4353827948402588303382),(175,4611933745546099154973),(177,8322211925),(178,12483674284),(179,55529364168752),(181,1004420928095117408),(182,106115691282591),(185,72846488364282292471103628),(186,139100905914525),(188,106115557081140),(189,881448370804924729788666847237),(190,139101174472878),(191,89471284018450945624293380),(192,846774597487591476),(193,125905692565556),(194,9335178533707510562868),(195,125905155432500),(196,14363033721),(197,1139533865390080096),(198,86871888109601),(201,123155906043937),(202,51177630859707705304161907528784125958),(206,108210298305266000844955695),(207,9335137992515239993397),(208,132504104681649),(209,959376132037197876),(210,12282388532),(212,12550823988),(213,105015642783903),(214,162734633574436),(215,9335174030108284944436),(216,1139543212245393585),(217,72846340956985430338166943),(221,396349756114501664),(223,20871577622),(224,454911944433221664),(225,139104328786126),(226,139100906020916),(227,7674714833305776300084),(232,123155771826209),(233,13208337187768711634999),(234,117660697174102),(235,1121518367436087502),(238,125350835830836),(240,123709689602254),(241,8892344071655957995679),(242,139100905775156),(243,9335083923479846879284),(249,153948271583264),(252,1491011),(253,549703412597462412191520178318),(255,139100905906228),(256,35062759942487018461372469),(258,123153624596567),(259,1002834194795866254749638639620),(266,1008922871542317109),(269,396363500479750176),(276,56630687997974),(279,16980582614),(281,16643792961),(282,15237474524030059560982),(283,9187564039927511048352),(289,767558491579603399040955498500),(292,10331293660306599215126),(293,16711606324),(295,19608263083712834334675715583677448196),(299,3837319128083958333462),(301,1860043275114045471),(302,139104060145843),(303,68010047279112320812572822),(304,584376917884760118676025540660),(305,8707894651364685422644),(308,1396149973036613654),(313,1121513969188003924),(314,16644751449),(316,16643792983),(318,12953509940),(319,5839167543),(321,22817726549),(322,136354408833144),(326,18791718944),(328,138553900974145),(329,116556286443604),(333,8377402724799645886168793166045222),(336,423386199433322518),(337,153937332674577),(344,96716463925149484414402589),(350,616566985277805979232159326239),(352,76473450452709699157786676),(353,138552693170263),(355,4989982850318530796942535959953552),(357,139101174472756),(359,1396180759362289695),(363,1878049428829863989),(366,136903559659584),(368,136902150684724),(387,139104865665144),(391,8302007728900203085969),(393,463919143822032927),(398,136355549806712),(399,117659959279639),(400,1121518367436087446),(411,136353804124257),(415,18791194679),(416,74962182511230067832971303),(427,12027736550504854511622),(433,15053020597939398524959),(434,1117016416941178908),(437,5839167553),(438,8120885333),(442,15053020595190753755202),(453,15385147562957692182545),(456,37782916756040584928862237),(459,981897982155620454),(460,9187455935386055524416),(476,7637807818416556556438),(496,170427993604127),(502,1603406818850963541),(505,10921553461109404270630),(511,186922882998340),(515,1842030525603495980),(519,28413003779746914973777942),(522,4280108544246585925700),(523,56826413324834500674486412),(525,32040039493021579400593414),(526,102762974789298525183787014),(528,3468384250458057998358),(535,999917878962077846),(547,9076811516241478590662),(566,7181353014),(568,9076770979996205965335),(592,1008928926306238620),(626,136353669718105),(627,13134550210374361849861),(641,396347006328766495),(644,1139547059529613432),(650,6510272597),(652,1139543212379906260),(696,153937533919239),(747,8892339564757392293904),(760,1261056278537674774),(782,37782178872765186451062813),(792,8302007728900203356305),(815,1121521664493649974),(819,1769950938648330244),(824,1842008532686258180),(825,1117016416941883512),(828,1261056276121698321),(830,3547445),(833,136901479456832),(836,1751958533056086060),(841,3449113),(843,3514649),(844,3547417),(846,3416349),(848,3514653),(850,10367601624420723245078),(851,1121519465470361654),(855,63777513578551),(858,3481897),(860,3547433),(861,14942340130748496445506),(868,277330607695589446404865884176),(875,262474420603587145679784525828),(876,1387172460461703173),(880,3547447),(881,125357211492452),(883,3252551),(884,14462706768234515324934),(885,1139537156407820316),(888,3481929),(901,3416373),(905,113260906021007),(907,5704810528),(910,139103322095700),(911,6912925751),(915,6778691616),(917,12886392885),(923,138552828133500),(928,131956429291616),(929,454911945238552605),(945,1117012568181407864),(948,8301967182756440096913),(950,20871118870),(951,262470492037476332793527459884),(953,1121531562716569813),(962,9076883578784258318534),(963,30239120162847),(970,7932955736241568268447),(974,8892357587952733921380),(976,16711688244),(979,589329584920170785998054547488),(995,9335174030110769184956),(1008,1035945022820499553),(1028,48384216432672),(1033,56631627276341),(1040,1121528813736100055),(1041,1117010369560707136),(1042,1387177408264028189),(1045,1121528813736173783),(1048,123159664631894),(1050,136354877857879),(1070,869283245211238428),(1087,108203214755541699464314935),(1097,1387164214929825821),(1105,14905446623357811671084),(1118,126456723021926),(1122,16108011625),(1138,3416421),(1141,3383639),(1143,3383607),(1146,1139536056761974812),(1150,4353854987594686005270),(1154,1139516265283977244),(1156,139103523487844),(1157,8744711522236567945300),(1158,153937534001169),(1161,7121262956101197553687),(1162,9150310206077084893214),(1163,1139528367697477686),(1166,3416405),(1171,138555109081185),(1179,3383655),(1186,105565331103798),(1193,16643727445),(1205,15237433991633413062711),(1209,12544308442111001927748),(1216,136904768676053),(1219,162734499340326),(1222,1265544482787663898),(1226,1531279404549447762),(1230,3726638648796146565142),(1233,67102393593621030745907350),(1236,1026920776303419446),(1238,3246919721187780329503),(1249,1396172513494884383),(1253,105563586043937),(1255,138551351017569),(1270,131953610170422),(1271,2150128559605231334346751075393563),(1275,136355548995704),(1277,8523409190731657134287),(1279,153937533706257),(1281,15237433991633413005350),(1283,1139542662220480540),(1286,1085497268072390852),(1288,55531176370231),(1290,8892344075504450134176),(1291,8302007728900270194847),(1292,8892344072205848141984),(1298,126457864577158),(1302,1139548160853319868),(1309,136352327770232),(1321,136352327729239),(1322,136347764326487),(1325,1130533264211607716),(1327,1531292598688981074),(1328,396352505027805215),(1333,9150553421901131186296),(1344,1121514519011033236),(1348,1333122671084699653),(1349,154488363417638),(1350,468422742979674144),(1352,999917878962077719),(1357,72845418376549429549342860),(1362,8892375605650314944687),(1364,138553900974177),(1366,138551350796352),(1369,16644571233),(1373,277330607695589446404865826832),(1376,139102515888156),(1377,3246906210388898218006),(1378,463926291654434864),(1381,16107700321),(1386,16913399905),(1388,735403486688466248008510922790),(1391,72845455265533977341075596),(1394,1387177408263913501),(1398,107603142224867673168977988),(1401,10367493556174091436087),(1407,22817841237),(1417,16107962433),(1420,35062095778621275825758237),(1427,1139543212245352635),(1434,9076770979996205965462),(1435,16644735065),(1449,1121518367436087431),(1452,136904768757975),(1464,7121262956101197283358),(1468,116561924366485),(1484,136354475212865),(1487,1121512868400496694),(1491,262474420603564631530274086916),(1492,1139547059461750880),(1496,74357830281905344559308966),(1497,1117016416471720056),(1498,108307801612320),(1518,138554573062240),(1522,139103321096220),(1526,396364601669099542),(1527,16107700349),(1530,15033958525),(1536,16644964449),(1540,1013431976446263329),(1553,463924093772275765),(1560,16644489269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x29438880790d4d 0x194442a80870b2e 0x22bc43688c50872 0x15d422f888b0bde) (w 0x12445685fb1166 0x12600c801f08c2 0x6640ae80a90089 0x211a022c5fb0476)) (q (w 0x115c30480450266 0x1072022c01f1192 0x13c4234087816e 0x5143dc885f0502) (w 0x115c2fd8051027e 0x233c43e801f1192 0x231402288950bde 0x6456a864f003e))) (q (q (w 0x12343a040458092 0x57423881c2809f 0xa0441e823b0332 0x22b400183ef0c12) (w 0x22b42fd8741003e 0x2f74052c48d003e 0x4ac068885c8163 0x34619080eb0152)) (q (w 0x23206ac4bf03c1 0x344075812b02be 0x1cac00c80d5091e 0xa045f7408d84ce) (w 0xbc04689ed01a3 0x12405280290162 0x3ea046c019008a 0x1e40cc87110e72)))) (q (q (q (w 0x2152052c5ef0bf6 0x29441e8b130502 0x22b4459888b0aea 0x2314001886d115e) (w 0x22439540b1803e 0xa0445e408984ce 0x27fa06ac01f1082 0x18c43c083cd00e6)) (q (w 0x3c2f784530f46 0xbfc140809d092a 0x38e209808908da 0x114c1df8c0900e1) (w 0x4ac187878280e3 0x1c403980df13fe 0x114c0078905097e 0x22423688510bde))) (q (q (w 0x17ec07186510826 0x6404480d50aea 0xab409e821a80e3 0xa0442f8a0700e7) (w 0x1c444a884708a6 0x2c400f88c50112 0x640248045011a 0x1b64056824e8093)) (q (w 0x5742bc8031003a 0x8ec0cc80a50116 0x7622985fb0bd2 0x225400e80d1108d) (w 0x190c464887d119e 0x231402280490052 0xc60468019003e 0x22ec446844f0149))))) (q (q (q (q (w 0x2102022c26703f2 0x12600f88590502 0x702038c2bd0f95 0x22e43f08457017e) (w 0x22e11d853d003e 0x125c004847102b9 0x18244618457090a 0x6422f83ef0476)) (q (w 0x191430181991026 0xc400c853d0116 0x22e4040888e8117 0x21a058c01f011b) (w 0x1140ae87110aee 0x22ec44685ef00f2 0x66413381f90476 0x2c4022c8130c06))) (q (q (w 0x14f428b808b08ae 0x2672043c0310032 0xacc11f80a90dae 0x70459a8335054e) (w 0x4fc00480c70376 0x126c24287a3092e 0xfbc209846d0c12 0x115c00f884103f2)) (q (w 0x117c140883f02ee 0x191401d408b8032 0x6429e808b0077 0x261a045c0870062) (w 0x73434a8ba70d6a 0x2a3406f81c1066a 0x2fe0bb80c70376 0x31e32f8081173d)))) (q (q (q (w 0xc429e80870116 0x54c3d940878032 0x223c3e382a505a2 0x22e00f8aa9003e) (w 0x82c1c784a1024d 0x16a42d1817d0622 0x6cc0d887c700be 0x7c038890b1132)) (q (w 0x17e27089810b16 0x1e42bb87110839 0x149c13381f9014a 0x66411d815d016e) (w 0x1cca038c5ef0c06 0x235c27d87c70226 0x17c03885470a92 0x57405485270992))) (q (q (w 0x22c30181990476 0x1f1a02fc6451302 0x115c02f407985a2 0x2c4293804480bf) (w 0x1164c0845700be 0x4fc3d180790075 0x20e429385ef00a2 0x7c14081f91082)) (q (w 0x11423680c708ae 0xc420980871302 0x204c455403b8032 0x13440028320808b) (w 0xfbc0f1806302ae 0x11441e400588be 0x7c1408005115a 0x22ec00e888c800b)))))) (q (q (q (q (q (w 0x204c0fc8001006e 0x60588267008a 0x31a00ec2151155 0x1428b80018002) (w 0x1c441e40058a7a 0x22b400188af1116 0x11600f882b0502 0x11405885270001)) (q (w 0x6401d80051302 0x272c05f40018062 0x115c293885b109a 0x140428aac800b) (w 0x400f885910ae 0x64036801907f6 0x15c3e340058062 0x272c3e28783155a))) (q (q (w 0x14441981390286 0x42442885ef00e2 0x21340188457000a 0x442c852710b6) (w 0xa32002c019003e 0x134436a83210d2e 0x123c09587a515ca 0x5dc031848d0052)) (q (w 0x215441588570212 0xc400c8001000a 0x1619988088003 0x160415185d70b41) (w 0x122416b80090d22 0x15841528175093a 0x1cc3d7853d0f8e 0x26c41580031116)))) (q (q (q (w 0x20ac17f806d0ca6 0x11632980008077 0x22e403787430f65 0x24c3a18ac080a3) (w 0x15c246800280af 0xc401d80190296 0x15e02280010032 0x2234229807311e9)) (q (w 0x53c09887ca80bf 0xe7c50c87890d42 0x84410b821d0daa 0x59c449871d065e) (w 0x21945f282ad00d6 0x11b4046805f0102 0x104c00e84610112 0x15c0a5803b003e))) (q (q (w 0x400c8031008a 0x22d200cc3370003 0x218446d8019022a 0xc652a88a6803b) (w 0x194400e403b8002 0x170c11a401d91b6 0x418340458d1e 0x10402280da80af)) (q (w 0xd940008275114e 0x15c46f8279116a 0x11600088a71196 0x19ca02bc3dd0b51) (w 0x107c46083490f0a 0x209457285c302ee 0x229c04788df003a 0x23ac348870b0002))))) (q (q (q (q (w 0x123c3dd80db0d1e 0x22d4618860f0bfa 0x9d445380450032 0x2fb444b40458002) (w 0x413a88a7008a 0x3bc1dc82c6808b 0x52417a82310342 0x4ec4c689fe80bf)) (q (w 0x1da41dc879701c2 0x123c3dd82b70ce6 0x22d448a80f711be 0x2a413a810b0032) (w 0x11405d884905ea 0x1ae4308001114e 0x1be0008c23114d 0x1ccc33e819509f9))) (q (q (w 0x187416b87110b82 0xf942f782b70506 0x2ecc3dd407182c6 0x245412f852700e2) (w 0x20d41a7806f116a 0x42c46988811196 0xbd405c80a904ea 0x229c02280bb1092)) (q (w 0x1ac233889710c2 0x8c402b406f8002 0x16c2aa813b0f2e 0xf9413a82b70722) (w 0x4453889702c6 0x17c0034057803a 0x145445a80570f76 0x230429b84df154a)))) (q (q (q (w 0x225c037860f0102 0x2ec42482f500d6 0x445380450152 0x103a003c861003a) (w 0x2d409682b7096e 0x445380070fb6 0x6445a80f711be 0x12dc150401d90c2)) (q (w 0x1eec2478897016a 0x1f6c00088a7003a 0x112400c88b5000e 0xea003c001114e) (w 0x268a003c0070c8e 0x218200cc1a10616 0x210200ec8df01ee 0x8ba01dc01f0176))) (q (q (w 0x2f72022c0070002 0xa202bc04515aa 0x16e2648001045e 0x1a02fc00700ae) (w 0x15e02b864300b6 0x47202dc0171151 0x7c464885f0502 0x15c00088a50c8e)) (q (w 0x105202bc05f000e 0x191c02d405f8882 0x1c00082dc80d7 0x1ae000800700d6) (w 0x46a037c0450295 0x1c00f8001045e 0x2102038c64500d6 0x7c4568859033e))))))) (q (q (q (q (q (q (w 0x245a039c057000e 0x1cc38f883d091a 0x1eca039c06b0002 0x9fc020888f091e) (w 0x22b4420803b0476 0x1c4039811b0892 0xee003801f00d6 0xefc2318b7109ad)) (q (w 0x95c41c84a5096e 0x149c22482290842 0x10638f883d069e 0x11fc01f8a150011) (w 0xa0a01fc4630916 0x37c3488079923a 0x244c18f803f1072 0x20f422480010082))) (q (q (w 0x1c02b806b0e3e 0x4b424787a28083 0x206095803f0f86 0x106c0aa80790e29) (w 0x8a402f8021015e 0x104040883907ca 0x1c7c4198843107a 0x1cc08d85e90076)) (q (w 0x7c03580570892 0x1caa010c071000e 0x122010c02105fe 0xee003802104ce) (w 0x14414840418ca6 0x10445687730a7a 0x15c00f84490076 0x1c010860b00d6)))) (q (q (q (w 0x8414080068083 0x1160228aad0093 0x21342938449017d 0x4b401a405190b6) (w 0x144095803f0f8a 0x21543b9853d10ae 0x1ac02b80450092 0x10400380210c16)) (q (w 0x194c0378006806b 0x11201ac035007f 0x2740c540418ca6 0x17a4100404581d2) (w 0x1c01d82730d06 0x10402287370042 0x112401a800100d6 0x1e92000c03f00d6))) (q (q (w 0x1644294007825a 0xd604e88988043 0x2010c0211151 0x130400640018026) (w 0xee0488128801b 0x233201cc4970071 0xd4445403f8dd6 0x1060d58794806b)) (q (w 0x52022c1d510a5 0x121401d40158002 0x4c02588de8077 0xb8446f404990c6) (w 0x12602480010026 0x1240098ab31751 0x117c4108aca8097 0x12c22f8821009e))))) (q (q (q (q (w 0x29ac3ed404b8092 0x6641428503086e 0x9f42c088490b4a 0x98c130818302ca) (w 0x171c2e780a3027e 0x97446580390f76 0x6c424d8b2700a6 0xb2c1f785610076)) (q (w 0x407b88b508ae 0xec07b831c8077 0x1e8400980490096 0xc201dc0010096) (w 0x45c018c03b0026 0x7c140811a8093 0xec018805b0092 0x40e28b268093))) (q (q (w 0xc401d822e8097 0xee32380318092 0xa6a024c6450061 0x644451404f91de) (w 0x22d2028c26904da 0x1e1a029c48f0092 0x78c03187db0256 0x191c43089f70332)) (q (w 0x229c02488b50062 0x27ec33940578026 0x22d422e80571196 0x4c45383ef0092) (w 0x14e00980528093 0x1e5c1ee80ed0185 0x12dc579803c80af 0xd241a0403d85d6)))) (q (q (q (w 0x1e9c31d84211406 0x15f433940598176 0x19e402c868e80bf 0x1c7c46580bb0276) (w 0x191445a805f00ae 0x56c01e87db02da 0x1eec29b864710c2 0x112438f88cb00a6)) (q (w 0x400980310092 0xc432288b50916 0x1dbc02840498026 0x14613381f90d76) (w 0x4c018804913ed 0x14e000827c8093 0x212401d805790c2 0x1b4024c0490026))) (q (q (w 0x1643d0885280b3 0x166000803b0092 0x12401887a117dd 0x2162018c0590002) (w 0x12400f871f0f42 0xc601d80310002 0xec01887a11065 0x122018c0010092)) (q (w 0xc601880010496 0xc428484690155 0x13241198861124e 0x232a01dc01311b6) (w 0xb0428c816f0196 0x1a92024c0010062 0x249a02cc0d90192 0x4fc11988610092)))))) (q (q (q (q (q (w 0x139446d803b0f76 0xee00988490062 0xee01d858b1801 0x1e8432981af10c5) (w 0x126322803b0002 0x217a02fc0010f41 0x12400086530f42 0x16a01dc64f0076)) (q (w 0x40c0404982c6 0x1b600081a480d7 0x60a037c0010351 0x40c340718002) (w 0x1e600081e480e7 0x92a040c00103fd 0x40bc40858002 0x2260008096810f))) (q (q (w 0x772045c0010309 0x40d7408d8002 0x25e00081a28127 0x79a04dc00102fd) (w 0x4015409d8002 0x28e000815a8057 0x30204cc0010131 0x404f40a58002)) (q (w 0x2ae00081c6813f 0x3d2057c0010491 0x406240b18002 0x60008010816b) (w 0x22d2008c01311b5 0x180c02740b78026 0x7c008404f8332 0x7445da40b99192)))) (q (q (q (w 0x1f1c058807909ea 0xc018888b0ac2 0x28429e805f10aa 0x22cc00988b500be) (w 0x64c4d640a18076 0x2152058c0030f9e 0x20ac14440bf80be 0x27c06940c185fe)) (q (w 0x30606080a0813f 0x622062c08f0241 0x1422063c0c10062 0x191c0188737045e) (w 0x30a060c0c1018e 0x2832055c3dd0156 0x6fc1f040c78726 0xc444b89530166))) (q (q (w 0x28441580130332 0x5cc08380008193 0xc5c0b680710aca 0x9ac05482390032) (w 0x626080a504d2 0x175424180330ec5 0x15427980d30b92 0x5b42b28173004e)) (q (w 0x6dc0b7820f062e 0x149c0cc8031035a 0x124c04480a51056 0x1cc03540278982) (w 0x1bc0548a6b015e 0xb7c18b81a10032 0x1adc47786970002 0x17fc05280270d62))))) (q (q (q (q (w 0x626081991056 0x6dc09d819d1575 0x1ae449b81f3035a 0x297c38887070d32) (w 0x234c13585c30482 0x9e293819912a6 0xccc10386ab0135 0x1ad434b83ff0ae2)) (q (w 0x1b6c36e86df123a 0x4ec002809a8067 0x72c34486c90d52 0x149c0cc81ad036e) (w 0x16fc0e9841c800b 0x24dc34b8a5f0ae2 0x1acc35886b7123a 0x9c17382e9000a))) (q (q (w 0x245400087bb0066 0x66429380c90fb6 0x234c01d81f909c2 0x17fc00d88df0bce) (w 0x225c060886112a6 0x28441580310026 0x232c0488bb28003 0xbac58c40059056)) (q (w 0x166c06383968067 0x21c0b28317002a 0x28c26f8bb10a1a 0x232c30680910a6e) (w 0x2a402c40159056 0x1e5c389813b024e 0x5b400a818f0156 0xcc3ed89150982)))) (q (q (q (w 0x28c04880050f76 0x17fc4a980011196 0x6c46f85e70076 0x4c44b80c110c2) (w 0x6050882b0062 0xc406282c30089 0x5638f8852800b 0x17c019c71f114d)) (q (w 0x3040008005002a 0x216400f8822802b 0x179c35788a6808b 0xc4149801b0e6e) (w 0xc400a804500be 0x2840608001000a 0x10bc1a4804e8003 0x2b0c06f80a90d1e))) (q (q (w 0x160cc87b9027a 0x1424a864711b9 0x130400988db08c2 0x6644628a610fb2) (w 0x225405084f708a6 0x2e417180310002 0x17fc16740058002 0x217c02f8010802b)) (q (w 0x2252002c001000a 0x217a022c03106d6 0xdb446d804f80be 0x22940228031112a) (w 0x2122000c001000a 0x211c41580058026 0x11601d8001107a 0x191c02ac05f1065)))))))) (q (q (q (q (q (q (q (w 0x245c053884b1092 0x60008031008a 0x17c45a40458ca2 0xec02288550026) (w 0xa601488de80b3 0x17041a48a9102b9 0x285a037c4fb09fe 0x37c1f9812b00fe)) (q (w 0x1bc39c86990d72 0x66424084610982 0x2412037c01b08a6 0x1bc3e28503025a) (w 0x6642ba852108a6 0xa400d886110b2 0xc40098045006a 0x17fc000858b0076))) (q (q (w 0x2b406d403580b2 0xa400d886080df 0xd400f80450026 0x225a01ac0590076) (w 0x232a01dc85100be 0xd202cc85900be 0x142201ac0010c86 0x12632187370092)) (q (w 0x225c321822f0e6d 0xd400980490062 0x12000c0010062 0x4022883300be) (w 0x4c04288968003 0x2432002c0010062 0x4c5cc40359516 0x360d5800c808b)))) (q (q (q (w 0x3c2e883d10085 0x15840008611145a 0xe7c19689ee8087 0xc0c00783ff01fe) (w 0x104c2368211042e 0x254c3dd888104ce 0x7cc348891d0d3a 0x405a8005092a)) (q (w 0x1265bc8a5a801f 0x5bc2488a2d00d6 0x3c18481b9054a 0x1584036803105ca) (w 0x1ad401588cb0a4e 0x7cc34b86e50d2a 0x3e00080b5000a 0x1e5c040814f0019))) (q (q (w 0xac107821d0086 0x122006c001019e 0x6f404e808b0922 0x6e40c7816f0082) (w 0x3c3ed800d036e 0x7cc29386950d6a 0x232c46f85610096 0x1b4018801311b6)) (q (w 0x1400080b50056 0x2143238651008a 0x8c39b40058002 0x21432380050062) (w 0x4c02b40058002 0x404280050002 0x1604c809e8003 0x3619c897309cd))))) (q (q (q (q (w 0x3e15c82ab080d 0x4009808d1169 0xae418805a8047 0x34c02684170105) (w 0xb2002c147000a 0x8c329885f0126 0x52a016c02300be 0xc6011802d0936)) (q (w 0x2022020c02d00f9 0x412021c0030282 0x19c00280cd03f6 0x5ac021814707aa) (w 0x2419880b10112 0x22dc03c8489093a 0x21441e81990082 0x8c00f88ad1166))) (q (q (w 0x215445580311116 0xe2002c001005a 0x18241f7845f166a 0xc03088aa8013) (w 0x2444540318002 0x22dc56180a90062 0xc17181990c8e 0x744011801f115a)) (q (w 0xe0168855000a 0xb400180851079 0xe011805f0046 0x2c00140058c9e) (w 0xac0118005017e 0x1613c80038046 0x273c0018413045d 0x12004c645000a)))) (q (q (q (w 0x230a002c00900be 0xa004c0011212 0xe5fa8005040a 0xc02f8005016d) (w 0x1e3c10e80348007 0x29843e88a17029e 0x145c246888d08a6 0x11845ac81990f3a)) (q (w 0x22fc00988c10902 0xc00d8857113a 0x4c46040058002 0x400288b9003e) (w 0x4c04288c0800b 0x44618005107e 0x142098008800b 0x230402f86e2800b))) (q (q (w 0x1600080050026 0x270a004cad91589 0x4dc17182930eda 0xc4c01f400b8166) (w 0xc26487bb003e 0x90c10b82b08047 0x23bc372800d07da 0x1a3c34b891d11ca)) (q (w 0x114c01185f10d22 0x2cc246800b0bd6 0x17fc1718495026e 0x400184c90052) (w 0x123439387ca8017 0x362648029031a 0x1e2410e8009036d 0x118411b8199029e)))))) (q (q (q (q (q (w 0x2626088970526 0x182011c07b00c1 0x114c01182370256 0x34260848d0012) (w 0x1417184950016 0xc26480130052 0x2e04988608013 0x4c014801b0012)) (q (w 0x8a004c0030992 0x360028897166e 0x20e400dc9a90e2d 0x634246800d010a) (w 0xc2648029092a 0x4ac00d40238002 0x3404282371072 0x8c2608495091a))) (q (q (w 0x400184c90052 0x2c02f80f6801b 0x4c0148009001a 0x229a004c0030992) (w 0x14bc004400b802e 0xc26480290016 0x191c004c013000a 0x644007812e8017)) (q (w 0x1741f084b906c6 0x1a4c34e838b11de 0x7e406b86910d1e 0x4ac17580b304ce) (w 0x1dc03187bb0f2e 0x1400188d3091e 0x170c4ca400d8fb6 0x1a3c48e88ef002a)))) (q (q (q (w 0x2cc06e800f8d22 0x2cc00780da802b 0x1f6c0068897166e 0x14004800b10c2) (w 0x664374400d8026 0x7e454481b70cce 0x3f43cb400f84ce 0xc5c0b6800f00ea)) (q (w 0x15c41b780a90032 0x1ae437880db00de 0x194388870d0d32 0xe7c052833107fe) (w 0x1840a88bb307a2 0x13040f18897166e 0x128c1c183ce801f 0x10dc37383f50e06))) (q (q (w 0xd241d0860d06ae 0x15c41b780590152 0x1bc416f802701b6 0x1c3405586e10d32) (w 0x2bfc03287970e22 0x18400787bb0276 0x78c44b8b370662 0x2c430800d0982)) (q (w 0x4c00280030992 0x362ff80090c56 0x1f12007c6470075 0x114c00a80178c8e) (w 0x17c0098005001e 0x4ac50c8094801f 0x1184004848f001e 0x3e001800d005e))))) (q (q (q (q (w 0x191c347825b00b1 0x5c05982eb01ae 0x7c02f80090026 0x1c3e24015801a) (w 0x17c0078015031a 0x2bb42d24007801a 0x2b14399820f11ca 0xcac323805910fe)) (q (w 0xecc04b8a251502 0x111c5a981d70692 0x182400f85ff0bca 0x1c9c01d400f8006) (w 0x8dc095800f0c8e 0xc00680070982 0x1e0048013000a 0x212400480531475))) (q (q (w 0x2512006c013000e 0x24006805f010a 0x14bc0024007800e 0x2c16e4007800e) (w 0x1e0038013114e 0x26304853f0c35 0x400f88a508c2 0x1c00988db0006)) (q (w 0x13240478028800f 0x4c323800b8006 0xbfc144400d800e 0x1eec224803c801f) (w 0x21240038003091e 0x265200ac0130fb6 0xf94220896b0e0e 0x12dc1758015112e)))) (q (q (q (w 0x212400380050fb6 0x1a3c19f40158026 0x1c224884912d6 0x156c0bd40178026) (w 0x9b402886710b82 0xe2c4778375017a 0x1a44347819711ca 0x2ec09d86791586)) (q (w 0x46200cc52f0bca 0x8c43398a9b0afa 0x12c400c879707ba 0x17f40028017096a) (w 0x3dc46f888111a6 0x232c24787bb0892 0x218400a81510066 0x104c4248003001e))) (q (q (w 0x5e0008013000e 0xd2c1c580470edd 0x108434885bf07d6 0x17f409d867911fa) (w 0x1429780070176 0x15fc08c8ade8033 0xf7411880c3010e 0x6200dc00102a2)) (q (w 0xb7c00d87970c76 0xcc3dd88cb002e 0x234c209848f0892 0x237c00388491102) (w 0x3c430801501ee 0x12007c0030026 0x3c44b88491422 0x294a002c0070026))))))) (q (q (q (w 0x4c003800500a6 0x3e0018025000b 0xdc0008069122d 0x104c001800f0c8e) (w 0x2162007c005000e 0x15400f871f00be 0x2140078005000e 0x1e0088005800a)) (q (w 0x14003800d009d 0x22003c651000b 0x7402f801f0732 0x842c584c90026) (w 0x40018007000a 0x4c00580050c86 0x50c86 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h20 h36 h63 h64 h92 h110 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R (R Z2140 u10 10) u46 46),(R u57 Z3013 57)⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,(R u92 Z1427 92),(R u110 Z2358 110),Z3372⟩,⟨(R (R Z697 u10 10) u46 46),(R u64 Z1615 64),Z2620,Z3689⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),Z2842,Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1201 20),Z2195,(R u57 Z3112 57)⟩,⟨⟨Z504,Z4127,Z504,Z504⟩,(R u85 Z1493 85),(R u110 Z2377 110),Z3456⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),(R u20 Z2654 20),Z3763⟩,⟨Z962,(R u37 Z1959 37),(R Z2906 u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),(R u12 Z2227 12),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1532,Z2415,Z3524⟩,⟨(R u12 Z794 12),Z1758,(R (R Z2697 u84 84) u100 100),Z3817⟩,⟨(R u85 Z1064 85),(R u36 Z2016 36),(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4076,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1325 92),Z2255,(R u64 Z3290 64)⟩,⟨Z618,Z1559,Z2541,Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),Z2790,Z3864⟩,⟨(R u85 Z1108 85),(R Z2059 u100 100),(R u57 Z2949 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),(R u110 Z2144 110),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u110 Z2365 110),Z3401⟩,⟨Z718,(R Z1627 u28 28),Z2639,Z3708⟩,⟨(R Z930 u84 84),(R u37 Z1911 37),(R Z2858 u127 127),Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1218,Z2205,(R Z3155 u127 127)⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,Z1507,(R u63 Z2388 63),Z3488⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u20 Z2660 20),Z3776⟩,⟨(R Z983 u84 84),(R u101 Z1985 101),(R Z2911 u128 128),Z3948⟩⟩,⟨⟨⟨Z262,Z4062,Z262,Z262⟩,(R u121 Z1271 121),(R u36 (R u12 Z2232 12) 36),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,Z1538,Z2435,Z3545⟩,⟨Z806,Z1765,(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2028 36),(R u121 Z2936 121),Z3968⟩⟩,⟨⟨⟨Z336,Z4083,Z336,Z336⟩,(R Z1362 u28 28),(R (R Z2275 u76 76) u100 100),Z3321⟩,⟨Z625,(R u63 Z1571 63),Z2567,Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1839 36),Z2794,Z3875⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R u57 Z2953 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1187 20),(R Z2167 u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1461 21),(R u110 Z2369 110),Z3433⟩,⟨Z735,(R u92 Z1644 92),Z2644,Z3715⟩,⟨(R u20 Z941 20),(R u101 Z1934 101),(R u64 Z2873 64),Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1228,Z2219,Z3193⟩,⟨⟨(R u12 Z517 12),Z4136,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1514,(R u63 Z2394 63),Z3508⟩,⟨Z780,(R u36 Z1726 36),(R u20 Z2665 20),Z3784⟩,⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R u101 Z1995 101),(R u57 Z2918 57),Z3953⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1288,(R u36 Z2237 36),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1542,(R u110 Z2465 110),Z3566⟩,⟨Z813,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨(R u21 Z1081 21),Z2045,(R u121 Z2940 121),Z3973⟩⟩,⟨⟨⟨Z353,Z4087,Z353,Z353⟩,(R Z1366 u28 28),(R u110 (R u101 Z2307 101) 110),Z3327⟩,⟨Z648,Z1582,(R Z2591 u122 122),Z3656⟩,⟨(R u20 Z894 20),(R u36 (R Z1843 u4 4) 36),Z2804,Z3882⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),Z2999,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1194 20),Z2191,(R u92 Z3098 92)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R u85 Z1484 85),(R u110 Z2373 110),Z3439⟩,⟨Z757,Z1659,Z2648,Z3722⟩,⟨(R u20 Z945 20),(R u110 (R u101 Z1939 101) 110),Z2882,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2223,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u12 Z521 12),Z4141,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1520,(R u63 Z2402 63),Z3515⟩,⟨(R u12 Z784 12),Z1732,Z2675,Z3792⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),(R u101 Z1999 101),(R u57 Z2923 57),Z3957⟩⟩,⟨⟨⟨Z300,Z4072,Z300,Z300⟩,(R (R Z1311 u10 10) u28 28),(R u12 Z2242 12),(R u64 Z3279 64)⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u28 28),Z4159,(R (R u12 (R Z588 u10 10) 12) u28 28),(R (R u12 (R Z588 u10 10) 12) u28 28)⟩,Z1546,Z2488,Z3572⟩,⟨Z823,Z1808,Z2770,Z3859⟩,⟨(R u85 Z1104 85),Z2052,(R u121 Z2944 121),Z3977⟩⟩,⟨⟨⟨Z400,Z4092,Z400,Z400⟩,(R u92 Z1375 92),(R u101 Z2316 101),Z3335⟩,⟨Z671,Z1591,Z2615,Z3665⟩,⟨(R u20 Z899 20),(R u101 Z1890 101),(R u63 Z2824 63),Z3896⟩,⟨(R u85 Z1156 85),Z2112,(R u57 Z3003 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R Z2141 u10 10),(R u57 Z3014 57)⟩,⟨⟨Z405,Z4098,Z405,Z405⟩,(R u92 Z1433 92),(R u110 Z2359 110),Z3380⟩,⟨Z705,(R u64 Z1621 64),Z2626,Z3691⟩,⟨Z927,Z1905,Z2851,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1206,Z2196,(R u121 Z3137 121)⟩,⟨⟨Z505,Z4128,Z505,Z505⟩,Z1496,(R u110 Z2380 110),Z3460⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u36 Z2655 36),Z3764⟩,⟨Z980,(R u37 Z1960 37),(R Z2907 u128 128),Z3945⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4059,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u57 Z1251 57),(R u36 Z2228 36),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,Z1533,Z2417,Z3525⟩,⟨(R u12 Z795 12),(R Z1760 u100 100),Z2700,Z3820⟩,⟨(R u85 Z1066 85),(R u36 Z2017 36),(R u57 Z2928 57),Z3965⟩⟩,⟨⟨⟨Z331,Z4077,Z331,Z331⟩,(R u92 Z1328 92),Z2261,Z3317⟩,⟨Z619,(R u63 Z1560 63),Z2562,Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2791,Z3866⟩,⟨(R u85 Z1109 85),Z2064,(R u57 Z2950 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1171 85),(R u110 Z2154 110),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,(R u110 Z2366 110),Z3403⟩,⟨Z724,(R u92 Z1637 92),Z2641,Z3710⟩,⟨(R Z931 u84 84),(R Z1931 u46 46),Z2859,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1222,Z2211,Z3158⟩,⟨⟨(R u12 Z513 12),Z4133,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1510,Z2389,Z3495⟩,⟨Z777,Z1712,(R u36 Z2661 36),Z3780⟩,⟨(R Z985 u84 84),(R u101 Z1986 101),(R u57 Z2914 57),Z3950⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4063,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1274 121),(R u12 Z2233 12),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,Z1539,(R u64 Z2443 64),Z3546⟩,⟨Z807,(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),(R u121 Z2937 121),Z3970⟩⟩,⟨⟨⟨Z343,Z4084,Z343,Z343⟩,(R Z1363 u28 28),Z2276,Z3322⟩,⟨(R Z642 u5 5),(R u63 Z1572 63),Z2579,Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 (R Z1840 u4 4) 36),Z2796,Z3876⟩,⟨Z1128,(R u57 Z2076 57),(R u57 Z2954 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1188 20),Z2170,Z3052⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),(R u110 Z2370 110),Z3434⟩,⟨Z740,Z1646,Z2645,Z3716⟩,⟨(R u20 Z942 20),(R u110 (R u101 Z1936 101) 110),(R u64 Z2874 64),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1229 u84 84),Z2220,(R u110 Z3194 110)⟩,⟨⟨(R u12 Z518 12),Z4137,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1517,(R u63 Z2398 63),Z3509⟩,⟨Z781,(R u36 Z1727 36),(R u36 (R u20 Z2666 20) 36),Z3786⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1996 101),(R u57 Z2919 57),Z3954⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,Z1293,(R u36 (R u12 Z2238 12) 36),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z559 u76 76),Z4156,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1543,(R u110 Z2472 110),Z3568⟩,⟨Z817,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z3841⟩,⟨(R u21 Z1085 21),Z2046,(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨Z369,Z4088,Z369,Z369⟩,(R u92 Z1369 92),(R u110 (R u101 Z2310 101) 110),Z3328⟩,⟨Z654,Z1584,(R Z2592 u122 122),Z3658⟩,⟨(R u20 Z896 20),(R u36 (R Z1844 u4 4) 36),Z2806,Z3885⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R u63 (R u57 Z3000 57) 63),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1195 20),Z2192,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z492,Z4124,Z492,Z492⟩,(R u85 Z1487 85),(R u110 Z2374 110),Z3447⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),(R u36 Z2650 36),Z3724⟩,⟨(R u20 Z946 20),(R u110 (R u101 Z1940 101) 110),Z2889,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1239 57),Z2224,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u12 Z522 12),Z4142,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1527,Z2409,Z3517⟩,⟨(R u12 Z788 12),Z1737,Z2678,Z3810⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u57 Z2924 57),Z3958⟩⟩,⟨⟨⟨Z305,Z4073,Z305,Z305⟩,(R (R Z1312 u10 10) u28 28),(R u36 (R u12 Z2243 12) 36),(R u64 Z3280 64)⟩,⟨⟨(R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28),Z4162,(R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28),(R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28)⟩,Z1547,(R u57 Z2490 57),Z3574⟩,⟨(R Z826 u76 76),Z1809,Z2771,Z3861⟩,⟨(R u85 Z1105 85),Z2053,(R (R u121 Z2945 121) u122 122),Z3978⟩⟩,⟨⟨⟨Z401,Z4093,Z401,Z401⟩,Z1393,(R u101 Z2320 101),Z3337⟩,⟨Z674,Z1596,Z2616,Z3668⟩,⟨Z902,(R u101 Z1894 101),Z2829,Z3897⟩,⟨(R u85 Z1157 85),Z2117,(R u63 (R u57 Z3010 57) 63),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R (R Z2142 u10 10) u46 46),(R u57 Z3015 57)⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u110 Z2361 110),Z3388⟩,⟨(R u110 Z706 110),(R u64 Z1622 64),Z2630,Z3694⟩,⟨Z928,(R u37 Z1906 37),(R Z2854 u127 127),Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1216,Z2198,(R u121 Z3138 121)⟩,⟨⟨(R Z506 u76 76),Z4129,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1500,Z2382,Z3463⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),(R u20 Z2656 20),Z3774⟩,⟨Z981,(R u37 Z1961 37),(R Z2909 u128 128),Z3946⟩⟩,⟨⟨⟨Z258,Z4060,Z258,Z258⟩,(R u121 Z1265 121),(R u12 Z2230 12),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,Z1536,Z2421,Z3528⟩,⟨(R u12 Z796 12),(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨(R u85 Z1068 85),(R u36 Z2022 36),(R u57 Z2929 57),Z3966⟩⟩,⟨⟨⟨Z334,Z4081,Z334,Z334⟩,(R Z1339 u122 122),(R (R Z2271 u76 76) u100 100),Z3318⟩,⟨Z621,(R u63 Z1563 63),Z2563,Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1815 u100 100),Z2792,Z3868⟩,⟨(R u85 Z1110 85),(R u57 Z2067 57),(R u57 Z2951 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,(R u110 Z2156 110),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1449 21),(R u110 Z2367 110),Z3427⟩,⟨Z730,(R u92 Z1638 92),Z2642,Z3712⟩,⟨(R Z932 u84 84),(R u101 Z1932 101),(R u64 Z2861 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,Z2217,(R Z3183 u46 46)⟩,⟨⟨(R u12 Z515 12),Z4134,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1512,(R u63 Z2390 63),Z3500⟩,⟨(R u12 Z778 12),(R u36 Z1723 36),(R u20 Z2662 20),Z3782⟩,⟨(R u20 Z990 20),(R u101 Z1987 101),(R u57 Z2916 57),Z3951⟩⟩,⟨⟨⟨Z284,Z4065,Z284,Z284⟩,(R u121 Z1277 121),(R u36 Z2234 36),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,Z1540,(R Z2457 u46 46),Z3563⟩,⟨Z811,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨(R u21 Z1078 21),(R u36 Z2030 36),(R u121 Z2938 121),Z3971⟩⟩,⟨⟨⟨Z346,Z4085,Z346,Z346⟩,(R Z1364 u28 28),(R u37 Z2291 37),Z3323⟩,⟨Z645,(R u63 Z1573 63),(R Z2588 u122 122),Z3652⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 (R Z1841 u4 4) 36),Z2797,Z3880⟩,⟨Z1129,(R u57 Z2080 57),(R u57 Z2955 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z1189 20),Z2187,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),(R u110 Z2371 110),Z3436⟩,⟨Z747,(R u92 Z1649 92),Z2646,Z3718⟩,⟨(R u20 Z943 20),(R u101 Z1937 101),Z2875,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1230 u84 84),Z2221,(R u110 Z3204 110)⟩,⟨⟨(R u12 Z519 12),Z4138,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1518,(R u63 Z2399 63),Z3512⟩,⟨(R u12 Z782 12),(R u36 Z1728 36),(R u36 (R u20 Z2667 20) 36),Z3789⟩,⟨(R (R u20 (R Z1013 u4 4) 20) u28 28),(R u101 Z1997 101),(R u57 Z2921 57),Z3955⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,(R (R Z1309 u10 10) u28 28),(R u12 Z2239 12),(R u64 Z3277 64)⟩,⟨⟨(R Z562 u76 76),Z4157,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1544,(R u110 Z2474 110),Z3569⟩,⟨Z818,Z1785,Z2753,Z3854⟩,⟨Z1102,Z2047,(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨Z373,Z4089,Z373,Z373⟩,(R u92 Z1372 92),(R u110 (R u101 Z2311 101) 110),Z3331⟩,⟨(R Z666 u69 69),Z1585,(R Z2593 u122 122),Z3660⟩,⟨(R u20 Z897 20),(R u37 (R Z1888 u5 5) 37),(R u63 Z2811 63),Z3886⟩,⟨(R u21 Z1145 21),(R u121 Z2102 121),(R u57 Z3001 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1199 20),Z2193,Z3105⟩,⟨⟨Z495,Z4125,Z495,Z495⟩,(R u85 Z1488 85),(R u110 Z2375 110),Z3452⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R u20 Z2651 20),Z3756⟩,⟨Z954,(R u101 Z1941 101),Z2898,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),(R u36 Z2225 36),(R u63 Z3227 63)⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,Z1529,Z2412,Z3519⟩,⟨(R u12 Z789 12),Z1755,Z2684,Z3813⟩,⟨(R u85 Z1060 85),Z2009,(R u57 Z2925 57),Z3959⟩⟩,⟨⟨⟨Z308,Z4074,Z308,Z308⟩,(R (R Z1314 u10 10) u28 28),Z2250,(R u64 Z3283 64)⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u28 28),Z4163,(R (R u12 (R Z590 u4 4) 12) u28 28),(R (R u12 (R Z590 u4 4) 12) u28 28)⟩,Z1551,Z2511,Z3577⟩,⟨Z830,Z1810,Z2776,Z3862⟩,⟨(R u85 Z1106 85),Z2057,(R u57 Z2947 57),Z3979⟩⟩,⟨⟨⟨Z402,Z4095,Z402,Z402⟩,(R u92 Z1421 92),(R u101 Z2322 101),Z3339⟩,⟨(R (R Z693 u10 10) u46 46),(R Z1601 u127 127),Z2618,Z3670⟩,⟨Z903,(R u101 Z1895 101),Z2838,Z3899⟩,⟨(R u85 Z1158 85),(R Z2138 u46 46),(R u63 (R u57 Z3011 57) 63),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1169 85),(R (R Z2143 u10 10) u46 46),(R u121 Z3027 121)⟩,⟨⟨(R Z429 u10 10),Z4100,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 Z2362 110),Z3395⟩,⟨(R u110 Z715 110),(R u64 Z1626 64),Z2636,Z3707⟩,⟨Z929,(R u37 Z1908 37),(R Z2856 u127 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1217,Z2201,(R u121 Z3150 121)⟩,⟨⟨(R Z507 u76 76),Z4130,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1506,(R u63 Z2385 63),Z3465⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R u36 (R u20 Z2657 20) 36),Z3775⟩,⟨Z982,(R u37 Z1971 37),(R Z2910 u128 128),Z3947⟩⟩,⟨⟨⟨Z261,Z4061,Z261,Z261⟩,(R u121 Z1268 121),(R u36 Z2231 36),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1537,Z2426,Z3539⟩,⟨Z805,(R Z1762 u100 100),(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨(R u85 Z1069 85),(R u36 Z2024 36),(R u121 Z2935 121),Z3967⟩⟩,⟨⟨⟨Z335,Z4082,Z335,Z335⟩,Z1341,(R (R Z2273 u76 76) u100 100),Z3319⟩,⟨Z622,(R u63 Z1566 63),Z2565,Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),Z2793,Z3874⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R u57 Z2952 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u110 Z2161 110),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1452 21),(R u110 Z2368 110),Z3432⟩,⟨Z731,(R u92 Z1643 92),Z2643,Z3713⟩,⟨Z936,(R u110 (R u101 Z1933 101) 110),(R u64 Z2868 64),Z3910⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4047,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1224,Z2218,(R u110 Z3192 110)⟩,⟨⟨(R u12 Z516 12),Z4135,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1513,(R u63 Z2392 63),Z3501⟩,⟨Z779,(R u36 Z1724 36),(R u36 (R u20 Z2663 20) 36),Z3783⟩,⟨(R u20 Z993 20),(R u101 Z1988 101),(R u57 Z2917 57),Z3952⟩⟩,⟨⟨⟨Z285,Z4066,Z285,Z285⟩,Z1282,(R u12 Z2236 12),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1541,(R u110 Z2462 110),Z3564⟩,⟨Z812,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨(R u21 Z1080 21),Z2035,(R u121 Z2939 121),Z3972⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4086,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1365 u28 28),(R u110 (R u101 Z2304 101) 110),Z3325⟩,⟨Z647,Z1580,(R Z2589 u122 122),Z3653⟩,⟨Z883,(R u36 (R Z1842 u4 4) 36),Z2803,Z3881⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u57 Z2956 57),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,(R u20 Z1193 20),Z2188,(R u92 Z3087 92)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R u85 Z1482 85),(R u110 Z2372 110),Z3437⟩,⟨Z749,(R Z1656 u128 128),Z2647,Z3721⟩,⟨(R u20 Z944 20),(R u101 Z1938 101),(R u64 Z2879 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1231 u84 84),Z2222,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z520 12),Z4139,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1519,(R u63 Z2401 63),Z3514⟩,⟨(R u12 Z783 12),Z1729,Z2674,Z3791⟩,⟨(R (R u20 (R Z1014 u4 4) 20) u28 28),(R u101 Z1998 101),(R u57 Z2922 57),Z3956⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1310 u28 28),(R u36 (R u12 Z2241 12) 36),(R u64 Z3278 64)⟩,⟨⟨(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),Z4158,(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28)⟩,Z1545,(R Z2486 u128 128),Z3570⟩,⟨Z819,Z1791,Z2764,Z3858⟩,⟨(R u85 Z1103 85),Z2051,(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4090,(R Z378 u4 4),(R Z378 u4 4)⟩,(R u92 Z1373 92),(R u101 Z2313 101),Z3333⟩,⟨(R Z669 u69 69),Z1587,Z2594,Z3661⟩,⟨(R u20 Z898 20),(R u101 Z1889 101),(R u63 Z2823 63),Z3891⟩,⟨Z1154,(R u121 Z2106 121),(R u57 Z3002 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1200 20),Z2194,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z502,Z4126,Z502,Z502⟩,(R u85 Z1490 85),(R u110 Z2376 110),Z3454⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),(R u36 Z2653 36),Z3758⟩,⟨Z956,Z1958,Z2904,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),Z2226,(R u63 Z3237 63)⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,Z1530,Z2413,Z3521⟩,⟨(R u12 Z790 12),Z1757,(R (R Z2696 u84 84) u100 100),Z3816⟩,⟨(R u85 Z1062 85),Z2011,(R u57 Z2926 57),Z3962⟩⟩,⟨⟨⟨Z309,Z4075,Z309,Z309⟩,(R u92 Z1316 92),Z2252,(R u64 Z3284 64)⟩,⟨⟨(R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28),Z4165,(R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28),(R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28)⟩,Z1553,(R u121 Z2516 121),Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2777,Z3863⟩,⟨(R u85 Z1107 85),(R Z2058 u100 100),(R u57 Z2948 57),Z3983⟩⟩,⟨⟨⟨Z403,Z4096,Z403,Z403⟩,(R u92 Z1424 92),(R u110 Z2356 110),Z3341⟩,⟨(R (R Z694 u10 10) u46 46),Z1606,Z2619,Z3672⟩,⟨Z908,(R u101 Z1898 101),Z2839,Z3901⟩,⟨(R u85 Z1159 85),(R (R Z2139 u10 10) u46 46),(R u63 (R u57 Z3012 57) 63),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
