import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 155653) (lf 128104984289447) (lf 1679437) (lf 3227907)) (node (lf 110512261111941) (lf 3691421747) (lf 16846119067) (lf 3408201)) (node (lf 47830433718279) (lf 12416639145) (lf 15638241449) (lf 15033565200)) (node (lf 123705863954577) (lf 35738221944865) (lf 2023603) (lf 15302418532))) (node (node (lf 4630683653) (lf 3288703013) (lf 1695823) (lf 3408153)) (node (lf 113811198828687) (lf 33538661720085) (lf 15101206689) (lf 3408215)) (node (lf 18143619751945) (lf 16845873339) (lf 62129722662989) (lf 15033663516)) (node (lf 29139809902597) (lf 6778593349) (lf 7986667575) (lf 1925344))) (node (node (lf 4765048839) (lf 4228259887) (lf 123709085573321) (lf 3162411)) (node (lf 14161207443) (lf 93696104730989123407855654) (lf 1044961022799544484) (lf 3359079)) (node (lf 87421711769747) (lf 139100906021021) (lf 132507192058063) (lf 1835171)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 16980599003) (lf 17047715966))) (node (node (lf 22541666230281) (lf 26941189333009) (lf 5973401671) (lf 3277117)) (node (lf 3557007381) (lf 1515577) (lf 57731273498697) (lf 3539313)) (node (lf 720663361889681550) (lf 69823350956079) (lf 16175194289) (lf 109963377180726)) (node (lf 127004935774343) (lf 110514274869385) (lf 17114718399) (lf 127004935774343)))) (node (node (node (lf 1335429) (lf 8560118009301034123400) (lf 6241755205) (lf 3350935)) (node (lf 110512261243017) (lf 3691405331) (lf 6241755165) (lf 3539273)) (node (lf 47832446984199) (lf 12416622761) (lf 132506789159081) (lf 100065759117336)) (node (lf 123705863905425) (lf 11806208975238511067168) (lf 1859763) (lf 17047249022))) (node (node (lf 13221568645) (lf 7315365933) (lf 909391) (lf 3522841)) (node (lf 6493974569610265067656) (lf 93091568007182266614972436) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 84628054252200188107194376) (lf 16845856923) (lf 139104396091621) (lf 98966650126366)) (node (lf 55528894275589) (lf 6778560517) (lf 17114783927) (lf 126459138850916))) (node (node (lf 11208351879) (lf 91277957943850287122137102) (lf 114912724066449) (lf 3457327)) (node (lf 1220629) (lf 93696104730988573316399126) (lf 108203214782563847118798918) (lf 3506535)) (node (lf 120407194820755) (lf 103915996946589) (lf 131407143362735) (lf 2064547)) (node (lf 56628003282983) (lf 127007486173319) (lf 9372081034554964132026) (lf 56628003282983))) (node (node (lf 79790579942186610048679940) (lf 62126769446957) (lf 1777753) (lf 3440961)) (node (lf 99516071190675) (lf 35737953558569) (lf 57731273269289) (lf 3252619)) (node (lf 1318945) (lf 106115691405495) (lf 1007733) (lf 131953610063926)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 2089201) (lf 6715398561535624495238)))) (node (node (node (lf 1597575) (lf 1433773) (lf 15906513101) (lf 3178761)) (node (lf 112710479126669) (lf 12550856883) (lf 123709890863261) (lf 3293515)) (node (lf 87421443301511) (lf 12416524441) (lf 909419) (lf 15033630744)) (node (lf 811043) (lf 581699) (lf 7852564533) (lf 131954818023496))) (node (node (lf 13221666949) (lf 12684992677) (lf 16040714439) (lf 3195173)) (node (lf 7674638256168252833928) (lf 103915996881045) (lf 59930162520101) (lf 3514795)) (node (lf 119307280490633) (lf 35738222026781) (lf 139104127590573) (lf 125354929586206)) (node (lf 95119098552453) (lf 125907840311429) (lf 1908921) (lf 139653278580836))) (node (node (lf 13356032135) (lf 12819226791) (lf 8855446076609906966672) (lf 3473717)) (node (lf 1946329107) (lf 101717107859607) (lf 9076870068535266394310) (lf 3342701)) (node (lf 51131384602653) (lf 9298023808194401697964) (lf 1974385) (lf 15033761832)) (node (lf 56628540203047) (lf 40136939708425) (lf 16980484285) (lf 56628540203047))) (node (node (lf 110510650499207) (lf 62126769446929) (lf 5973286937) (lf 3547567)) (node (lf 99516071190661) (lf 35737953542169) (lf 62129453998121) (lf 3416479)) (node (lf 35736342732817) (lf 140200551866551) (lf 974899) (lf 15033958464)) (node (lf 22542605918217) (lf 8560262142083443753096) (lf 2072801) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 1532079) (lf 13758931085) (lf 3522835)) (node (lf 87420906365063) (lf 33538661834789) (lf 8523538511) (lf 3473749)) (node (lf 100615985488007) (lf 8254890043) (lf 1958123) (lf 10940022812)) (node (lf 1859747) (lf 1728707) (lf 8523800663) (lf 2064470))) (node (node (lf 2617319431) (lf 15906349229) (lf 1712209) (lf 3408169)) (node (lf 10134659219) (lf 846776247694688404) (lf 107598678058756990325784612) (lf 3391845)) (node (lf 7969822186296669536392) (lf 11658617006051033448476) (lf 69826572574823) (lf 12080930868)) (node (lf 125905424130181) (lf 47834058006599) (lf 8523833435) (lf 2064491))) (node (node (lf 40133852209159) (lf 16040583343) (lf 1531274456746983444) (lf 3408183)) (node (lf 1946361877) (lf 9076653869361651925142) (lf 9076870068535266164902) (lf 3441009)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 13577312605488510992432) (lf 15033860148)) (node (lf 100617059377319) (lf 99135754527523827993837576) (lf 8523833407) (lf 100617059377319))) (node (node (lf 84122371432581) (lf 132503030833321) (lf 14564270233) (lf 3211591)) (node (lf 1237015) (lf 101717107974313) (lf 15638257865) (lf 3441023)) (node (lf 88521357631633) (lf 9371810785588751548590) (lf 13651140118578578866226) (lf 139650862661696)) (node (lf 89464347826477860678582280) (lf 1695939) (lf 1144052859925168320) (lf 89464347826477860678582280))))) (node (node (node (node (lf 9518817198302440767492) (lf 6789194545579406164104) (lf 5436448837) (lf 3252619)) (node (lf 92919001391241) (lf 3959857203) (lf 1126020867820241050) (lf 3424585)) (node (lf 47832447000599) (lf 12416639129) (lf 128108474212521) (lf 16912613392)) (node (lf 88521223381137) (lf 11806208975238779568176) (lf 2056419) (lf 1925315))) (node (node (lf 4630814725) (lf 4094042157) (lf 663631) (lf 3424537)) (node (lf 927837190414786694) (lf 93089501971846011145191444) (lf 1013430876934635680) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 12819325083) (lf 62129722662957) (lf 125354795368476)) (node (lf 55528894308389) (lf 4899512325) (lf 2089207) (lf 16107962480))) (node (node (lf 10134560903) (lf 7449485359) (lf 114912858284177) (lf 3244331)) (node (lf 12013756563) (lf 93696104730989123407855638) (lf 1062977070777794724) (lf 3408231)) (node (lf 102815008792731) (lf 106115557138605) (lf 132507192058031) (lf 15302156388)) (node (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 16980598971) (lf 8412490009117514285188))) (node (node (lf 40133852274697) (lf 62126769446959) (lf 5973401623) (lf 3350935)) (node (lf 3556941829) (lf 35737953558581) (lf 57731273498665) (lf 3359091)) (node (lf 855771900802187414) (lf 69823350956063) (lf 16175177905) (lf 15033876534)) (node (lf 127005875364007) (lf 119310502125705) (lf 140204578824383) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 8560118009301034107016) (lf 7315497029) (lf 3416479)) (node (lf 7379454313395251101828) (lf 12282405043) (lf 1567303803656044572) (lf 3162443)) (node (lf 84022336846697872777953286) (lf 12416622745) (lf 15638012073) (lf 105563317338136)) (node (lf 123708011454617) (lf 11806208974138999439392) (lf 1728691) (lf 15034024008))) (node (node (lf 11074117765) (lf 11879686309) (lf 14027448519) (lf 3195163)) (node (lf 7674566190327676371080) (lf 93091568025198314593222676) (lf 15504023779) (lf 3178845)) (node (lf 84122774184073) (lf 9224227824150620029082) (lf 132507057823949) (lf 105563719991326)) (node (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 16577781943) (lf 15301697636))) (node (node (lf 13355835527) (lf 11879702695) (lf 132506252353741) (lf 3375413)) (node (lf 15944596496403) (lf 105015777091763) (lf 108203214782563847118798886) (lf 3539303)) (node (lf 981886983952621714) (lf 139100905971885) (lf 9372026984762366017710) (lf 17046986878)) (node (lf 30239321546759) (lf 927851487757353094) (lf 16980599021) (lf 30239321546759))) (node (node (lf 79791760533807327459983364) (lf 35737416572945) (lf 5973401673) (lf 3473729)) (node (lf 99516339626131) (lf 35737953558553) (lf 62129454227529) (lf 3449251)) (node (lf 35736342749213) (lf 106115691372719) (lf 958563) (lf 16912924726)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 2089185) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 1417379) (lf 14027432077) (lf 3211529)) (node (lf 95118293049477) (lf 12282388627) (lf 139103053652125) (lf 3342667)) (node (lf 100615985504407) (lf 7084382990303170461848) (lf 876643) (lf 16912678936)) (node (lf 1351843) (lf 811075) (lf 958517) (lf 16913072200))) (node (node (lf 13221798021) (lf 11611185293) (lf 13893165199) (lf 3309861)) (node (lf 1204243) (lf 846777897163571364) (lf 57731139018789) (lf 3309923)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 8855504637150434525356) (lf 126454441230366)) (node (lf 125905692598437) (lf 918844288368394372) (lf 1777849) (lf 15435915366))) (node (node (lf 1122313) (lf 11745419407) (lf 14698569875) (lf 3506485)) (node (lf 3556941843) (lf 105015642742935) (lf 9076870068535266394278) (lf 3285391)) (node (lf 103914386137229) (lf 9298023808194401632412) (lf 62129856946257) (lf 16912810024)) (node (lf 56628540137479) (lf 44535120453641) (lf 1139548160517701820) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 15101272265) (lf 3178821)) (node (lf 99516339626117) (lf 31339638497305) (lf 15638257893) (lf 3359103)) (node (lf 35736342700049) (lf 105015642808479) (lf 1007715) (lf 125357211287616)) (node (lf 89462576903014139050622984) (lf 12175328519692063703106) (lf 2072769) (lf 89462576903014139050622984)))) (node (node (node (lf 2483101701) (lf 1532067) (lf 15906611405) (lf 3178773)) (node (lf 96217938927759) (lf 29140480991253) (lf 8523538463) (lf 3490133)) (node (lf 711652314142883974) (lf 8254906427) (lf 1925347) (lf 100066027552796)) (node (lf 1351717) (lf 1859779) (lf 8523800631) (lf 15302656100))) (node (node (lf 4764803079) (lf 15906218125) (lf 62127843434569) (lf 3424553)) (node (lf 10403094675) (lf 846777897163456660) (lf 107598678076773038304034852) (lf 3457381)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 62129856897071) (lf 12886237248)) (node (lf 125906229502117) (lf 56630687899719) (lf 8523833403) (lf 2064619))) (node (node (lf 22541666164741) (lf 16040452239) (lf 1531287651155116052) (lf 3473719)) (node (lf 1677893637) (lf 9076626847213796245654) (lf 9076870067985174806694) (lf 3457393)) (node (lf 8117414155484147122316) (lf 35738356211759) (lf 13577312605488242360368) (lf 16912908340)) (node (lf 127005338443943) (lf 99135754527527676485877768) (lf 8523735103) (lf 127005338443943))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 123159866572952) (lf 3227975)) (node (lf 30238247673875) (lf 101717107974297) (lf 15638257833) (lf 3473791)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 2056439) (lf 1597526)) (node (lf 89464347826477860678565896) (lf 1794255) (lf 3162371) (lf 89464347826477860678565896))))) (node (node (node (node (lf 1106053) (lf 8560118009301034123428) (lf 6241787981) (lf 3293443)) (node (lf 110511187435657) (lf 3557187603) (lf 1810525) (lf 3457353)) (node (lf 47832446984211) (lf 12953526453) (lf 16175145161) (lf 10939990040)) (node (lf 123705863938201) (lf 11806208975238779568160) (lf 2056403) (lf 2064451))) (node (node (lf 10000343173) (lf 7315267629) (lf 647239) (lf 3473689)) (node (lf 18143082831881) (lf 93091568025198314593337380) (lf 1859683) (lf 3473751)) (node (lf 84628054252196339615170568) (lf 16845889723) (lf 13429734148749316948012) (lf 16912711708)) (node (lf 55528088969221) (lf 55530236715013) (lf 2023655) (lf 2064608))) (node (node (lf 11208302727) (lf 7449468967) (lf 123709085573265) (lf 3260715)) (node (lf 14161240211) (lf 93696104703966975552176150) (lf 1892455) (lf 3424615)) (node (lf 120407194837147) (lf 106115557138589) (lf 140203773452495) (lf 15436374118)) (node (lf 1368103) (lf 127007486189767) (lf 17114816699) (lf 1368103))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 5839052823) (lf 3375425)) (node (lf 83417800140907063963435012) (lf 31339772813353) (lf 62129454243913) (lf 3391859)) (node (lf 855771900802187406) (lf 69823216705591) (lf 16174948529) (lf 126456051843126)) (node (lf 127005338427527) (lf 119310502109321) (lf 1148555360443678910) (lf 127005338427527)))) (node (node (node (lf 1204359) (lf 385069) (lf 7315628109) (lf 3547567)) (node (lf 86321394720901) (lf 12550840499) (lf 123709890977949) (lf 3244363)) (node (lf 87421443301523) (lf 12953526441) (lf 8855486620552901755048) (lf 13087473688)) (node (lf 303139) (lf 12953575613) (lf 1126035161941164210) (lf 125357748158536))) (node (node (lf 13221601413) (lf 12685025453) (lf 16040730831) (lf 3326241)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 8634112179769926238370) (lf 3277149)) (node (lf 119307280507029) (lf 1548349) (lf 132507057823917) (lf 109961766567966)) (node (lf 88255274414894044026257412) (lf 125907840344261) (lf 2023609) (lf 131956697071716))) (node (node (lf 11208417415) (lf 12819243183) (lf 123709085556881) (lf 3391797)) (node (lf 29138736029715) (lf 101717107957927) (lf 108203214755541699262988326) (lf 3178861)) (node (lf 1286173) (lf 139100905971869) (lf 8855513644349823500462) (lf 100066832859176)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 16980598973) (lf 56628540153895))) (node (node (lf 79791760605864921497911300) (lf 62126769446953) (lf 5973401625) (lf 3506497)) (node (lf 86321931657349) (lf 31339772715033) (lf 62129454227497) (lf 3187075)) (node (lf 35736342749209) (lf 106115691372703) (lf 958515) (lf 139650191573046)) (node (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 2089153) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 1532077) (lf 14832738501) (lf 3326217)) (node (lf 918828891648401540) (lf 6863008549520194945170) (lf 8523571287) (lf 3375445)) (node (lf 100615582834823) (lf 4228358203) (lf 1007723) (lf 139648178307096)) (node (lf 1368227) (lf 1614019) (lf 2023543) (lf 139651399532616))) (node (node (lf 1105927) (lf 15906218149) (lf 16040714383) (lf 3309863)) (node (lf 1543675923) (lf 846777897163571348) (lf 107598678076773038304280644) (lf 3342691)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 9298240007368015970476) (lf 131951999451166)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 135255501242552) (lf 16913317990))) (node (node (lf 22541129293831) (lf 16040452263) (lf 119860928987282) (lf 3522869)) (node (lf 15944596496389) (lf 7010591510958326464662) (lf 8781695141208057757862) (lf 3375473)) (node (lf 8117288054694580748428) (lf 1564735) (lf 62129856946225) (lf 100067638165556)) (node (lf 88858040197222780681601030) (lf 44535120437257) (lf 2089087) (lf 88858040197222780681601030))) (node (node (lf 110511187370119) (lf 132503030849705) (lf 123709622395033) (lf 3227973)) (node (lf 702645114753925252) (lf 35737953443865) (lf 128108608659625) (lf 3383707)) (node (lf 10625473221738958618640) (lf 140200551833775) (lf 1007667) (lf 15772155968)) (node (lf 89464347826477860678582308) (lf 1695949) (lf 1974497) (lf 89464347826477860678582308)))) (node (node (node (lf 4630585349) (lf 1053944579064430754) (lf 14832738445) (lf 3211543)) (node (lf 113810124972175) (lf 33538930286613) (lf 8523472927) (lf 3539285)) (node (lf 1253401) (lf 12819341499) (lf 2056427) (lf 105563585773596)) (node (lf 29140078370853) (lf 1613893) (lf 7986798679) (lf 15436873830))) (node (node (lf 2617434119) (lf 1433647) (lf 62127843418185) (lf 3457321)) (node (lf 14161191059) (lf 1499191) (lf 1062977070778040516) (lf 3506533)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 69826572574799) (lf 1335382)) (node (lf 125905692565637) (lf 47833655336967) (lf 8255135803) (lf 16913399920))) (node (node (lf 40133852209157) (lf 8781505959783715618958) (lf 1531287650886516756) (lf 3506487)) (node (lf 3556974613) (lf 9076653869361651826838) (lf 1908841) (lf 3482023)) (node (lf 8117414157133615890572) (lf 35738356211743) (lf 13577312604388730732592) (lf 139650057355316)) (node (lf 100616656707719) (lf 99135754527527676485861384) (lf 14093884496544902529086) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 8855301943827497320592) (lf 761947) (lf 3342663)) (node (lf 47830433718291) (lf 12416639157) (lf 128108608430249) (lf 3506559)) (node (lf 88521357598865) (lf 1581121) (lf 2023651) (lf 1835075)) (node (lf 97318121824421) (lf 1794243) (lf 3187075) (lf 97318121824421))))) (node (node (node (node (lf 1204357) (lf 8560118005452542083208) (lf 7315529805) (lf 3326211)) (node (lf 110512261177481) (lf 3959873587) (lf 6241869853) (lf 3490121)) (node (lf 47832447049751) (lf 101716973658265) (lf 16175145129) (lf 98966247473176)) (node (lf 123705863938193) (lf 11806208975238779502624) (lf 2056371) (lf 2064579))) (node (node (lf 11074084997) (lf 4094009381) (lf 7449731143) (lf 3490073)) (node (lf 114908697059465) (lf 93091568025198314593337364) (lf 6913040483) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 12550824091) (lf 13429720636300764741676) (lf 139648446742556)) (node (lf 55528894341157) (lf 6778626117) (lf 2023607) (lf 17047486590))) (node (node (lf 13355786375) (lf 7449600047) (lf 123709085556937) (lf 3309867)) (node (lf 7748434236364146507923) (lf 93696104730989123407757334) (lf 61029808136231) (lf 3457383)) (node (lf 120407060603027) (lf 139101174472885) (lf 140203773452463) (lf 2064419)) (node (lf 30239724216359) (lf 127007083520135) (lf 16846119099) (lf 30239724216359))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 12618104419557713690646) (lf 3408193)) (node (lf 86321931657363) (lf 31339772813337) (lf 62129454243881) (lf 3539315)) (node (lf 855771900802154638) (lf 69823216672815) (lf 974965) (lf 12214689846)) (node (lf 127005875298439) (lf 8560262142083443769540) (lf 2089213) (lf 127005875298439)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 14027432133) (lf 3383707)) (node (lf 95118293082253) (lf 12148170899) (lf 139103053766813) (lf 3260747)) (node (lf 100615582834835) (lf 12953526425) (lf 893035) (lf 109961363914776)) (node (lf 319523) (lf 565315) (lf 958565) (lf 13422649416))) (node (node (lf 11074183301) (lf 15906250925) (lf 14027448463) (lf 3178789)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 1876069) (lf 3318163)) (node (lf 101715094446217) (lf 35738222026805) (lf 139104127590605) (lf 15033679902)) (node (lf 99517413531813) (lf 125907571875973) (lf 1908953) (lf 16913301604))) (node (node (lf 13355901063) (lf 16040468655) (lf 123709085524113) (lf 3424565)) (node (lf 1677893651) (lf 105015777091751) (lf 108203214782563847118569510) (lf 3309933)) (node (lf 33537319477269) (lf 139100905906333) (lf 9372026984762365821102) (lf 105564391079976)) (node (lf 56627600613383) (lf 1646665) (lf 16980484317) (lf 56627600613383))) (node (node (lf 84122371432583) (lf 62125695639569) (lf 48934106505241) (lf 3522881)) (node (lf 99516339658901) (lf 35737953542185) (lf 57731139051561) (lf 3219847)) (node (lf 35736342732825) (lf 105015911309471) (lf 974947) (lf 13087801408)) (node (lf 1384489) (lf 8560262142083443769480) (lf 2072817) (lf 1384489)))) (node (node (node (lf 873787397950718084) (lf 1433763) (lf 15906480325) (lf 3244303)) (node (lf 9961593097067841052678) (lf 1482805) (lf 8523571231) (lf 3391829)) (node (lf 100615985488019) (lf 4094124083) (lf 1941739) (lf 86871887822876)) (node (lf 1466531) (lf 1630403) (lf 8523800679) (lf 1835094))) (node (node (lf 1543577607) (lf 12684992653) (lf 1071971074416623758) (lf 3375401)) (node (lf 10109040946669330530323) (lf 828761849185206420) (lf 107598678076773038304280612) (lf 3375461)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 1957999) (lf 16912728094)) (node (lf 125906229469349) (lf 1630279) (lf 2056315) (lf 139653412798566))) (node (node (lf 22541666164743) (lf 12819226767) (lf 1531287651155116100) (lf 3359031)) (node (lf 29139004497941) (lf 9076653869361651925158) (lf 9076843046387410583718) (lf 3408241)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 13577312605488510992464) (lf 105565196386356)) (node (lf 88859811084653856798556166) (lf 99135754527527676485877828) (lf 8523833455) (lf 88859811084653856798556166))) (node (node (lf 110512261111943) (lf 97318390276241) (lf 15101272217) (lf 3260741)) (node (lf 810733704834072708) (lf 106115288719541) (lf 132506789404873) (lf 3408255)) (node (lf 88521357631641) (lf 140200551833759) (lf 811059) (lf 16913006656)) (node (lf 89464347826474012186542088) (lf 1679555) (lf 1843393) (lf 89464347826474012186542088)))) (node (node (node (lf 2483200005) (lf 1417261) (lf 8707854109071898083468) (lf 3375385)) (node (lf 96217938911367) (lf 31339638464533) (lf 15101305041) (lf 3359063)) (node (lf 18143619768329) (lf 12685107355) (lf 1941613) (lf 13087506460)) (node (lf 55528357437477) (lf 5167980613) (lf 7986798647) (lf 1835115))) (node (node (lf 4764917767) (lf 3288719399) (lf 62127843385361) (lf 3522857)) (node (lf 10403111059) (lf 93694038668630720082395158) (lf 1062977070778040484) (lf 3539301)) (node (lf 10404369013426501156891) (lf 139100906021045) (lf 69826572574767) (lf 1835043)) (node (lf 125906229436549) (lf 56630687948871) (lf 17114833147) (lf 139654083887216))) (node (node (lf 40134925950981) (lf 1450033) (lf 1531287651154952212) (lf 3522871)) (node (lf 1946329093) (lf 9076653868811560468630) (lf 62129454243941) (lf 3506545)) (node (lf 1302559) (lf 69823350956087) (lf 16175194349) (lf 105565330604086)) (node (lf 127005875314855) (lf 119310502125765) (lf 17114816703) (lf 127005875314855))) (node (node (lf 110511187370117) (lf 1466419) (lf 14698569883) (lf 3375433)) (node (lf 47830836387863) (lf 101717107875993) (lf 15638241481) (lf 3539327)) (node (lf 123705863954585) (lf 35738356260897) (lf 2023635) (lf 1835203)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 3195139) (lf 128104447402149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e0b5835d0709 0xb5616a858105b9 0xaea16ec28b05b1 0xfaa3e2c0f3036a) (w 0x1bc435c47c789fa 0x2523e4c6d70d73 0x37415344198832 0x1a7a3e5c2810b26)) (q (w 0x1f3e33f87cd8dea 0x187c3e8c6f50cad 0xa0409182c30fa7 0x71c16047d581ba) (w 0x190c0d5820f06ce 0x18042fe86030c5e 0x18be2cd80030bf6 0x1f5e2c0858909a5))) (q (q (w 0x1f66081846d0245 0x187a3edc5390bb9 0xa0416147dd8f9a 0x11ac22d47df820e) (w 0x3a407880168fc3 0x1bce37a86f28fc7 0x1f963ad85e70eb9 0x1f9e2f985f10ee1)) (q (w 0x1e943f4c5f70eed 0x5fc09d47eb8fce 0x1fbe25384c88fdb 0x1fc623c84770f15) (w 0x1fc438784730e21 0x1fc62f8875a8e1f 0x1bd434a47f38eb2 0x1bc433347f58d3e)))) (q (q (q (w 0x183c37185788fef 0x1e9c2f387a48dc7 0x193e375864e8ff3 0x1fee36386dd0d49) (w 0x1a5a3fec7d10c95 0x1fdc32647ff8de2 0x18ae377862a8fef 0x1992085c61d0215)) (q (w 0x6bc10e461d8fa2 0x200e2c082b49003 0xb02402c17702c1 0x15b415148078cae) (w 0x1bd436a42a38556 0x169c2da42ab8d82 0x1abc34848098a16 0x202e10783f30c8e))) (q (q (w 0x16d2406c28f0569 0x16a416c480f8a16 0x204e2bb84b89023 0x4d240ac3550711) (w 0x103c1f7481782ee 0x8ac10e440f87da 0x206e378864c9033 0x207634d86b10ca5)) (q (w 0x208622e881f8552 0x208e2c9828105c6 0x209635d86dd0d31 0xad2413c4b908ba) (w 0x76416a4829869a 0xdc61b8821c9057 0x1a6a416c7f70715 0x164c410482f8d62))))) (q (q (q (q (w 0x6140bb872e9063 0x64c0ca82069067 0x20de37a86c0906b 0x15fe2bf858b05b5) (w 0x8222c5c647041d 0x120a323c4fd03c2 0x19620a3c453028e 0x120e32682c30c16)) (q (w 0x5a414c28b1051 0x1e243b68115021e 0x9b441682a28edb 0xbf4384482d8346) (w 0xc2c3aa48398e0e 0xb0241cc8390606 0x1bc431c483b86be 0x20fe076813c907b))) (q (q (w 0x210631d86eb0cd1 0x7d2421c4170a69 0x1bac35148458336 0xd8c1c446a38df2) (w 0x21263758682908f 0xc32186e90c01 0x130411a85349097 0x8d4105484d897a)) (q (w 0x1632427c535045e 0xd2c10e48518b92 0x18ee375863a90a7 0xada429c33f10a5) (w 0x1ba434648019002 0x215e14582b690ab 0x216634b86f10d01 0xb0242dc52f097d)))) (q (q (q (w 0x166c171885d8502 0xd041a7821c90bf 0x58419183788683 0x1824303432382ce) (w 0x31e14780c6869f 0x130411785631085 0xc240db84bf0416 0x182c34b8456845f)) (q (w 0xdbc118821c8c0f 0xa2c16e82b7056a 0x182e148858c8c13 0x1974421c6b10d4d) (w 0x2036075880c90c3 0x13b4431c1a303e9 0x219e148821c90cb 0x217a434c0f31051))) (q (q (w 0x1fdc1c2485f86be 0x16843ef486b854e 0x21b62e2821c8fbf 0x1a1a437c8610589) (w 0x183431446878d62 0x21c61d084568c53 0x180630186010005 0x1a5a301c60f100d)) (q (w 0x13bc1ec460f907a 0x20f60a18162900f 0xb62403c067100d 0x21ce0ca81e310ce) (w 0x163243ac28b0565 0x183431f4877864a 0x197e306865e8c7f 0x20ea43cc1db0439)))))) (q (q (q (q (q (w 0xa04154487b85d6 0x195243ec0dd05ce 0x212c10746558c1a 0x21fe0dd88749097) (w 0x1302440c2fd10ad 0x190c1074883873a 0x22162bb82c08c87 0x1eb2443c06707b1)) (q (w 0x1a341f9488989de 0xcee19d821c8d1b 0xcf61a4833d0439 0x2002445c7750e3a) (w 0x200628e85870642 0xf5a36dc6dd0db5 0x1ec2446c3a109d6 0x1ef2447c7af0bce))) (q (q (w 0x1efa448c5e70bd2 0x224644887c10bde 0x193632686f10c41 0x1b82432c26d10c9) (w 0x1836337855d0c1a 0xad2449c02f0569 0xbac3aa48958462 0xb9c3ab475585e2)) (q (w 0xaa23aac7550ebe 0x21ea44bc59301ba 0x1b74342487b8b36 0x30e06182948d0b) (w 0x21d214ac85908b9 0x19a41c4489985fa 0x227617e82dc9137 0x117244fc531097d)))) (q (q (q (w 0x1882450c4c1073a 0x17ec00148a38ffe 0x3042c645fb8bfa 0x18f636e863c8bfb) (w 0x1f7423348a58c4a 0x229e2d081030fb2 0x225a437c86f08cd 0x147443648a98caa)) (q (w 0x116c451812290db 0x1d7c17a874c9157 0xbac176874e8e9b 0x1844036474d8e9a) (w 0x1d7e0a283fe8e9f 0x19a4311c6eb0c45 0xafa457c123115b 0xfc215fc2c70ae2))) (q (q (w 0x22b409342c78872 0x22c607c81668ae3 0x12ea459c14102ad 0x16d245ac6b10d7a) (w 0x1bd431b48b788f2 0x21ba32bc6571173 0x2ec0b0486f8b42 0xca4193858c8177)) (q (w 0x3e402981328653 0x22f6140886e9177 0x4f218fc31f06a1 0xd4623c83110112) (w 0xb24430c86108cd 0xc2c2da42c98b42 0x23060be80ae917f 0xd4a19dc3430675))))) (q (q (q (q (w 0x1ff415348c38462 0x58c219875e8ffb 0x1f023afc39702ce 0x11dc45f48c58be2) (w 0x22be457838a918f 0xd4237ac6f50d6d 0x17ac3d248c982ee 0xb62466c5e71197)) (q (w 0x11ea467c3030226 0x11b445348d1878a 0x234e03381f8914f 0x1f9c3f448d589e2) (w 0x4c007811a8fd3 0x236637586f891af 0x169427984ab09ad 0x1c002811a91b7))) (q (q (w 0x216642c83dc91bb 0x224e14588931131 0x237e2c783a108b9 0xcee1a387bb0675) (w 0x238623984ff0b69 0x119a471c8530eed 0x1b0a472c4cf0ff6 0x14416d48e78de2)) (q (w 0x10c42a748e9809e 0x156415584c891d7 0x1f3e3e783d891db 0x16d2477c4ab09a5) (w 0x1b62478c47309f2 0x1b142ac88f38dd6 0x11409d48f58996 0x1f843fa846691ef)))) (q (q (q (w 0x23e62ce83bb08d6 0x3c409e8027056d 0x1f263e4855891f7 0x15dc35886c90999) (w 0x167423382c90d4e 0xf4e1e9855a8593 0x1b12353c8250969 0x1b74363482591b2)) (q (w 0x133447386968d8f 0x1b0645c86c08d2f 0x1f0445cc49b0e6d 0x22d434d48d98f32) (w 0x1aee36e86ba8d37 0x22d609d8025026d 0x239e2d284f30b69 0xadc15a831d1185))) (q (q (w 0x23f607782ba9187 0x972341c8f30d05 0x78c16b425d8136 0x23fe0a1832a91e7) (w 0xe641cd83fd10a1 0x12e437a869e90a3 0x129c1dd83a108ce 0x1bd612688188d3f)) (q (w 0xaca40cc04709ad 0x10fc1ee49018b12 0x24162c482b69207 0xb6a1a7c34f0005) (w 0xeec164490783ce 0x242e04d81669213 0xdc2486c31d06f5 0x8641a9437186ea))))))) (q (q (q (q (q (q (w 0x24460df82b6921f 0xb6a489c25505ad 0x245614582dd04a2 0x15ee2bd85c3043a) (w 0x14e42ad868307b5 0x129c2654917887e 0x246e2d588f29233 0x243248ec5ab05b9)) (q (w 0xada486c2dd122a 0xa541ec4895912a 0x5fc48682b4923f 0x2362490c28b026e) (w 0x44c2f889238bd6 0x249e190858c924b 0x1f8c02287ed11b1 0x169c490828b05b6))) (q (q (w 0xe6c43b88508fc7 0x22743f187830732 0x17ac14585f7124a 0x1e0e17085a70be2) (w 0x1daa337c6710cdd 0x1e0c2f887e905d2 0xb5412981668f07 0xdc416e47e386e6)) (q (w 0xeec25384cc90a3 0x2454304890c9243 0x2142486c28b056a 0x167449048518b52) (w 0x1e0e23b87829243 0x239221bc09d086d 0x23962cc85390776 0x9be381826f0f79)))) (q (q (q (w 0x12602280490151 0x238a492c0bd0b19 0x1407a47758eea 0x13416b48e3801a) (w 0x1b1637586c49253 0x1e0c375c5f10e25 0x1d223c1c7e905ea 0x65c17082b3068e)) (q (w 0x24ae3c1873b0326 0xadc07785f106a5 0xdf417a87050566 0x65c0c9821b1256) (w 0x1e0e17087830426 0x14ae29583ad0979 0x1dda495c39d07cd 0x1e0c3ad492d85de))) (q (q (w 0x24be08981368f07 0x17dc49685f10f05 0x1a6c22b47838be2 0x119c1db83e88d37) (w 0xfcc42a8674925b 0x41c3b546758756 0xe843d741078e6e 0x8cc0e148558f26)) (q (w 0xb420c49318056 0x24c60c989308833 0xf3228ec51d0b91 0x14642a643cd872e) (w 0x152e28c854a8a9b 0xf2a256c39b0959 0xe6422a43cb872e 0xed61ca83b488ab))))) (q (q (q (q (w 0x7a21d9c3950765 0x6540f641e9832a 0x7ae0ca81ea83db 0x14ca2a7c5190a9d) (w 0x145c29a45338a2e 0x70e0c981c28a6b 0x22720e0c1930381 0xc9c06145c98b4e)) (q (w 0xc9e0c986f48187 0x149a28cc51911d5 0x143c29245278a1e 0x7560c781d48a4b) (w 0xeaa0c7c18f03ad 0xe441e141d7871e 0xf0e28984a88757 0x6b20d5c18d0355))) (q (q (w 0xb9c3e541ad831a 0x191e03b86468953 0x21f237ac74b0ed9 0x1cec445476d8b26) (w 0x21f617e88928f97 0x23c2445c5a7119d 0x138449048938b4a 0x1f6e2cb87da913b)) (q (w 0x20ea404c3011011 0xbbc432483b8b36 0x21ce2d5887290cb 0x1d7a28bc517109d) (w 0xb9c3ea475f82f6 0x20b6177882c8fab 0x1822427c4e511c9 0x139448b4609922a)))) (q (q (q (w 0x1a7e2ce869e919f 0xa0c6c18d0c5d 0x17fc00146058c0a 0x2de30c80b68007) (w 0x83a2ffc641041d 0x1924124420f8c8a 0x186634583f28493 0xfca317c68f07e5)) (q (w 0x1a4c1f946418d22 0x191635a83c287e7 0x15e21e1c6b30785 0x1b9c2bc46498dca) (w 0x192637886488af3 0x189a124c6dd0491 0x19c405b46278d62 0x17fe37685fe816f))) (q (q (w 0x18c230cc6ed0c31 0x1bbc00146318dde 0x19c6374867a8007 0x83a33bc6d30ced) (w 0x1b4c317420f8da6 0x181635786048c5f 0x1852320c6af0c81 0x198c31646158cc6)) (q (w 0xfe61fc80168c5b 0x5a1ccc399002d 0xe5c00b4395872a 0xe6e1cd8016872f) (w 0x5a1fbc3f7002d 0x1e0400b43fd87fa 0x19ee3b780168cc7 0x5a345c787002d)))))) (q (q (q (q (q (w 0x1dec00b468f8f12 0x1a4e38680168d23 0x5a357c77f002d 0x541ff40178e3e) (w 0x2e00583fe802b 0x12b2008c01107fd 0x65c06143ff8332 0x6660cc839a8187)) (q (w 0xf0a1cdc1910c89 0x1d0c33141918322 0x12b639d867a8787 0x1a3a322c7490d15) (w 0x1cf434846638e96 0x1a2e38286928cf7 0x5a347c7410d5d 0x21cc16a40178e32))) (q (q (w 0x8be280822e8d23 0x12b2349c4e10d3d 0x12ea34fc115021e 0x204c15246af8346) (w 0xcd439246b18346 0xa14141884a8d67 0xa8c15381a10d6b 0x225401381c28da7)) (q (w 0x1ae435846dd856e 0x135a358c5911036 0x1b9e0ef86e58b56 0xb5a374c65f0585) (w 0x93413e46ed9186 0x22541a982b48ddf 0xada2e2c5870b8a 0x2042378c1b7051e)))) (q (q (q (w 0xe843ca470d86e2 0x6d415b471f8f62 0x7741cc47438516 0x1ff43ef457f8afe) (w 0x1dbe1ae82e30502 0x2a612682570151 0x1dee15d893102b9 0x115a3bfc63f03f5)) (q (w 0x11723c0c7ff0b1e 0x73c42547878ffe 0x7140fa47898392 0x14e40e684ca8ffb) (w 0x161c2e94811894e 0x23c04882b90a66 0x2462299c15d1262 0x14442ac4587839a))) (q (q (w 0x1b3c29348138a1e 0xa2416146cf8c82 0x198207dc0fb10e7 0x2042107c339041e) (w 0x32c30243398b36 0x19862ba82c08197 0x204603383a107b9 0x236046807b0161)) (q (w 0x239625385390991 0x21d2475c2f705b1 0x90c2ee48f18336 0x1b3429249178482) (w 0x1492490c50f0c32 0xbdc15a4931844a 0xdcc12e49338516 0x24d62bb84cc84bb))))) (q (q (q (q (w 0x246201fc03f0999 0x4a2121c243047e 0x1c9249bc05b01b6 0x24ca49cc347068a) (w 0xf401f4933868e 0xbdc1a38874807f 0x102420684ba85ef 0x1a3406786009277)) (q (w 0x24fe20684b4927b 0x23aa1edc06707b5 0xcc1ca48eb8516 0x69402d81fa9283) (w 0x4a445281fa9287 0x25060c98940928b 0x12d2201c4030c0d 0x17724a3c50f0a26))) (q (q (w 0x78c26949498b76 0x21040fc45438a86 0xafa4a5c3891083 0x19a41c2494d8cbe) (w 0x22b4094494f8c46 0x25462cf8586915b 0x13324a9c6c103f1 0x129c2718587084e)) (q (w 0x70a213c1cd0b3e 0x161e17e887510fa 0x1b2a4aac8ad0711 0x1f4c15f49578cbe) (w 0x180c31b47d3824e 0x25662cd85dc8c07 0x49a444c4f11111 0x7ac16d48a5914a)))) (q (q (q (w 0x65c0c982b292b7 0x1c6638c834512bb 0x19944afc7d10585 0xb1e1ce82c692c3) (w 0x103e20783b507d9 0x135c268825503d1 0x226e311889a92c7 0xf9a1ffc51b07fd)) (q (w 0xf9a28dc3ef0052 0x7344a54965876a 0x211631d88449297 0x23ca4b3c957057d) (w 0xedc1f748f386e6 0x10b6216854e92d3 0x25ae35e882f08ad 0xad24b6c1d905ad))) (q (q (w 0x17c43a9496f81de 0x58412b80a292e3 0x25ce1fd80a382c6 0x4f24bac6490ded) (w 0x16324bbc07f01e2 0x11dc09b497988aa 0x241e2d5890692f7 0x2062467c3bb119d)) (q (w 0x1e409e4819808a 0x5f4088813a80f3 0x12ac40c497d80de 0x4dc021813c92ff) (w 0x260e48284c09303 0x19ce2fd867303ad 0x70e15b88950385 0x181e2c783a10c0d)))))))) (q (q (q (q (q (q (q (w 0x12e234dc3a10d35 0x1ffc35c845d053e 0xdcc445429f8b1e 0x21c62c78870930b) (w 0x261e27984ab0979 0x236a489c2591225 0x24a42e4498983ce 0x2272494c28b0b4e)) (q (w 0x1340f5498b906e 0x263e3fd84cc931b 0x13844c8c3a1104d 0x119a270c58f094e) (w 0x10e42ad49938f9a 0x265e12581ea932b 0x1172412c8250bb9 0xd2443f46a78d4e))) (q (q (w 0x266e07989109333 0x1d424cec2710ab5 0x137c25b497192e2 0x11f422d499f894e) (w 0x268e08184669343 0x20fa4d2c4ab0b19 0x17c43c2483f80fa 0x26a640e82a6934f)) (q (w 0xaea4d5c3c509a1 0x38415349ad836e 0x26c611a81c0935f 0x203a4b2c51b12c9) (w 0x195435f480f8622 0x26d60b4815c9367 0x229a4dbc30b0569 0xc1415a49b981b2)))) (q (q (q (w 0x5f40418132860b 0x26f613583889377 0x26fe42d83b30981 0x1302407c479101d) (w 0x26a422e49c18956 0x270e1af82c29353 0x16d24e2c2390a69 0x9b42ad49c789f6)) (q (w 0x269e4d3877c9393 0x4924e5c0890db9 0x1d409a49cd9146 0x274618185b4939f) (w 0x12f24e9c28b05b5 0x4ea4d8c4c11362 0xb7a4eac11500ea 0xa6c3244815902a))) (q (q (w 0x275e0ef82da8537 0x11e42d384ff13a1 0x6dc07482b693b3 0x2776044813a93b7) (w 0x272c09c49df88ea 0x278611981c09397 0x215a4f1c2f90569 0x81a42bc2f9036e)) (q (w 0x1e624f2c4fd0102 0x153a4f3c79308d6 0xa3415949e9849e 0x16ac16b49eb836e) (w 0x22de2d288b693db 0x27be206847d07e5 0x702305c5ab0c15 0x12ac37349f18066))))) (q (q (q (q (w 0x10de221843693e7 0x15b62b685670585 0x27d606980e3069d 0x4205dc0b90175) (w 0x8724fbc441088e 0x9410149f9863a 0x1ad415349fb805e 0x205e08888168d6b)) (q (w 0x27ca4fec0f11129 0x17c439f49f389ea 0x249619289248e7f 0x27ea4a7c94f0245) (w 0xdac4b649fb845a 0x184135895493ff 0x1cfc3a3495585ea 0x1d1e1d084b88e7f))) (q (q (w 0x280617c80f10e85 0x280e0da8025040d 0x4a2477c1e311dd 0x6ec44f4a0580c2) (w 0x282620b83b2940f 0x10c41e54a0b8052 0xc042da4a0d89a6 0x169c4e84a0f8b4e)) (q (w 0x23be2d588ee93a3 0x261a508c29111fd 0x1f409e4a13873a 0x51428e858c942b) (w 0x23228ec3290186 0xe4c0c8408d889e 0xe4e1c9839a8323 0x1d0a1cdc2fd1251)))) (q (q (q (w 0x16ac479474385f2 0x24a62d289a491e7 0x27ba45bc4f9116d 0xc1c4ed49a58a1e) (w 0xce6273833893b7 0x1aba472c4df11c9 0x16fc2e246af8b22 0x268e2d089a28b8b)) (q (w 0x1e1a349c46b0d25 0x13bc40849ef8b26 0x1b3e28786ce9023 0x213a201c58f0805) (w 0x16744c94a1788d6 0x25560b989549327 0x135626a857d09b1 0x254226cc28f13b5))) (q (q (w 0x165c472495189c6 0x1a4e2c7869291cb 0x100a408c4711021 0xc42074403880a) (w 0x35406549db87da 0xa6c22e40cb8e7e 0x2d401f884a81ab 0xaa41528241062a)) (q (w 0x195442e82c503ea 0x167c140865f0c7e 0xa92120c73f039a 0x195412081f50446) (w 0x88e0e682810c7e 0x91c120c60303e9 0x7342cf84e30486 0x2d4302424392a2)))))) (q (q (q (q (q (w 0x12e41628021007e 0x206c35c87d10552 0xa042c886390c6e 0x68c2cf84a7134e) (w 0x91e39f81cd09c6 0x195411180190551 0x24c2111c9a70502 0x12e425b840b0aaa)) (q (w 0x7dc0fa82230d7e 0x162c2ff86cd048e 0x129c0e684e30b22 0x14440d182810486) (w 0x2482121c73f12a2 0x16f42bc42478816 0x15541128243048e 0x88c35f84b9096e))) (q (q (w 0x144421389a70b22 0x138c0fb81f512a2 0x88e253859f039a 0x115a112c1a90551) (w 0x11ac1d0824790b2 0x109e39f86728537 0x164415489b30971 0x16f6078869e8aab)) (q (w 0x13222ffc8850995 0x180e25384c98776 0x1632339c1030249 0x133a366c5bf0b52) (w 0xef429c8467007a 0xfcc320834f0322 0x20dc3e6856f0932 0xc1c4b7456f8e7e)))) (q (q (q (w 0x1cc0ee82069097 0x3400280f690b3 0x16741dd846681ef 0x248629084b4910b) (w 0xb1608282890589 0x1cfc2fd861b01c9 0x1e6078807881cb 0x91611f82450ab5)) (q (w 0xe0a30dc28b13c5 0xd7c2cd828112c2 0x95c11b89f89263 0x58c402815502ae) (w 0x102c291880a846f 0x95e39f84b9096e 0xeaa205c18102c1 0x1264405467d8cfa))) (q (q (w 0x49a4b0c73f092a 0x1b4a4b7c0ff02da 0x1cfc3c446d38e7e 0x17ee39f85fa8f13) (w 0xd3a001c73f0005 0x1cfc300434f8e7e 0x181639f86048c03 0x190a2c5c73f0b15)) (q (w 0x1cfc40546438e7e 0x83e39f820e9017 0x1ad249ec73f1279 0x1cfc4fa46b58e7e) (w 0x26ce2d287648e7f 0x63a4f1ca0f0b6a 0x1daa4fac6050c6a 0x25c24fcc71305fe))))) (q (q (q (q (w 0x18142c54a1985de 0x181431a81d49437 0x22da01fc0b5007e 0x22410541d58606) (w 0x52c0ad4a1d8a16 0x52e003802f0056 0x18ca50fc5fb0c21 0x1b0a510c1ab0c0a)) (q (w 0x129c30183a1053e 0x129c4c8429f8b3a 0x2c008868e9323 0xfca511c7a1002a) (w 0x9c1024a25869e 0x13f426942058412 0x572513c5890b02 0x21e211dc23b0472))) (q (q (w 0x7c5104879832a 0xe4a510c2a5054e 0x28a61dd83bd0e7e 0x21d2085c0030215) (w 0x76443342f985f2 0x169c16a82d910cf 0x219c3864a2b8602 0xdc42f2486785aa)) (q (w 0xb0c30e87c2945b 0xcd44d7435d86ba 0xe7c512461d8b26 0x26be2d589d68f87) (w 0x168417381030585 0x11c1e542e78502 0x7ec45d82c293af 0x1a3433883aa9177)))) (q (q (q (w 0x4ec05c813c8ce3 0x28c60e6885c945f 0x492519c0dd0249 0x15dc2644a358c52) (w 0xd941148242946f 0x165c1408a31054a 0x18dc41b87d11036 0x68c31c86b9096e)) (q (w 0xb62121c4e3094e 0x19f21b2c2d7131a 0x66c25f467d869e 0x12fc4f884bc931b) (w 0x28e6076813293e3 0x28ee074810d026d 0x23da51ec78312e1 0x122434648f7809a))) (q (q (w 0x1a3630080e5090e 0x1fb251fc4730795 0x290604484750226 0x290e17f811305a9) (w 0x12da522c04f0799 0x1b0a114c2270452 0x1fdc1c144b793de 0x291e089837a8fef)) (q (w 0x292614182850f11 0x119a035ca1f00d5 0xb0250fc3c10212 0x24d632f8837126a) (w 0xaca525c1690711 0x19c0fd4a4d8b02 0x29463c481f4949f 0x7f610081fd0985))))))) (q (q (q (q (q (q (w 0x2462100c2f511a5 0x218e43186c18d82 0x217a3d0c5f10f41 0x1e843dd48d3838a) (w 0x7340818a168f43 0x11c406e89ee8f77 0x295615584c894a7 0x295e29185211015)) (q (w 0xa92456c8ad0715 0x252a52cc1a30b22 0xe844f7494b86be 0x9940fd4a5b81ba) (w 0xea425c4265833e 0xd644a44a5d834a 0x1484201855c94bf 0x298603383dc8807))) (q (q (w 0x298e32181cb0c01 0x299607e8101069d 0x162a533c4050ab9 0x133a534c36106b2) (w 0x39c4594a6b8a72 0x28e603e8a389167 0xfa2536c1cb0c09 0x162a537c39d0872)) (q (w 0x108c2ad4a71833e 0x3ac1e144298852 0x53c1c143c381e6 0xe9c49f8456829f) (w 0x18bc356848a927f 0xfcc30a806c8c5f 0x16ac1b688ea8c2b 0x1ed43b587770e6e)))) (q (q (q (w 0x23ae02081f686db 0x109400e83d10ce9 0x10244d08467024a 0xa8a1e8c45b08ba) (w 0x1a3a33ac333034e 0x20a24d0c1e701d2 0x289217dc0ef05f6 0x1b8a539c3a30772)) (q (w 0x1e842bd43198632 0x29d60f384d68af7 0xda41b581950439 0x29de3d082d905b6) (w 0x37c24384891449 0x6400f81fa94f3 0x29ee1cf83f2803f 0xa8a130c2610c85))) (q (q (w 0x63253ec19d0666 0x29fe0d18281033a 0x1c1e38389330e11 0x186433b83b903ad) (w 0x102424586ab0d5a 0x6460c886e283af 0x982245c40d0a4d 0xcbc528426184ce)) (q (w 0x1ac0fb42678666 0x18043218261047e 0x269c3c481f5134e 0x1174204842680d7) (w 0x29ec22b426188b6 0xb0418d86e2884f 0xe7c1de8a728583 0x149e0bf87168637))))) (q (q (q (q (w 0x7da30cc03b11d5 0x1864233803d006e 0xe141358174806f 0x6741508a690706) (w 0x18bc2068a6682eb 0x186601589e0833b 0x676214847d0339 0x18b439f8175006d)) (q (w 0x1b8a0bac3f30c82 0x65416b42998532 0xa0c0354429832e 0x28c42ed84ce80d7) (w 0x734267462d839a 0x175c29c81908cef 0x1aae08a86448323 0x1b8a356c0d114f1))) (q (q (w 0x41443945d98bb2 0xa2614485d90dc7 0xd3c011801d03ed 0xc6c33e401d858a) (w 0x14c40e040218042 0x8763d0821c8bb3 0x1822348c7a10d21 0x1e8411746098f42)) (q (w 0xd063d08340845f 0x213219ec7a10679 0x1e843af47178f42 0xc9e3d083268ebf) (w 0x214a1b8c7a106e1 0x1e8448647898f42 0x21463d08850909b 0x2a386c7a10e19)))) (q (q (q (w 0x1e84008400b8f42 0x563d080148023 0x8da429c7a113ed 0x1e8451542378f42) (w 0x23ae3d08a2c90e7 0x219a43cc7a110f1 0xa1c16047a18f42 0xc6614383188583)) (q (w 0x2d64d380b50215 0x4dc085c10d0c89 0x243608c82d490cf 0x162a2aec26d0ab9) (w 0x244c47549e186b6 0x9fc0cd82b293ef 0x28b613687bc9457 0x2c528c0150c89))) (q (q (w 0x214e223844110a6 0x2462533c60514e1 0x108c1eb4a71838a 0x76419d4423884a) (w 0x29ee36d855894e7 0x260a540c03b08cd 0x27024c1c1b70a06 0x4452844f589ea)) (q (w 0x8841c140118016 0x162a110c2a51442 0x1d62510c32f0666 0x119a528c71101ba) (w 0x64c15b4a83877a 0x16a44fb4a85832e 0xf143e349f78b7e 0x4245414a878886)))))) (q (q (q (q (q (w 0x20cc29387209507 0x22544fb87888a4f 0x27de145861b150a 0x9ee13d85090411) (w 0x25b2544c1b709e9 0xa2c1a487cb06e2 0x1a3a3e5c73b0b52 0x872545c0e701da)) (q (w 0xbe213ac27504f2 0xdbc10e4a8d836e 0x38c05a436f86e6 0x1e861b887a0816b) (w 0x8da17cc1af05f1 0x11d43f642378282 0x1aae355876a951f 0x1e6a548c02304c1))) (q (q (w 0xa924f9c79d13e6 0x26720d3c333034e 0x10c101499d887e 0x27e44ef87929527) (w 0xda410e49f9823a 0x2a561d48a2486d3 0x113c043809b0155 0x26ba54bc153067a)) (q (w 0x16243734a998516 0x1c4a27ec4fd135e 0x1d22383c70b0e0e 0x243217bc19305ee) (w 0xcac10e490d83ba 0x1e241b7882a9537 0x8221a5c34b153b 0xd3c213427584ea)))) (q (q (q (w 0x44409944278d5a 0x43411b4a9f80e6 0x37c0688426846f 0x109e2e1821c81a3) (w 0x27521b4c36b06d1 0x11d44e7436b88ea 0x1f0e1d187c288eb 0x273e08b81190d1d)) (q (w 0x1d0c30d8895153a 0xd3a54ec28b0e82 0x1a2a550c0cf01b6 0xdbc486882b022e) (w 0x1d0c30d88950f12 0x186e14587050e26 0x1a2e3d788290e45 0x2a321a5c34b1519))) (q (q (w 0x1ea43a287b50f12 0x1c8e2b987da8e0b 0x1d0e3d2817f13f1 0xf723d4c089151d) (w 0x1d0c39b49f9880a 0x1ffc253893e8e87 0x6dc4e0493f8d72 0x38429381329383)) (q (w 0xa4413a4a8f8192 0x77c27e89af07c6 0x20f410e42758a12 0x245c1c1450986de) (w 0x245e29f8558907b 0x65e0cb89af0e89 0x1ce2376c28b0dd9 0x25b239cc1931102))))) (q (q (q (q (w 0xad444a833d06de 0x22723a2c28b0b4e 0x135a3fdc8850ff6 0x16d2506c4fb141a) (w 0x1fc2551c50b08e6 0x1cda552c7390e8a 0x1e92394c7291052 0x2a943ac8a9d953a)) (q (w 0x36400b47298e52 0x222c2e4861b022e 0xadc1b781b5121a 0x5e064828b112a) (w 0x1fc400b85f10e6d 0x1cba00bc0c90e72 0x1ca400b8759153a 0x25ea00bc0c90936))) (q (q (w 0x17ac3e0461b830a 0x1fc63f288290e53 0x76416b83750f4d 0xa2c2d382b5067a) (w 0x11541fd854c921b 0x1f922a6c58d0bca 0x179639c87f1121a 0xb5c101822d06e1)) (q (w 0x36438a42038b52 0xaf442686f50e4e 0x17f42a645a98192 0x17a448981df07fe) (w 0x21441b888eb0dda 0x6d42d485c513ee 0x215c2d38881112a 0x1fcc1be80c90516)))) (q (q (q (w 0x32439c80170bca 0x43c2f88644802f 0x215425c454d822a 0x36438845a98f5e) (w 0x96428c45e58e42 0x13f44d78a2705aa 0xdd43e044fd83be 0xad419e81d905ae)) (q (w 0xdd614588290b4e 0xffc2c680c10731 0x7fc2fb86ec8bd3 0x22042d385f1118e) (w 0xb5c53984ac83ff 0xa2c08c836f022e 0x20a41a287768bfb 0x191238ac28b056a))) (q (q (w 0x1a7c08a810f1266 0x225453b884c8e4f 0x6d439347e58516 0x24e438e47279102) (w 0x1f94393870701b2 0xa2c2d382b50e2a 0x17540648739057a 0x1d5c2f9875a8e0f)) (q (w 0x1f2c3bc47078e0e 0x1c2a1a2c14d068a 0x1c7442880d90d3e 0x27fc19d469f8ef2) (w 0x6d41a2869f0e17 0x169c44082b5112a 0x1d721a2c0c90516 0x1c1c1a287570bda))))))))) (q (q (q (q (q (q (q (q (w 0x5e0648739002e 0xbe21a2c4090c5d 0x10261b9836f067a 0x6d448a810f0d55) (w 0x212c39c8881067a 0xa2c15e80ef05f6 0x1d1446c45ed8b4e 0x1a7e2ea87391052)) (q (w 0x10241268a930235 0xa2c19e81d905ae 0xac43a4824d8b4e 0x109a355c0eb069a) (w 0xe6416b858d03b2 0x4641b781990c8a 0x1cb4551872e884f 0x169c39887331322))) (q (q (w 0xfd41da8a868e0f 0x17c423d86ef13d2 0x13ec2da820909aa 0x1cdc38385ef0ddf) (w 0x77447480430936 0x6bc213811b0736 0x2264546895d0336 0x1a7c07580f30d56)) (q (w 0x169c1be828b002e 0x21da34fc5d50bda 0x3cc1bd857f0332 0x7743f2840901d6) (w 0x172448a82db032a 0xdf414585d50d3e 0x1ce41ba437b8b4e 0x3ac158824c86eb)))) (q (q (q (w 0x16340ec886c8813 0x198c0cc839905ae 0x17e22bfc11906de 0x2a8c1f582090aca) (w 0x209c3ca839d0a16 0x1c7a2b2c4a71322 0x12942fc88271546 0x82426a84d70ac2)) (q (w 0x1ec42b287b709f6 0x1e5455187a68ac3 0x1eda2b2c19b1322 0x15842f785650dde) (w 0x23a402183710f62 0x15fc08d839b03ba 0x2264546819b035e 0x3ac2d3828b0812))) (q (q (w 0xddc214456181e6 0x169c2b0874b11ae 0x22640d788508ac3 0x6540ee833d0cc6) (w 0x3cc2b0891505b6 0x17b41bd837501d6 0x169c1be828b002e 0x4540ff868e86eb)) (q (w 0x7fe44081b5021e 0xdee1ff85cd0b19 0xa2c15a88570b4e 0x23441f183ca8acb) (w 0x16d410484d50be2 0x3042b283e389f6 0x1c1a2b2c5a70236 0x10c10484fb0936))))) (q (q (q (q (w 0x1e2419389130aca 0xb4c1b788c3063a 0xad442b85a706fa 0x22040cd828b112a) (w 0x7fe00b837503fe 0x7640ef88010bd1 0x7fc1cd82d70acb 0x215c44082b5036a)) (q (w 0x420ffc5a70516 0xfdc1fc8a230be2 0x45407883f787fa 0x27ec1b745cd8172) (w 0x17d43de42d385a6 0x2a8c3c98a170bd3 0x77c3c487b50f4a 0xb4c16b81c503b2))) (q (q (w 0x173407a887d11ba 0x169c14581ff0172 0x3d20ffc0f906ea 0x86c5428429148e) (w 0x7fc0098009042e 0x17541ba85a706fa 0x3c407483f683ff 0x17363e1845c842f)) (q (w 0x133c36187ff01fa 0x14e408084950932 0x1e4c3de83bb109e 0x1ed43d28aa30bea) (w 0x16642d387130f0a 0x2f42bd858c8d3f 0x2a3407a81af07fe 0x1a7c3c4887d1132)))) (q (q (q (w 0x6540ee87e5042e 0x2a6448a82db038a 0xa2c00b85d503fe 0x16320ffc3750b4e) (w 0x4542e281990732 0xa2c15e86f5021e 0x169c145837a821f 0x198c48980c107c6)) (q (w 0xc741b88789064e 0xad442b82d70dda 0x6d4087828b112a 0x169c2b285a71102) (w 0x6d414582b510ae 0x26443ca410f9102 0x82427d850b0f6e 0xc741b883270f62))) (q (q (w 0x43c1cd81dd0086 0x220415a88950336 0x43e145873910ae 0x3c409582030cc5) (w 0x80e15880b90516 0x80c07a82d30235 0x6bc1b842038172 0x80c43e88990cc6)) (q (w 0x2e42d3828b05ae 0x85e46587c08407 0x43c10181d90f12 0xdd40ff801706fa) (w 0xe6436686448407 0x80c43e86630332 0x7fc08780b90516 0x80e00b837d06ea)))))) (q (q (q (q (q (w 0x2e4002811501e9 0x25742f38352864f 0x80c109821b0e96 0xdf400b810f064e) (w 0x230a101c1ff06ea 0x11ea109c2b50f12 0x130c2da820b07ca 0x1fea10dc5010bd6)) (q (w 0x1ebc39b879301fe 0x16321bdc7130f6a 0x1f0410d83ff0bbe 0x169c14580e9017a) (w 0xb6c0ee86448733 0x1f041bb837a87c7 0x9410585010a16 0x8e41cc83e301e2))) (q (q (w 0xc743c4821d045a 0x84c0e28a990562 0x169c48a82db032a 0x96145837d0b92) (w 0x1e8410e89250cc5 0x226454681af07fe 0x774109802510fa 0x172448a82db032a)) (q (w 0xdd40ff82031532 0x96145837d0b4e 0x1caa0ffc1af06d1 0x12b408c82038936) (w 0xe6c213811a8563 0x169c14582b106d2 0xe6c08d42b1835e 0xac42b0857f06d2)))) (q (q (q (w 0xa2c2048899035e 0x3cc07580ef0b4e 0xdd638c873a8563 0x77444c81ff0959) (w 0x172448a82db067a 0x3ac07983750562 0x5c0a685a70e2a 0x20aa0ffc0250516)) (q (w 0xac61a1833b06d2 0x22540da85fd0405 0xa2c440810f056a 0x7643ba410f8b4e) (w 0x21f416982d70407 0x2e4193811b01ea 0x169c145810f0b7a 0xcec1b4896c821f))) (q (q (w 0x169c1458305112a 0xc16145870a85a7 0xc1443e85f30c89 0x43c16980b9064e) (w 0xe344ae410f8b4e 0x169c087873b0852 0x2f443b821c821f 0x2a3425681af07fe)) (q (w 0x84c3ba887d1132 0x65448a85c91532 0xa2c2d382db03ba 0xc1417c8a768427) (w 0x43c16d81950426 0xa2c01281ff0b4e 0x158c2fc4017802e 0x43e2f88758804b))))) (q (q (q (q (w 0x82200bc0170fe5 0x87413c827513ae 0x16d412c85190862 0xb5427d87d70dce) (w 0x169c16d82910b12 0x84e2f087d683ff 0x279a13ac47913b9 0x16d4285878b0be2)) (q (w 0x5c23584690b4e 0x9e642b868a802f 0x2a34126834d0e91 0x17c43cd424d836e) (w 0x3ac12687af05a7 0xf0a17cc14d04f2 0x6540ee833d151a 0xbe40eec91505b6))) (q (q (w 0xa2c0a685ed04f2 0x17c43d742f98b4e 0x77c50b87048677 0x1ef450181c503b2) (w 0x231c05c85f101ea 0x17d419d850110ae 0x1e6a19dc0f90b4e 0x4b423d43438b1e)) (q (w 0xd0c28088570b6a 0xcee2c785a70676 0x1eb43de834b0e69 0x17bc2fa87a48697) (w 0x1bec24d87db0696 0x6541dd84cd0d8e 0xb6c1aa8705038a 0xcec54c85c9122a)))) (q (q (q (w 0x169c145856b05f2 0xbe62b385690b1e 0x280426c88590331 0x17c42e8847b097e) (w 0x14040db8a8d0b6a 0x169c17c878d0f26 0x9343cd42f98b1e 0x7740a6827901d6)) (q (w 0x169c145814d04f2 0x7f43c4802483bb 0x20401881d90416 0x2e407a80091406) (w 0xd0c42b81b7151a 0x1e92012c37d0baa 0x6543cd8a8d0f12 0x774012891505b6))) (q (q (w 0xbe42858aa3101e 0x962c785a70516 0x7763d785f30ee5 0x2450183050405) (w 0x2e4096824d01ea 0x140442b8a8d0b6a 0x1dd20eec5a703ba 0x6543cd8a8d0562)) (q (w 0x1fa40ee891505b6 0x163c2d3828b004a 0x7762f588c4804b 0xfd422483cd07d5) (w 0x1e24116827d0a6a 0x7640ef820b03fa 0x2450180810062 0x154423d832701ea))))))) (q (q (q (q (q (q (w 0x2e4448812d049a 0x215c0db8a8d0b6a 0x7742d3888f0a02 0x82c098821a8013) (w 0xd4c3e0822d0472 0x16d418e8789067a 0x140442b81b7151a 0x245416d8195111e)) (q (w 0x169c14580090b92 0xc14546888e8013 0x169c012800905ee 0x6cc44f40098b1e) (w 0x5c00487f2804b 0x32441340098602 0x5e15982b50336 0xf62096c9cd08b9))) (q (q (w 0x228c3ec41dd80a6 0x263c4d141fd88ba 0x86e1d3862e8407 0x1ffc54180d108b9) (w 0x199433387cd0932 0x25ca068c35f070e 0x210c1e841498292 0x196432e87ff0c4e)) (q (w 0x9361a688fc845b 0xeca13cc89f0439 0x240413c427d882a 0x82c125878913d6) (w 0x2242818279840e 0xd7c4a742b1836e 0x191217bc2eb02de 0x20fc15b8981051e)))) (q (q (q (w 0xbe623b818501de 0x1cc182c1110fd9 0x126c18287368677 0x3a4078864500e6) (w 0x2a0c24c86ac860b 0x1ffc421887108ba 0xeec47286c30d92 0x22fc27d87b50687)) (q (w 0x1ef418282b70b02 0x1e4c42a87c10e4a 0x16842f584af05f2 0x219a17cc4770bea) (w 0x23641a5c17f153e 0xbe40da87c1060a 0x269c23b85eb0ed6 0x1cc32242f98012))) (q (q (w 0xa34425430580fa 0x1e921a9c33d043a 0x282425f42f985f2 0x231c2be822e86d3) (w 0x136418287a50a02 0xbe617c83758f5e 0xbe617c858f06e9 0x7b21bac3b507e1)) (q (w 0xadc12589db00a2 0x2242858a1d040e 0x203c2d2858108f2 0xfd4215837483db) (w 0xe741f84375881e 0x129c3d288270942 0x3243d787b50b1e 0xf3402789cb0276))))) (q (q (q (q (w 0x66c0da840f06ea 0x16042d2822f03da 0x203c04484790afa 0xbe600482f90a16) (w 0x1e743d183a10685 0x16642c7878b0e42 0x1e9a1a1c9a70ec6 0x179c3ca43778bce)) (q (w 0xe1e1a1837686f7 0x17c4126850709f6 0x81c0398a0c871b 0xe342f7838703b6) (w 0xadc3c485810be2 0x93454282bb120a 0x6644f484d0870f 0x81c0f0839707f2))) (q (q (w 0x22fc09888350416 0x9342f7834309f6 0xe362ea80f101d2 0xe342d285ef0685) (w 0x179c3df4343849a 0x180c25a83d70aa6 0x1aec3ce84a70776 0x1a5434c88370d0a)) (q (w 0x16842c783a108ba 0x198a1bdc0c906f6 0x4c42f3820703c2 0x1d8c1bd84fb117e) (w 0x3c607880e90bde 0xd0c07885a30f4d 0x1b82078c3870be2 0x3c416943438cde)))) (q (q (q (w 0x93c039820881e3 0x16242698a0d06f7 0xd341a9884b03b6 0xe1e2f8876286a7) (w 0x21c421180190d19 0x1af4343882f07b2 0x1a4c25c81050212 0x163c25383bb1322)) (q (w 0x269c3ce80198742 0x12e21c6c19b023a 0x1e2a1ccc58f12d6 0x17c41c683c38be2) (w 0x2417c80f1070e 0x6bc0c98352871b 0x2a0c53c435389f6 0x12e435b87cd0932))) (q (q (w 0x1a3c25280b3104e 0xe842d0858f141a 0x3440b887008167 0x1cc104825f04e6) (w 0x16842c784870166 0x134a059c3a109f6 0x1bcc068c5dd0a6e 0xe6434a8573094a)) (q (w 0x1e2443c80b310e2 0x66c0c9832d067e 0xe842d081b5035e 0x1e9c1af83530e42) (w 0x13ec2f987710bce 0xdec3eb40b38be2 0xa3c10e88790d1e 0x64c05982b5051a)))))) (q (q (q (q (q (w 0x13ec2f881b5035e 0x17c41c3838d0f16 0x2417c80f1134e 0x20dc01f889c8167) (w 0x1a4c25c80df0d6e 0x1d9438d84a71322 0xfe1d0858f134e 0x6406fc5f10f39)) (q (w 0x244d381ef007e 0x16942ca819b023a 0x200c3c4823d069a 0x2cc1e1819305f2) (w 0x6600482f901e2 0x1a3c1af81e101a1 0x13ec2f987a70ee2 0x129434a86f30f3a))) (q (q (w 0x2644413845d0ae6 0x1e2c2d0858f0742 0xfe2f883870bce 0x16942c789910f39) (w 0x3a42f8803f0f16 0x6d40cd80190192 0xb4c00482f901e2 0x174425f401985f2)) (q (w 0x9e201fc2bb120a 0x26fa059c1b7106a 0x2cc03e80730332 0x6428081b709b2) (w 0x26541f8401985f2 0x209c41b839d0daa 0x1e8c25388e50a72 0x17c42c7879d0f4e)))) (q (q (q (w 0x97c064879b0bde 0x14402782091396 0x103c1ba83b7079a 0x7b42f8819b036a) (w 0x22dc2c085a30166 0x142c407808908f2 0x6600482f90032 0x1adc41b88e50f79)) (q (w 0x163c3da84a70972 0x12841f8839d0f82 0x22409d850b0bea 0xf3402787af0f4a) (w 0x6d42078375076e 0x169411781ed0336 0x203c044857d0b46 0x1ce23489e70a16))) (q (q (w 0x97c25c82c70ab5 0x20dc10486b90daa 0xf3447280510d86 0x14e42078375076e) (w 0x66c0da858f094e 0x1e6c3d3879d0f46 0x2cc2f885ef03da 0xf0c2858089116e)) (q (w 0x11a423580730bce 0x1c4a00cc0090032 0x239436488431346 0xeec3c940738f7a) (w 0x17d43b587b500e6 0x1ce3d780190012 0x125409089f91279 0x268c1c280db0772))))) (q (q (q (q (w 0x1994438845d1506 0x1f443ff86851086 0xb0c32c865b0cba 0x1fac08182eb06be) (w 0x163c2cc83a10e26 0xadc196827f0f26 0x714103407d8576 0x49415f805301a3)) (q (w 0x1fac175835f0206 0x1a7432f86290e26 0x13ec00c83a108ba 0x1f406487930b1e) (w 0x6400489a70ed6 0x1a9a039c7af00e6 0x1cc394407d8b1e 0x9140c740738f4a))) (q (q (w 0x1ae432f86d7057e 0x148421e84bb0d7e 0xee424a863507e6 0x2a0c4d18aa10c0a) (w 0x1a4c2d083a10b1e 0x3c606d80cf0206 0x1ae416185770b51 0x63e35486a10cbe)) (q (w 0x64e34e85770dd1 0x63c078845d104e 0x1fac3e082eb06be 0x1c4c3de81030bd6) (w 0x7bc1d0876b0b42 0x66c00c8009134e 0xb0a039c58f00e6 0x1cc3c940f18cb2)))) (q (q (q (w 0x221435187da80e7 0x66651a86a8831f 0x1eba05bc13f016d 0x1ce3d285f500e6) (w 0x364175816f03f9 0x6be2d289c6827f 0xf5c30185530f45 0x1ae434286c7096a)) (q (w 0x1c444d186a10d4a 0x6bc3ce84a70776 0x16842f8847b0bde 0x6400483a1070e) (w 0xd3a0fec58f00e6 0xf041f987d10512 0x22ac23e84990c3e 0xbac0b787d9114e))) (q (q (w 0xf0a122c1030b42 0xe220fec07303fa 0x7f4169427382de 0x282c25f407380e6) (w 0x140425589c1045e 0x17d429a41fd836e 0x130425f8239082e 0x6dc28089050576)) (q (w 0x12fc0188a08845f 0xbac3bb42798982 0x7141038053024a 0x1a9431486c7099a) (w 0x1dac08189a30d52 0x1c4c3da859d0776 0x17dc3c980c9036e 0x14041178279094a)))))))) (q (q (q (q (q (q (q (w 0xada0fec1fd036e 0x8be2be858104f2 0x16d423d85f103f9 0x1cc28081b7045e) (w 0x1f62039c0190012 0x17c43b541fd9136 0x74c16442898012 0x25d44a4428d8782)) (q (w 0x1772163c5bb050e 0x197c37982c30aea 0x125412b86bf0d6e 0xbac1af82c70932) (w 0x1fac12bc58f0206 0x14e4392833d047a 0xadc15a819b0f7a 0x129c06480d9150a))) (q (q (w 0x1cdc54b8702847b 0x5bc0b987490e4a 0xadc196894f02d2 0xbac24d8581149a) (w 0x246215bc35f0206 0x95c0e882bf12ae 0xbac1af82b70336 0x14e425381030b2a)) (q (w 0x17d411e87bd0eee 0x17dc55185950b02 0x17c42f587c10be2 0x1c4c3da82890f5e) (w 0x644d388930be2 0xed43e3423d80e6 0x93c4f4842d07ea 0x78432383c709aa)))) (q (q (q (w 0x6438841e180ee 0x8f43d24257847a 0x196449f83f28513 0x7841618aa10f3a) (w 0x125413f85ef006a 0x203415a868f0932 0xd7c2c7834d0f8a 0x1e6c2f2810305d6)) (q (w 0x175428589a70ec6 0x1a3a15bc0c90b32 0xd343e2880d03c2 0xec02087d2858f) (w 0x5bc4dc84890ce2 0x1e742f782c70e42 0xbac081850b079e 0xe9c206807c8077))) (q (q (w 0x4fc1d4824485a7 0xec25382d30c5e 0x1e6c2c7835f0baa 0x784263879c8077) (w 0x15d4347827b0bba 0x1f144068087038a 0xafc16189a3069a 0x1f3437987210e02)) (q (w 0x1a540b781730cbe 0xec22d88ab0d3a 0xd7c2c78499092a 0x1d8c3cd810305d6) (w 0x16642ea850b134e 0x1f9c2f387a7056e 0x2411e82570512 0x271201dc0730032))))) (q (q (q (q (w 0x293426084bf075a 0x142c55185f50afa 0x74426541e1836e 0x7843d241d18a76) (w 0x1dc211ec03b00e6 0xcb41a3872105ee 0x1bc415980c901d6 0x1e9c3478103051e)) (q (w 0x1c4412bc1b70ec6 0x179c03b80810be2 0x142c01d823d0166 0x2600c800900e6) (w 0x2423686eb0e21 0x66c06840098032 0x5200cc6930ff6 0x1d6a039c48d0922))) (q (q (w 0x243ac85f10012 0x10449086708013 0xafc16189a30aee 0x1a6432f87cd0d76) (w 0x11b422b869d0d2a 0x22068c58f0206 0x1fd454140098612 0x64c25c423d90e2)) (q (w 0xafa0c9c58f08ae 0x226c09340418082 0xa26031827104f7 0x1f3a147c3810339) (w 0xace2d08a83077a 0xee415bc7cf1345 0xb4e1598aa107e6 0xa2217bc0090fe5)))) (q (q (q (w 0x77400c428982e6 0x1a141dd87af10aa 0x663c988850d4a 0x197c3638a370585) (w 0x168444286a90d4a 0x1a843ff80d483bb 0x11ac2c988850d26 0x208a06ac4a70742)) (q (w 0xd8441e42f98352 0xa8c33a81a90d6a 0x199c37b869d0caa 0xd1e2c9845d13de) (w 0x25841a9c263122d 0x492141c2a70506 0xd1c310810100b2 0x16617883a114b6))) (q (q (w 0x186a1bdc0530249 0x1c940c2883f0a9a 0xe3623b80c901c2 0xe6606a81af0f69) (w 0x1e4c1daca4111b1 0x11dc3e085990732 0xf8e24d87428733 0x6bc3da8539053e)) (q (w 0xb8c3b5839901f2 0x180a1f5c4770f82 0x14e41f183a1096e 0xe6407c81af0f6a) (w 0x1f042cc876b071a 0x28541a5439988ee 0xea44fa434b82fe 0x11741c1803d047e)))))) (q (q (q (q (q (w 0x20ec16186e30fb6 0x1f44379882f0cce 0xa9c32586531036 0x126c39b834b0192) (w 0xfac1cc828106be 0x16643c2859303de 0x1e4a1ccc4770f82 0x14e414f83e39546)) (q (w 0x1dac2d381af0f6a 0xa7e23b87c105c6 0x20bc22e83b510a9 0x164c1c682a70ca6) (w 0xea41348a1a871b 0x11741c1803d047e 0x199c41d82c30dc6 0x194c40d87d1105e))) (q (q (w 0xd2c06482a70c96 0x1dac1af849b0e6e 0x15d42dd829f071a 0x1e1417b85930732) (w 0x8fe23b87c10b32 0x4ec30d80e70609 0x42a14fc18508ee 0xa7c24d87370222)) (q (w 0x8fc3598185107e 0x42e3e082f708ee 0xfb41f8842b0799 0x1e1402c83e2847f) (w 0xbdc06e87c10b32 0x215202cc5a70bd6 0x194c417845d1546 0x164c02c8575054e)))) (q (q (q (w 0x1c4c17b80dd05e2 0x17ac2fa87bd0216 0x14dc26a40598b4e 0xdfc3da85dd03be) (w 0x119c0918019076e 0x77c0ff40198b32 0x1f343798018860b 0x1a7434a84fb0c52)) (q (w 0x215406a845d0f6a 0x3742cc85930f26 0xa6434a401985e2 0x3562c9845d104e) (w 0x190a14cc5a71545 0x894258860106a6 0x15dc32a86db0552 0x3f4080869d0d32))) (q (q (w 0x215400c845d01aa 0x16643c285930532 0x1c4c06e82f10f82 0x17ac2fa87bd0216) (w 0xbdc02c832f0666 0x98c29f83d28033 0x1b6c405812508ce 0x148431487cd0932)) (q (w 0x1f434e86950d32 0x1e143c9885508ba 0xbc42c98aa30b32 0x42c38982f701ba) (w 0x16e42b985a70f7a 0x29941f942998f82 0x6a42908499071b 0x1e1442a855500fa))))) (q (q (q (q (w 0x16e414c8aa301ba 0xcbc00c85750ae6 0x1f042d380590666 0x1ef4085871305e2) (w 0x6617b85eb0bea 0x1b6c254828f08b5 0x196c0b7881b0ffe 0x16617387d50cb2)) (q (w 0x643b5835f0206 0x164c085871301ba 0x17d43de878505ee 0x662f587c10b32) (w 0xd7c08180dd00b1 0xc04188876b0e26 0x1f043de85990032 0x17ac17b85930f0a))) (q (q (w 0x8b417340198bea 0x1eba02cc35f0206 0x120c15340198032 0xd2c3d480c901f2) (w 0x6141a8410b8502 0x1dbc1ae80c90e4a 0xb8c0858737020e 0x1912083c76b0502)) (q (w 0x20fc517840f009e 0x41c359829f030a 0x224404876b06be 0x279c38985990a16) (w 0x11a42f585930f82 0xc44389410b88da 0x64236810b051f 0xebc261401985ee)))) (q (q (q (w 0x1b62085c5030372 0x20bc1e842998c9e 0x192c32987cd0c4e 0xd760ef8a0c8697) (w 0x4921ccc5a70956 0x8c00d89ef0c42 0xf461b78872876b 0x71430f837b040d)) (q (w 0x1ed41dd8a171326 0x46432283990372 0x37417888d9022e 0x238423b87930e26) (w 0x14042d38301141e 0x19121bdc0f90f82 0x11dc088810d107e 0x8b21e9c17b0622))) (q (q (w 0x1c941e9871301ba 0x1cdc32c881b0c3a 0xa041af849b0586 0x3e41bd876b05c6) (w 0x1e1425782f70b26 0x17321bdc7c10b32 0x20bc0848105092a 0x12643c9865303ba)) (q (w 0x41c070861d0a72 0x1ed4171828106be 0x239c3b586b30e4a 0xc4423b89d1053e) (w 0x1e1428082f70b26 0x15cc0c7429f8b32 0x1b1c16a84c906aa 0x221450b86a5038a))))))) (q (q (q (q (q (q (w 0x15ba0c7c5390b32 0xf5c264805d087a 0x1a04361869507b2 0x12543e18a5308ba) (w 0x3742cc85930932 0x3f408083bb0a72 0x23843da8793031e 0x12bc2d38301060a)) (q (w 0xa7c38987850e92 0xf8e17b87c106f6 0xbc41f180590ed5 0xdec14f871301ba) (w 0x1e143e087bd0b32 0xbdc2c985eb0bea 0x236202cc019095e 0xd7c08386b307a6))) (q (q (w 0x164c18889e70ed6 0x16642348501141e 0xa7e3e0846d0e26 0x1acc3b5835f020d) (w 0xc444f389df030a 0x11a42808a0f0b26 0x1f0423687130b32 0x6402c85eb053e)) (q (w 0x71434b401985ee 0x26bc10982d480b3 0x1934091410783be 0x41e27d81068427) (w 0xef4159803910dd 0x6600c87a48073 0xe7416d805908b9 0x12fc2618589094a)))) (q (q (q (w 0xa7e0bb8a3880b3 0x45e08b81190c89 0x26a200cc0190fd5 0x9c445641198b26) (w 0xd72031c17300c6 0x169450642b38b4e 0x1f6c1aa8a4286bb 0x13242678573038a)) (q (w 0x14e41dd88370de6 0x63400d83d886f7 0xccc197865f0d0a 0x117408c869d0d32) (w 0xb8c14085931046 0x63424a87c2831b 0x12640ee8109020a 0xd7c17183bb0a72))) (q (q (w 0x8243e888d287a7 0x984011845c8413 0x164c40d87ff0552 0xf8e306838284c3) (w 0xfae39f843d07e5 0x122c20285d70aad 0xfcc22b83330c92 0x841108a290da2)) (q (w 0x199454184670e7e 0x19743e886db1086 0x164c0f782c30cb6 0x125424c835f0502) (w 0xbdc06987ff1036 0xf5c34185568043 0x103420285d70443 0xe4c1f984570c92))))) (q (q (q (q (w 0x424232873f0f86 0x126414085930042 0xbdc06987ff092a 0x103420282208043) (w 0x1cfc3e183f308ae 0xeec29c81dd0212 0xbdc2c980d30042 0x1ffc24a849906be)) (q (w 0x116c1cf862e8043 0x164c3ff802108ba 0x8624a849905ee 0x1f0c1eb83eb0319) (w 0xb0c3718a8308ca 0x8432c86810d42 0xbdc1408499092a 0x86c22d402186be))) (q (q (w 0x206c3ff861d08ba 0xe9c54a418d8b26 0x119c01181d683bb 0x1874154845d08b6) (w 0x197440d87ff1086 0xa042c982c30cb2 0x86e1d482f88047 0x184c31580b70005)) (q (w 0xcbc32a822500da 0x164c22e81190d3a 0xe9c1d486148007 0x4940b781730006) (w 0x3740c686210246 0x3541a3400385e2 0xa140ee85770aea 0x190c290835281ab)))) (q (q (q (w 0x8941a7860107e6 0x1a74199832f0caa 0x7742c9845d0232 0xc36b80fd03bb) (w 0x3740f780d5031a 0x492001c2f705e2 0x40431086a11502 0x6ac31886128443)) (q (w 0x4940b9801b00da 0x75c233401b8246 0x1f3422e845b0002 0x188430f87ff04c2) (w 0xa9c44b83330036 0x164c17880dd0696 0x11741a2845a8003 0x1b63028a688037))) (q (q (w 0xf6421e805d0719 0x117434c868507ae 0x77202ec0fd0f86 0x6ae06a818d0dae) (w 0x12541af818d01e1 0x3c617182810932 0x6360e983c110dd 0x57c17f8113151d)) (q (w 0xa0417189c282bf 0x75e1e584da83a7 0x8a0eec35713c1 0xb8c2d0849506be) (w 0x27bc54882a28047 0x8962c9881b0ffe 0xe8410581b30f35 0x57c09d845d0b5e)))))) (q (q (q (q (q (w 0x1c04041817d04ee 0x14e434a86d5133a 0xf443c5879d06f6 0x164c089880f060a) (w 0xc043d385990e82 0xd1c4f940838b4e 0xedc1c085d70a72 0x884233819d0aae)) (q (w 0x1a643ff87cd0db6 0x1174202840d0d2a 0x1df42c983450c5e 0x294424a84990b32) (w 0x20c38882f1052e 0x1e8c3d3849b0e5e 0x1fac2f885e70bde 0x1d3a0afc2f70032))) (q (q (w 0xed44f985fb11f2 0xa9c151828501aa 0x125424c877d03de 0x4943ff82210caa) (w 0x1c44178869d0c52 0x1a543e68467076e 0x1cbc0418a5108b6 0x1fac2f787a30936)) (q (w 0x166417b8593052e 0x642f885e70f4e 0x11ec0d7879c85f3 0x1f6a17fc3cf0776) (w 0xc4f980010aea 0xedc17c837f05fe 0x1f34379822108ce 0x57c22d86950ffe)))) (q (q (q (w 0x16643be859303de 0x294418084950932 0x1c440b982f1052e 0x1e9c24d872f0106) (w 0x179c3f585ef0f46 0xe00c85f105ee 0x14040d980870415 0x17413b879b0f16)) (q (w 0x40423283d10356 0x1c0400180f901fa 0x1df43a0859302e6 0xc0424a84990b32) (w 0x1c44178829714a2 0x1e9c24d872f0106 0x17c42f385ef0f46 0xe17b80190fd6))) (q (q (w 0x22ac31083450f0d 0x14c402c405d8246 0x1e743cd85010366 0x119418283d10356) (w 0x164c07c80fd0202 0x12642cc877d0e82 0x29442d38301092a 0x20c38882f1052e)) (q (w 0x1e8c3d3849b0e5e 0x1fac2f885e70bde 0x17202cc2f70032 0x12643be85930006) (w 0xbc414b8a51092a 0x126c39780830e22 0x179c2f787a30f4e 0xbdc00c87eb0be2))))) (w 0x380b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5926233891151459537340363859017774849318141389385712298803206),(1,55314591724304939583463452),(4,6678482521300979605556),(5,119860593524869),(8,138553096519884),(10,119860593524883),(11,31240590312500690620991037716359217220),(12,1135000021944303703),(13,6896306499370537182446435474571284),(14,37363092622690908750083621025418102599588860182534),(15,89464347826477860678443013),(16,1036062029087641384597727435597820484808280548561557839900),(17,172881056695239753683363384942124456919060),(18,9335097462319832473769),(27,56830500705233119050761766377640722439),(28,17281749012672659935620359800200806407),(29,4624845006277166691098761167036468),(31,76473118411300978417762452),(32,93694370737046194709774343),(36,6494006103054195196039),(44,55314591724304939583463447),(46,1293587516193950617881600518534723927367925780),(49,2292130184724847539777751966973969),(53,1814554048502982860098680270239711819468176670579750912004),(54,2576128482901765028581510140182532),(57,1013431426018943123),(60,65288783476248604302254213),(62,32644834507279763644121108),(65,2832499563623668824352445204034604752767033397),(70,68009493737162028201681029),(81,62265583384414002768642182),(84,7047444454062500708488),(89,76473118411300978417803400),(90,16322454054790491575328774),(91,71950185134213539732540502621827530771),(93,720663361554112654),(97,100067639189659),(99,7748447747163028619411),(101,14942159953224739758086),(104,48548059590800308487502821157506575586983582486838520548151451673),(106,778596042526400647433333745174885586252166190696776237062),(111,16980426854),(114,163423802254450952530827460612),(120,1416257950998200937866120443882669483682349076),(123,98966516703367),(125,93696104730989123407650835),(131,9408879910273145970838),(133,1062975419631083653),(135,16980017204),(139,1135007722082852996),(140,26598877058962633867542548),(150,287228687991249154967444029448),(159,287228688692279494956382658585),(163,1126020867819806867),(164,66194592298159348361855110),(165,544759510679549850211432243333),(167,792301272474860606769139523605),(186,633686690534463256280996763395347125262496857415383613889289698372658035786186773),(198,255042247670805559115583242247),(199,250478231186890200533357226637949129007126),(200,8377635460247631199197891656450098),(201,3969693275897650298529553837386367013379932182),(203,6789226070776596316262),(204,103668635911126749116792840),(206,911158024979622164719332622364),(211,762606126775098141238918266925),(213,6378258785614478693138583016629753381461950492838567841251334),(214,10773348927599370608644),(215,127008090030249),(224,810742502202318980),(225,68915560935102388437680260),(232,886400735609443500039457923119),(233,93696437024588977114882070),(234,127007083389081),(235,609138438938087854518983508102),(238,14905446628856175190060),(240,76170776257927826407596201),(244,819750800968704134),(245,1035923583082487942),(246,564561413225790614244471111833),(254,1764730586463218913406525357891604),(255,628943362212281995260392128662),(256,732891938021772498227228360729),(257,19608222563471558921442948324329308185),(258,8560118009301034123397),(260,68626101257039462554892436382337654837),(263,32038784983802034472189980),(265,93392766444406249623830548),(267,2064510),(269,30528623864990575448195077),(270,102266259734690),(272,1030001779244133821205190967303),(273,59488956659663841742907523725196075044),(274,567607605159102996941814120012330530127878),(276,107598678058756990325727277),(278,3467926510924654703377433573519982802017370132),(279,74659729681887830950191268),(283,544742584684935975686930333843),(285,8744747577974843482260),(286,292184378042892288426275954695),(287,70126184012810432111771782),(288,19608222461947780761284058029656162340),(289,6024190124117173855499940625031209),(290,778594545948712866132425508952476962581680036052451098628),(291,287233524580115474450269896712),(292,128452426897000134244352014),(294,9334881263145278742681),(299,23204159848631568166186543120961107000121210101785),(302,71937838568131166416920721),(304,567607605159102996941666532547292704161798),(306,732891939054790170753278222344),(307,221503179748899273917651246082044149981908098636464132),(311,1135039057156775977),(313,96716463925153882662215705),(314,7416419872882147139734),(316,8560320698774136848533),(317,1785012996066870552296478654775304),(318,121509458256004),(321,151401886830821495247834851399801089834504554606657569645364871188),(324,2292130184724847548784951221731345),(326,257522661258232978109280468999),(327,138550881624088),(330,1481748054985441300),(332,3023157),(333,287233524912174886024311808008),(335,55616823417928518548504709),(337,11363464596172608667668),(341,3023207),(344,626466878297995236099029745817),(345,8523413685533043662982),(347,2109588502523518067561203526475784),(351,11437260579666835849238),(352,8377402724800088585502516341825574),(354,93696104843579114092019731),(355,2832539045850259093272799716992021011950280861),(356,2109625641027444592703873126547478),(361,9683608108583830789752077264584320387134624276488),(362,855785096552431766),(366,9076653869361651949718),(371,11437373172956055117849),(379,761166618121920564),(381,1139511323186667673),(386,76775312770053954499526806),(396,124825944829283294681456695),(397,262470492369504218070599090194),(399,9298023808193998979227),(401,628931575111713238986182017166),(403,824244503850426503),(404,1108009767241474203),(412,108203546837467422882455593),(413,68010047175517984443801735),(414,851279847053607069),(416,1139514621251829917),(417,3023169),(418,32039965719552235154194460),(423,1842008532686258180),(424,905316444572688532),(430,8523413685532104114310),(434,609136019573626447386241253544),(436,70126147164357731277897860),(437,68009493773203469805756551),(438,76169005032672344358174750),(439,860288145685758111),(440,1148522920622260386),(442,70126110225837436143992964),(443,16980377726),(451,16980033590),(457,224307217989731),(458,887298196832829572),(459,896305396087570564),(460,8523427196331925774470),(461,104465887043719),(469,12027736546106405347334),(473,112163609419908),(481,16980181064),(485,113263121064070),(486,126457663250566),(488,6752283043033209102486),(489,95043005503199350957737257583769253110353720945057812),(493,812120101089506725772310945817),(497,2292179711696147481845634343305264),(505,15053020595190753755202),(507,89070240841860),(508,932334193106534532),(510,986377388634980484),(513,1032553218108844285700791181360),(517,8301750990182512992398),(519,70126110225834137407783044),(524,108313439240333),(534,1144046262788169902),(539,8781582534722819711121),(554,14631461010),(570,68009493665100585403318407),(612,886400735498763035597200875593),(624,3800484191129942917140),(634,1040457421158686884),(638,628946084029451144145503854742),(644,453138648998012049449500778646),(651,623994324093810174514053849224),(652,1144046262788087982),(653,8560262142083443769477),(654,42208100642526010571310295726876237979),(658,1639371844329504812),(659,88520953937948),(661,8892375604550803497161),(665,344405636788797412577180640848649682845841),(666,1135039063399170220),(673,74357830281905344559374511),(677,1144046262788341934),(678,1013410531741196420),(679,1144046262788145326),(686,111225344855152482161532969),(694,11437508280944943357974),(696,97019543903250137147949064),(700,15938536383718563266610),(707,8412562074958963245224),(709,1819512527466643500),(740,104465887043734),(748,76473302878739515617616004),(754,123155772538901),(756,16913277040),(765,1751936540138848260),(767,59489240650539215899052608955766726694),(768,1787965337157812228),(770,1823994134176776196),(771,1878056576125435977),(772,609122116668432939773768941716),(773,9224412492627606724791),(775,2793769),(780,98967322140813),(781,8301863581822666064020),(782,11363487114170745634845),(785,3449113),(787,3514649),(788,3547417),(789,3219739),(790,487335859591778750118532608494361691725865),(791,32039965719552235623956508),(797,3449129),(798,3481897),(799,3547433),(800,14942340130748496445506),(802,138548264091780),(806,2531609),(810,3547445),(811,2548009),(815,3547447),(816,93696289450634738238152742),(823,3547457),(824,2150187984958800258232302042628102),(825,693273021577830176428195479560),(826,93091014645394101443600404),(827,886400735498763035595321565225),(829,80273342496854),(830,252563344724350999821138575364),(833,3023177),(834,3481929),(835,3514697),(839,123155101302916),(840,8523251547150365327510),(841,3800484190580187103254),(845,287234733948715500241706098724),(854,32039965665502439871258630),(855,107598382910851808959569961),(856,1032473428561865710277509947433),(857,1134992872366907445),(858,3434472669205577010997255577311419462680887300),(860,3416421),(861,3481957),(864,89767096033440752204554278),(866,3449191),(867,3481959),(870,9408979012556504359090),(871,32946918338680239438708780),(873,3434472669205577010997255577311419464090288134),(877,3481969),(878,68915560935102388437680265),(881,93696104843582412694151187),(882,8560329705973257527462),(883,8560329705973257527465),(888,8449437547607555735699),(889,3383679),(902,77075810226508334890238102),(903,14563213336),(907,76171182117838041390874820),(913,14093884491596093481022),(916,16913277054),(927,1842008535035191302),(931,107598678058756990325825572),(934,864791195288018969),(938,864791196093325337),(943,68009604521225754697244822),(950,1387138925356941337),(957,4624934140076169162931527503552660),(959,130870057148278909912252424),(960,1878056576125435972),(961,15099961385),(964,1139514621721690274),(980,68009493773195773157253270),(989,314470925933311835586177605657),(993,262470492037462823644113813510),(996,13171484235866900856880),(998,3383639),(1000,3383607),(1001,1785005566613209172068741805162504),(1003,1071984270166614182),(1004,84628017358724685541613588),(1005,14093884496544566927422),(1006,2810137),(1007,93694961032856553415680031),(1008,12544308438262644023316),(1009,6789226074074929946774),(1011,2072640),(1013,64),(1015,108203214782563847118823494),(1017,1474612),(1019,11400380605617169432624),(1020,1835134),(1022,89466672332408328712167460),(1023,3416405),(1025,1112492474403037332),(1026,5866771765253798805646),(1027,812119194395110487953636663321),(1028,118760746180777),(1030,846777897163399315),(1032,12101519019901194674201),(1033,1657386792460812336),(1034,53174109757298990929493213199947137056),(1035,65287861030954679141466247),(1036,9076843046387410083975),(1037,3416373),(1038,2793781),(1039,103065206019002957306298388),(1040,287228687991249170362485997588),(1041,26598877081480082248466452),(1042,13245334269154263154750),(1043,287233524912201908171026235412),(1044,9334881264245931221140),(1046,279804976653788186213557207060),(1048,26598877040946585889177620),(1049,88521223381022),(1051,3383655),(1052,101708449873944),(1056,97020134199069293020495880),(1057,3514711),(1058,127245530408389195583528998),(1059,96718751334929821528752159),(1060,3449161),(1062,5152341163862081262357426180636820),(1063,314470925933316346883594305558),(1065,1135030815786934473),(1066,138553767559237),(1069,9335097462319832735908),(1070,93696104730989123407880230),(1071,11437553318590417379366),(1072,11474406286987721490454),(1073,19608344260406572546786495825784938534),(1074,89464680070542517336350758),(1076,9334881264245931221125),(1077,2352920464969264934159934936055828),(1078,1148555905367113890),(1079,217903743633599948705191215126),(1080,1531279404817907785),(1082,846777897297813668),(1084,1040433780048076967),(1085,93696436785892698970439705),(1086,103366375415941),(1087,8449455563656272453805),(1088,100617461989524),(1089,1044961022799282245),(1090,12618036865563303157782),(1091,812120101089475198925517692953),(1092,1080989261941514281),(1093,855784546461016217),(1094,99136086627472196929921094),(1097,127008694149304),(1098,828761849185280148),(1099,11363446580124630417433),(1100,103366375415972),(1103,9335097462319832473764),(1104,841869352861222924866036629524),(1105,2793753),(1106,89765988985562362099712008),(1108,15975132598552018321433),(1109,287229897654938536393492840468),(1110,1785012995462407642489164067405832),(1111,1785012995462407642489164067422228),(1112,855771900802088983),(1113,66497856775239681491280019),(1114,7969822190145161576581),(1115,127007083397273),(1116,138549069340759),(1117,1900515980978896054562077594822053722229434392650319208484),(1118,217903743633599948705392541718),(1119,1108013066178961561),(1120,62870636590031125970272392),(1121,623979815286658158755778363540),(1124,7416352313389977116820),(1126,255),(1127,2576145825245727513670405222178824),(1129,11437733496661043765301),(1130,732894658104826098746225115161),(1132,17047715998),(1133,127008962560166),(1135,1531279404549349396),(1136,1108011417515663544),(1137,85772108734599),(1138,13208440776058035019846),(1139,127008962707640),(1140,9076694401758298259591),(1142,2393604140929220610521119093997616),(1143,8781695141208258961583),(1144,846777897297813541),(1145,8523224525002509770911),(1146,2393604140929220610521119093817382),(1147,7969822193993922060423),(1148,35062649212482429607133204),(1149,65288783476258500376731781),(1151,75564874335441879278280861),(1153,812122821762932697843544236040),(1155,8523224525002509566087),(1156,2109625641027444606214672008658966),(1157,7010550965916021211281),(1159,9298023808193663434908),(1160,8449437547608159715461),(1161,9076874545743393079471),(1162,9076626847213997645974),(1164,108203214782563847118823462),(1165,8523251547150365376687),(1166,8523251547150365401238),(1167,287233524432473962368288849928),(1169,16913277086),(1171,9076816013242291151026),(1172,1126026915805282482),(1173,8560262142083443769413),(1174,56828878335323354424339385227886125078),(1175,65288783485255803959713940),(1176,314456417236916848212872396822),(1178,71952842199210164903807937833893027878),(1179,84628054252205136379322373),(1180,106115557138460),(1181,107598678058756989990314020),(1183,126034796807881184953172045),(1184,108312969494662),(1185,732891939054749633958316810245),(1186,17281748935912820717339926705188536328),(1187,13134604256868827963460),(1188,14093884494345342009403),(1189,21103604058719614459712162575398731784),(1190,15975159621799385546774),(1191,1785012996067018162277865350152212),(1192,13208364209366676987945),(1193,108504929485408270180204552),(1194,26598766387497142648471569),(1195,2941239),(1196,14093884496544365264951),(1197,4990042270533722211557799604961414),(1199,124825944586065824656539670),(1200,314468809722782156182425813036),(1201,609136625549358428175966994566),(1202,70126110225837986101665990),(1203,13245041498890371907606),(1204,8560262142083443261511),(1207,693273021577870709375000322056),(1208,1376296),(1210,14130755464495027208242),(1211,65289410679069454651039877),(1212,9224480046622554079378),(1214,7969822189595405721735),(1215,9076843046387611410567),(1216,7969822190145161560199),(1217,69218419646861845674139796),(1218,824256600089026713),(1219,129757876101316),(1220,1040457421293019271),(1221,15237474531176885067814),(1222,1062977070778040357),(1227,1035925232349929606),(1228,8449437548707872874653),(1229,8449437547608159789189),(1230,111225344864159680946511889),(1231,107598678099293235598630948),(1232,571996004748067680566918684804),(1233,12617969311017995788313),(1234,1837528577592639554),(1235,67),(1237,74357719601440902302261449),(1238,8449455563656138137748),(1240,70126147164355531113824388),(1241,135801900679222),(1242,8117414155483744403489),(1243,846776247694598292),(1244,26296719373020321737318425),(1245,55616823417926319323906193),(1246,96716463925153882192478225),(1252,111225344864159681416273961),(1255,1008906932516479108),(1256,127557845835929),(1257,9076626847213997572246),(1258,65289410679070554162667655),(1259,113263121064073),(1260,125907571761305),(1261,70126110225834137407889544),(1265,8560262128887155966006),(1266,69822882502617717389164677),(1267,16913072217),(1268,1144046262788145329),(1270,8523251547150365376678),(1271,1878049427688955924),(1272,71335183677961894102401192),(1278,6789217068525815013509),(1282,693273020434064477219409002513),(1283,9335097462319832539309),(1287,127557845835945),(1288,75564874335441879613825181),(1289,129757876101189),(1292,92363339276341),(1295,103367511472571335861264391),(1296,14905446628856040955950),(1297,123159933731020),(1298,262470492037476332790507159556),(1301,846777897162530853),(1302,1135039051855175721),(1303,7969822190145161552008),(1304,767558491468922935149192454185),(1305,84628054252211732979302408),(1309,65288783476248604704972947),(1310,15100870713),(1311,1013429226996031622),(1314,126457663250583),(1316,2150190453584401461496005454520324),(1317,11806641322452408795184),(1318,1112492474403037348),(1319,732891938021731965830582009881),(1320,123157383151637),(1321,1878041181351747609),(1322,913635416363041401644981608521),(1323,2292182188181463838263381710028846),(1324,93091014622876103306788905),(1326,107598678058756990325563397),(1327,14093884494345342033979),(1328,812120101089506725772176728089),(1329,17613609726801645310645872814238875652),(1331,17614319630945720442027993338986151940),(1332,14905541226988472623148),(1333,886403455877045606638934343718),(1334,122406174453919455710953476),(1335,7969898772228406386757),(1336,108205022599515166275854437),(1338,74357498236005667501957255),(1341,15680241429891399876656),(1342,93089686439286747905204244),(1343,28318010464897041616727438137292993056726893772804),(1345,103367511405016790755368967),(1346,101167217795220),(1348,1040457421158785193),(1349,1008892638462648454),(1350,1031427681043259561),(1351,55616233081574211612557333),(1357,619027450555899340452879679642),(1359,55616823422433217687486599),(1361,1108009216881655977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd84134848912c1 0x253c45788ab06b2 0x164001833502de 0x20c528871105e2) (w 0x1fac17b8593052e 0x1cbc2f787a30efa 0x17c42f387a70936 0x1a41ee40038032)) (q (w 0x21c40ce840504e2 0x1a1436d83f30c22 0x196c39f85fb0ffe 0x7bc0e980390cb2) (w 0x34c14084950932 0x38401083a101c6 0xe62cc82f705c6 0x8dc21f8485048d))) (q (q (w 0x26ec34780530e02 0xe407c829f151e 0x2a7c3c580210742 0x38439085271192) (w 0x1df43a085930192 0x1cbc2cc85ef0f46 0xb8c2f387a70936 0xbdc3f580030ec6)) (q (w 0x642f887110622 0x16607880228073 0x84034c2750f15 0x126c397814d02ee) (w 0x6ac07c87110622 0x4142f787a30212 0x166424a849900b2 0xb8c01c85e70f4e)))) (q (q (q (w 0x1df43f580030ec6 0x8617b80190be2 0x21ac3e1816900d1 0x8439083350232) (w 0x16407c8109020a 0x164c38883110072 0x125424c85990efa 0xd7c17b82e30502)) (q (w 0x1e9c3f580030ec6 0x8600c85f10bce 0x8406e810300b1 0x1fac17b80030ec6) (w 0x179c3d385990efa 0xc12001c0190be2 0x234c10340198602 0x208c34e819b0cbe))) (q (q (w 0x18ba010c59308ba 0x19fc1eb8457087a 0x5bc1a240398d2a 0x1ffc09189a708ba) (w 0x23e435486a10c52 0x1a61788593110a 0x1e42041c34f0725 0x17bc2d387a31546)) (q (w 0x17c43d340f18602 0x30c0a089788233 0x57e0cd88a08187 0xaa432588370445) (w 0xa042c981a30486 0x68453f41ab85ca 0x636084818c840f 0x16643e888370c59))))) (q (q (q (q (w 0xe84410423785ca 0x81a123c5930346 0x1a7434a865f0632 0x207c22d427785ca) (w 0x6840418276853f 0x1a7432a82a70552 0x21ba041c2e50502 0xc8a13bc1cb077a)) (q (w 0x59a17cc549086a 0xc1612c82ff84b6 0x19448143198a9e 0xb063e882c0868b) (w 0x12f218cc2f90631 0x504298889f1282 0x152421a88050a12 0xd1e08984ab09e6))) (q (q (w 0x153c1e5825511b5 0xdcc28c4347868e 0xd1c0f3898905aa 0xbcc4b843478226) (w 0x7ac05c82da8697 0x91c2bb882686a7 0x91e2c981a30742 0x1f0a0ccc1991109)) (q (w 0x284c22b4357871e 0x1f21acc4850b9e 0x132203ec7ab0742 0x23fc10e437b8b3a) (w 0x1d8c23987608703 0xac2e7815c871b 0xebc07684c1097a 0x12f42ec84c08727)))) (q (q (q (w 0xebc0df84c0876b 0xfae02684d68783 0x196c31e86c70445 0x23ba111c2810346) (w 0x78c1c0424f849e 0x8721c0c5ab05be 0xa4416687d705fe 0xffe32682a285ff)) (q (w 0xe02123c4ef048d 0x15044d5438186de 0x1036508821c8813 0x88e1af82231461) (w 0x108e4f8822b097d 0x13bc2c981a30d35 0x170c2a1821c884f 0x29f436944298b06))) (q (q (w 0x8961128666886b 0x1f244cf44838716 0x4662f38118890f 0xbfa245c36f0d21) (w 0xbfe1c0848b06de 0xe0618181130275 0x12a603081731289 0xea44a1860f08b9)) (q (w 0x1ffc11080d4895b 0x16642c9845b053e 0x24ea06ac4950932 0x67431786d70d72) (w 0x1f9c24c849501aa 0x9b43cf877d0b26 0x1e8c27681a30fce 0x71c3028a2081ab)))))) (q (q (q (q (q (w 0x217c37180370706 0x1f443e6863d0cce 0xaa432586511036 0x164c140821b06be) (w 0x1aa10dc1a30b32 0x18dc32582a9050a 0x1bcc52f896080d7 0x73c0e4852300d6)) (q (w 0x218c24383a9074e 0x1e742538539104e 0x1c4410d876303aa 0x9b40d184ed01aa) (w 0x1e2c3cd877d0f3e 0x53408c85990f46 0x17c43f38a190b26 0x1c04042838080d7))) (q (q (w 0x5c4388870f0e5e 0x1d8c0b4816f02d6 0x13b419a821b105a 0x1df43cf872104da) (w 0x1e9c3d1878b0f36 0x1f9c50c85ef00d6 0x2172035c5e70be2 0xd6c0e388650cae)) (q (w 0x356181892e810b 0xda0b5c5f10f45 0xe0a0e7c6390d42 0x28841d386b10cce) (w 0x38c39f860507e6 0x21920eac9a701a6 0x4240e581d30cae 0x16641af808503aa)))) (q (q (q (w 0x1d8a0eac4ed04da 0x1cbc41981d501aa 0x1c3c24d8499092a 0x5ac3cf872114a2) (w 0x37406485f10fce 0x1ac08c879b01c2 0x17c43f38a190bde 0x199a035c5f10ea2)) (q (w 0x120c1c5838f13de 0x356457810101fa 0x174c298836f0819 0x25410a83788437) (w 0xe2449b806c812b 0x1b6314866f04da 0x206c4a482070549 0x227c17f41918322))) (q (q (w 0x15d42db82a90336 0x6840f942078956 0x134c51081c50c0a 0x81c2ee85370a7e) (w 0x166407c80fd023e 0x81e255832d04da 0x19f43158285016d 0x4941d5805b0cf2)) (q (w 0x1664262820708ce 0x18fc314832f066a 0x9b433783890caa 0x81e20386ce816f) (w 0x14e414fc9c90ab2 0x88405b879d09ce 0x1ffc3e686f30db6 0x5e434e86950d32))))) (q (q (q (q (w 0xcd419987210036 0x1df42cc84af0b26 0x1cbc136879f0e82 0x2de3f389550e02) (w 0x5bc33387ff0035 0x164c05b80d50706 0x9b43cf877d095e 0x3f403640b78fce)) (q (w 0x6c02e869d0202 0x1f9c19a833306fe 0x88421a405d8b26 0x6c34e87ff0caa) (w 0xd8402e80d502de 0x169c4ec8711016e 0x1df42cc84af0b26 0x13fc3f3826d0f3e))) (q (q (w 0x20c00d405d8f16 0x19641c18a31066a 0x41408482610cce 0x1d8c140835f0046) (w 0x126c24c849500ba 0x1d443be879f04da 0x1f9c50c85930f46 0x8e2f88599095e)) (q (w 0x7cc04b80a50711 0x1f4431e82490cca 0x14fc0e3885f0cb6 0x18143008a210c2e) (w 0x258a02ec35f04da 0x12ac2d2806d876e 0x4240e5879d10de 0x1d8c3a88035031a)))) (q (q (q (w 0x25e150805c806b 0x199c3e886f30321 0x181404b83830cca 0x126c1af8499006a) (w 0x276427f87630502 0x29443c5879f04da 0x34c4d387a30ea2 0x16642f8802301c6)) (q (w 0x286403584af0232 0x43c2f787e70b26 0xd632a8a7c8047 0x18840cd888314a5) (w 0x13c40b78129128a 0x2ba035c06704da 0x1f0c01c4097830e 0x1b6c53e829e8073))) (q (q (w 0x9b434e86990caa 0x19c0b788ac814b 0x236c0e288d4815f 0x247c34e83b70c7e) (w 0x2de03384f108ba 0x29433785db0705 0x1eca0c8c26d0d3a 0x1444289881314aa)) (q (w 0x40407e83568493 0x1f9c0338069123e 0xfca034c3bb0b26 0x10840e7873f092a) (w 0x109c51187ff0a42 0x1214249848f10e2 0x1e7c27889a70b32 0x133a0e7c79b0346))))))) (q (q (q (q (q (q (w 0x2d401e805312a6 0xc0c089818f151e 0x13c406e8599057a 0xf629c83bb04da) (w 0xa0411b818d0071 0xd1a01cc03d0ec6 0xf8a05ac30302ee 0x63632086cf14d2)) (q (w 0xac01789b51289 0xed42e885cf0336 0xe7439089870982 0x164c03380b700d6) (w 0x12ac279826d09e2 0x286412385f10f36 0x1ae24a801a8057 0x2de36b87ff0932))) (q (q (w 0x1174029877f0d39 0x23c1ce819b0162 0x12fc4f884230306 0x10e428f8701130e) (w 0x2dc4e48559133a 0x1f9c13684f1029a 0x12ac279879f0efa 0x156414c82a28163)) (q (w 0x261c260851f0336 0x1254052845d073a 0x2c439083350932 0x1df413684f10b26) (w 0x91c3cd84ab09e6 0x7d2058c7e71432 0x1a8431f87ff02be 0x6f444f40b78d52)))) (q (q (q (w 0x9441fc83230a12 0x149c40281670282 0x10cc0288741029a 0x1b3c141415f8e5e) (w 0x206c36d848914fa 0x644333866b0fc2 0x57c39083350706 0x126c24a85db01f2)) (q (w 0xf2c0e280b708ce 0x134426983b700a2 0x1c4405885370a7a 0x169427984ab0056) (w 0x179c2c983cf06fa 0x1df413684f10b32 0x17c408c879b0f3e 0xae3f38a19048e))) (q (q (w 0x156c0c680350dc1 0xa44445403584da 0xe0a058c36f043a 0x1b3c53485590686) (w 0x5f43f180b1043e 0x190401a843f0e02 0xc0c0898489066a 0x29438887e10036)) (q (w 0x12543b1872f00d2 0x14e41e9849b0932 0x1d043cf802b0f3a 0x28642c982470efa) (w 0x9b427881190be2 0x2064045402b8fce 0x5742c1808f0126 0x16bc1a0823b0ba6))))) (q (q (q (q (w 0x2a3c09b87e30916 0xc0c01e81130f3a 0x149c0ea87630b4e 0x73c24d84950e5e) (w 0x3241e784af0932 0x2864390879f0e82 0xd62f880e10fce 0x147c367821f13e1)) (q (w 0x13c44e48559087a 0x16640ba403d84da 0x19bc06e89a701c2 0x1b543e686e10c7e) (w 0x74c05a876280d3 0x16641db846509a2 0x169424d872f0e82 0xf5a049c4ab09e6))) (q (q (w 0x1a41cf8093087a 0x1b8436c865f1092 0xf3c27984ab007a 0x384390879f134e) (w 0x126c27884990f36 0x28645288035092a 0x179c0b5802b0fce 0xe201ec1190be2)) (q (w 0x13c42c987e70776 0x1e7c4d380d301c2 0x22f43b140398e5e 0xf2c0af80f90226) (w 0x134c1db8051038a 0x12ac01e853709a2 0xe43ce85a509e6 0x126424d84950e5e)))) (q (q (q (w 0x294439080350f36 0x4640b5802b01c2 0x1f9c50c83cf06fa 0x2882015c5e70be2) (w 0x17c43a8403584c6 0x201a015c02b0073 0x163c033812d08ca 0xac087403d8742)) (q (w 0x107a015c5ef0046 0xeb424984490122 0xa8413340698a5e 0x2963fb82a28127) (w 0xebc09a802f0981 0x11fc22a40b180fe 0x182c19580b5818a 0x1fdc15340b78522))) (q (q (w 0x9da062c28106be 0x96c0eb412d8212 0xb12050c0a1013e 0x1684371415f8b42) (w 0x60e2cd81d282eb 0x10220c6c31104e9 0x269c072418f89ee 0x6462cf8a3081cb)) (q (w 0x19da0dec3910cf9 0x163c52e41cf8b3e 0x69e2c881a683a7 0x5220eac5a11505) (w 0xc040834149801a 0x75e18382b0820f 0x7420f0c5f103c1 0x13c41a241d18b3e)))))) (q (q (q (q (q (w 0x8de5428608843f 0x24c211dc58f0535 0xb94121424785c6 0x9862d08a1e8487) (w 0xc6a131c3910ce1 0x151417c42678722 0x8f62d0823c84eb 0xa3213bc50f14ad)) (q (w 0x94c05041098212 0x94e542884c8143 0x218a141c58f104d 0x11bc0cc428d89c6) (w 0x31617180c48333 0x67214cc2e91295 0x7c049419d9026 0x20e2cd80828127))) (q (q (w 0x203202ec2e500b9 0xb940c8429b869a 0x78618481e08323 0x8f2121c5910485) (w 0xd0410d423d88d6 0x24e14e80928437 0x19ca14ec30b116d 0x2e416c429f80ce)) (q (w 0xad40dd80f506de 0x169c17e887510fa 0x3e448a42a58516 0xa9e1968789115e) (w 0x247c34a81f11315 0x7c62c788df09c2 0x19a2158c1d314cd 0x662162c4bf108a)))) (q (q (q (w 0xac20ccc0670206 0x57c0fa826103a2 0x1f3441b82c10d76 0x1a5434c865f0c7e) (w 0x129c2c781cd0d3a 0x19ac139872082bf 0x7d4347863d01d6 0xb6c1aa81c503ce)) (q (w 0xad40cd89cf123a 0x23cc3c4887510fa 0x1cbc3cd826d09da 0x169c2f887410f46) (w 0xbd417e85ef0516 0xf044e7848a83a3 0x17c43c587410e5e 0x74427984ab140e))) (q (q (w 0x74617e87e70936 0x16d42f884f90f15 0xbf408c81d10e1e 0x7d20e8c5a70056) (w 0xb6c0cd81c50d82 0x21a41a689cf10ea 0x344ad42618516 0x161c07a89cf0422)) (q (w 0x169c17e887d056a 0x1c840b782a70516 0x139c136853904c2 0x1d043d1872f0f36) (w 0x169c17e85ef0be2 0xd4a130c2f5023a 0x161c07a8211001a 0x169c17e887d056a))))) (q (q (q (q (w 0x166413040f58516 0x9863f3849b01be 0x26644e7836f0b91 0x9ce3a082fd10d2) (w 0x1c84152816f054d 0x1e8c397826d04e6 0x17bc17a811d0e82 0x17c4139c5a705fa)) (q (w 0x9863f3849b04c2 0x7144e482ab1231 0x1d41f482db0872 0xe7434788e9064e) (w 0x21f415a801701d2 0x129c2c784dd0516 0x169c2da84ff0f36 0x126c397401785fa))) (q (q (w 0xa9e3c48985054b 0x1c4429c82fb002e 0x17c43c587410f46 0x37c130870f0bde) (w 0xac3f3828b03a2 0x98a00bc1190b32 0x187c24a87d10082 0x4fc3ec8425074e)) (q (w 0x40c1af816f1372 0x6f44d140418b1e 0x197c3e6822102ea 0x6c34e86950ffe) (w 0x13b424a8499095a 0x1042f787a304da 0x269c2cc879b0b1e 0x17c43cf84c506be)))) (q (q (q (w 0xc620e8c7e705d2 0x10dc46d8963009a 0x12ac27c85a5078a 0x236c026816084c3) (w 0x51c1fe83c70132 0x288c2e0848f028a 0x1d04034817904c2 0x5bc0fe404d8be2)) (q (w 0x9b4380804d0e42 0xf042f787a312aa 0x17c439781d10956 0xd7c2ea837d09f2) (w 0x1f9c1c382e90936 0x51e23e862e80d3 0x24fc22d81d3048a 0x126432c87ff0d72))) (q (q (w 0x163c25384e3057e 0x1e743cf879b039a 0x17c4174810306be 0x17bc3d141d18fce) (w 0x1bfc2b487db03a7 0x73415f865f045a 0xd7c2cc879d0f3e 0x12bc3f382e90206)) (q (w 0x269c03481d10be2 0x1c42034c3c3070e 0x26920e8c5f1053a 0x117432f863f003a) (w 0x57c36588f508b6 0x1e8c13683390a72 0x138c24c81090f3e 0xba42cc858f094e)))))))) (q (q (q (q (q (q (q (w 0x1e743cd81cd06be 0x4ea00ec7e70be2 0x1d4088866b1496 0x3a40fa868f0c7a) (w 0x7f652688030336 0xcb42e882c50705 0x1cbc273826d03fa 0x22fc2be83c10f46)) (q (w 0x734388830b08f2 0x13fc2f8849b0f3a 0x269c0e885ef003a 0x1f9c1c3835f05d2) (w 0xac08c801700d2 0x237a00bc0390786 0x1a1401e401d8ffe 0xbd43cd88df0d32))) (q (q (w 0x1f9c24d876304e6 0x236c3d9403d8be2 0x11741db82670f56 0x5d42b689a3038a) (w 0x1f443e688df057e 0x188430f84950ffe 0xd7c081829f0332 0xf63f382f5007a)) (q (w 0xeec3cd83a103e1 0x26820ccc79d00d3 0x122c12982db13fa 0x7463a0828b0226) (w 0x169c2ea837d054a 0x6643f3803d0e22 0x1e2443f41999112 0x7c6445898506de)))) (q (q (q (w 0x1c443a0849b0e5e 0x20e42f7828b0332 0x17c43b1803d052e 0x197c31f88ba8333) (w 0x1e6c29388df0d3a 0x66c13f87a304da 0xd34077824d136e 0x126c1af8599029a)) (q (w 0x22243f387110616 0x7f601e81990bde 0x247c21e805f1449 0x1a142c783a1111a) (w 0xb0a02fc8df0d32 0x17c23281931456 0x7541968151092a 0x1aec1c1838902ea))) (q (q (w 0x1a64337865f0f9a 0xe8446f869d0d2a 0x12643cf879b0e42 0x22240fe87a304da) (w 0xc2c1af89a70b32 0xf40cc85ef0e22 0x2064099405f8fce 0x1cbc419868f0222)) (q (w 0x3bc126829b037e 0x12ac27985a50616 0x64e31f87fc8267 0x1f340ba803706ad) (w 0x1b8436a865f0c7e 0x5d40ea8356806f 0x7ec31b87d10f9a 0x66c01b855d07aa))))) (q (q (q (q (w 0xe7425e84c10a3e 0x156a01bc26d09e2 0x1a6436d8559040e 0xe2419b815108b2) (w 0x15a422e41518706 0x199c37987ff0bba 0x22c20a8c1510cca 0x197c1c482bf02d2)) (q (w 0x14c46041fd8cde 0x1a2410f83d90e02 0x10cc125825103fa 0x1441e581e90856) (w 0x134426983b7038a 0x125401b81510a6e 0x12643cf872f0e42 0x4cc3d184f104da))) (q (q (w 0x17c25784f30956 0x269c1e785990b4a 0x1c4424d835f057a 0x1f9c01e81990bde) (w 0x1e740af88de80a3 0x166444482490f36 0x116202fc7a304da 0x1ffc36a8151033a)) (q (w 0x414361883706ae 0x14e442784cf092a 0x1e740e683bb0212 0x13c424c8249095e) (w 0x1443d1826d00be 0xd7c4d385990bde 0x1462f887e70332 0x126c3b181d10e5d)))) (q (q (q (w 0xdf42d287110baa 0xba451e82e1007a 0x37a02fc7e700a2 0x17bc444805f00d2) (w 0x7c202fc051147a 0x1d8c3a0872f0516 0x28f402f87110936 0xf402882e105d2)) (q (w 0x46400b80390fce 0x1e3c00140178056 0xe1a01cc4dd0a16 0x15244f4403d8602) (w 0x27b414887d7043a 0x279410281b106de 0x1d040ef84fd139e 0x1c040b9838880a3))) (q (q (w 0xd54105843704be 0x130c16c83e507be 0x940d9854b0b12 0x288c4e783d10422) (w 0x173c249848f0216 0x14450785a70e82 0x9fc000405f8bde 0x7641e882d701f2)) (q (w 0x169c0f7821106e6 0x170c012821c8003 0x17c000821b0b06 0x1a743ff866f0442) (w 0x53424a84990036 0x1d043be85930b32 0x1443ce84df0f36 0xbc424d872f0bde)))))) (q (q (q (q (q (w 0xc01c85d50f16 0x607887e70f3e 0x6e40d989cf07a1 0x9c438080870416) (w 0x5bc19a80d504be 0x137c3cd80010e42 0x3c400180510f3a 0x1e7c3a0872f0bde)) (q (w 0x175401c87630f16 0x1d643f382f10936 0x283a000c03d0be2 0x402fc7630e1e) (w 0x46400b80390be2 0x145428985788003 0x164c17380590cbe 0x269c1af85990502))) (q (q (w 0x1f9c02cc10f0206 0x21e2f8871080d3 0x25f422840d58622 0x12f4215852f079a) (w 0x1e6c1ce83ed07e2 0x22400184df0042 0x1cbc388879d0f46 0x17c42be878b0f3e)) (q (w 0x3540d785ef0b6a 0x1f9c01c849b0e1e 0x5c08c800100d2 0xf9426140018fe6) (w 0x2a3405981b70ba2 0x1d8423d8a0e80d3 0x37c02882a481ab 0xbdc034879b09be)))) (q (q (q (w 0x1e7c2f78a0f01e2 0x47408c80d50ec6 0xc242f885e7052e 0xe42f8805f0072) (w 0x1c82028c0170002 0x137c3ce8041058e 0xa5c3cf82f70f36 0x1063f382eb0f46)) (q (w 0x2cc03b808104ad 0x179c2f885ef0082 0xf0c15e83090072 0x1a626f879a8083) (w 0x1e743d182f703ae 0x1e2c3cf87410e22 0x1c3c0d785ef0be2 0xc2402881190082))) (q (q (w 0x600b8001052e 0xc287851300f9 0x1462f8847a8083 0x1c2203ec9470005) (w 0xe6206ac3110602 0x1da2078c019022a 0x283c2f789e309ca 0xc01e8051021f)) (q (w 0x283a01ec11d079e 0xf3c01e876700a2 0x1404020403d823a 0x16401e404189ba) (w 0x5aa01ec7e70082 0x3c202cc4eb0bde 0x37c007c399001e 0x11ec3cd81d309ca))))) (q (q (q (q (w 0x35402c8041021e 0x1d8c2ea83cf007a 0x17c43cf40d58be2 0x74a06ac0d50006) (w 0x1a6435d807d09d6 0x37e1d0858f11be 0x46401e83110e21 0x8201ec0170002)) (q (w 0x216c1ce83b30052 0xd5a010c4ab09ea 0x5d40ea80f1892a 0x192c3e887cd0932) (w 0x840cd88230552 0x1e7414082e30b26 0x13943cd879f0eb2 0x1041e7803d03a6))) (q (q (w 0x37c3f380d506be 0x8600b80010232 0x8401ec79f0005 0x142010c5f1002e) (w 0x8bc01f85b50262 0x14618480b3036e 0x1a6435d805900f9 0x1e6c1d0858f11be)) (q (w 0x17c402083cf00a2 0x600b80010042 0x192c3e884630305 0x27443b182810552) (w 0xbbc236871108d2 0x4da00bc1a30b26 0x20cc08989d51516 0xd5405240218e5e)))) (q (q (q (w 0x44c39082d5066a 0x71424d872f0042 0x9b43b1828d0606 0x1e743d181ab0a72) (w 0x68c00b84f90a0a 0x11ac3c5859908d2 0x5e177846d0e22 0x562020c1450185)) (q (w 0x66c242889f0832 0x1ffc154845f009a 0x164c2ea86591036 0x17bc4ec87630502) (w 0xe7425584ff0726 0x71418c84d280b3 0xdf40c1885f01f2 0x1f625585a50baa))) (q (q (w 0x10415485cb1319 0x1f432c80591036 0x1cbc2938393076a 0x169414082ef06fa) (w 0xcd4390832d0956 0x17bc3d1826d018a 0x27643b185930ea2 0x10624d875909fe)) (q (w 0x139c29c8461039d 0x196c36385ef0f46 0xd7c020879d0322 0x5c3cd89d90ec6) (w 0x1d443c587590e22 0x253200bc46d08d6 0x5a020c6cb08c6 0x1f9c00081190be2))))))) (q (q (q (q (q (q (w 0x7340208338802f 0x255c0e7404186be 0x1662318461057e 0x296000846d010d) (w 0x30e1458741054d 0x1b5425c8a6f0ab5 0x246436188370d72 0x1d408a82db038a)) (q (w 0x66c074868f11d2 0x30c43a887d056a 0x14e42cc85a70516 0xc2c2f387a70f46) (w 0xa743ce84a70bde 0x1d8c174804081ab 0x179c3d3858f01aa 0xa743ce84e708d2))) (q (q (w 0x1e2c2f787a304da 0xd7c02c404188d6 0x27643b182e9039a 0x14e427380410f36) (w 0xa743ce85ef0f46 0x179c3d3846b0f16 0x17c4020c7510fd6 0x5e0008017014a)) (q (w 0x23240c681111515 0x97c104405982ee 0xcd430e80c50c96 0x126c39780590e42) (w 0x17c3f382e30502 0x1e2c3fc850b0112 0x1fcc2c9831108da 0x42358017014a)))) (q (q (q (w 0x1a417b40598be2 0x1e7c3ce87a30166 0xa5c2f8850b0112 0x17bc04383c30612) (w 0x164184805f835e 0x11a4235846d002e 0x14c4b440018002 0xdbc4858508802f)) (q (w 0x1a60e2881480b3 0xce420181cb04c5 0x20dc36d82bf08ce 0x199c33587d10f9a) (w 0x125424c84ed0cca 0x119c0e581bc810f 0x1a7449a8694814b 0x37e0b7812281ab))) (q (q (w 0x58a087c35708b9 0x20a42f24115828a 0x408cc0c905fa 0x21ba091c3cf0046) (w 0x40c2d082030aee 0xe0c11381ac8263 0x18cc31e866503ea 0xafc302865b0fa2)) (q (w 0x1e740e684e70212 0x72c0e681bc8213 0x268c1c4812103e6 0x1f4431e88430cca) (w 0x66c161865b0cba 0x16cc15a82bb04fe 0xd34136835f0932 0x1d3406785a10206))))) (q (q (q (q (w 0x1d443d387a301b6 0x17bc388838d0bca 0x1f9c011837d0246 0xf3c00080c908d2) (w 0x54623687108243 0x1e7406883c51255 0xce2068c79f079e 0x3420afc1cd12ce)) (q (w 0x110c0af879d09f2 0x121424784931446 0x5a40b987010a66 0x1e6c27680870712) (w 0x16641a6879f079e 0x12643a887a304da 0x40c3f3835f092a 0x1840b9827a810f))) (q (q (w 0x12ac1e0804c81a3 0x344380810909fe 0x9b43978087095e 0x40c2f787a30936) (w 0x36c3a680cf06be 0x17943a887a70ec6 0x48c14b89a70e22 0x3241e781210046)) (q (w 0x5443f3837d0002 0xb4c21e823a8047 0x1e6c29983a1090a 0xd34033879f0192) (w 0x21e3a887a309e2 0x1b7c2b6819d08ad 0x1a04343865f0ffe 0xb4c21e8a610d12)))) (q (q (q (w 0x21c27984ab006e 0x1254380879d02f2 0x13c43dd84990e5e 0x1e8c24d828904da) (w 0x16641af81030bde 0x1d8c3a680d900ce 0x1e7c2f287510f4e 0x4644d387110f16)) (q (w 0x1f9c1be80230056 0x1e9a011c00102a2 0xac14582b50186 0x8c18180010192) (w 0x1c8424d8020806f 0x1043d3875901c2 0x11e40008303006e 0x5a414c40218046))) (q (q (w 0x21e09c813700a6 0x1fc1d784ff07d9 0x57c34783b70f36 0x3e4088810d0592) (w 0x139c24d872f010e 0xba41af81cd04da 0x1e9c3b1879d0f46 0xc2c2f7829d0ea2)) (q (w 0x406487e70056 0x21e010802308f2 0x72c380805503e5 0x1264397805d009a) (w 0x269c25583930936 0x18f4196837d0f3e 0x19941c481690cb6 0xd7c3ac82e50fa2)))))) (q (q (q (q (q (w 0x1d4413687a70ec6 0x2882026c4f90f46 0xb94042886514da 0x1e74273809280ab) (w 0x18f402a879b009a 0x60c123865b0542 0x1e7c4d3826d08c6 0x16643ac87630ea2)) (q (w 0x1fac3d187210f4e 0x38406980e30bde 0x8404380410eb2 0x1e2a010c0230002) (w 0x7c072404188d6 0x1e0432c863902ea 0x20cc3bd8485047a 0x474064814d069a))) (q (q (w 0xe843f382e9052e 0x1360a78388803f 0x1ffc0ea86ad10e1 0x13433286670f9a) (w 0x269c3cd801f0e42 0x1d443f382e90f3e 0x9fc0e68240803f 0x4cc4db819b0f3a)) (q (w 0x1664185834d049a 0x9b427882e906be 0x119a02ec7e70f46 0x96c12c817d1162) (w 0x134c38083b70a32 0x7ec0e2806511b6 0x13cc01f819b03ea 0x166418585a50956)))) (q (q (q (w 0xfe3d184f10f4e 0x1e741dd81cd14d5 0x1f3441b863b007e 0x1c8402686650cd2) (w 0x1264397801f00ba 0x1e8c278826d0936 0x16641af82e90bde 0x1e2c3a887a70ec6)) (q (w 0x1f9c01580370616 0x32401180210082 0x4c200fc5e70002 0x2422010c1cd0776) (w 0x7a011c1cd09d2 0x2944000401f8be2 0x126c293402b8be2 0xd440708377006f))) (q (q (w 0xac00080c9003e 0x1363c5803f8eb2 0x1e6c3ce800f0ec5 0xac00f87a309d6) (w 0x17bc1bb85d5007e 0x13943d1400f809a 0xf402685ef001e 0xd640ab400f803e)) (q (w 0x21e43ff83410286 0x941ae865903b6 0x1cbc255807d153e 0x149c3ce87210f36) (w 0x38427284eb0e82 0x1e8c24d82bd0b26 0x7c18887e70bde 0x1772012c0010192))))) (q (q (q (q (w 0x1454288851312ea 0xc26e8024809b 0xa041af878b009a 0x164c1bb8599001e) (w 0xfc3f3802b003e 0xd42007c5f10eb2 0x17c402087f9006e 0xac00787f301c2)) (q (w 0x3e00f80010192 0x1e741a689ad058d 0xc2400080c90bca 0x7c01c800f0bce) (w 0x1dc1ca40258bde 0x260c37880b3075e 0xde3cf803a8057 0x94015879b09be))) (q (q (w 0x2a1414b85ef0f46 0xe400080c90612 0x963c5801f001e 0x16d4401834d0bc9) (w 0xf3c23d80010192 0x7c0078309004a 0x13742808036804b 0x3c1848297004a)) (q (w 0x29142074025803e 0x4e40f681b506ea 0xa7404481d71012 0x1e2c1848a8508f2) (w 0x4064801f0072 0x22000c025001e 0x1e7c3d1879b09d6 0x3c14b80510bde)))) (q (q (q (w 0x600083cf003e 0x7c00084dd0079 0x11ac02f40018be2 0xc24000846908da) (w 0xaa2000c01f001e 0x2614280fd0426 0x19d415181a90d69 0xd41c4400f8b22)) (q (w 0x59a00fca69070a 0x65c0ff4025813a 0x77c2628301020e 0xacc02786e68057) (w 0x10ac26d403589f6 0x9a45344037885a 0x3e510800e8073 0xee19883370b15))) (q (q (w 0xe61c280390715 0x7c01c820d1441 0xb401480aa803f 0xd9c0e3885c805b) (w 0xf604c80aa8073 0x296201fc311035d 0x169c4d940418fee 0x35c1ff8128809b)) (q (w 0xe9425c4051866a 0x14202ec4ef034a 0x17e0b782f50346 0x86274846f0041) (w 0xe2c1c2826903b9 0xeec443403b8076 0x1f6081818280ef 0x21e41b846111c9))))))))) (q (q (q (q (q (q (q (q (w 0x5bc06f80cb0075 0x1bcc391837a8077 0x83a049c539106e 0x1a446a40ab8452) (w 0x1894313863d0cda 0xe84141406984da 0x23b2059c1a309de 0x1342061c26d09ce)) (q (w 0xc2c3ad40cb89f2 0x3960e38a6281bf 0x236c26983050a31 0x60c42f80f9038a) (w 0x12ac2f5817f0f82 0x1ebc3d287370f6a 0x1042a885b10b5a 0x19943e881910502))) (q (q (w 0xb84359826d0706 0x1f7c3cc410981be 0x1acc1c186650fa2 0x37c136810905c2) (w 0x4262f487a481bf 0x37e188875301be 0x1dac06f835f042d 0x38443540df8606)) (q (w 0x66c25284be8233 0x18f436381f50996 0x6841d188208243 0x4c627984c08247) (w 0x62014c0290a2d 0x43a44019820e 0x433d41078e7a 0x11c406e88de8267)))) (q (q (q (w 0x4e440e876c8273 0x17ac28c41438346 0x169427988db09a6 0x5460b98a04829f) (w 0x135c26882550a9d 0x58e0338a3282bf 0xfda0b5c4f912c5 0x13fc38b417d820e)) (q (w 0x5ae2d2816a831b 0x11ac14f88a311bd 0x58e1798162832f 0xbac33786290075) (w 0x2e005817c8077 0x25920ccc0710079 0x220d0c4f9078a 0x26066834b0346))) (q (q (w 0x142066c8a503f5 0xfac4b1405182de 0x55418f815c834b 0x4c6255813082ab) (w 0x42c1f884470a2d 0x11bc03b410b875e 0x6a6076813480ef 0x6ae2cb882512a1)) (q (w 0x6aa0d6c0e70c35 0x197c0e6859b0cc2 0x9da0d5c9510d96 0x24644a485590392) (w 0x127441b86f30db6 0xe24332866b092e 0x9b42cb816d06c6 0x197c36285fe835f))))) (q (q (q (q (w 0x6ce341855c8363 0xa20dac16d108d 0x6e425f84c1082e 0x1bfc0d886f88053) (w 0x14720d8c59b0bba 0xd7c4ac41b9816a 0x7262af85d2837b 0x73e209841d0945)) (q (w 0x14e40d8857311e9 0x153a0e8c59f06be 0xa3c3a941d384b2 0x16ac1e38a7483af) (w 0x12fc11c889883b3 0x74c26941db8376 0x2dc15a82cf06e2 0x31a0eec28b0b56))) (q (q (w 0x31e14582b505a2 0x78c477825905bd 0x14ac0ee41df8b56 0x10c418e80150796) (w 0x12ac2d586e505be 0x854009800d0516 0x114c06080bd0b0a 0xc7416782b483bb)) (q (w 0x63c00a41e98516 0x105c1d9818f8a6a 0xcfc15684c1097e 0x12ac2d580b7123a) (w 0x3042c28215000e 0x77426940b788a6 0x16ac05e80b703d2 0x14ac1e540b78956)))) (q (q (q (w 0x134c2188519002a 0x21b42e3800d0dca 0x12ac14580b70b1a 0x85410c80130b56) (w 0x12fc20b818e801b 0x247415782790982 0xc9400680c70172 0xca42e183210b8e)) (q (w 0x16ac10a80b70b1a 0x872006c28b0956 0x4c25581e303b6 0x14b40e94015801a) (w 0x87415785e3097e 0x77c16f82db0b1a 0x4c14580b9017a 0x134c3728431001a))) (q (q (w 0x2de2d584ab002a 0x6ec25f82390571 0x87417e8912817b 0x5426980b7017a) (w 0x12ac2d58013001a 0x9e4488400d8516 0x249a009c1bf0782 0xfec15c821d08aa)) (q (w 0x12fc1e582790a5a 0x5600281bf0782 0x10a40e4827d0979 0x77c2a787890a52) (w 0x1b94269804f0792 0xa2c2d581d903ce 0x3409984ab140e 0x15241e586e4816f)))))) (q (q (q (q (q (w 0xae43c481e311de 0x140df83c104f2 0x2de14584ab016e 0xae429a833f0439) (w 0x12fc13c83b1017a 0x6fc1e080150982 0x23bc0ca81e7072e 0x12ac2d584d309a2)) (q (w 0x2a6a00ac00d0516 0x151c1b880b50f12 0x281c05b86cd0b7e 0x5600a828b0956) (w 0x79c37282fd11d1 0x191414584ab0b56 0x4a006c015001a 0xa2c255800d05fa))) (q (q (w 0x113404b400d820e 0x560a2840a8027 0x94a034c0690251 0x25e14588950e1a) (w 0x2de07580f302f9 0x2f60da816d0ae1 0x1a603382f500d1 0xafa006c4f30019)) (q (w 0x306081846d10c2 0x82012c1810049 0x1694065402185da 0x1461788050818f) (w 0x1d1a01cc2e50071 0x13a403b40cb8b1e 0x3ae238816280ef 0x4fa079c2f502a1)))) (q (q (q (w 0x167c06a410788da 0x1660bc805881ab 0x24a042c2e50109 0x12ac0a7409389ca) (w 0x4fe1fa81a08267 0x25a0a7c2ed032d 0x9ac2544097950a 0x58e2cf822282a3)) (q (w 0x102068c26b01a1 0x11bc15b404185de 0x2be17a80ae82f3 0x42a071c0e30245) (w 0x11b411640818102 0x48e17a81ae8217 0x63e38980dd0eb5 0x18640aa823102b9))) (q (q (w 0x5140a0800a82ab 0x2a240db83688017 0x84448741958956 0xc5c18a82c2832f) (w 0x6be0b889bc8343 0x16e02d80db0249 0x1ed208ac1770229 0x734432417789b6)) (q (w 0x1ebc3a987b50486 0x6de27f850b09f2 0x1c9435982e30231 0x5a40c581850eee) (w 0xc411f41198502 0x2e44ed804f0c8a 0x11ac46f40318256 0x4ae26f81088173))))) (q (q (q (q (w 0x1ed40c5c4e50005 0xfc3de879313ce 0x1ee423b85f50f52 0x1e4a0ddc7990ea6) (w 0x1ed408484690316 0x169c00c8a0f1546 0x6ec38981030ed6 0x1e643a987490f72)) (q (w 0x1d4c3dc80028033 0x6426e850b13ce 0x6649187990ea6 0x1ef40c5c7b90315) (w 0x1ea446c41bb8bea 0x1ed40dd8793037f 0x1d4c23b85eb007e 0x42c0c141c98f32))) (q (q (w 0x1d6c0c781d38b26 0x137c3d781e103b3 0xc2ca876b05d6 0x1ddc3da87c10212) (w 0x224c2f58aa3141e 0x1ee4239850b0bee 0x76e38987530f0a 0x7620c5c18b0f25)) (q (w 0x1ebc2558029032a 0x1f042d082eb09d6 0x17ac3b587eb0006 0x62c3da84fb0056) (w 0x1d4c3c287b90aa2 0x7240ed87930e26 0x6608487990032 0x11b438981bf13cd)))) (q (q (q (w 0x1e643a98019119a 0x63c3aa81d28033 0xd40ca876b0eb6 0x13ac3d784ab0052) (w 0x62c00187b509ba 0x1e143dc811d08de 0x1fac00c80f90ea6 0x16642fb85f50212)) (q (w 0x1e4c3cc85eb0f82 0x279c0dd87b48053 0xa43898477007e 0xa63cc87530f26) (w 0x1cdc517833b0c89 0x1d6c2c9849b0232 0x142c23981e10102 0xbda015c08906be))) (q (q (w 0x4ac2c783510232 0x1ee401587af0062 0xd7c3da850b08e6 0x1c4c23681da8057) (w 0x224c507876b0056 0x1f0401484730a16 0x3e42f587eb0bea 0x663a987990032)) (q (w 0x117400184b30215 0x11b40c785930eda 0x1f432c881b0ffe 0xc4417087850f72) (w 0xc243ad830d0eee 0x1e642d081d70206 0x1d4c00c83010ed6 0x9b402040038e52))))))) (q (q (q (q (q (q (w 0xd7c00185f50f7a 0x16c1a740198502 0x188c1f9817503aa 0x19a424a87d10f9a) (w 0x9b424c83830cca 0x1e0c3c287b90212 0x11bc1af81030802 0x34438140298006)) (q (w 0x1eba015c783089a 0x1c944c380d9029e 0x1ed424884150836 0x1ca2018c0030042) (w 0x41c0a340298052 0x1ebc42a858f10e2 0x11bc1e787850f72 0xa60148712806b))) (q (q (w 0xedc02e88db0f5d 0x15dc1f989a3069e 0xb0c2b684950932 0x1ae43e887cd02ea) (w 0x188430f81c50396 0x1e143dc81270fa6 0x11bc03381030b42 0x1eba01fc0210f6a)) (q (w 0x2dc0a7803d12fe 0x16bc048815d0192 0x5bc25187030e4a 0x1cdc01f816902e6) (w 0x1e0c1af849b0056 0x169423781030802 0xc400180210f6a 0x1ca4014832d0e26)))) (q (q (q (w 0x212442a83dc8053 0xe243da866911ce 0x112c3de84f10532 0xd7c1e787830872) (w 0xae001826b00ca 0xc6251817f1171 0x1ebc46788e70f69 0x199c3ff88710212)) (q (w 0x9ac032835f0712 0xf3c4f38031090a 0xac001878308ee 0xae1e789e708ee) (w 0x1cdc4be8a3b02f9 0xf60c480790936 0xc2c23b85eb0f82 0x199413f895e807f))) (q (q (w 0xcb4045838311f6 0x57409e898101f2 0x1c9407784910c36 0xac0b48171039e) (w 0xd7c01f870304d6 0x11dc18585eb0f82 0xc3c181ef0052 0x672014c3cf0b42)) (q (w 0x1a1c33786df035e 0x215411d83dd0d12 0x233c3da88e70f5e 0xf3c3c284f1087e) (w 0x424135806506be 0x279c23b80030f06 0xf4381402b879e 0xc2c2f587c10056))))) (q (q (q (q (w 0x6cc408403d88ee 0xd3c1f9843d0a42 0x5e406d80cf077a 0x1ee442a814f092a) (w 0x126403383cf0f0a 0x1b201fc7af09e2 0xe741d98179000a 0xfc25584f30e2e)) (q (w 0xa42fa87bd09e2 0xf3c15e81ef0fe6 0x843da85a500ce 0x37408540298006) (w 0xa40a182e70b26 0x1e0c3c287b90206 0xa61af85a10006 0x258c0648819102d))) (q (q (w 0x169425584f30036 0x1ed424a8499076e 0x1e143dc802308ce 0x11ac2d082bd03de) (w 0x10cc1e5401b8e4a 0x6e440c880512c6 0x8e2d284ab09e6 0x1254342835707b1)) (q (w 0xeec0c884990cb6 0x14c01187b509d2 0x32407081350e4a 0xf3c15e81ef0f72) (w 0x1d6c140812d0baa 0x8e08280f908d6 0x126406a8495021d 0x11ac0e684e90776)))) (q (q (q (w 0x1c5c2088030807f 0x1f841ce8485130e 0x12ac2fa84f308ba 0x8c01f87b50106) (w 0x164c3c287b9020a 0x11ac3ad8281025a 0x1ebc0bf80030f06 0x210c30e801a8047)) (q (w 0x196432e881b0ffe 0x1e0c3d780230306 0x164c140835f0006 0xf43ad849b0e6e) (w 0x149200dc0290e26 0x69c35780551276 0x1ae435886070c7a 0x1ee432c865b1036))) (q (q (w 0x13bc2c982810f0a 0x62011c3a10346 0x1b4401180391442 0x20c4069873f0c0a) (w 0x38c00d81a30742 0x1d6c1408593025a 0x11ac0148713007a 0xc3c187850f72)) (q (w 0x79419140198b42 0x258c0d288db0132 0x5a40b983b70e06 0x189c42181271346) (w 0x1694081837d057a 0x6f200dc4f30956 0x15d40e284d30a6e 0x197437e82c3057e)))))) (q (q (q (q (q (w 0x168425584f30036 0x1694081835f0baa 0x32a00dc49b0e6e 0x9940cf86390d72) (w 0xafc2bb828701ca 0xd2011c4ef0586 0x1a144388811080a 0x8c32c865b0ffe)) (q (w 0x5e406d80cf0772 0x1ebc42a84ef029e 0x8403387b50036 0x11a423b87130206) (w 0x1e143dc835f0032 0x1684001878303de 0x6143594019879e 0x8600c87288037))) (q (q (w 0x8e05985771061 0xc3c3b580190eed 0x126c3cc40298606 0xd645a86448063) (w 0xc62f580310f81 0x111c076800b02ad 0x1e4c19686b30882 0x1dac3228019048e)) (q (w 0x3e40898111021a 0x42413685eb0f82 0x128424f80030fd6 0xc0c1b580348017) (w 0x27c04a403588ee 0x454196880502b2 0x32407b80c5028a 0xa5c3e0864508ea)))) (q (q (q (w 0x37a01cc76b0292 0x1445a80a3028a 0x113c0a480350072 0x17ac23b8853088e) (w 0x1fac084826d0bee 0xe6250849f0006 0x191404580a70175 0x233c2c48176807b)) (q (w 0x1bc022870305b6 0x169c3f1842d007a 0x22d43b5805313ae 0xa400c813b026e) (w 0x7bc01c879313ce 0x17ac3e085f508ee 0xc3f5810904da 0xe63cc800b0942))) (q (q (w 0x1144838589006d 0x1dac05d83f90fc6 0x13409d8137116a 0x233c01480190f6a) (w 0x1c0c3c989e700ca 0xe421784450882 0x1e6401887370016 0x1f042fa84770e92)) (q (w 0x1fac084826d0bd6 0x2e2c984a10006 0x233c3b5804d13a5 0x1e4c4f387030056) (w 0x1d403780450f32 0x22d402980e90c8a 0x1f0423b813b026e 0x1fac084826d0bd6))))) (q (q (q (q (w 0xa63f9830b0006 0xae2f5811111b1 0x25dc322810d11b1 0xc2c01585eb08ee) (w 0x1e4c00c87988057 0x17ac3e087eb0056 0x153414588fa8057 0xa4015876b0063)) (q (w 0x128400587f30616 0x11dc018400b88ee 0x1daa018c7f30616 0xae3f980310056) (w 0xac018c17f11b1 0x17ac018402b8bd6 0x17ac08988d8806f 0x13b413b86ae8073))) (q (q (w 0x125424c87af010a 0x1fc1f8839d075e 0x2364088810d0c8a 0x1e6400c8793036e) (w 0x166c00584770f0a 0x4241368247065e 0x60c32c86b90006 0x1f0401580390ed6)) (q (w 0xae3f580f90bd6 0x9b40e8851f0241 0x139c29c81cd0b36 0xf603f81a88073) (w 0xfbc07383c70c89 0x1cda01fc03d026a 0x1914039849b1166 0x1acc01e803f00ea)))) (q (q (q (w 0x1ebc09f8041065a 0x2c001826d08ee 0xd7c08c82810056 0x643c981b70b26) (w 0x1fac2f587c10f32 0x1cc0aa403d8212 0x5ac1f083c50262 0xfc03a812f0c8a)) (q (w 0x238425580df0162 0xc0f785a5007a 0xac00585f708ee 0xd7c08c82bd052e) (w 0x643c981b70b26 0x1fac2f587c10f32 0xe43d7400b8212 0x1ed40c881630cb6))) (q (q (w 0x643c981b70016 0xc3c1835f0f32 0x17ac3e081090fd6 0x10400d80348017) (w 0xb6c1aa827f0526 0x1fac084826d05aa 0x1ebc18185a70006 0x6b401a401993b2)) (q (w 0xe0c1c486b302d2 0x19ac181826d0f06 0x640e288650c7a 0x1fac4ec87af0006) (w 0x5fc01a40198212 0xd8c16c87370526 0x1f043f5801906aa 0x6618185a70bd6)))))))) (q (q (q (q (w 0x5fc45a88f70c89 0xb6416a87370526 0x20c200dc35506c6 0x26243d788550346) (w 0x279c13f88cf0f6a 0x11c38182db0f32 0x1e4c2d3806f008a 0x4dc064813b00a6)) (q (w 0x21041c140358606 0x39c16d86b3038a 0x14c01a86450526 0x9b409d8137116a) (w 0x1e4c27883030b4e 0xc0c00c801b0062 0x1e0c005876b0b4e 0x4242f587c108ee))) (q (q (w 0x2e01580030fd6 0xac00580370051 0x6629c81aa8017 0x13fc43d80390cb5) (w 0x640d887af0aea 0xd7c0e6853909ce 0x3ec02d80a48033 0x196c31286a5057e)) (q (w 0x59200dc46d0206 0x9643228167017e 0x4cc26983c70136 0x60427c85a509ae) (w 0x69413a40298956 0x3041db815f018e 0x12ac1e08029038a 0x1c4c001878303de)))) (q (q (q (w 0x16941be82bd0016 0x7e2014c18109f2 0x259200bc0c1002e 0x2aa015c3e7082a) (w 0xe0c16181a10aee 0x1aa4337865f0076 0x71c01583b71346 0x163c27680170396)) (q (w 0x18f435d80290f5e 0x60422784a30036 0x34439b87030932 0xa5c081846d0936) (w 0x224c27c83130f32 0x166c1af80190f6a 0x7bc3c287b90baa 0xaf400587130f06))) (q (q (w 0x154423983cf06fa 0x424394800304da 0x1e4c0108798802f 0x1ed200bc7eb002e) (w 0x3e408d869311e6 0x1449c833d012e 0xad4392819b000e 0x32406c88810386)) (w 0x1e642d387130e92 0x1ebc3f9828b05fa 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,16913276968),(4,27916140921087744438399645666351718419),(5,16913277081),(6,127008962437301),(7,549947482372259778042607226537179384807430),(8,138553096519884),(9,68009641311112967805321352),(10,68010157743385838343037070),(11,16913276983),(12,623990695323814711694994079765),(14,1878056575856877588),(15,8194885799887981708993058002346016),(17,2048741269481138157138780505800724),(18,8301967182756440096913),(22,7674732831760427630725),(36,6494006103054195196039),(40,26598766346961997491544072),(44,55314702657001202174312593),(47,250090486701993780275893706760),(49,2292130184724847539777751966973969),(52,2743240775690218320820122400466542947052232724),(53,56494765974112717256002465838399717396),(59,99135717629532080812924953),(67,124826276857168574034944087),(70,68009493737162028201681029),(73,124826276857168573095288894),(75,74356022284786947610296468),(80,74357461319985226751139983),(84,7047444454062500708488),(87,1785032804014341057049386668990484),(89,30528992903464736673570836),(90,1728667),(91,99516339626118),(92,1531279404482240532),(94,2576083916757787191033488939859976),(97,2393604140929220606014768808468521),(102,17281748935912820717339926705188552712),(117,10330505473189956755478),(120,314468809722791167230709219334),(121,84628054292737532555853841),(122,569521333779792990280233484440),(132,2064496),(139,1135007722082852996),(145,172882219972599780439520567234344234770457),(152,127008962543780),(153,8855477612803689660582),(156,1531279403542552601),(165,544759510679549850211432243333),(168,2109588495873798739760253547741201),(170,5111711971772587440219856609452180),(175,628947897750361596845895565510),(198,76171182104325591764902084),(199,138550545940501),(201,130872381654209377945853988),(203,1135012671898640540),(204,62871558931741709610090631),(206,111225344837132035398434844),(218,96718751334929821528743961),(224,810742502202318980),(225,68915560935102388437680260),(239,70126220964835477874401430),(245,1035923583082487942),(256,732891938021772498227228360729),(274,436939176261462626971878270758531536928774),(283,74355727132377067642077332),(287,70126184012810432111771782),(295,8560329707621518287023),(297,628947895979257966596365402260),(302,71937838568131166416920721),(311,1135039057156775977),(321,31435797993684394429415444),(326,2393596711173106243296563449634854),(330,1481748054985441300),(337,11363464596172608667668),(366,9076653869361651949718),(404,1108009767241474203),(414,851279847053607069),(427,32039854985041848588976134),(434,609136019573626447386241253544),(438,76169005032672344358174750),(439,860288145685758111),(461,104465887043719),(473,112163609419908),(485,113263121064070),(486,126457663250566),(493,812120101089506725772310945817),(653,8560262142083443769477),(707,8412562074958963245224),(756,16913277040),(770,1823994134176776196),(780,98967322140813),(788,3547417),(799,3547433),(802,138548264091780),(823,3547457),(826,93091014645394101443600404),(834,3481929),(857,1134992872366907445),(877,3481969),(878,68915560935102388437680265),(907,76171182117838041390874820),(916,16913277054),(943,68009604521225754697244822),(961,15099961385),(998,3383639),(1006,2810137),(1008,12544308438262644023316),(1013,64),(1015,108203214782563847118823494),(1017,1474612),(1023,3416405),(1030,846777897163399315),(1037,3416373),(1048,26598877040946585889177620),(1051,3383655),(1066,138553767559237),(1082,846777897297813668),(1086,103366375415941),(1088,100617461989524),(1090,12618036865563303157782),(1097,127008694149304),(1098,828761849185280148),(1099,11363446580124630417433),(1108,15975132598552018321433),(1111,1785012995462407642489164067422228),(1121,623979815286658158755778363540),(1130,732894658104826098746225115161),(1133,127008962560166),(1136,1108011417515663544),(1137,85772108734599),(1139,127008962707640),(1140,9076694401758298259591),(1144,846777897297813541),(1161,9076874545743393079471),(1162,9076626847213997645974),(1165,8523251547150365376687),(1172,1126026915805282482),(1174,56828878335323354424339385227886125078),(1180,106115557138460),(1186,17281748935912820717339926705188536328),(1207,693273021577870709375000322056),(1219,129757876101316),(1227,1035925232349929606),(1228,8449437548707872874653),(1229,8449437547608159789189),(1240,70126147164355531113824388),(1259,113263121064073),(1268,1144046262788145329),(1302,1135039051855175721),(1311,1013429226996031622),(1316,2150190453584401461496005454520324),(1319,732891938021731965830582009881),(1336,108205022599515166275854437),(1341,15680241429891399876656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x17d40e28a2d0401 0x3e407f82db06da 0x18fc342812500ee 0x2e434e86990c52) (w 0x1ebc42a84ef0032 0x19c2d3878303de 0x2c38980030f26 0xa2c17e879908d2)) (q (w 0x6e00b876b0fe6 0x8dc1b7899911c5 0x245416d873703d6 0x1d2407c80ff05ba) (w 0x86006828b0e26 0x25bc381825d0e6d 0x244c12f826b038a 0xcf40fd81f70eee))) (q (q (w 0xad4392819b1272 0x49406480d91102 0x22143e6861f0c6e 0x343da84e90042) (w 0x1fcc17e828b0036 0x169c3c181ef0e92 0x1e4c03380170ed6 0x11a400587130006)) (q (w 0x1f74075400d8f32 0xa5403b401b910a 0x11f424c83568043 0xa634087ff0fc2) (w 0xf6c084843b01e1 0x13a42f587c10052 0x1c4c01087b90776 0x3f408080030016)))) (q (q (q (w 0x11a400187b50036 0x2c38980dd0f32 0x4c00840298b26 0x13c269801513d2) (w 0x28fc4eb81e70096 0x5c3b585a702be 0xa42f584ab09e6 0x562fa8793001a)) (q (w 0x17d438b802d0765 0x541fa8445013a 0x5b438187250e6e 0x2c389817302de) (w 0x3401484ab09e6 0x52a00ac1690f26 0xca40bd89290902 0xbc0ad8155016a))) (q (q (w 0x70413f8725065a 0x8d415480510546 0x4c44c3819b0c32 0x11743f0839d090a) (w 0x4a4310881b0ffe 0x12ac3f5837d002a 0x169c3c181ef0052 0x1e4c03380170ed6)) (q (w 0xa5c3cc84690006 0x164c005871301ba 0x68c0114015801a 0x37400a87af10aa) (w 0xc3c18469001a 0x363c9800b0e26 0x2cc34e85771151 0x11c406e81a30272))))) (q (q (q (q (w 0x293c00e8638802b 0x2a200ec47109de 0x2dc48a891b0086 0x1c940c38153067a) (w 0xcb403180af0e06 0x740cd88751102 0xbf423885a70e92 0x1c4c00a87f30516)) (q (w 0x5c3b587830016 0x143400c800304da 0x1fac08485f50b6a 0x7bc00a87f305fa) (w 0x5c3b585a70f06 0x2c38980030f26 0x235200ac7af001a 0xd540e280930c6e))) (q (q (w 0x6613682d905b6 0x1c9435980d7015d 0x77c0f38132803b 0xbf4478402389e6) (w 0x2bc3f98945065a 0x1c9400e816f01b2 0x25a00ec47100ce 0x3240c7802985fa)) (q (w 0x6743f0402b8b4e 0xa2c3ad8593005b 0x13c42d3878500d2 0x1b6c31087ff04da) (w 0x19c23881290c4a 0x1e4c0018783005f 0xdf401587990e26 0x2c00b876b0fd6)))) (q (q (q (w 0x3f408080f08063 0x12642c9801b0042 0x4c3af401b88e2 0x9412780a113ae) (w 0xb34165813311b6 0x6c3da84f311ce 0xa2c3ad85eb0f82 0x169c00187b90b12)) (q (w 0xac3cc85510f26 0xc40b9870306fa 0x3400a87eb029a 0x2c38980170ed6) (w 0x941e5815e8027 0x77c0118133059e 0x169c27984ab11ce 0x6c17e87f28043))) (q (q (w 0x1f0401087b50032 0x169c00187830f72 0xac3cc85510f26 0xc40b9870306fa) (w 0x3400a87eb029a 0x2c38980170ed6 0x72006c5eb0026 0xba009c26d09e2)) (q (w 0x534006873702da 0xc3c1802b0026 0x5c3b587eb06fa 0x1e6400587130f26) (w 0x1e0c05e8728801b 0xc3f5826d00ce 0x2c389879308e2 0x7200cc00d01f2)))))) (q (q (q (q (q (w 0x6e17e828b1336 0x5343ff86db0059 0x3ac00986210c4a 0x6c3ad818f0b26) (w 0x3e400c8737022e 0x13c41368799001a 0x1c4c00187830f0a 0x543f587930016)) (q (w 0x3608480170ed6 0x4e41885770505 0x1ffc370819d08b5 0x17c0fd86390c7e) (w 0xe742c883f100a6 0x13b40d1846d0026 0x1214251401584da 0x164423987ff08b6))) (q (q (w 0x24b200cc00d089e 0x1a840fd8053023e 0xe740b480190c72 0x1ed42ce826d0026) (w 0x1c0c227801509f2 0x11b40d184ed02a2 0x2c38984730bd2 0x343c280030f06)) (q (w 0x199c00f87288033 0x17a400187830f72 0x292429d828c8037 0x6c40d8675001e) (w 0xea43dc82850c0a 0x13e43da859d0026 0x544381844f002a 0x15c006878508e6)))) (q (q (q (w 0x13b41368019128a 0x11b40d187830bd2 0x3e001800b0e26 0x181444b881b0035) (w 0x251402b800f0012 0x7bc3c2826d0032 0x11b400983a90b22 0x13b40d1800b0e26)) (q (w 0x1fac00187830bd2 0x4c41e640098f32 0x111c1f883e7004e 0x1427f847307ea) (w 0x147c53d8624801f 0x9c38184c301e6 0x8fc273853900f6 0x3c0c684ab0f6a))) (q (q (w 0x1fac1368551000a 0x17ac3e080030bd2 0x11b4006847309fe 0x1c4c3cc80090f5e) (w 0x1ffc03540058016 0x156406186d7077e 0x166413687850f72 0xf32007c53909ce)) (q (w 0xfc41f3843300e2 0x1c0c2278187015a 0x18640e0822b02a2 0x3c28f84c30336) (w 0x129425587b509ce 0x17a4001878303de 0x17ac3e087eb052e 0x11b4006847309fe))))) (q (q (q (q (w 0x164c00587130f32 0x140a680090f5e 0xc0f780051362 0x243d784ff052e) (w 0x5043224005801a 0x27404781610332 0x128c246801100b2 0x1c0c0c08117089e)) (q (w 0x18a40da80f30e6e 0xeb422e869d0cde 0x1d24002839d075e 0x1dac3f5826d0f06) (w 0x1f0400185e9002e 0x11b400684730bd6 0x164c00587130f32 0x892002c0090f5e))) (q (q (w 0x22bc1c580fd0202 0x1439286b302de 0x243f5826d08da 0x1c4c00187830f0a) (w 0x17a400683cf0016 0x238c0f540058f32 0xd9407c88c305b6 0x3d41968197115e)) (q (w 0x2614582fd0b4e 0x199416d883714e1 0x3e457838b01f2 0x17dc3c181ef0011) (w 0x23842f4889304da 0xc3f985a705fa 0x2c389872502de 0x1dac00680050fd6)))) (q (q (q (w 0x21c31b4009802e 0x66c16d81c503ea 0x169c43e8875022e 0x1992008c28b05fa) (w 0x44196838b010e 0x1e0c392816f0012 0x48c39b826d0f32 0x1fac44987b50a72)) (q (w 0x16d426e85e90f0a 0x169c17e88e10f5e 0x17ac3e0800b0e26 0x3423980050fe6) (w 0x2600180170ed6 0x46005846d0e25 0x45c38189970119 0x24540b9839b05ae))) (q (q (w 0xd2419e800f06de 0x1e0c0f78749065a 0x5ec2cc826d0516 0x1ed429c81230e6e) (w 0x17a43c287eb1126 0x23843d785b509ba 0x2c38985a705fa 0x3423985eb0f82)) (q (w 0x4400180170ed6 0x1e6400287f30012 0x1240a88702801f 0x66c119822b05b6) (w 0x161c40681170c8a 0x44007887d10ea 0x48c39b800902f6 0x13743da87af0a72))))))) (q (q (q (q (w 0x1f042da889311c2 0x17ac17e828b0fd6 0x1e143cc80050fe6 0x1c4c001878303de) (w 0x5c3b585a70016 0x162f4800d08e6 0x220436e803307d1 0x146c27f82fd0516)) (q (w 0x14005818e8013 0xc0f78009001f 0x3423980170ed6 0x332004c0050192) (w 0xc3c1819b08da 0x1fac0b9800b0e26 0x9bc030800f1102 0x1c4c004844f0e06))) (q (q (w 0x3400b876b0016 0x139c00280c90aa2 0x263cc85e90006 0xbf414588e10385) (w 0x240c780118b4e 0x1dac00581ef01f2 0x14064800d002e 0x17dc01440098006)) (q (w 0x1dac2d38009001e 0x2600280c9002e 0x2c0c782fd1125 0x1400680170ed6) (w 0x1b2c0c982d68027 0x1ebc08d87ef06de 0x1c13685970a72 0x94c47088e90336)))) (q (q (w 0x225400887eb0f82 0x17dc17e828b1102 0x241db800f0bd6 0x32400987b509ce) (w 0x169c00685e9000a 0x1e0c00580170ed6 0x1e943a4800303de 0x162f887968007)) (q (w 0x1e62000c0010005 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h42 h47 h48 h62 h107 h122 h124 h128
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1022,Z1905,Z3321⟩,⟨Z183,(R u57 Z1239 57),(R u101 Z2322 101),Z3653⟩,⟨Z521,(R u124 Z1429 124),(R u124 Z2688 124),(R Z3909 u48 48)⟩,⟨Z812,Z1620,(R u121 Z2938 121),Z4088⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),Z1958,Z3433⟩,⟨Z346,Z1305,(R u128 Z2481 128),Z3718⟩,⟨Z576,(R u85 Z1482 85),Z2765,(R Z3952 u48 48)⟩,⟨Z897,(R u42 Z1726 42),(R u57 Z3015 57),(R Z4136 u48 48)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2042,Z3517⟩,⟨(R u65 Z447 65),Z1363,(R Z2591 u122 122),Z3784⟩,⟨Z645,Z1536,Z2838,(R Z4000 u48 48)⟩,⟨Z930,Z1785,(R u121 Z3137 121),(R Z4167 u62 62)⟩⟩,⟨⟨Z158,Z1188,(R u47 Z2175 47),Z3602⟩,⟨(R u42 Z478 42),Z1394,Z2650,Z3832⟩,⟨(R Z772 u111 111),Z1562,(R u128 Z2894 128),Z4053⟩,⟨Z972,Z1848,(R u128 Z3246 128),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1040,(R u37 Z1910 37),Z3328⟩,⟨Z187,(R u57 Z1251 57),(R u42 Z2347 42),Z3660⟩,⟨Z532,(R u124 Z1435 124),Z2692,Z3924⟩,⟨Z821,(R Z1631 u64 64),(R u121 Z2943 121),Z4102⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1085 21),(R u47 (R u37 Z1972 37) 47),Z3439⟩,⟨Z400,Z1312,Z2511,Z3724⟩,⟨Z591,(R u85 Z1493 85),Z2790,Z3964⟩,⟨Z903,(R u42 Z1732 42),(R u121 Z3038 121),Z4141⟩⟩,⟨⟨(R u65 Z126 65),Z1154,Z2050,Z3540⟩,⟨Z459,Z1367,Z2615,Z3791⟩,⟨Z657,Z1543,Z2851,(R Z4014 u62 62)⟩,⟨Z943,Z1810,Z3155,Z943⟩⟩,⟨⟨Z162,Z1197,Z2223,Z3616⟩,⟨Z488,Z1399,Z2657,Z3854⟩,⟨Z777,Z1580,(R u57 Z2915 57),Z4061⟩,⟨Z983,Z1866,(R u128 (R u124 Z3295 124) 128),Z983⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R u101 Z1934 101),Z3351⟩,⟨Z288,(R u121 Z1274 121),Z2370,Z3668⟩,⟨Z543,(R u124 Z1440 124),(R u37 (R u21 Z2716 21) 37),(R Z3931 u48 48)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R u57 Z2955 57),Z4110⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u101 Z1996 101),Z3489⟩,⟨Z405,Z1331,Z2548,Z3763⟩,⟨Z606,Z1503,Z2797,Z3973⟩,⟨Z921,Z1757,(R u128 (R u124 Z3096 124) 128),Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2061,Z3568⟩,⟨(R u42 Z466 42),Z1375,Z2641,Z3817⟩,⟨Z687,Z1548,Z2859,(R Z4025 u48 48)⟩,⟨Z954,Z1822,(R u128 Z3199 128),Z954⟩⟩,⟨⟨Z174,Z1202,(R u42 Z2238 42),Z3620⟩,⟨Z499,Z1406,Z2666,Z3875⟩,⟨Z791,Z1592,(R u57 Z2922 57),(R Z4070 u48 48)⟩,⟨Z992,Z1870,(R u128 (R u124 Z3302 124) 128),Z992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1066 85),(R u101 Z1938 101),Z3410⟩,⟨Z331,Z1293,(R u47 Z2399 47),Z3712⟩,⟨Z555,(R u21 Z1456 21),(R u101 (R u85 Z2742 85) 101),Z3942⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R u57 Z3011 57),(R (R Z4131 u62 62) u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),Z2011,Z3509⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),Z2565,Z3776⟩,⟨Z615,(R Z1525 u62 62),Z2811,Z3984⟩,⟨Z925,Z1770,(R u57 Z3117 57),(R Z4158 u62 62)⟩⟩,⟨⟨Z150,(R u85 Z1170 85),(R u42 (R Z2139 u41 41) 42),Z3574⟩,⟨(R u42 Z472 42),Z1390,Z2645,Z3828⟩,⟨Z721,Z1557,(R Z2881 u64 64),(R Z4041 u48 48)⟩,⟨Z967,Z1842,(R u47 Z3227 47),Z967⟩⟩,⟨⟨Z178,Z1221,(R u124 Z2269 124),Z3644⟩,⟨Z512,Z1422,(R u124 Z2681 124),Z3883⟩,⟨Z805,Z1601,(R u57 (R Z2929 u41 41) 57),Z4078⟩,⟨Z1014,(R u101 Z1894 101),(R u128 Z3314 128),Z1014⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1036,(R u37 Z1906 37),Z3322⟩,⟨Z184,(R u57 Z1242 57),(R Z2325 u111 111),Z3654⟩,⟨Z522,(R u124 Z1430 124),Z2689,(R Z3916 u62 62)⟩,⟨Z814,(R Z1628 u64 64),(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R u47 (R u37 Z1960 37) 47),Z3434⟩,⟨(R Z349 u69 69),Z1309,(R Z2483 u111 111),Z3719⟩,⟨Z588,(R u85 Z1487 85),Z2766,Z3953⟩,⟨Z898,(R u42 Z1727 42),(R u124 (R u121 Z3026 121) 124),(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),Z2044,Z3521⟩,⟨(R u65 Z449 65),Z1364,(R Z2593 u122 122),Z3786⟩,⟨Z647,Z1537,Z2839,Z4002⟩,⟨Z932,Z1788,(R u121 Z3138 121),Z932⟩⟩,⟨⟨Z159,Z1191,(R u47 Z2177 47),Z3613⟩,⟨(R u42 Z479 42),Z1395,Z2651,Z3833⟩,⟨(R Z773 u111 111),Z1563,(R u128 Z2900 128),(R Z4056 u48 48)⟩,⟨Z980,Z1853,Z3252,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1041,(R u37 Z1911 37),Z3331⟩,⟨Z190,(R u121 Z1265 121),(R (R Z2353 u48 48) u62 62),Z3661⟩,⟨Z533,(R u124 Z1436 124),(R u124 Z2693 124),Z3925⟩,⟨Z822,(R Z1632 u64 64),(R u121 Z2944 121),(R Z4105 u48 48)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1103 85),(R u101 Z1985 101),Z3443⟩,⟨Z401,Z1314,(R u121 Z2516 121),Z3742⟩,⟨Z593,Z1496,Z2791,Z3966⟩,⟨Z906,Z1735,(R u121 Z3040 121),Z4142⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),Z2051,Z3563⟩,⟨Z460,Z1368,Z2616,Z3792⟩,⟨(R Z670 u69 69),Z1544,Z2854,Z4016⟩,⟨Z944,(R Z1813 u107 107),(R u128 Z3186 128),Z944⟩⟩,⟨⟨Z163,Z1199,(R u42 Z2225 42),Z3617⟩,⟨Z491,Z1400,Z2659,Z3861⟩,⟨Z780,Z1584,(R u57 Z2916 57),(R Z4063 u62 62)⟩,⟨Z985,Z1867,(R u128 (R u124 Z3296 124) 128),Z985⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1061 85),(R u101 Z1935 101),Z3352⟩,⟨Z290,(R u121 Z1277 121),Z2375,Z3670⟩,⟨Z544,Z1441,(R u37 (R u21 Z2719 21) 37),(R Z3938 u62 62)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),(R u57 (R u42 Z2956 42) 57),(R Z4112 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),(R u101 Z1997 101),Z3495⟩,⟨Z406,(R Z1336 u122 122),Z2557,Z3773⟩,⟨Z612,Z1511,Z2802,Z3974⟩,⟨Z922,(R Z1760 u106 106),(R u128 (R u124 Z3097 124) 128),Z4148⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u121 Z2109 121),Z3569⟩,⟨(R u42 Z469 42),Z1384,Z2642,Z3823⟩,⟨Z714,Z1550,Z2862,(R Z4032 u62 62)⟩,⟨Z956,Z1825,(R Z3209 u122 122),Z956⟩⟩,⟨⟨Z175,Z1214,(R u124 Z2266 124),Z3632⟩,⟨Z502,Z1408,(R u124 Z2675 124),Z3880⟩,⟨Z794,Z1596,(R u57 Z2923 57),Z4071⟩,⟨Z1010,(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3303 124) 128),Z1010⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1069 85),(R u101 Z1939 101),Z3412⟩,⟨Z334,Z1296,(R u47 Z2401 47),Z3713⟩,⟨(R Z560 u107 107),(R u21 Z1462 21),(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u57 Z3012 57),(R Z4133 u48 48)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),Z2017,Z3510⟩,⟨(R u65 Z437 65),(R Z1340 u122 122),Z2567,Z3780⟩,⟨Z616,Z1527,Z2813,Z3988⟩,⟨Z927,Z1773,(R u57 Z3118 57),(R Z4159 u62 62)⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u42 (R Z2140 u41 41) 42),Z3577⟩,⟨(R u42 Z474 42),Z1391,Z2646,Z3829⟩,⟨Z722,Z1558,(R Z2884 u64 64),(R Z4048 u62 62)⟩,⟨Z969,Z1843,(R u47 Z3231 47),Z969⟩⟩,⟨⟨Z180,Z1227,(R (R Z2271 u106 106) u107 107),Z3645⟩,⟨Z515,Z1423,(R u124 Z2682 124),Z3884⟩,⟨Z807,Z1603,(R u121 Z2935 121),(R Z4084 u107 107)⟩,⟨Z1015,(R u101 Z1895 101),Z3317,Z1015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1037,(R u37 Z1907 37),Z3325⟩,⟨Z185,(R u57 Z1245 57),Z2329,Z3656⟩,⟨Z528,(R u124 Z1433 124),(R u124 Z2690 124),Z3921⟩,⟨Z816,(R Z1629 u64 64),(R u121 Z2940 121),(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1080 21),(R u47 (R u37 Z1969 37) 47),Z3436⟩,⟨Z358,Z1310,Z2488,Z3721⟩,⟨Z589,(R u85 Z1488 85),(R Z2777 u62 62),(R Z3959 u62 62)⟩,⟨Z899,Z1728,(R u124 (R u121 Z3027 121) 124),(R (R Z4139 u48 48) u62 62)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2046,Z3522⟩,⟨(R u65 Z450 65),Z1365,Z2594,Z3787⟩,⟨Z648,Z1538,Z2849,Z4004⟩,⟨Z936,Z1797,(R u121 Z3144 121),Z936⟩⟩,⟨⟨Z160,Z1193,(R u47 Z2188 47),Z3614⟩,⟨Z480,Z1396,Z2653,Z3835⟩,⟨(R Z774 u111 111),Z1566,(R u128 Z2905 128),Z4058⟩,⟨Z981,Z1859,(R Z3263 u111 111),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1044 21),(R u37 Z1913 37),Z3339⟩,⟨Z284,(R u121 Z1268 121),Z2359,Z3665⟩,⟨Z539,(R u124 Z1438 124),Z2696,Z3927⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 Z1636 128),(R (R u121 Z2945 121) u122 122),Z4106⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1104 85),(R u101 Z1987 101),Z3475⟩,⟨Z403,Z1325,Z2537,Z3746⟩,⟨Z595,Z1500,Z2792,Z3969⟩,⟨Z908,Z1750,(R u128 (R u124 Z3085 124) 128),Z4144⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2052,Z3564⟩,⟨Z462,Z1369,Z2618,Z3810⟩,⟨Z671,Z1545,Z2855,Z4018⟩,⟨Z945,(R Z1817 u107 107),(R u128 Z3188 128),Z945⟩⟩,⟨⟨Z164,Z1200,(R u42 Z2227 42),Z3618⟩,⟨Z496,Z1402,Z2660,Z3866⟩,⟨Z783,Z1585,(R u57 Z2918 57),Z4064⟩,⟨Z988,Z1868,(R u128 (R u124 Z3297 124) 128),Z988⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1062 85),(R u101 Z1936 101),Z3359⟩,⟨(R Z296 u69 69),Z1282,(R u47 Z2394 47),Z3707⟩,⟨Z546,(R u21 Z1449 21),(R u37 (R u21 Z2720 21) 37),Z3939⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2999,Z4113⟩⟩,⟨⟨Z88,(R u85 Z1109 85),(R u101 Z2000 101),Z3505⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),Z2562,Z3774⟩,⟨Z613,Z1512,Z2803,Z3977⟩,⟨Z923,(R Z1763 u106 106),(R u124 (R Z3102 u122 122) 124),(R Z4152 u62 62)⟩⟩,⟨⟨Z147,(R u85 Z1168 85),(R (R Z2112 u106 106) u107 107),Z3570⟩,⟨Z470,Z1388,Z2643,Z3826⟩,⟨Z719,Z1553,Z2863,Z4034⟩,⟨Z957,Z1831,Z3211,Z957⟩⟩,⟨⟨Z176,Z1215,Z2267,Z3635⟩,⟨(R Z507 u106 106),Z1411,Z2677,Z3881⟩,⟨(R Z799 u48 48),Z1597,(R u57 Z2925 57),Z4074⟩,⟨Z1011,(R u101 Z1889 101),(R u128 (R u124 Z3307 124) 128),Z1011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),Z3424⟩,⟨Z335,Z1300,(R u47 Z2402 47),Z3715⟩,⟨Z565,(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨Z894,Z1712,(R u57 Z3013 57),(R Z4134 u48 48)⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2023,Z3512⟩,⟨(R u65 Z441 65),Z1341,(R Z2588 u122 122),Z3782⟩,⟨Z617,Z1532,Z2814,(R Z3998 u107 107)⟩,⟨Z928,Z1774,(R u57 Z3124 57),(R Z4163 u62 62)⟩⟩,⟨⟨Z156,Z1180,(R u42 (R Z2141 u41 41) 42),Z3578⟩,⟨(R u42 Z475 42),Z1392,Z2647,Z3830⟩,⟨Z723,Z1559,(R Z2885 u64 64),Z4049⟩,⟨Z970,Z1844,(R Z3233 u64 64),Z970⟩⟩,⟨⟨Z181,Z1232,(R u47 (R u37 Z2278 37) 47),Z3651⟩,⟨Z516,(R u124 Z1424 124),Z2683,Z3885⟩,⟨Z808,Z1606,(R u121 Z2936 121),(R Z4085 u48 48)⟩,⟨Z1016,(R u101 Z1898 101),Z3318,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1039,(R u37 Z1908 37),Z3327⟩,⟨Z186,(R u57 Z1248 57),(R u42 Z2336 42),Z3658⟩,⟨Z531,Z1434,(R u124 Z2691 124),Z3923⟩,⟨Z818,(R Z1630 u64 64),(R u121 Z2941 121),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),(R u37 Z1970 37),Z3437⟩,⟨Z386,Z1311,(R u57 Z2490 57),Z3722⟩,⟨Z590,(R u85 Z1490 85),(R Z2778 u62 62),Z3960⟩,⟨Z901,(R u42 Z1729 42),(R u124 (R u121 Z3029 121) 124),(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2048,Z3524⟩,⟨Z455,Z1366,Z2613,Z3789⟩,⟨Z651,Z1539,Z2850,(R Z4013 u62 62)⟩,⟨Z941,Z1801,(R u121 Z3150 121),Z941⟩⟩,⟨⟨Z161,Z1194,(R Z2194 u41 41),Z3615⟩,⟨Z486,Z1397,Z2654,Z3841⟩,⟨(R Z775 u111 111),Z1571,(R u57 Z2914 57),Z4059⟩,⟨Z982,Z1865,(R u128 (R u124 Z3291 124) 128),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z3341⟩,⟨Z287,(R u121 Z1271 121),Z2365,Z3666⟩,⟨Z541,(R u124 Z1439 124),(R u37 (R u21 Z2710 21) 37),Z3928⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u57 (R u42 Z2954 42) 57),Z4108⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u101 Z1988 101),Z3488⟩,⟨Z404,Z1328,Z2541,Z3756⟩,⟨Z605,Z1501,Z2796,(R Z3972 u48 48)⟩,⟨Z920,Z1754,(R u128 (R u124 Z3095 124) 128),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),Z2055,Z3566⟩,⟨(R u42 Z463 42),Z1372,Z2619,Z3816⟩,⟨Z683,Z1546,Z2856,Z4019⟩,⟨Z946,Z1818,(R u128 Z3198 128),Z946⟩⟩,⟨⟨Z172,Z1201,Z2232,Z3619⟩,⟨Z497,Z1405,Z2663,Z3868⟩,⟨Z789,Z1591,(R u57 Z2920 57),Z4066⟩,⟨Z989,Z1869,(R u128 (R u124 Z3301 124) 128),Z989⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1065 85),(R u101 Z1937 101),Z3385⟩,⟨(R Z322 u5 5),Z1288,(R u47 Z2398 47),Z3708⟩,⟨Z550,(R u21 Z1452 21),(R u101 (R u85 Z2736 85) 101),Z3940⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),(R u57 Z3010 57),(R (R Z4124 u48 48) u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1110 85),(R Z2009 u111 111),Z3508⟩,⟨(R Z429 u41 41),(R Z1338 u122 122),Z2563,Z3775⟩,⟨Z614,Z1514,Z2806,(R Z3979 u62 62)⟩,⟨Z924,Z1765,Z3105,Z4153⟩⟩,⟨⟨Z149,(R u85 Z1169 85),(R u42 (R Z2138 u41 41) 42),Z3572⟩,⟨Z471,Z1389,Z2644,Z3827⟩,⟨Z720,Z1554,(R Z2880 u64 64),Z4035⟩,⟨Z959,Z1839,(R u47 Z3225 47),Z959⟩⟩,⟨⟨Z177,Z1220,(R u124 Z2268 124),Z3637⟩,⟨(R Z510 u106 106),Z1421,Z2679,Z3882⟩,⟨Z804,Z1598,(R u57 Z2927 57),(R Z4077 u62 62)⟩,⟨Z1013,(R u101 Z1890 101),(R u128 (R u124 Z3309 124) 128),Z1013⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1076,Z1957,Z3432⟩,⟨Z343,Z1302,(R u128 Z2475 128),Z3716⟩,⟨Z570,(R u85 Z1481 85),Z2753,Z3948⟩,⟨Z896,(R u42 Z1723 42),(R u57 Z3014 57),(R Z4135 u48 48)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2030,Z3515⟩,⟨(R u65 Z443 65),Z1362,(R Z2589 u122 122),Z3783⟩,⟨(R Z642 u5 5),Z1533,Z2815,(R Z3999 u48 48)⟩,⟨Z929,Z1782,(R u121 Z3132 121),Z4164⟩⟩,⟨⟨Z157,Z1182,(R u42 (R Z2142 u41 41) 42),Z3579⟩,⟨(R u42 Z477 42),Z1393,Z2648,Z3831⟩,⟨Z724,Z1560,(R u128 Z2887 128),Z4050⟩,⟨Z971,Z1846,(R u128 Z3241 128),Z971⟩⟩,⟨⟨Z182,Z1235,(R u101 Z2320 101),Z3652⟩,⟨Z519,Z1428,(R u124 Z2687 124),Z3886⟩,⟨Z810,Z1609,(R u121 Z2937 121),(R Z4086 u48 48)⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),Z3319,Z1019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
