import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228243471) (lf 193520556818512) (lf 3416479)) (node (lf 1543675923) (lf 31339772813337) (lf 140203773452495) (lf 13087522846)) (node (lf 10404369013426366930962) (lf 35738356228129) (lf 3195139) (lf 139650191573046)) (node (lf 2751766533) (lf 62128917192721) (lf 3506497) (lf 2751766533))) (node (node (lf 4630814725) (lf 62126769446957) (lf 1603340847951675428) (lf 92368640737296)) (node (lf 3556941829) (lf 4362575931) (lf 13577312604388730732592) (lf 1638435)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 3178773) (lf 15033983072)) (node (lf 100617059377319) (lf 186922480205844) (lf 3490133) (lf 100617059377319))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 62129454243881) (lf 10200973336)) (node (lf 47830836371463) (lf 35738356244535) (lf 811059) (lf 11274838056)) (node (lf 18143888220177) (lf 14027399305) (lf 3227941) (lf 131955757547606)) (node (lf 89464347826474012186542088) (lf 1843401) (lf 3539297) (lf 89464347826474012186542088))) (node (node (lf 110512261177481) (lf 1499191) (lf 892973) (lf 10469408796)) (node (lf 1253401) (lf 106115691405495) (lf 208915397443644) (lf 15033172020)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 3473717) (lf 88521223381137)) (node (lf 7315267629) (lf 53332690001951) (lf 3408241) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 193520556703776) (lf 3539325)) (node (lf 1220629) (lf 35737953542185) (lf 9372022478413690945710) (lf 126454441230366)) (node (lf 1286173) (lf 11806208975238779568160) (lf 3293443) (lf 117660629778496)) (node (lf 95119098552453) (lf 132505178579145) (lf 3227975) (lf 95119098552453))) (node (node (lf 11074183301) (lf 106114751783081) (lf 57731273252903) (lf 13422952464)) (node (lf 83572884127876) (lf 4362575925) (lf 132507124990128) (lf 15033720928)) (node (lf 105014032031895) (lf 1630279) (lf 3424537) (lf 17047249022)) (node (lf 127004935774343) (lf 12618104422856248672326) (lf 3424599) (lf 127004935774343))) (node (node (lf 22541666230281) (lf 3959873587) (lf 909419) (lf 13087473688)) (node (lf 87421443301523) (lf 69823350956087) (lf 8523800663) (lf 123156577386536)) (node (lf 53330676293661) (lf 1679555) (lf 3424553) (lf 15772418144)) (node (lf 96768366002340) (lf 1794139) (lf 3457381) (lf 96768366002340))) (node (node (lf 95118293082253) (lf 93696104730989123407855654) (lf 69826572574823) (lf 117658213859356)) (node (lf 18143619751945) (lf 106115691372703) (lf 2089087) (lf 16107044916)) (node (lf 8264866511433774596240) (lf 6375989319) (lf 3408183) (lf 8264866511433774596240)) (node (lf 7315365933) (lf 52232909938719) (lf 3539313) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 1450033) (lf 7315677253) (lf 3441023)) (node (lf 3556941843) (lf 4228358203) (lf 62129856946225) (lf 11274616867)) (node (lf 88521223348365) (lf 106115624304816) (lf 3449251) (lf 15772155968)) (node (lf 56628003282983) (lf 712787) (lf 3293515) (lf 56628003282983))) (node (node (lf 2617319431) (lf 106114751766697) (lf 108203214755541699262988326) (lf 15771762704)) (node (lf 47830433718291) (lf 4094074925) (lf 1007735) (lf 1335403)) (node (lf 1318945) (lf 12027736546106338197510) (lf 3244315) (lf 1638507)) (node (lf 8486285992611741450374) (lf 12618104422856248573974) (lf 3391835) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 33538930286613) (lf 1958123) (lf 126454038577176)) (node (lf 100615582834823) (lf 34638576148511) (lf 7986667575) (lf 131952670539816)) (node (lf 53330676293649) (lf 1794243) (lf 3195179) (lf 139653412798566)) (node (lf 10994736881380318609442) (lf 122060556427418) (lf 3408231) (lf 10994736881380318609442))) (node (node (lf 87420906365063) (lf 93696104730988573316399126) (lf 69826438291535) (lf 131951865233436)) (node (lf 10330428900450345598996) (lf 140200686117023) (lf 14093884496544365527102) (lf 13087719478)) (node (lf 417827) (lf 16040730831) (lf 3522871) (lf 417827)) (node (lf 12684992677) (lf 69825364418591) (lf 3506547) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 35737416622097) (lf 7315431461) (lf 85771570872336)) (node (lf 1677893637) (lf 12685107355) (lf 13577312605488510992432) (lf 12214255651)) (node (lf 52231030448159) (lf 565315) (lf 3383707) (lf 1638595)) (node (lf 30239724199943) (lf 5839151123) (lf 3375445) (lf 30239724199943))) (node (node (lf 4765048839) (lf 132503030833297) (lf 15973802150) (lf 86871619387416)) (node (lf 47830433718279) (lf 106115557073053) (lf 1007715) (lf 17046986878)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 3522845) (lf 123159664394326)) (node (lf 22542605918217) (lf 122060220711062) (lf 3440993) (lf 22542605918217))) (node (node (lf 92918464454789) (lf 11363464596172608782356) (lf 7584194605) (lf 139648178307096)) (node (lf 118209782210711) (lf 69823216672799) (lf 8523833435) (lf 548916)) (node (lf 88521357598865) (lf 7315529805) (lf 3326251) (lf 88521357598865)) (node (lf 1532079) (lf 53332690034775) (lf 3539303) (lf 1532079))) (node (node (lf 7674638247921714299016) (lf 12752183446) (lf 132507192058063) (lf 92369580261406)) (node (lf 10805780631) (lf 140200551833775) (lf 17114579134) (lf 126456051843126)) (node (lf 1351717) (lf 1712209) (lf 3350935) (lf 1351717)) (node (lf 3288719399) (lf 140202699579551) (lf 3187075) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 1585320401457250336) (lf 3441021)) (node (lf 82814444134824463330082835) (lf 35737953558569) (lf 140203773452463) (lf 13423067166)) (node (lf 10404369013426501148690) (lf 35738222010401) (lf 3227907) (lf 12885450816)) (node (lf 3557138469) (lf 12396716465226540220432) (lf 3522881) (lf 3557138469))) (node (node (lf 10000343173) (lf 62126769446953) (lf 1892455) (lf 9664102416)) (node (lf 83417800140907063963435012) (lf 4094124085) (lf 132507192107217) (lf 1638563)) (node (lf 88521357615255) (lf 630853) (lf 3211543) (lf 15435874371)) (node (lf 127005338443943) (lf 22817570836) (lf 3539285) (lf 127005338443943))) (node (node (lf 1122313) (lf 3691421747) (lf 7584161833) (lf 100065759117336)) (node (lf 47832447049751) (lf 69823350956091) (lf 679987) (lf 13087604776)) (node (lf 35736342732825) (lf 936859236700815496) (lf 3211559) (lf 139652339056726)) (node (lf 89464347826477860678582280) (lf 1843353) (lf 3375461) (lf 89464347826477860678582280))) (node (node (lf 1155085) (lf 34638441930775) (lf 132507057627309) (lf 100066027552796)) (node (lf 18143619768341) (lf 106115691405471) (lf 25502367804) (lf 15435874356)) (node (lf 106113677893785) (lf 5436465223) (lf 3506485) (lf 106113677893785)) (node (lf 4094009381) (lf 69825498701903) (lf 3441009) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 15101321377) (lf 3359103)) (node (lf 29138736029715) (lf 35737953542169) (lf 1974385) (lf 15771877406)) (node (lf 33537319477269) (lf 11806208975238511067168) (lf 3326211) (lf 123158187999296)) (node (lf 94569074278532) (lf 132506252353741) (lf 3342663) (lf 94569074278532))) (node (node (lf 13221666949) (lf 132503030849705) (lf 56631493189671) (lf 117657408552976)) (node (lf 85772108734596) (lf 35738221912093) (lf 1085498367919390896) (lf 15435874339)) (node (lf 122606218076311) (lf 56630687948871) (lf 3473689) (lf 14362935382)) (node (lf 127005875364007) (lf 12617996332616565440534) (lf 3473751) (lf 127005875364007))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 876643) (lf 13423018008)) (node (lf 100615582834835) (lf 35738356146207) (lf 8523800631) (lf 126455112319016)) (node (lf 35736342700049) (lf 1925325) (lf 3457321) (lf 131956428636256)) (node (lf 92919873962120) (lf 8255135771) (lf 3506533) (lf 92919873962120))) (node (node (lf 95118293049477) (lf 93696104730989123407855638) (lf 62129856897103) (lf 123155772080156)) (node (lf 31338296188949) (lf 140200686117047) (lf 14093884496544902529118) (lf 17046683700)) (node (lf 1335331) (lf 7449731143) (lf 3424567) (lf 1335331)) (node (lf 11879686309) (lf 69825364451359) (lf 3359091) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 35737416622121) (lf 7315677221) (lf 3506559)) (node (lf 29139004497941) (lf 4228341787) (lf 62129856913489) (lf 11275624488)) (node (lf 6936696433977169445004) (lf 106115624304800) (lf 3514795) (lf 131954281152576)) (node (lf 30239321546759) (lf 745555) (lf 3342667) (lf 30239321546759))) (node (node (lf 4764803079) (lf 132503030833321) (lf 108203214782563847118569510) (lf 131951059927056)) (node (lf 30238650343447) (lf 4094074909) (lf 974947) (lf 16107044899)) (node (lf 18144022470673) (lf 127007486189767) (lf 3277083) (lf 1925320)) (node (lf 8486322024707295297670) (lf 14967038151) (lf 3318163) (lf 8486322024707295297670))) (node (node (lf 110510650499207) (lf 31339638464533) (lf 1941613) (lf 10201423896)) (node (lf 100615985488019) (lf 69823216705591) (lf 1040507) (lf 139649252048936)) (node (lf 87046201075363972919820304) (lf 1925339) (lf 3244331) (lf 16108052592)) (node (lf 1433773) (lf 123709890977949) (lf 3424615) (lf 1433773))) (node (node (lf 927837190414786694) (lf 105015642742935) (lf 69826438291503) (lf 139648446742556)) (node (lf 10330428896601853558792) (lf 105015911309471) (lf 14093884494345342271550) (lf 13423263798)) (node (lf 811043) (lf 14966972615) (lf 3178813) (lf 811043)) (node (lf 11611185293) (lf 123710025195679) (lf 3539315) (lf 11611185293)))) (node (node (node (lf 2483134469) (lf 62126769446959) (lf 1603340847951921220) (lf 86871082516496)) (node (lf 3556974613) (lf 104466222637210) (lf 111225344864161882050265136) (lf 12215148598)) (node (lf 34636696870935) (lf 581699) (lf 3178761) (lf 14362001475)) (node (lf 56628540203047) (lf 22817685572) (lf 3391829) (lf 56628540203047))) (node (node (lf 79187223900077411688054791) (lf 106114751733905) (lf 15503769766) (lf 10200834072)) (node (lf 47832447000599) (lf 105565801365676) (lf 1007699) (lf 11274715176)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 3522847) (lf 126458199326806)) (node (lf 89462576903014139050622984) (lf 1843415) (lf 3473761) (lf 89462576903014139050622984))) (node (node (lf 110510650499205) (lf 11363446580124630417428) (lf 7584194637) (lf 86871887822876)) (node (lf 118209782145159) (lf 96111964126363120197550110) (lf 8523833403) (lf 1597492)) (node (lf 106113677910169) (lf 7315497029) (lf 3375413) (lf 106113677910169)) (node (lf 1925295) (lf 69825498701915) (lf 3285391) (lf 1925295))) (node (node (lf 7674638256168252850312) (lf 12282282134) (lf 132507192058031) (lf 10603626526)) (node (lf 720660063086346376) (lf 140200551833759) (lf 140203706269886) (lf 12214689846)) (node (lf 29140078370853) (lf 62128917192783) (lf 3375425) (lf 29140078370853)) (node (lf 4228259887) (lf 140202699514015) (lf 3219847) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 193520556818464) (lf 3473789)) (node (lf 10134659219) (lf 35737953558553) (lf 8855513644349823500462) (lf 117658348077086)) (node (lf 102815008792731) (lf 96716463925156082222497824) (lf 3252619) (lf 13087801408)) (node (lf 3557072901) (lf 132505178595529) (lf 3547567) (lf 3557072901))) (node (node (lf 11074084997) (lf 62125695639569) (lf 57731273482279) (lf 100065222246416)) (node (lf 86321931657349) (lf 35738221977645) (lf 132507192107185) (lf 14362001443)) (node (lf 105014166282391) (lf 565253) (lf 3375385) (lf 1925187)) (node (lf 100616656707719) (lf 1761367) (lf 3359063) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 3959857203) (lf 1925227) (lf 105563317338136)) (node (lf 47832446984199) (lf 35738356211759) (lf 13651140118577370775602) (lf 13423149096)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 3375401) (lf 126458870415456)) (node (lf 89464347826477860678565896) (lf 1646745) (lf 3391845) (lf 89464347826477860678565896))) (node (node (lf 9887797121270329483268) (lf 34638307680295) (lf 130307833036972) (lf 105563585773596)) (node (lf 31337759301653) (lf 140200686117051) (lf 208915397443644) (lf 876596)) (node (lf 106113677893777) (lf 7449747535) (lf 3522869) (lf 106113677893777)) (node (lf 3020201997) (lf 69825498701855) (lf 3457393) (lf 3020201997)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 1013431976714698912) (lf 3383707)) (node (lf 1677893651) (lf 31339638497305) (lf 62129856946281) (lf 131951999451166)) (node (lf 10478020867438799962132) (lf 11806208974138999439392) (lf 3350935) (lf 126456722931776)) (node (lf 1368103) (lf 132505178546321) (lf 3195211) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 108203214782563847118798918) (lf 123154966773776)) (node (lf 1237015) (lf 4362575917) (lf 132507124760752) (lf 15436374118)) (node (lf 122606218043535) (lf 56630687883271) (lf 3490073) (lf 15034024032)) (node (lf 127005875298439) (lf 12618104422856248672278) (lf 3490135) (lf 127005875298439))) (node (node (lf 9740061023700435124228) (lf 33538661834789) (lf 1007723) (lf 117657945423896)) (node (lf 87421443301511) (lf 69823350956079) (lf 7986798679) (lf 11275165736)) (node (lf 53328528744465) (lf 1695939) (lf 3522857) (lf 139653010145376)) (node (lf 96768366002312) (lf 12765696389844703002650) (lf 3539301) (lf 96768366002312))) (node (node (lf 112710479093893) (lf 93696104703966975552176150) (lf 62129856897071) (lf 126454307012636)) (node (lf 84626873552489231146975240) (lf 106115691307167) (lf 14093884496544902529086) (lf 105565330604086)) (node (lf 303139) (lf 7449731087) (lf 3473719) (lf 303139)) (node (lf 12685025453) (lf 69825364418639) (lf 3391859) (lf 12685025453)))) (node (node (node (lf 872488965) (lf 26941189333009) (lf 7315726405) (lf 3539327)) (node (lf 1946361877) (lf 8254873627) (lf 62129722695761) (lf 426019)) (node (lf 8117288054694580748428) (lf 106115624206496) (lf 3547567) (lf 139650862661696)) (node (lf 56628540153895) (lf 679955) (lf 3244369) (lf 56628540153895))) (node (node (lf 2617434119) (lf 106114751766673) (lf 131407143297191) (lf 139647641436176)) (node (lf 47830836387863) (lf 95507501207548606221221916) (lf 974931) (lf 16107462768)) (node (lf 53328528793629) (lf 127008023060679) (lf 3391773) (lf 16107765872)) (node (lf 1384489) (lf 14967038103) (lf 3375457) (lf 1384489))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 925805) (lf 15771828248)) (node (lf 118209782145171) (lf 34638307647519) (lf 1007707) (lf 12214255668)) (node (lf 106113677910173) (lf 1053962173398220994) (lf 3260715) (lf 17047576702)) (node (lf 1417379) (lf 123709890863261) (lf 3457383) (lf 1417379))) (node (node (lf 44532435656713) (lf 104465886920854) (lf 110620845065368920025317422) (lf 10603487262)) (node (lf 10330428900450345598984) (lf 140200551866551) (lf 17114710238) (lf 117659958689846)) (node (lf 1351843) (lf 16040714439) (lf 3211583) (lf 1351843)) (node (lf 15906218149) (lf 140202833862815) (lf 3252619) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 1603340847951921188) (lf 9663963152)) (node (lf 29139004465157) (lf 1548349) (lf 13577312605488510795824) (lf 12885426211)) (node (lf 52231030431767) (lf 680003) (lf 3326221) (lf 14362894422)) (node (lf 56628540137479) (lf 22817685524) (lf 3424597) (lf 56628540137479))) (node (node (lf 11208417415) (lf 132504104607913) (lf 7584161895) (lf 10939990040)) (node (lf 47830836371475) (lf 103916332482716) (lf 1007667) (lf 100066832859176)) (node (lf 53328528793617) (lf 14027399367) (lf 3211553) (lf 14362173526)) (node (lf 89464347826477860678582308) (lf 1761481) (lf 3490145) (lf 89464347826477860678582308))) (node (node (lf 110512261111941) (lf 11363464594523139899412) (lf 7584194605) (lf 10469269532)) (node (lf 7895918115861830975622) (lf 96114251527134608856825886) (lf 8255283261) (lf 1638452)) (node (lf 106113677910161) (lf 15906513101) (lf 3391797) (lf 106113677910161)) (node (lf 1053944579064430754) (lf 53332690001999) (lf 3342703) (lf 1053944579064430754))) (node (node (lf 7674638256168252833928) (lf 35737953558581) (lf 140203907735759) (lf 100066161770526)) (node (lf 17044376608787) (lf 1581121) (lf 3162371) (lf 15772074038)) (node (lf 29139809902597) (lf 62128917192781) (lf 3408193) (lf 29139809902597)) (node (lf 7449485359) (lf 8265145767599913156766) (lf 3375485) (lf 7449485359))))) (node (node (node (node (lf 1335429) (lf 12819243183) (lf 1585320401457250336) (lf 3506557)) (node (lf 10403111059) (lf 31339772715033) (lf 9372026984762365821102) (lf 123155906297886)) (node (lf 120407194837147) (lf 11806208975238779568176) (lf 3260675) (lf 13423345728)) (node (lf 88253503491431971867082756) (lf 132506252353743) (lf 3211591) (lf 88253503491431971867082756))) (node (node (lf 10000375941) (lf 62126769446929) (lf 61029942616135) (lf 13087408144)) (node (lf 85772108734610) (lf 35738221977629) (lf 132507124990160) (lf 14362632278)) (node (lf 122606352326807) (lf 112713432342661) (lf 3408153) (lf 16107724912)) (node (lf 127005875314855) (lf 52232641372183) (lf 3408215) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 3557187603) (lf 893035) (lf 10201096216)) (node (lf 84022336846697872777953286) (lf 35738356211743) (lf 8523800679) (lf 117659019165736)) (node (lf 53328528777233) (lf 1695949) (lf 3408169) (lf 15033262176)) (node (lf 792726454291169416) (lf 123159665246360) (lf 3424613) (lf 792726454291169416))) (node (node (lf 86321394720901) (lf 93694038668630720082395158) (lf 1957999) (lf 13423050780)) (node (lf 31338296188951) (lf 106115691372719) (lf 25502253116) (lf 1925172)) (node (lf 123708011454621) (lf 5436465167) (lf 3359031) (lf 123708011454621)) (node (lf 7315234853) (lf 69825364451415) (lf 3482023) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 843875) (lf 3408255)) (node (lf 29139004465171) (lf 35737953443865) (lf 62129856946257) (lf 139648580960286)) (node (lf 10478020867438799912972) (lf 869299194305052832) (lf 3416479) (lf 12885778496)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 3244363) (lf 30239724216359))) (node (node (lf 1543577607) (lf 132504104607919) (lf 108203214782563847118798886) (lf 126453501706256)) (node (lf 30238247673875) (lf 4362575901) (lf 132506990543024) (lf 1925155)) (node (lf 7010483411371519295630) (lf 12027664488512300269574) (lf 3522841) (lf 15436677222)) (node (lf 6715398561535624495238) (lf 12618104419007622332438) (lf 3539287) (lf 6715398561535624495238))) (node (node (lf 84122371432583) (lf 33538661834773) (lf 1941739) (lf 123155503644696)) (node (lf 100615985504407) (lf 69823350956063) (lf 7986798647) (lf 15771959336)) (node (lf 53330676293657) (lf 1925327) (lf 3162411) (lf 15772467302)) (node (lf 96768365985928) (lf 14967070875) (lf 3359079) (lf 96768365985928))) (node (node (lf 17043571204103) (lf 93696104730989123407757334) (lf 69826572574799) (lf 15771861020)) (node (lf 10330320810210796666888) (lf 140200686117039) (lf 14093884496544902398014) (lf 12214362166)) (node (lf 319523) (lf 14966989007) (lf 3506487) (lf 319523)) (node (lf 15906250925) (lf 52232641437727) (lf 3424627) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 62125695688745) (lf 7046996005) (lf 83572547584016)) (node (lf 29138736029701) (lf 12819341499) (lf 13577312605488510992464) (lf 1335348)) (node (lf 1302559) (lf 106115489988768) (lf 3358983) (lf 1638467)) (node (lf 56627600613383) (lf 6107619411) (lf 3342673) (lf 56627600613383))) (node (node (lf 4764917767) (lf 132504104607917) (lf 15973802182) (lf 85772107743256)) (node (lf 30238247673863) (lf 106115557187741) (lf 974899) (lf 17046683683)) (node (lf 18144022437905) (lf 127008023109831) (lf 3490077) (lf 17047289982)) (node (lf 26940786663461) (lf 14430036119) (lf 3408225) (lf 26940786663461))) (node (node (lf 110512261111943) (lf 11363464596172608782372) (lf 7584194637) (lf 131951596797976)) (node (lf 100615985488007) (lf 69823216672815) (lf 1007675) (lf 12885426228)) (node (lf 123705863954589) (lf 1679437) (lf 3309867) (lf 139654083887216)) (node (lf 1532077) (lf 1826911) (lf 3506535) (lf 1532077))) (node (node (lf 44533509398537) (lf 12752183462) (lf 140203907735783) (lf 10940039198)) (node (lf 10330428900450345582600) (lf 105015642808479) (lf 17114710206) (lf 123157516910646)) (node (lf 1368227) (lf 16040845519) (lf 3277119) (lf 1368227)) (node (lf 15906349229) (lf 140202699612319) (lf 3449251) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 1603338648525766692) (lf 10939924496)) (node (lf 3557007381) (lf 35738222026781) (lf 13577312605488242360368) (lf 12886237248)) (node (lf 86441664234464075638292494) (lf 1630403) (lf 3358995) (lf 15033172035)) (node (lf 88859811084653856798556166) (lf 186922480205844) (lf 3473749) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 132504104607889) (lf 7047274537) (lf 92369177608216)) (node (lf 47832446984211) (lf 1564735) (lf 811091) (lf 105564391079976)) (node (lf 53330676293663) (lf 13490512009) (lf 3326241) (lf 15772336214)) (node (lf 89464347790445215167578120) (lf 1761433) (lf 3514795) (lf 89464347790445215167578120))) (node (node (lf 92919001391241) (lf 11363464596172608667668) (lf 893005) (lf 92369446043676)) (node (lf 7896026202252887867526) (lf 96114251522628260181950494) (lf 25502367852) (lf 14362001460)) (node (lf 123708011454623) (lf 15906480325) (lf 3424565) (lf 123708011454623)) (node (lf 4094042157) (lf 69825498701911) (lf 3375473) (lf 4094042157))) (node (node (lf 1204243) (lf 31339772813353) (lf 140203907735727) (lf 105563719991326)) (node (lf 10404224882845128286226) (lf 35738356260897) (lf 3187075) (lf 131953610063926)) (node (lf 3557105701) (lf 53331750395921) (lf 3440961) (lf 3557105701)) (node (lf 4228243495) (lf 1843297) (lf 3391869) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6619583dd0751 0x1d6e29485f70b71 0x1d7604d80f1080a 0xb643afc4d309dd) (w 0xe441d647618996 0x7c40f981128ec7 0xb9417781dc83e7 0x12d425d84ee8ecb)) (q (w 0x1da630085c48ecf 0xeae1d884b50755 0x26c12c43b187c2 0x18342d2476b8486) (w 0x1dbe30685668edb 0x3c413587718a4a 0x1d823b9c09b0486 0x18042ff476187ca))) (q (q (w 0x137c3bbc5b70eeb 0x2ec0784779880a 0x1df623484ec8ef7 0x9aa3bfc76d0a49) (w 0x18442b784ef097a 0x16a42d685110a26 0x12dc26183ac8f03 0x30c121826a8f07)) (q (w 0x1e1e306860a8f0b 0x1e2e27787898bfa 0x125c26f87750bc1 0x1e360498258892f) (w 0x7721d8c0b50761 0x10b2176c2e305da 0xf0c396478f881e 0xf043274791878a)))) (q (q (q (w 0x14d23c9c7910c96 0x166229ac5b70c02 0x1e5e2d287958c1a 0x4ba3ccc6010af9) (w 0x18342da412f85e2 0x101c3cec60b0f37 0x14642f584c48f3f 0x1e8e2fb855e8f43)) (q (w 0xfe43d2c2f109f1 0x17542f385aa87f3 0x1e9e3b7855a8b57 0x166a3d4c2fb04f1) (w 0x1eb62db87ab8c02 0xea43cdc79b0b49 0x1ec60d3843a8f5f 0x16043d9c5bf0b79))) (q (q (w 0x1ede3cc855c8f6b 0xa561e582950205 0xf2e38a87a90dd9 0x1ee6287855d04b5) (w 0x13aa3ddc5f70b39 0x56c09747bd8976 0x1efe16484ee825f 0x31a3e0c1630cb5)) (q (w 0x1dbc2bd40c78a46 0x15fc3d1825e8a47 0x8c40ee4305860a 0x1f161e286dc8f87) (w 0x177a3e3c56704d1 0x144c29b45df8c1a 0x1f2611e84a88a6f 0xd142ab85b30b21))))) (q (q (q (q (w 0xbc418a47cb83a2 0x14342ac47cd82b6 0x1d9c1d4455983a2 0x1f460f581dc8f9f) (w 0x158a3e9c6010ab9 0x96c3eac5a10b7e 0xefc39547d7873e 0x179c2cf47d9878a)) (q (w 0x1eb420447db8b92 0x1f7e17a81dc8fbb 0x16823f0c7b70619 0x8f40e747e38b7e) (w 0x5d40bb81ca8fcb 0x1fa630685ce8fcf 0x155c0e847eb8b86 0x13b42ef860a8aaf))) (q (q (w 0x1fb611e83148bbf 0x19de33b86810025 0x1a060e781f50951 0x32e06880cb0025) (w 0x1c02068c23d0399 0xc22065c7290196 0x1e8c30145238a46 0xacc27182590f47)) (q (w 0x17dc30147ef8126 0x1fce3d184e28fe3 0x5fc11187e104bd 0x1fd63db82588fc3) (w 0x9a23fbc78909c1 0x148e26582c90a46 0xc243ccc7990bfd 0x157430085468ff3)))) (q (q (q (w 0x130c12c47fb837a 0x1ffe09f86388ffb 0x144c30885ad0f9d 0x9a42b5856f0a22) (w 0x1f3e26882c907be 0x1844400c5f70b51 0x1efc402c3a91007 0xf7c3e784bd0986)) (q (w 0x17dc2b547cf8996 0x13bc134856b8c22 0x20262fa8502900f 0x1522405c0010aa6) (w 0x163a2a4c5e30bee 0x20261a280011012 0x203628785ff09c5 0x1024407c77709c5))) (q (q (w 0x204e1ef83a89023 0xb2418548158992 0x20661218268902f 0x5fc20f481b84fa) (w 0x207e3ce84ee903b 0x106a285c50d0a15 0x166c2e2839b097e 0x1db42fe450d8a1e)) (q (w 0x20862df85ac8b8b 0x5fc0de48238ade 0x1d7a413c443104b 0x184420284e305fe) (w 0x146428885b50bfa 0x13241d485a50b52 0x192a17fc4d30722 0xe72414c64d066a)))))) (q (q (q (q (q (w 0x1044262482b813e 0x137c1ce839b049e 0x17f42cc84d309c6 0x143c2f685a50a32) (w 0xf7c26483a90b4e 0x20b632083910652 0x132c1f282d9100d 0x1ddc204482f89a6)) (q (w 0x20c617083128eef 0x20a632c882d1051 0x1934416c3b309e9 0x18e241ac3911067) (w 0x9c432280c305e2 0x16b4289856f1036 0x90c15f84d10752 0xca40d386431066))) (q (q (w 0xf5c3208835031a 0x10d441484f509ee 0x10143da83089067 0xaa4144813f106b) (w 0xbac17d86450c72 0x82c419863f035e 0x13dc32083d7057e 0x10d4020817709ea)) (q (w 0x1ebc20248299052 0x9bc07584048f5f 0x16642da856f073a 0x16942d685190a26) (w 0xe4426880bb0752 0xafc1eb83290dbe 0x20ce0c686d50766 0x2cc38482f10d09)))) (q (q (q (w 0x1dac13384d10552 0xafc140824304d2 0x158c2cc85190ace 0x101241bc5a10a26) (w 0x19f417886ed029e 0x16dc41b86f50762 0x166c28c850f0b4a 0xcfc0e748378b32)) (q (w 0x5e438487650462 0x156c3b5825b0552 0xa0413485670a32 0x130c1c8873f0dea) (w 0xce441b839d096a 0xdcc1eb8329063e 0x20cc1d9809b057e 0x6340bb820b035e))) (q (q (w 0x13441d448338082 0x20e622a86fe906f 0x13da41bc391106d 0x20ce41484351066) (w 0xc223fcc7f909c5 0x20f612c883b8f6e 0x90c1ce84b504d1 0x17f428c85670136)) (q (w 0x20fe30185110b3a 0x210636f83350db9 0x20cc27a4843907e 0xe441ce4833886a) (w 0x211e4078404908b 0x7be25681ef094d 0x4ec05a828d0eb9 0x1a3436886e90e82))))) (q (q (q (q (w 0x21263cd84048ebb 0x1f821d8c13b0762 0xa3404d82a9029e 0x212e33c867b0cfe) (w 0xa3404d82a90fc1 0xec436386df0e12 0x7bc3ae884b0276 0xff419e835303ba)) (q (w 0xbac17a82fb078e 0x13dc1eb83730766 0x20cc0d381ab09ea 0x10d40bb83ff0652) (w 0x13443c243b19052 0x11923aec2810767 0x148a3c2c4a703de 0x148e121814f0552))) (q (q (w 0xeac3f0c82304d9 0x14ba419c0bb0486 0xae4176452f8a2a 0x212e0aa8317062a) (w 0x77417682b70625 0x554425884d8462 0x1bd419a86f2909f 0x20e2428c39d0722)) (q (w 0x137c22988538f92 0x21442ce85110c06 0xa2c38086ed09a6 0x1ba242ac09b0502) (w 0x215e22984550f92 0x21061ce83911081 0x1982426c1551099 0x19ec4208095109e)))) (q (q (q (w 0x1444305859d0ec2 0x137c2fe86030a32 0xa1426986d710ae 0x215436a86e70dd6) (w 0x68c0d3843502ee 0x205e0a78816909f 0x1d8433d884d0dae 0x1464287860b0afa)) (q (w 0x84437385fd0bfe 0x129c19e86dc909b 0x137c22984550dd2 0x1ba2426c4d3109a) (w 0x215622984550952 0x1b5c3e782c91085 0x182c3b0867b1096 0x215426f85fd0a32))) (q (q (w 0x6340bb8329109a 0x69c36a81a3086a 0x205a3b0c4d30dce 0x215c42a86d70422) (w 0x134c2bf860309be 0x205e04a86608f9f 0x14442ce87611082 0x10d436a86eb0f9e)) (q (w 0x180a3b0c84f034e 0x12ec1ce47cf8f76 0x180c2d0884189c6 0x157c2b185110a26) (w 0x1c54154876b1087 0x181c3f18850909b 0x26c154852309c6 0xcd4398452389a6))))))) (q (q (q (q (q (q (w 0x14142a981d10e7a 0xb5c05b80010a06 0x84428883f04da 0x96c15882a302da) (w 0x130c1c8839504b2 0xe8c1ce8319096a 0x14442b3855f0b3a 0x26c2fe86030a32)) (q (w 0x21460aa83128043 0x215638486690d0a 0xcd438387c90e69 0x159c13482bf10aa) (w 0x115412d855b0a32 0x132c22984350832 0xe8c0c68243105e 0x20be04d839d0722))) (q (q (w 0x140e28285030001 0x7442628553063a 0x2dc0b68413030a 0x9b412d82d7015e) (w 0x159c2f5856304d2 0x16642d085190a26 0x26c12184cb105e 0xa8c158829d0a46)) (q (w 0x137c22384e30566 0x134c0c681a70042 0x104c42986ec8827 0x148c01084df08a6) (w 0x69c21a818d09a6 0x11543e487568043 0xa743b5441388a6 0x144415f855f0622)))) (q (q (q (w 0x1f1a282c603107e 0x166415f85238a32 0x12ec14e839d0622 0x141426f84e70962) (w 0x104e20982430136 0x14a419a877b0e85 0x10242dc85110e6e 0x18d43ab814d0702)) (q (w 0x634209823b047a 0x69c380809b086a 0x213442787610042 0x1d8404d80210e02) (w 0x97a010c1a7109e 0x104e154884302fe 0x1416288859d0739 0x138c12c86030986))) (q (q (w 0x12431a45679086 0x12a4108823f0376 0x137c22984550eae 0x143c28885470c06) (w 0x9341ce859b0b3a 0x26c14685670986 0x1d0c19a8736849b 0x144c2d0839d0722)) (q (w 0x9340bf825b0ac6 0x96a126c28d0136 0x144c2b185b982fe 0x12ec25e839d0b42) (w 0xa342098715049a 0x8421a818d0da6 0x936414809b0762 0x1d02209c33d094d))))) (q (q (q (q (w 0x114c409841308aa 0x14442d2860309be 0xe742cc859d0a32 0x134c19484b70986) (w 0x1d8622a84de8bd7 0xe742ce85110c06 0x14442af85b88f8f 0x134c22a84df0c06)) (q (w 0xe743cb88128f93 0x1d02417c3910992 0x137c22984130f92 0x96c2af85110c06) (w 0x10d419a85eb02fe 0x104e2698329105e 0xa3420983ff078d 0x1446414809b049a))) (q (q (w 0x157e11f8165062d 0x17ae10582050621 0xd741c781650ccd 0xffc25684a9062e) (w 0x113c1c784a68f93 0x8dc11f81dd0696 0x6bc13c82e10f92 0xffc38383b70bd6)) (q (w 0xa7421a804102ee 0x134c2b382b30552 0x26c126828d0826 0xcdc41483b10042) (w 0x130c1ce438f8a22 0x14462ae859b04b6 0x4c410883170e0d 0x6ee0c680f70376)))) (q (q (q (w 0x59418b8211104d 0x12438386670c52 0x143c29385470376 0x6341c787350a22) (w 0x159c15982a9053a 0x934146841309a6 0x6ee0bf88290136 0x1b121c7c379094d)) (q (w 0x20bc0dd86c7066a 0x84194809b049a 0x11920ddc8290762 0x93625484ad06ba) (w 0x3a420a84190381 0xe6c20284df01d6 0x15142cc85b50bfa 0x20bc40985a50a32))) (q (q (w 0x1b7c1c884c907be 0x1aec375833509a6 0x3a60c683290dba 0x1cd2209c29d09c5) (w 0x12407a44a788aa 0x840dd80e88a23 0x159a010c8290762 0x15642ee40e98552)) (q (w 0xec628a854c8377 0x3a604d828b01d1 0x13b228cc5150ae1 0x1244187854d857e) (w 0x130c2dc44918422 0x90c12d4571873a 0x15922eec09b0502 0x202c0e845158a2a)))))) (q (q (q (q (q (w 0x1f2642182588bd7 0xaa404d880b897a 0x1aec074c0e90516 0x154c0e848138d7e) (w 0x209e26082688aa7 0x20a626f87cf0739 0x137a41fc4b1096a 0x16642fe839d0976)) (q (w 0x12f42618828909b 0x163e2c78344909f 0x138a3ccc79909cd 0x166c2ff839b0976) (w 0x179c2f2459b8a1e 0x102425085bb0bcb 0x1574300852690a7 0x215e04a866690ab))) (q (q (w 0x216614582850da9 0x216437682810dad 0x217604d825a90b7 0x132c05982d90ee5) (w 0x205e04d881690bf 0x1992430c3810c51 0x13ba431c14f028a 0x1eac2934865897a)) (q (w 0x13fc27e800090cf 0x13fe3b6855a89fb 0x14ac2a5c5e70a95 0x21a60a284048a57) (w 0x13da435c7e1075d 0xf7c17f486d85d6 0xe7443380f085ff 0x21c6433839c90df)))) (q (q (q (w 0x21ce0b6817110b9 0x2052294c5f70a51 0x2052424c3df1092 0x12dc13348158722) (w 0x2d433e426784de 0x11d416181ba84df 0xb0e27584ef0406 0x20ca43ac24304d9)) (q (w 0x144c303483389a2 0x21de22a84e08a27 0x138a43cc0ad04f1 0x21f612c887b897a) (w 0x143e287855d0bfe 0x1b4a2aec0b50d05 0x21f22ffc6c707be 0x151243ec6070ac6))) (q (q (w 0x1344435487f8c1a 0xe443ee882a90d7 0xacc04f87c88fbb 0x20ee41d82568f93) (w 0x22061598135108d 0x131423a81730375 0xa8c12783650406 0x1d7c22381e9091e)) (q (w 0x137c271840109d6 0x17f42da86110be2 0x16b430685f70b7e 0x205441785a50b52) (w 0xf7c26984c90722 0x11d622a84e68377 0x20ac2ce85f70c06 0x169641183ae8b3b))))) (q (q (q (q (w 0x1ea22d4c4d104e2 0x181c3b045f1819e 0x16f62de85bf1047 0x1b1a417c1bb0f89) (w 0x20bc3ec488382fe 0xf1439b83290846 0xf1419c837309ea 0x10d4020831f077e)) (q (w 0x1e9c12c40218042 0xc14111874a905f 0x5fc154813903de 0x1c2c34381dd051a) (w 0xbac17d82f50d92 0x82c15f8177034e 0xa0441941ef8e92 0x1b8404d81ef0dee))) (q (q (w 0xcf41e087930e72 0x13d41eb83730672 0xca40c6882d09ee 0x8421a8041063e) (w 0x88e1e0873683df 0x7be01081ef0e9a 0xc1615781430619 0xcf61f882cf09dd)) (q (w 0x159a416c0cf04f1 0x130420e48338566 0x171c443c25b110b 0x180c2c285f70aca) (w 0x1f3c27145658c12 0x12b41ae84a89113 0xcdc19983c686bb 0xcde2ef84988667)))) (q (q (q (w 0x177e1e0828d0db9 0x222e007800b01b9 0xc4c18b82350ec9 0x223e23484ea911b) (w 0x2246002800301b9 0x902449c2770da9 0xc54189820903da 0x1fc63f885c68483)) (q (w 0x1d8c44ac7970739 0x22660248628912f 0xe441d688171129 0xadc15c81dc912b) (w 0x22761fa84f89137 0x3ba444c8890739 0xf2c33f489f90e2 0x228626988888797))) (q (q (w 0xf2e05680b50795 0xc5a450c0951141 0x10413d48a382ce 0xdd42434041807e) (w 0x11c423987ca914b 0x22a625f8430914f 0x174c24c85f70bc5 0x22ae0c6842e8bc7)) (q (w 0x11a422a85e3085d 0x175c21845e3881e 0x16b62d684c10b7e 0x226a2ebc3ff0f25) (w 0x22b618a831705ce 0x8bc0ee889b1061 0x16a2418c8ad046e 0x16a626683af0b5a)))))))) (q (q (q (q (q (q (q (w 0x171a2d6c7cf09c9 0x1f6c20d45c78bee 0x182e3ca860a8f9f 0xc4c18b823705d9) (w 0x17562f385d48f2b 0x175a2e7c87f0b9d 0x179c2e445df8bbe 0xc5c11a82ec8b93)) (q (w 0x8dc0ee45e78626 0xc4c18b82e105ce 0x21fe194843a8fb7 0x772454c8a9075d) (w 0x41414d48af85c2 0x22c61758276820b 0x23e8c2070fa1 0xafc189450b8a16))) (q (q (w 0x6b413d48b3853a 0x1bfc061868c916b 0x1c6038807a916f 0x9da17cc2f90fbd) (w 0x103c21747df841a 0x63415f82749173 0x160e2c285829177 0xeb2102c20504e9)) (q (w 0x134c1f8833d1006 0x134c271433d8992 0x22fe1c888a0917b 0xaf22e9c5f70ba5) (w 0xc5215ec1d303b2 0x225a102c2e7040a 0x144c27348978722 0x161429d45138b42)))) (q (q (q (w 0x16863fb875e8a77 0x192a3fbc3c10db9 0xafc27c48c18782 0x231625e826b1187) (w 0x1222463c3f10ebd 0xc7c19d448988a2 0x121622884848677 0x6ba19cc31f0671)) (q (w 0x5dc0d941af82ee 0x6c60bb81b08367 0x1192243c451090d 0x5d40c54465889e) (w 0x1f460ba87d08317 0x67a452c4511149 0xc6c197419f82de 0xcc618d8330865f))) (q (q (w 0x1daa0c3c16d030d 0x1ae4065476b8502 0x1d6626687588197 0x231a3dfc4cb0f7d) (w 0x132c3c048c78992 0x1a0611986808f03 0xf2a42fc28110bd 0x27c41943cb8176)) (q (w 0x179e0ae85e69067 0x1dca2f1c43d0bc5 0x132c40347738502 0x229e22488a6900f) (w 0x2462c4b11189 0x140400045098a12 0x628380008a03 0x20a01dc5170075))))) (q (q (q (q (w 0x153c0e840838a3e 0x145e2a881d08a0f 0xd120e8c55503a1 0x16441a2451f8b1a) (w 0xd162c983448a9f 0x13121e6c5b10799 0x17bc26245518bda 0x13162f984c48aab)) (q (w 0x20a01dc60d0075 0x18041e640838c1a 0x15463008550879b 0x14b22aac5f70aa9) (w 0x161429c452d8b7e 0x141e2fc85068a73 0x145a280c5fb0a01 0x17ec28f45178bf6))) (q (q (w 0x15062fa85408a3f 0x22c2c5f50b11 0x176c0e840018bb6 0x14262d9850883a3) (w 0x14722a7c5b30a9d 0x15e429f451d8af2 0xd361a680128a7f 0x4a18fc31f0025)) (q (w 0xd4400943498692 0x15e6361801286a3 0x4a2c4c7190025 0x1ca4009458d8e0a) (w 0x164e39380128b23 0x4a2d8c71d0025 0x192400945b38de2 0x176e39080128b7f)))) (q (q (q (w 0x4a2f6c6db0025 0x441aa40138c4e 0x2600483548023 0x15e2006c00d06a9) (w 0x1a8c2c443558d26 0x162634f858c8af3 0x164a2c6c6b90b21 0x1a9c2d845918d6a)) (q (w 0x16c634d85b28b27 0x176a2d9c63d0b7d 0x1a5c2f645bf8d52 0x4e30f80128bb7) (w 0x221a2f1c4c70bc5 0x5fc21045ed82fe 0x171c44282568bdf 0x138430486030a2a))) (q (q (w 0x17ce0bf844308aa 0x18542fac51904d5 0x17e617c82788bef 0x111c0f0835b0f95) (w 0x20a2fdc41d083e 0x1d8a041c24701fa 0x152425040fd8f02 0x8940248381038a)) (q (w 0x15262e4841c848f 0x95c300c4b90ac2 0x11540bf84430be6 0x187e17783148c1b) (w 0xc4c1168235115d 0x12f43064627862e 0x1e6418645f38be6 0x107425c84de8c1b)))))) (q (q (q (q (q (w 0x2022324c7690eea 0xe8a361c3950726 0x202c2b346db90ce 0x6440cb85ea8acf) (w 0x8d411681dc832f 0x1bc60578502846b 0xd12382c2bf061d 0x22e238cc37b06fa)) (q (w 0x9242f5471d832a 0x1c9e29785e88e43 0x1012394c7190811 0x92c13547998f3a) (w 0x9e2405c0af1013 0xf6c202486785d2 0x1c04178867c910b 0xba4175868e910f))) (q (q (w 0x1d9c1ce4887910e 0x16dc2da87ab0f0e 0x12d41354767880a 0x1eac3b7839d0986) (w 0x2cc07885270a4a 0x126e393849a915f 0x2400680110b11 0x23260c9826c8e4f)) (q (w 0x16e033805b00f9 0x1072029c05300e1 0x1bc2038c16d02e6 0x55430d46f1816e) (w 0x36c2c648cb82ca 0x233e059826a919b 0xad2468c4d310ed 0x115432442b58ae6)))) (q (q (q (w 0xb740e885768ae7 0x113426f42dd8522 0x235626b84e291a7 0xc6618e83190735) (w 0x234a134c1fb04d1 0x77c27348d3888e 0x117c191850c91af 0x236615088d48a1b)) (q (w 0x22e246dc0370861 0x3da0fec1fd03f2 0x1b0a46ec0470132 0xc641ce83a30646) (w 0xee01d852491bf 0xc4246dc03511b5 0x112427548e185d6 0xe341a148e3889a))) (q (q (w 0x239e00e81c091cb 0x71246bc1e111ad 0x1c9a295c0f70a56 0x16541c147278e22) (w 0x18d411f875691d3 0x136e26d84ec91d7 0x17aa2a6c4670a99 0x1d6c07a48ed855a)) (q (w 0x84c10e855691df 0x240068592843b 0xb7a2c9c73f0022 0x114c1c742df8aee) (w 0x12c4278438f88ce 0x14bc46e44f189e6 0x15de267871c89e7 0x139246ec76509f1))))) (q (q (q (q (w 0x13da478c41d0972 0x106a479c2370eca 0xdac21847f18fe2 0x133c207843f0e3a) (w 0xafc188471d832a 0x1e643af48f5853a 0x13d623b84f48f33 0xf9447bc4d3108d)) (q (w 0x1fe615787f891f3 0x1dc607a877104cd 0x23ee1f183db0b1d 0x1012291c5230a89) (w 0x14b407647b58f6a 0xdfc20440ed8ade 0x8dc11781dc86ff 0x23f60fa8464846f))) (q (q (w 0x23fe2bd876f04d5 0x1832480c4d509bd 0x6ba306c2ad08ba 0x6be21d8437041a) (w 0xe72481c29d09cd 0x241e20289058f5a 0x22e2484c7b30809 0x6dc24c490b88ce)) (q (w 0x24362f2841d1172 0x13aa2ecc52f0bb1 0x2446202890f8f3a 0xe72489c4d309d5) (w 0xe41974915812a 0x1bc40ce826c922f 0x24662ab85530a12 0xd961b283630859)))) (q (q (q (w 0x10e248cc4cf1231 0x7be274843703de 0x21b248dc2a909c1 0x134c24b491d88ee) (w 0xdcc19d491f88d2 0x1154269833686e7 0x12ec272433788d2 0x17243f186050742)) (q (w 0x139a1d0c41b0b96 0x1fc615484550fe2 0x2486202879b0759 0x22061f284d31101) (w 0x2036269880d0c1d 0x20ac15984bb108d 0x248e20285b70f56 0x1e1c1d6826309dd))) (q (q (w 0xe72131c4d10eda 0x17f42cc84e304a2 0x98e1c884d304c6 0x214a032c51d00c9) (w 0x13c2113c2270702 0x12ec49044ef88d2 0x1ddc273451d908e 0x24961eb84f88eef)) (q (w 0x225a493c2b9061d 0x4f433c49298186 0xc4c44682f10c42 0x24ae09886930d9e) (w 0x8621b80210871 0x1d7a496c13f0f5d 0xf14362492f8992 0x1f7e10787de9263))))))) (q (q (q (q (q (q (w 0x1aea499c4cd0ec5 0x24c431f89358516 0x24e61bb8484926f 0x12ae22983790955) (w 0x6c20d5c1ab1161 0x9e43ef803d807a 0x24ee175886d1162 0x16dc44d892b0809)) (q (w 0xe7443687ab0fbe 0xa0404d83910d7a 0x1b3c1de86bb0d8e 0x1afc498863f0d26) (w 0xed413c492b926e 0x1af41dac2eb09f2 0x18fc35d83c70502 0x1afc1ff892b1262))) (q (q (w 0x248c35d492b926e 0x18fc495865f028a 0x8d4425492b9262 0x207c202493d856e) (w 0x184c09d8908903f 0xafc174875f0cf2 0xdb443c811e9213 0xe4c1ad81010f96)) (q (w 0x1b041ce83a3072a 0x16dc3d585c10a76 0x7a40e88533080a 0x1b3426988470ef2) (w 0x145c2ba82db0d22 0x24443af89090406 0x24dc35f86cd0d22 0x7a420285b50f0e)))) (q (q (q (w 0x94415182b30ef2 0x24ac36984d3108e 0x18fc35d82810d7a 0x12d41ce41019262) (w 0x211c35d82510202 0x134c20285b70f56 0x10b2080c92b0da6 0x223a08fc3ab0b56)) (q (w 0x8d418b436d898e 0x16ac21846c182ca 0x21e626488968d9b 0x197c447c93d0bcd) (w 0x19e40a68621028a 0x24c431f81010276 0x24dc35f86cf0d26 0x13ec104889a8203))) (q (q (w 0x212c0aa82f10626 0x18fc49a86be9213 0x8d4187492b9262 0xf9433c423582ba) (w 0x24d617582e90da6 0xf9433c80d904f1 0x24d427c86d30bfe 0x18fc35d82810d7a)) (q (w 0x24ac08083d71262 0x17fe1e086c48203 0xeba080c1010d92 0x10f420e492b8eda) (w 0x4ac08a4935881e 0xe5c4904115824e 0x235c186412b87b2 0x66c39048d7855a))))) (q (q (q (q (w 0x1c86133826b1016 0x17ca49bc0bb075d 0x1b6c078493d8552 0x24fe04980f08db7) (w 0x134418e831b126d 0x250e3ea82589283 0x30c1f081351241 0x251e04f8258928b)) (q (w 0x13ea391c42d0e45 0x16ba27dc47d07f6 0x14542e645f58bea 0x1e842ad82589293) (w 0x2536140826a9297 0x3ea4a7c2430166 0xc224a8c15900be 0x4fc20248ff91fe))) (q (q (w 0x25561e2871692a7 0x15423dfc4d30f7d 0xb644a749578486 0x256e1ef87be92b3) (w 0xe7a4aec4d306d9 0x15442b4495f9286 0x258e154825692c3 0x191c18c87971281)) (q (w 0x1e5e3cf84f08633 0x1c6c37783c50631 0xb243c04319877a 0x5e40e746ef87be) (w 0xc6618c87168f3f 0x7224b2c3850959 0xf842024967831a 0x25ae0d381ca92d3)))) (q (q (q (w 0x72a4b6c1a704f5 0x26c3bd496f80ba 0x25ce104848692e3 0x1f2a3e1c2290f85) (w 0x1de24bac2d305ae 0x10c077497789a6 0x25ee269891092f3 0x142a3ffc14f0ffd)) (q (w 0x16ca4bec0910142 0x1954004800d0022 0x13443c1826a92ff 0x26063b6876f0176) (w 0x134c4c1c2b309c5 0x261e15884e2930b 0xac412b81e709cd 0xcc20f3c7750fa6))) (q (q (w 0x5c44b1498986c6 0xf14350496382da 0x26360d382769317 0x1e603d811100f1) (w 0x1e8203dc4550839 0x21c06e411189aa 0x1ef41d64087834a 0x263e02480f68f7b)) (q (w 0xc4a4c8c0bb04d9 0x844188499382b6 0x15ae2b584ec932b 0x265e26983df09d5) (w 0x1872038c45500e1 0xbac3f6461d8092 0x10e41ba83388fdb 0x1a5414589629333)))))) (q (q (q (q (q (w 0x266e09d896892c7 0x9e24b2c47d12c9 0x231c33a499d85d6 0xafc17582e90d6e) (w 0x5bc14089908ceb 0x11d2463c69502e2 0x11dc0f749918c12 0x17743d388c6933f)) (q (w 0x262c31d869502da 0x158c3f1839c918f 0x26c14688731343 0x24cc35548738d2a) (w 0x13e40d380ad07ae 0x1adc33a88b104f2 0x1db43c387a109a6 0x21cc348817302e2))) (q (q (w 0x1a641c8898b0c76 0x1a54154869d118e 0x168c2cc851504ba 0xe440b68171073a) (w 0x262c31d86950136 0x84414e831082e3 0x6fc30e863a82e7 0xc4c10880f902ca)) (q (w 0x20ac32e889b0622 0x17342e583b10fc6 0x69c348844300e2 0x5ac0b7827904ee) (w 0x12d434a816d0d5e 0x134434c82eb0356 0x133435584c90d6e 0x2474359407182e2)))) (q (q (q (w 0x1aac268869900e2 0x5c426486b7099a 0x258c1e2863a80e3 0x21dc30486a10a2a) (w 0x1a7425886950552 0x1adc4cf86b300e2 0x5c426686ab0992 0x5ae30488bc80e3)) (q (w 0x1c435283bd0d41 0x5b615484e680e3 0x134c3b0416f88aa 0x12bc1b8848882e3) (w 0x255432341bf8952 0x20a2e5c94106e3 0x134449b4083811e 0x18761408970811f))) (q (q (w 0x98a31dc1490ff1 0x884306426387be 0x191e26487bc8c1b 0x29e05380050155) (w 0x265a055c43f0aed 0x103c40e45778992 0x19d644c864a8cbb 0xa4404088db0bd5)) (q (w 0x6f412d825703f6 0xec428a881904da 0x65426782430a32 0x77c12b45eb80e2) (w 0xec428a85eb037a 0x6f20efc1950486 0x10fc0fe82030a46 0x148e0558195099e))))) (q (q (q (q (w 0x7c46d80810a11 0x1dbc12d841f04da 0x151c2a287d30ed2 0x103c13083190486) (w 0x65421f817f099e 0x5c12d45eb80e2 0xc64121851503be 0xe5426241df84c2)) (q (w 0x17ec00c850909aa 0xcc0ef85cd083e 0x155c2f581c1037a 0x10c438e82610632) (w 0x103c2678195087e 0x11240bf82430a46 0x1312291c0710156 0x1c41ad84d70d86))) (q (q (w 0x107c20e81e10a46 0x98418c81df0b9a 0x6f405584490e3a 0x10fc21881c10066) (w 0x2ae20784cf032a 0x77e12d8949083d 0x1d8a1adc2fb09f1 0x2222218c0f10efe)) (q (w 0x10ba2f5c4bd0986 0x115c20d45fb904e 0x2fc125826c8837 0x138c00f88ec8d23) (w 0x1dd43d5839d0736 0x1484051469580e2 0x1d0a051c07109fa 0x1a3a290c3e507c2)))) (q (q (q (w 0x1486290868507be 0x196a34cc79b0755 0x186234ec61b028e 0x1a7634e8135027a) (w 0x4a350c3810e69 0x18c400680090022 0x10043cd87628d4b 0x2fc06280a28d57)) (q (w 0xf5420646af8176 0xbc444e440d8716 0x1ade0d388b08d67 0x138a361c7690bd9) (w 0xf9c275471d855a 0xfa41d6477f89b2 0x162c198479b816a 0xf9c1f687ca8f7b))) (q (q (w 0x1c416147f980e2 0x207603888a68587 0x13f20cbc071032d 0x1c400044fd80e2) (w 0x140603885008003 0x140a285c0710a15 0x1c4284450380e2 0x155e03885568a13)) (q (w 0x154a2acc0710ab1 0x1c4283455380e2 0x145e03885168a0f 0x237a0e8c07103a1) (w 0x1c43e5482780e2 0x876038821c8f97 0x1bc216ec07105b9 0x1c448c46f180e2))))))))) (q (q (q (q (q (q (q (q (w 0x1c86038872090e7 0x25f243bc07112e9 0x12dc432407180e2 0x2266144810090cb) (w 0xe6a453c5090aad 0xb3c3af48c78646 0x26c41e48db87ca 0xefc328483d8516)) (q (w 0x13c423380210e76 0x236c41e84c70992 0xb3c09f83e510ca 0x1c41a242cf901a) (w 0x13f627e851a89e3 0xf7c3b3404d809a 0x20361ec89068a37 0x44004800d0b7d))) (q (q (w 0x93c051483d8e92 0x104404080370aa2 0xea43b1801f0216 0xe741cd84e309be) (w 0x18443d587751002 0x134c4bd85770c1e 0x13241ef839106e2 0x93e28583448147)) (q (w 0xc8c040803706c6 0xea43b18401003e 0x20043d9839d0736 0x183c30886130f56) (w 0xd8e26483df0722 0xc2418682c10439 0x236e0a4840490cb 0x10ba451c89b1145)))) (q (q (q (w 0x14643f4826d0982 0x190c1d986388983 0xece15f82eb05e2 0x11cc16b856b1031) (w 0x940e4456b8336 0x14040634025839a 0x10c605a8430818f 0x237e1ee83d90b1d)) (q (w 0x9aa476c2a7128d 0x90c26882810176 0xfc405a83ac9233 0xf0439949378992) (w 0x251e22880209283 0x251c3a4c9410e91 0x1d4c11e86ce9283 0x1bf41758754928f))) (q (q (w 0x163c2c2833092ab 0xacc22a83a092c7 0x6543fd825a8743 0x20623fdc24304fe) (w 0xf143994971832a 0x654059826692eb 0x1df6269877c92fb 0x17b4318823b0d9d)) (q (w 0x1dcc3e98769026e 0xa044a785690136 0x25d44bf80b3057e 0x1b9c1a5834f06a6) (w 0xbc434582eb0dfa 0xafc10883370eaa 0xcde22a89410e9e 0x18c626784c712a9))))) (q (q (q (q (w 0x13b43af83eb1039 0x12f412281e90646 0x197420e87550d16 0xbac174885d04be) (w 0x1bf43e987690f0e 0x7143fd85470a8a 0x1b9c146817f0136 0x8f435286cf0092)) (q (w 0x84419b8753047e 0x25d44bf82bf0e4a 0x18c41a5834f06a6 0xcde4a0874f081e) (w 0xcdc21e843f128d 0x3d219bc9410e9e 0x14bc07943eb826e 0x1dd420983128c63))) (q (q (w 0x15dc4bd860f0262 0x104e39f84d307be 0x197619b845109ed 0x95c16981e90a45) (w 0x1f4c263824312e2 0x10742a287e90ede 0x103c0bf85470ed2 0xf413c4545887e)) (q (w 0xcdc0ed803d84ee 0x15140de41db8846 0x76c37e819504fe 0x10fc10886e702fe) (w 0x76e32e87550d9e 0xf041de84131079 0xd4c1a7834b0e66 0x1d4c19b8469098e)))) (q (q (q (w 0x19743aa81db047a 0x76c4a0874e83b7 0xcde28587bc83b7 0xd2e13684c3011d) (w 0x4021a7c0bf0759 0x7c35743538bbe 0xf0419c44138736 0x3a4373465d8776)) (q (w 0x1b3e4ba86548d4b 0x19523dbc7b7060d 0x1a9638889750d4a 0x13f402541db83b6) (w 0xcb406288a88097 0x1ef60a7830a89fb 0x1f2a3fdc2fb1139 0x173c45c481d88da))) (q (q (w 0x1fac29145cf904a 0xac4151817f126a 0x1a2a291c4550be6 0xc440aa82bf119e) (w 0x213414e876f062e 0x115404d866f0ace 0x133c37382430f92 0x12a43a980210e9e)) (q (w 0x1954227845103b6 0x19be352874912ea 0xd943be81ff0f95 0xac4151842f06fa) (w 0x247c3f487870726 0x159c21e840f08d2 0x1d3c4268829107e 0x115439284450042)))))) (q (q (q (q (q (w 0x113c0ed84a90ea6 0x1144436875509a6 0x1b9c4ba86550136 0xd963a4866f0dfa) (w 0xd9438880e90d9d 0xa0437343658dce 0xef439f444586ca 0x134c41483910e66)) (q (w 0x21b43aa84550136 0x195422286fd0dce 0x76c254875312ea 0x1b3a0edc44f08a2) (w 0x76c38886e70516 0x171c48641db86ca 0x17f430186050fd2 0xf7c2004365881e))) (q (q (w 0x113e3da830c888b 0x114622c84570f95 0x1efc3c087830bed 0x115e26482c90176) (w 0x1166263880506d9 0x1ea2fbc17f04ad 0x154a03dc40f02fe 0x91412b46558de2)) (q (w 0xf8c23884ea848b 0x604192841e8cdf 0x154c0c98502883f 0x2c405c850a8d17) (w 0xcc018834a8d4b 0x145c2a1434b8176 0xba418a46cf833e 0x1bf625c842e8dcf)))) (q (q (q (w 0x140a388c46906da 0x67427e4725818a 0x20640db825689fb 0x160c28c8515060e) (w 0x1cce0508502836f 0x1cfe02280b901e5 0x142a026c0330099 0xcb41d74749818a)) (q (w 0x244a3a7c6a50a16 0x1d4e1f683a906d6 0x7123aac9890751 0xe40e041c58092) (w 0x5540b386868efb 0x19ec3d486ea8f03 0x1c4445d84ee8f6b 0x1fae00b88e689df))) (q (q (w 0x2096226844b0f41 0x85610f82150aa5 0x8540fc804b0381 0x7e61b885030aa6) (w 0x6f210ac2a30489 0x65e1b8819703f2 0x702019c0330ef9 0xcc1d78035005e)) (q (w 0xce0bb8276805f 0x13e201ac0430385 0x65421941f985d6 0x91605f8808843f) (w 0x772219c1db0ec9 0x76c17641dd83b6 0x1d960ed884a85db 0x226a126c1db0499))))) (q (q (q (q (w 0x76c3c2477d83b6 0x20260ed88ac8f0b 0x1f423cac1db0f29 0x76c17c47d183b6) (w 0x1f6e0ed87da85f3 0x17e22f3c1db0bcd 0x76c00445f983b6 0x189e0ed86268013)) (q (w 0x3241ec1db1119 0x76c008400d83b6 0x212e0ed88f28023 0x8da446c1db11b9) (w 0x76c418423783b6 0x8d60ed82349063 0x2422447c1db111d 0x76c360489b83b6))) (q (q (w 0x1f0e0ed87c28d83 0x31a0edc1db1145 0x176a063c3710102 0x35c13a489d8012) (w 0x228e162855684eb 0x16c215ac5070569 0x19c2283c0090022 0x61a454c71302aa)) (q (w 0x11542b984e703c6 0x119c45541878eea 0x22ae12a84e683c7 0x61a278c4f10739) (w 0x1dd422a85731156 0x19ac0af865a830f 0x3444e48ad8f02 0x8c4219489d8022)))) (q (q (q (w 0xc5245dc313062e 0x1f02467c4330f86 0xb843e147c182b6 0x237a46ec3170626) (w 0x103c20e48e78646 0x1b5404d864291e7 0x9dc09180869213 0x21e2fc81dd0536)) (q (w 0x95a033c0670059 0x26c3704123897a 0x48c27145f98c9e 0x18dc04f86408247) (w 0x11542104817902e 0x5dc445827a8843 0xadc15c88ce9117 0x8cc0ee42b79176))) (q (q (w 0x59c15b422b8456 0x233e0af867c856f 0xbce17b82f303b9 0x21a17bc231124d) (w 0xbac18882290462 0x31e05080c6810f 0x1b8436b8697056d 0xf3626a83cc921b)) (q (w 0xa96152818304ad 0x2b41e5888704f1 0x13542a8491f816a 0x141e0068506924f) (w 0x127a4a0c2e103b9 0x7fc0cf446d88da 0xf7c0718404833f 0x233e46786f6928f))))))) (q (q (q (q (q (q (w 0xbb213ac1a504e9 0x264c18b894f8462 0xb9e173894092ab 0x250604680990a15) (w 0x25d604880a1114d 0x25fe012818b0391 0x1df24c5c3850911 0x237440489938452)) (q (w 0x20ac15985ac932f 0x268e1e186e08b5b 0x7b40e3805d0db9 0x4a40f9806b0226) (w 0x34c2ed827705e6 0x266421d406b81ae 0x4a63fb86e08227 0x10421d41c787be))) (q (q (w 0xd6c33d41f38226 0x1b841f086eb1333 0x19ea4d2c3d70fee 0x26924d3c3e10be2) (w 0xa8434a41c7838e 0x211c23985b70102 0xe444bd84051242 0xbfc19684d30992)) (q (w 0x11ce1e286408103 0x1b8c36e8081029e 0xbfc19487b10db2 0x1ecc4a387628103) (w 0x1b8234ac4c91042 0x2060e387f70102 0x1ec24a3c99f0dd1 0x24cc1d586e30652)))) (q (q (q (w 0x2b405a87b48757 0x10142da876d0756 0x1f14320814f1353 0x71c04087f70dc2) (w 0xc544c988dc8103 0xfc433d878105d2 0x59c4cb41c787be 0x80c0f482b491bb)) (q (w 0x244c27184df0522 0x184c0f4c4d30ebe 0x237437086950c0e 0x4240e387c50c82) (w 0x268a0e3c6d70992 0x4d433d429187be 0xad605680cf1242 0xd8c09a87b31109))) (q (q (w 0xba4497867b0c26 0xad436c8279057e 0x205c14883c30dc2 0x132436b81c70cc2) (w 0x26a20e3c6970722 0x554320867b07c2 0x24344cb813102c6 0xad2148c6d70dd6)) (q (w 0x1adc4ce86e3099a 0x205c1e186e1134e 0x1bac36b82910cc2 0xe4434b8081038e) (w 0x134c15788888103 0xa460a7851a838f 0xaec0f881ed0391 0x225a15ac273052e))))) (q (q (q (q (w 0x13343fb86e107be 0xaec4d288968577 0x224c0d386e3099a 0x2b417e8261056a) (w 0x1ae092806a856b 0x1b84092c3df10f1 0x20415a42bb8fee 0xcf4035867a856b)) (q (w 0x1a5c13083911126 0x133444b406b815a 0x16d44a986e086c7 0x19ec1d5876d0fee) (w 0x1bac130889305f6 0x1ae056806b134a 0xd8a15dc0ad0575 0x69c37182bb134a))) (q (q (w 0x1ae056808100d6 0x2a40c4896f0db9 0xcf433d80cf05e6 0x2b434b82611126) (w 0x2a60358391010a 0x372067c3e10251 0x1ec4020831f014a 0x19ec06783630dc6)) (q (w 0x9841d2889305f6 0x1bac04280ad0d2e 0x2a603580810152 0x178c37481050455) (w 0x33e37182110d2e 0x1b8c056892506c5 0x22440e780cf0dd6 0x176c01180a50052)))) (q (q (q (w 0x6340d281a704e6 0xad403580850152 0x24ca014c081074a 0xa44239406b9042) (w 0xafc36e83c10dc2 0x216014808104f2 0x1b841f0890512a5 0xe443da86dd0782)) (q (w 0xa60408029010a 0x2662042c391038d 0x1b844d4899b07ae 0x1b7432083c10286) (w 0xe743d585b70f8a 0x198404286eb0722 0x12a2014c0810052 0xa7411e83110a9a))) (q (q (w 0x114c22a84e30dd2 0x1f8c41487870c0e 0x1b5c1ce84d30b32 0xd8a042c3910992) (w 0x9e41eb86e3015a 0x1bac17584f90d6e 0x20401486d7010a 0x1efc08581e88053)) (q (w 0x20843ba861309c6 0x225c3b189210b4e 0x206269839107be 0x21606183e10ec5) (w 0x2961f0813f1241 0x2a61ef86ef0ec5 0x33e06183f101f9 0x7ba07ec165061d)))))) (q (q (q (q (q (w 0x13f428541058906 0x42e2688759068a 0x44a0d2c50311bd 0x13444a2405580aa) (w 0x7a64a08344838f 0x16ba115c039066d 0x5e44b342738c62 0xcb40ce85a88523)) (q (w 0x2062648080856b 0xaee3b687e90215 0x1b321a5c34b01e9 0xd8e3a7832d033a) (w 0x62a1d5c13b1241 0x7340f581130006 0x1f3c1cd44738396 0x1f8c25c88228a37))) (q (q (w 0x153622a839b0a36 0x235c27e82bf0e41 0x1fa430386e309f2 0x267c2c185190eda) (w 0x1ba42d185990fc6 0x1bac18c854d0736 0x134449083d70102 0x53c142886f0132)) (q (w 0x1b8401486d50176 0x1f1432083910fee 0x134420783628b53 0x149c2d3834a86c7) (w 0x267c37481870ad2 0x150428183630dc6 0x16a419188df068a 0x21bc1ee808d0132)))) (q (q (q (w 0x53c142812b1242 0x134418c81b50722 0x1fdc37080810dd6 0x1b543e286410176) (w 0x1e9433d41878052 0x1d8c4cd83d70697 0x16643d5876d0b6e 0xeae1f083aa86c7)) (q (w 0x1d940aa89930625 0xd8c1ce881705e2 0x19041d5867b0d2e 0x61c36b43638722) (w 0x1b8404086eb06c6 0x1f1432080bb0fee 0xa601486d509a2 0x1f8c25c860709bd))) (q (q (w 0x117c191839b0a36 0x3cc00c839e8103 0x61e10d830a8033 0x9320f9c1a703e5) (w 0xd8e3be82b908fe 0xd2e1eb83e10695 0xe7e3f1860702d9 0x1cda2a0c0e90051)) (q (w 0x1e9c48c45a9878a 0x15423945e38ed6 0x44e0d3811280ab 0x5b2239c2f304f1) (w 0x1dd42cd82570832 0x90c13e82a90fa6 0xe0e0a883828c63 0x1c420284010b2e))))) (q (q (q (q (w 0x42c27e875907b2 0x13f605080910722 0x1d8c13683690455 0x1002115c391075e) (w 0x165e46f88371312 0x1d8a34ac4b1108d 0x17161ef88bd0b8a 0x1bca366c3c50e69)) (q (w 0x90c11546ef878a 0xcb4377872184fa 0xe7446f80910a06 0x1db43dd83af0ec6) (w 0x18242fe86030a32 0x11542a6816d064a 0x3841b880810d9a 0x2b42a6c3910052))) (q (q (w 0x180c06385048ebf 0xbfc16788bd006e 0x254a063c2a90722 0xf8449642cf87c2) (w 0x89e0a882268a0b 0xf1434189510c51 0x1eec1ce8089044e 0x1b3422a816d0c06)) (q (w 0x5b2366c0290722 0xb3c41c85b70eea 0xa42a686cd0186 0x97c42a80f08a9b) (w 0xaa406385c48d9b 0x17160bc8934818f 0x9da3d3c7d511d9 0x1dd40b742f985f2)))) (q (q (q (w 0x24439085690f7f 0xaa413e85670142 0x26c1f888968f9f 0x26c1c887c68fab) (w 0x134c3e3482389a6 0x221615988a08f8f 0x11ca3eac0b50fa9 0x1d2a17bc2e905ee)) (q (w 0xa7438248899046 0x8ac129841c8e0b 0x180c28c876d0b8e 0x24412186090bfa) (w 0x15a42d3822a84a7 0x139c12882550ae6 0x24422a824304a6 0x139c12a841c84a7))) (q (q (w 0x94c15d85fd0b86 0xe4404084550122 0xaee0ff82dc84a7 0x134c2bb848f1051) (w 0x11a405148938722 0x16dc44984009143 0xe742cc87ab0f0e 0xbdc37f48938722)) (q (w 0x22a433880ad0176 0x1a341ef8985112e 0x1f8c30386b50eae 0xbde1c8809b073a) (w 0x1022449c3df1125 0x11d2454c14d0702 0x984443830f053a 0x2464382876a88eb)))))))) (q (q (q (q (q (q (q (w 0x8ec0ae84750e02 0x224c34788a90c6a 0x16dc303899b05ee 0x1eac3f185190a2a) (w 0x26c1c8839d0b46 0x9f43d3882a85ef 0x1e244ad44758486 0x161c2cb4635917a)) (q (w 0x1c8406285010a06 0x169c2db85d109fa 0xe4431880810ad2 0x9f42b380a10122) (w 0x1efc2db44fd8552 0x10022cbc3e112a6 0x56c37347058eaa 0xe743d684008dcf))) (q (q (w 0xf8406186aa8e43 0x100423384aa8d57 0x134c1ef857709be 0x158c3f1882a8957) (w 0x1e9e1c484ae8eab 0x168c08c85190eb9 0xe441ce889710de 0x1c1a3aec0b50136)) (q (w 0xf043c987ad81d2 0x1d8a3dfc02907fe 0x3c2476c56f1042 0xf0438349058272) (w 0x133426886f8921b 0x13543d584f0925b 0x1ebc42385b70656 0x30605282cf0182)))) (q (q (q (w 0x17c434183e1027e 0x1cbc26680c70e6e 0xe441d283c703e6 0x13c6154837104c2) (w 0x22e2063c4c9018d 0x119c0c689330b56 0x13dc13b80ad07ae 0x133417d87a909f2)) (q (w 0x1ffc1f080c08b57 0x194426685ab0c72 0xf140638659133e 0xe443c9808109e2) (w 0xa4154837104c2 0x1a0c2f887368183 0x1cb43258597018e 0x30413080290e6a))) (q (q (w 0x9dc0d3865089e3 0x18e432c82fb0b56 0x1e4c32b8597018e 0x98401484f1078a) (w 0xf1438340c18182 0x1efc06080c78c8a 0xbd617a87d08183 0x15dc414838f0801)) (q (w 0x13c61c884d307be 0x16ac44b83e10cfd 0x13341308715123e 0x13c43b087128b57) (w 0x16643c385ab09a6 0x1f8c30387ab0b6e 0x13c61c8870b073a 0x25ac0e682f50e29))))) (q (q (q (q (w 0x9dc233833f0aee 0x69c0f980210f62 0x16643c384f10e1a 0x26c2a0870b073a) (w 0xa41c883a50182 0x1d7c2a640c18f7e 0x192c17ac4fd0916 0xc64014872d0de6)) (q (w 0x4442fe44f1925a 0x24405084e70216 0x159c22a85a70ba2 0x13f4318840f0102) (w 0x190c328827d0486 0x24b427883c50c9e 0xa415483190722 0x192c26882f48217))) (q (q (w 0xc64014872d0de6 0x162c46f87048223 0x1f3c062850b0a06 0x169c2db80910142) (w 0x13f431880810ace 0x193c32184d104fa 0x42c2118111078a 0xa415483190722)) (q (w 0x3043df802901d2 0xaea063c0c70103 0x21f448c826d0562 0x168c3f183df0a32) (w 0x2ec3ae839d112e 0x90c063809b10b6 0x204376870b09a2 0x1efc01483910182)))) (q (q (q (w 0x3064c987648103 0x22ea063c20f0499 0x3e43f6410b8efa 0x267c38040f9933a) (w 0x1df418b41118df2 0x58c08542f582c6 0x13c615985128217 0x1a8c08544fd9056)) (q (w 0x41425384fd0cce 0x119c0518737133e 0xe441e2872f0042 0x18e41c086aa8a27) (w 0x22ec0b281550c2e 0x115427e86370efa 0x414321865709a2 0x28c32c86b7133e))) (q (q (w 0x18f4328802108ce 0x20c2289c3910a26 0x199c126816303aa 0x756051888108ce) (w 0x1a0c0ea80f90e6d 0x3e611e83c50dce 0x17f42da860f0955 0x75626987a10aa2)) (q (w 0x199c0b18363062d 0xf840618897013e 0x75439b87cd0d06 0x8f407c86f30486) (w 0x144c20784cd0722 0xc5207cc3c50d46 0x42e08582ef0452 0x199c0b188a10e6e)))))) (q (q (q (q (q (w 0x3e439a84a709fa 0x144c1c883c50d46 0x9341a0868081f3 0x205c44b41d5895a) (w 0x9e41eb877d015a 0x1fb417581f9010e 0x13541a2424d874a 0x169c038850d0aa2)) (q (w 0x24cc44b82b50656 0xf8406182bf023e 0x1d941b186390622 0x103c26683710722) (w 0x90c05186590c7a 0x97414888b8823f 0x168c2cc85150fd2 0x205c31b839d0566))) (q (q (w 0x9343218243023e 0x119c051865908fe 0x13341c8823d03aa 0x3e4325863d0a26) (w 0x28e04080290f26 0x7e443681a11271 0x24e427c411f9162 0x8c4114843309ee)) (q (w 0x94c49385a68523 0xf840618933112e 0x90c14887650c72 0xc9431b811f0c86) (w 0x228428d84fd0cb2 0x18f4051865708aa 0x108c266840f01f2 0xe441b887930a26)))) (q (q (q (w 0x31a051c0810052 0x59c0ed831503a6 0x5d40bb81c8818f 0x94e012818a81f3) (w 0x7fc08c82b105b9 0x18743b5876304da 0x90c05d82811232 0x1454297851909a2)) (q (w 0xa462cc876d0b46 0x1f7c15ac3870911 0x16b422984a9095e 0x24ca289c4e909a6) (w 0x1cdc48f81f907ae 0x1bcc0f9872f0a26 0x166428a876d0ed6 0x199c41582b30b46))) (q (q (w 0xe441d2872d018e 0x31e11e80f905fa 0x69c3d8833f0399 0x1a1c098885e8a27) (w 0x146e3be8765062e 0x16b44af84111295 0xa0428d866b0566 0x134c28986f70486)) (q (w 0x267c23d874d0992 0x8f407c809b0722 0x176407744118782 0x10c0c680b51172) (w 0x73c0e481310f02 0x7dc0fa866b0fb6 0x12bc22984650b5a 0x134c2448347070a))))) (q (q (q (q (w 0x3e404d839109d2 0x1d142668467047a 0x11ec126874c88f7 0x133407c80e10fbe) (w 0x8f40ea84110e8a 0x4c418b447b8782 0x252c292829d0c3a 0x90c04d83910f42)) (q (w 0xa441ce451b8502 0x1bdc28d84d30a83 0x1d14266840f08f6 0x31c1e081d50822) (w 0x20417e8391047a 0x31e01480a30136 0x199c442811f0e6d 0x1cd2208c6a311ba))) (q (q (w 0x7cc208447b9046 0x199a208c391074a 0x1cdc14882b71056 0x1a8c20886f308f6) (w 0xbf401483910e5a 0x104606380a30102 0x1f5433588ad132d 0x1aa41c884c9110a)) (q (w 0x47e35b811e88f7 0x150223dc47b0e9a 0xf0423d86f71112 0xbf41c880c70822) (w 0xa4051809b0102 0x12bc47e81c8818f 0x10bc1a38385031a 0x9343a88489081e)))) (q (q (q (w 0x1f7c233823d01f2 0x10c3cf825c849b 0x4c404380ef053a 0x13343a887ed123e) (w 0xe94289824d096e 0x145429780e105fa 0xe742cc87e90b46 0x75407c83910136)) (q (w 0x7d42574087847a 0x940e6818b0682 0x103c217818d0392 0x119c0438111099a) (w 0x12ac14883c703aa 0x20417e83a5047a 0x1e1c3f483ff01c2 0x181c3d585b70b32))) (q (q (w 0x26c063839d0fc6 0x21e01483910146 0x13a417e84c905ed 0x115441f82f683ab) (w 0x75404d82fd0eae 0x19f44478662849b 0x22a44cd84fd0c4a 0xa4441c869b0dfe)) (q (w 0x21c0ea824d023e 0x31c1ce87ab0b6e 0xa41c880a30136 0x1bca040c08105fa) (w 0x28e37b80878782 0x93a063c1630215 0x1d82085c32d0656 0x756269895d0f12))))))) (q (q (q (q (q (q (w 0x21aa126c5f50ec5 0x228a148c19d065a 0xf8449442c18582 0x104603081ce85ef) (w 0x241223dc3c50e5d 0xfec28344ab816a 0x253c18944b787ee 0x146e0aa87650a0f)) (q (w 0x141e0af8507062d 0xeb22a0c7e90155 0x314148454d8fc2 0xeb405684ee8523) (w 0x13243b687e90f0e 0x170c1d8854089df 0x103c0bf841d0b9a 0xa7431345418486))) (q (q (w 0x132416c80ce8b57 0x14460a68510819f 0x4022e1c14d131d 0x9cc3b145d9851a) (w 0xfc416c824c84e7 0x14542e485ec849b 0xe7416cc5a30b3e 0x17d628a825e8bdb)) (q (w 0x932318c9310c7d 0x64c2a6424d8186 0x90c12646ab818a 0x100424984ea8dcf) (w 0x1db441085b50c26 0x184e2db84008927 0x152c2ea841f0155 0x103c2b4856d0ed2)))) (q (q (q (w 0x121220fc24302fe 0xf3c14d47058412 0x2400685788537 0x2d446743cf8022) (w 0x255c37247518176 0x1d7e17480328ebb 0x97a3c0c1a112fd 0x107c4b8479f90aa)) (q (w 0x1efe21f88f28f43 0xb62035c06b0add 0x169c017456f8886 0x11407a402f8a8e) (w 0x1f463c388e28f9f 0x95a3eac46b1039 0x13243bf47e182f6 0x1a4626886908eff))) (q (q (w 0x1e6a122c4d10489 0xa1c4be479b872e 0x20862678970903b 0xcda025c3710095) (w 0x133c10f43378636 0x1ee21e807a843f 0x20c2337c4c70cdd 0x9fc291482382ce)) (q (w 0x151613f85448a47 0x258a2b5c4cb0ad5 0x56c4aa48398636 0x1146223845090b7) (w 0x932085c31b0215 0x1324373424d89a2 0x107e13f841e8dcf 0xe82224c4490fa9))))) (q (q (q (q (w 0xe5c40643a1813e 0xa161428456872f 0x219222bc43f0b9d 0x131c38845cf8506) (w 0x1f56130891e8e23 0x15322a0c43f0a81 0x1344355454d89a2 0x2ae0bf80aa8d57)) (q (w 0x1d3a1b2c44106c9 0x238c161474f899a 0x8ae2e5822a8587 0x20822e5c2891279) (w 0x10fc20f480d84fe 0x2a626480a8883f 0xeaa3eac4e90fa9 0x9fc05543ab816a))) (q (q (w 0x8ae268822a8157 0x2032410c43d0101 0x152c0554865857e 0x11a419b40ab8fd2) (w 0x50c078446f88de 0x21f60be825a8a97 0x1b7242bc8570c95 0x1632442c667013e)) (q (w 0x69c17c488981ae 0x1b0e3e986c285f3 0x2022450c75b01e1 0x5dc13d48a382ca) (w 0x233e1b583369173 0x1ec2239c8b908e5 0x62a089c113007e 0x23760e4802503ea)))) (q (q (q (w 0x7720e8c1d105bd 0xc7c3d84207840e 0xbcc0c4896a85bf 0xb7e06b80d305be) (w 0x155a179c1f103b9 0x222a14fc29f0556 0x2e43e742ab8ebe 0x1d7e2218734863f)) (q (w 0xd3a137c0bb04dd 0x63c40c434f8732 0x31446442d785ae 0x1ede3db85f68f9f) (w 0x1f4c3b6878304b1 0x222e07885270a4a 0xe04112849b0a21 0x144613f81008937))) (q (q (w 0x232606180bb0c71 0xec428a87eb0b71 0x5fc2a087bf0b9a 0x15060ca8243087e) (w 0x1efe2ec88990c89 0x1fae38082810cb1 0x222a471c99f0d59 0x20bc48c488b816a)) (q (w 0xd61088034905f 0xc2a479c48509ed 0x185a109c2cd0426 0xea20a3c637028e) (w 0x13ba166c31b063a 0xb0218ec36d0976 0x88618683090442 0x1a92027c04f01f5)))))) (q (q (q (q (q (w 0xd3c3a444ef808e 0xcac3c742cd859a 0xdc41c446b88d6 0x1dfa1d4c3a9075a) (w 0xb140c3474988d2 0x61e2a78221053e 0x140a14fc0bf0e49 0x2ec49f42c58062)) (q (w 0xc763c3831c8e4b 0x223bfc0d31111 0x7121c2c3850712 0x144432041c5844a) (w 0x190a3c7c101050e 0x20e60808283051e 0x1c3a444c77d0621 0x3c247ec6e51236))) (q (q (w 0x17f208cc119023a 0x364433411d8fa2 0x241604d80f08fa3 0x51448fc2b3108d) (w 0x68411e8888924f 0x1a2e0c7868a9113 0x1262468c78911a1 0xce2494c4550886)) (q (w 0x9ec23c83b70082 0x2562020c4390876 0x250c415427b8996 0xfd444d4339813e) (w 0xfae02483ea87eb 0x3c249cc1311175 0x101a00bc0f5002e 0x14942da80f500ee)))) (q (q (q (w 0x3d203bc0bb1302 0x202c1338017058a 0xdfc2e085190a5e 0x156403b83dd068a) (w 0xab415082190aa6 0x134409583090616 0xc412740778176 0xf7400b80f506fe)) (q (w 0x14a43d9880b04ce 0x15fc2c0876f1302 0x134409580770af6 0x8e403e40178176) (w 0xac43f04077871a 0x3d60b1883080fb 0x59c095c77d0625 0x8e6121882e8433))) (q (q (w 0x10ea127c39110dd 0xb16353833502ee 0x15e207cc23d01f1 0x1c005837f878a) (w 0x1cca203c63d001e 0xb4c26d45298122 0x10bc48b842c89b7 0x10be25c8548885b)) (q (w 0x90c2ad80ab0ac1 0x26c1c885ec8157 0xb162a086ad058a 0xe4405d814d113d) (w 0x18435380130136 0x1a4c0e583bd0086 0x2c003800f058a 0x11542ed817702ea))))) (q (q (q (q (w 0x1a8c0058007001e 0xf9409d89768027 0x115406c86b90cee 0x16c445c82ab1162) (w 0x2c003800f0026 0x176a009c0e102ee 0x1c009858901d2 0x18f2009c00f0016)) (q (w 0x2043494175878a 0x1a5a0e5c6b1051e 0xaac2d842c58bb2 0x1a7c16280290502) (w 0x3c1de86a70396 0x384358800b000e 0x4e35181750026 0x1a4c21d833f0fcd))) (q (q (w 0x4c21e84430d5a 0x23a009c1770d46 0xf04354417589fe 0x1c00785790026) (w 0xab416040138016 0xd441de83ce82ef 0x72e0098349069a 0xb1604680990a11)) (q (w 0x121a27fc45109bd 0x121e21d8437041a 0x14642ea86150e21 0x90c4a645498ada) (w 0xe7422a856e8ac3 0x16cc1c8809b051a 0xd340e58593078a 0x15be00983510692)))) (q (q (w 0xe74414842f0b3d 0xd442b783ce885f 0x15be0098349069a 0x16c414e89390c39) (w 0x14bc303811f09ce 0x134c2d187e30b1a 0x3a4414839d0e4e 0x11541e285b30136)) (w 0x15bc1aa83cf0916 0xd440e585930722 0x176c009834d0692 0x397))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,1335409),(11,144295842228659863863643006526055090692113),(12,841883854546949854386505023493),(16,15973802081),(18,96768366002309),(20,761166618121920564),(23,8437774580403647658882075254358023),(25,12752183459),(26,89467041415934979422363686),(29,84929621543246900267909127),(30,1035932380182200488),(32,1085494517212569766),(37,885524789128048197636),(38,21460868448531279285133316),(39,5903647236803349586055),(41,62871559003799854343397511),(42,8523359642336575668377),(45,62871559003799854209179781),(50,15089778950056423038980),(51,59243416400319521383055493),(53,1400676115270000662),(56,1842008535035191302),(59,72845197002109745213046920),(60,62870636581021727692275848),(61,1603343596663513129),(62,11363446580124630491177),(64,92915846938711),(65,124824616379946375282081811),(66,12618104424505515892767),(67,15100985398),(71,12617964804669589348377),(81,12214599734),(82,35666890738840112227147798),(83,10470228117),(84,38386973832963681417617430),(85,11400551738554248929284),(96,7121294485701065433245),(99,9408708765239559299225),(101,9371635123209427206198),(103,572004985190408223),(104,1085473624411127944),(116,4362510361),(118,93996048654502607250948104),(122,8892199938872273248409),(124,132504104542371),(126,7121298999746992775313),(128,11274756136),(130,17114652847),(133,262474421489161483201370275844),(136,1085467574210969654),(137,8523359642337515217047),(138,67405731727066671241920652),(140,84628312538155611974737940),(142,1715941284936245342),(143,1148549859328319657),(145,14020912637693596704804),(146,572010484828651540),(148,786484),(149,7121298992049471881373),(151,77076142159802075190575246),(163,5756068777312087449624),(181,28992069692),(182,208914457567285),(183,208914793111605),(184,25502408817),(185,106115623264305),(186,11400479695804758941721),(187,14905446628856175239223),(195,3568273057008844520987282489614879135558271005),(197,11544076420),(203,27038962371691805735869221986840817531787568791556),(207,10847144917140509089798),(210,2150175607069896720337864199553028),(213,1148544911525994671),(215,1040440377788924038),(216,1035923583082487942),(217,1035927981531652230),(219,71946858757142748189193566066825379881),(221,4685932415216370892853),(223,9372031486712457068718),(226,732894659248524227467590967313),(227,3579060208550902226973),(229,80273342496881),(232,311992928758686608703401328670),(234,69826572509278),(237,8301904124666082246813),(238,102266259734690),(239,257521149362949080337843781652),(241,108207679151342560238952546),(243,1878031834496253997),(244,262470492037476332790977044486),(247,17114710247),(249,1040449175090028713),(252,140202632290487),(254,13208400238713585934383),(258,869295345141809302),(259,860289795288826018),(265,96718751334929821461717024),(266,1387141124581662756),(268,8301904132362663641245),(270,14905446628855839596585),(271,108202919607636518030991401),(272,8194885795656482901274490455908384),(273,17047494782),(275,4169450606599229415441),(277,56830784619348349801546431463096991748),(282,58337681405932862709162129),(283,1085473625552068770),(284,215420307399721715249061240852),(288,72544367589844176610787472),(290,11437373172956122243091),(291,2292179711696774630600197338767377),(294,4685864838679824318495),(295,3209985687998458675220),(297,792728103759954085),(305,4685909891718662512693),(307,11437260579666835849238),(308,767558489734897463724165423142),(311,819741999438700567),(313,292182262238096372811765547016),(314,855784545857036423),(317,11437553313092724842521),(322,4685896380920317272089),(328,31133049957871486172020743),(330,1270082716897075218),(333,1004423126179086523),(335,14647106643980540108804),(338,11363487114170745634861),(341,963876435411624088),(346,76775681952659250477670574),(347,9408852893622244491421),(349,311992928795602618697113722910),(350,12685009052),(352,14905446628856175190060),(353,63473212966842433723142138420552802348),(354,1823994134646661126),(358,1012738319646873103254794985476),(359,1585320400987365407),(363,767561212105392368128467787817),(364,103064911087272209536065556),(366,311992928795602618697247981598),(367,571986031110001813932322513032),(371,869299743725289634),(374,869299742987010207),(377,851282595832701090),(378,7121235941654688669849),(379,4353868498391756169236),(380,9408879909722651959458),(383,572010484829044801),(386,11806208971939439157273),(396,1491011),(398,1022593785491953435013056020567),(399,84628017358716988960219143),(407,1468220762757849094),(408,1468229558850871302),(409,1040454673118060696),(411,3763487110841554223108),(412,3025536274855891451933),(413,1035945575865442438),(414,4685864852974146412566),(418,15053020595190753755202),(421,9408708725652643831860),(423,12618104422856248451091),(425,15100870713),(429,140202632208543),(430,132507124736176),(433,77077913200374781635215517),(434,115154538258862062625939497),(438,14093884496544566927454),(440,548888),(441,1035950524204638342),(447,84122438516868),(449,831929559901757939104627564577),(450,1085487370991116421),(455,132498601123921),(459,436899197472735252),(463,187473980825653),(464,4169432588900238794781),(468,56826890406612503869041826583324246092),(469,4353868498393568108569),(472,3547433),(473,6288178384889771512600837054963736),(474,140202162528439),(485,7084117225690567483415),(486,1878052727767580698),(501,84626873593024926529536017),(506,9408852893621774704797),(508,140202162528415),(515,1335320),(518,8892344075503711551645),(520,905320293467455633),(521,6896234691593818120354094314086421),(525,13134590744420275560516),(527,1400676112652476457),(528,1603343596730744868),(534,7261909810680282510471119617310798),(535,486445939863879700),(536,292182262238096376660660264980),(537,1148524020670759074),(546,1585336894333050960),(548,279808000370424893023302664236),(551,29319919406307579768733728),(552,34156176199688194714189870),(555,292187098531670657082077814822),(556,314473646385412919117069566022),(562,15906472108),(565,108203214796074646000820303),(566,111225344837137533896097839),(567,38387564236863727164506116),(569,100616857968790),(570,369330907263705117),(573,15436292198),(578,1080995317645164718),(579,1144046262251274438),(580,1144045712428351662),(584,63474551769297054193658676232479154225),(585,849265254846080673927710646366),(587,4501514521223411597392),(589,18777576772944822524385603081306554385),(595,16107765869),(597,84628017399257631876653076),(603,9408843892471176093750),(608,71952842199211978329579463414175285270),(610,15938536383717355175986),(621,14093884494345341984823),(631,123615875086324775648419849),(632,187473980727325),(633,15975132591953740505093),(634,140203907670238),(637,1148550410023714975),(638,59379131260957),(639,940871306263756782623368101934),(640,1769950938648330244),(641,1787965337157812228),(642,35666890738840112562970655),(643,8301904131262816469151),(644,1823994134176776196),(645,1842008532686258180),(646,27985248333),(647,1878034033720860692),(648,92362802389045),(649,1040442027123540137),(650,3547445),(651,1769972931565568044),(652,3547447),(653,7121289982101438062749),(654,35666890770368058062274582),(655,14499618272979467206722),(656,1144031963700273247),(657,508963386433118249),(660,1787965339506745350),(661,2109509262572796317218077564633096),(662,3514649),(663,3547417),(666,2892061),(667,3514653),(668,3547421),(669,3547423),(671,3350817),(672,3984960621472899309609),(674,10957937993564689965097),(676,93998668456996079970009126),(677,84627205701971148200394772),(678,232759024547746369773009944598),(679,14942340130748496445506),(680,15385134061506068627506),(681,1783483730447679532),(682,15532708014095745040434),(683,1819512527466643500),(684,1842030525603495980),(686,900806792731369495),(687,1085473625686122641),(688,93696104730988573517619222),(690,115154169283418501283086356),(691,32989107363860),(693,38387896242220013063675951),(696,12545173109597607895060),(697,229255758544932),(699,1720444884026662999),(700,109960961769604),(705,3547457),(706,3252551),(708,864771401797632064),(711,14610298737421724516418),(712,1080944183911415920),(713,981902380337037398),(715,4169401057655331921951),(717,27984953404),(718,508951841896570909),(720,38387896309802597393875004),(722,11474406286437630132246),(724,17046904958),(725,7121267460254876180541),(726,549498533670461469),(729,684627416702812184),(732,11363446580124630458388),(734,23690428529),(735,1008886589873487968),(737,84628386293598462681448465),(738,1603372184637374567),(739,3449189),(740,3481957),(741,62126769479721),(743,1000352269719158943043713048608),(745,3449191),(746,3481959),(747,1843224),(748,92362802372633),(749,80273342496820),(750,1387138925356941337),(751,15099961385),(753,3210012724991399206937),(754,3481969),(755,869298093048455313),(757,4026949652),(759,13134568226420125245481),(760,140200014766233),(761,508939747000229929),(762,15975150614599996571668),(763,11363464596172608782377),(764,123155503644693),(765,59489240650539215899052608955766726694),(767,15100870696),(768,1391679912071200804),(773,3137877),(774,508942495779233824),(777,228704928907344),(782,10330568524685056933913),(783,1148524019664150688),(787,7121289989798019465361),(792,11274616856),(794,4685909891719199424567),(797,4501442438887274643485),(803,115465033918161135642271766),(804,229255423000612),(810,2150098843603716468584700197396484),(814,123708884181126),(823,14093884496543895789647),(826,900803498021822473),(832,1085498363691212936),(837,2150098843603716459575852614696964),(840,11437373169657520111635),(842,535981688279760928),(844,1589822351347335190),(846,711654512695975969),(848,1080973868241920017),(850,15089828501747556081668),(853,232759024547746369773009969159),(855,215421516141055859897210675204),(857,140202833617055),(859,1148544911525994665),(864,7121289991447286882449),(865,126034501659950163855482900),(870,148569731631237256790002548756),(871,262474118076930293647676858374),(877,2509009413197495713812),(883,4685864838679824343071),(887,12215066678),(888,14647012062339038109700),(894,108203399286036679835312166),(898,1080995317645164721),(908,123314603042287727034376258),(910,208915397091373),(912,436900846405025812),(913,886434585716887172540965371971),(914,693272718202672635502240440345),(916,1010265461698437987236273733664),(927,84628017358716988490416135),(932,14093884491596093415511),(935,8296352310013454361379438493581316),(936,58337386136381010359820311),(937,115465033918165533218979919),(938,169880049852445),(940,12618036870511105556559),(941,2892057),(942,126035018231862663072858167),(943,131954817966121),(944,25502367857),(945,1540295950055694358),(946,869291495978688669),(947,4685909895567288565780),(948,3416421),(949,1387141674270367769),(950,3383639),(951,3383607),(952,153521491862174761383691993096),(953,35665599322623819349434390),(954,3416445),(955,486442091439161376),(956,549498534677430304),(957,84628017358724685541613588),(958,869298643609600157),(959,9371770235597569949822),(960,824255500577505449),(961,1540282755446104086),(962,132507124760780),(963,3383679),(964,3137917),(965,14056991008397483294782),(966,93089501971846011145134105),(967,92369177747511),(968,1253472),(969,786456),(970,8892199941621052342431),(971,38387453493361538668937248),(972,4686004472810878517280),(973,12618104421206980812825),(974,3137889),(975,10367340416192292880404),(976,292185285142968258385817280553),(977,3121461),(978,140202632290463),(979,1085497266327330992),(980,140200014766230),(981,3416405),(982,109964048113689),(983,35666890770368059538980896),(984,127006882062505),(985,3514721),(986,824241203637026846),(987,160950945671164982053787009065),(988,15384836788193312669716),(989,3449173),(990,96717644530288698027540505),(991,864783497632882741),(992,869283249036443676),(993,869296994543542434),(994,1253428),(995,69826572337172),(996,30789882757149),(997,262470492037476332793191841836),(998,1148524019664019609),(999,767558490878600102642631122951),(1000,118210453495967),(1001,3416373),(1002,9408663684156731105303),(1003,24785488311524642127118356),(1004,1253462),(1005,8892199941622461644960),(1006,3579060207451256389661),(1007,16040517807),(1009,3514709),(1010,1085473624411111560),(1011,11342733448),(1012,3383655),(1013,9371765728147973546037),(1014,9408924951217222000800),(1015,4501257784704677158937),(1016,4169432588900238893109),(1017,20737638460),(1018,11843079942089057124372),(1019,1843252),(1020,2576128491667288936085707345477676),(1021,140202833535135),(1022,11363568181163262910484),(1023,711652310518341665),(1024,3449175),(1025,3137879),(1026,14130737436900431904838),(1027,314473645684251975838515740710),(1028,7121267467951591915677),(1030,11437445230550093045801),(1031,23690428476),(1032,549492486222348320),(1033,105564390883353),(1034,1540300898059345990),(1035,10470227989),(1036,93696104730989123407880230),(1037,93696104744503220824875046),(1038,93695551328666361425813529),(1039,38387896309796550079922208),(1040,761170466546966615),(1041,8892344059559316570269),(1042,1860051524471373874),(1043,12544263394565292081156),(1044,67077457723412),(1045,186922480082973),(1046,104465886863513),(1048,8892199938872273272989),(1049,67073967824925),(1050,29319919406308679548862496),(1051,1540282755446259767),(1052,819747501359243321),(1053,160950945671164982053786910752),(1054,9408708775684919787665),(1055,7986839572),(1056,208930026782740),(1057,20737130516),(1058,22817726484),(1059,549492487161872416),(1060,4685909891720340357152),(1061,9408924975956904779938),(1062,27649736724),(1063,7248175124),(1064,869299194304913565),(1065,34156139369260888378179616),(1066,2531609),(1067,109961633005589),(1068,100059920670745),(1069,7121289982101438062745),(1070,11363446580124630417433),(1071,4685720721840937361433),(1072,900799097895395409),(1073,864776896871931929),(1074,11437841569857290018857),(1075,106115154305174),(1076,1585320401456832537),(1077,215426352397754669868924583958),(1078,140203706032311),(1079,3025518247261363159060),(1080,18858262548),(1081,28317776302989068642133190450579977017154502541316),(1082,93696104703966975753502742),(1083,2576128490155799620174094440783916),(1084,572008835561209876),(1085,25501859891),(1086,93089354384380972715114501),(1087,15503507527),(1088,572010482547023901),(1089,963862685005815845),(1090,13423050773),(1091,869299739899117598),(1092,596745436616936698020436918429),(1093,1906761922446046244282941676134420),(1094,1148539963723579554),(1095,869283799195951249),(1096,963857191877664901),(1097,572019281593294868),(1098,5755915627436295004182),(1099,531476438914875412),(1100,92363339276341),(1101,9408839382822892593309),(1102,119860593524788),(1104,13023653535211940134932),(1105,7121267467951591891089),(1106,1144046262788087982),(1107,262463237744553761983627837444),(1108,1585329197751148561),(1109,1711427235585761301),(1110,869283245211238428),(1111,18740416487078581449728020),(1112,140200686051494),(1113,106113610014781),(1114,127005875159175),(1115,8855256897381701705751),(1117,9408708775685389566112),(1118,25502408764),(1119,572004985458630681),(1120,15100739608),(1121,17114579007),(1122,93701159859478093910958102),(1123,22817685581),(1124,711652309847171095),(1125,869283249304879120),(1126,76774722469722402436710526),(1127,4095636590559383044100),(1128,210565000470588),(1129,3113067),(1130,25501859899),(1131,14020966683637904154656),(1132,25501900859),(1133,1585320401457127453),(1134,130303940436134),(1135,119687567288493311217205314),(1136,1148524020469522608),(1137,140203907113062),(1138,8892235975917911023752),(1139,119687567288493311217147970),(1140,14610325754071686414352),(1141,9371815281487770419216),(1142,1400684361607208982),(1143,13023653535211940134920),(1144,14021128836867210838052),(1145,9408920467960103420078),(1146,106114683756605),(1147,572010485298724896),(1148,572010483016794143),(1149,119688342092277903713206338),(1150,1711473419705221227),(1151,2393485284176568275008928950255638),(1152,25502253147),(1153,25502916716),(1154,10330428911995687477270),(1155,436900846404632596),(1156,100065759117333),(1157,13208945181965146710054),(1158,15101067328),(1159,13023973340269748535390),(1160,38387896309803697107091488),(1161,1720444884563640414),(1162,186922479886361),(1164,11437373172956055117849),(1165,1711434935858372661),(1166,1148550411634352311),(1167,4501442454829589069853),(1168,35666890770368059538669590),(1169,436900844458475549),(1170,17114316895),(1171,4501442454829589045273),(1172,1657386792661680169),(1173,15237542077474378661910),(1174,126456051982423),(1175,1720444882952839230),(1176,11275542568),(1177,1540287703718486038),(1178,1603343596999467044),(1179,12618144951404268347417),(1181,1148544361770180776),(1184,1842008533156143110),(1187,140203235606580),(1188,2924853),(1193,1585320401457127455),(1197,14093884482798926438455),(1198,1720444884228038750),(1200,11474424317879643684914),(1202,1148550410023805104),(1204,1585320400987095071),(1205,1040432130579267720),(1206,127005875314838),(1207,905316444975431813),(1209,1144046262788145329),(1210,262463237744585288282276012038),(1211,572016532814282784),(1212,10330793692020162609172),(1213,4686004479957905686560),(1215,96768567353510),(1217,208915396993053),(1218,208915732537373),(1219,208915396993069),(1220,1468229559052197894),(1221,76775681952659249403863214),(1222,127006345191593),(1224,28991955004),(1226,106115624304689),(1227,7121267464103301218461),(1229,1585320400987086873),(1230,140200686051478),(1231,17114734823),(1232,20737310740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa045c08b0a01 0x222a0bac39102ea 0x17ac12e43498136 0x21ec2fb434d9086) (w 0x48a1a8c7d30eea 0xce2091c7d30eea 0x7d40df43398566 0x21d20dfc1d303d6)) (q (w 0x8b43be4355832a 0x15be154883a879f 0x77a2bfc0d51199 0xacc12f41df881e) (w 0x5fc0ef458d8126 0x118e23187a683bf 0x13da2d8c3df11ed 0xe644b042418482))) (q (q (w 0x7721ccc24b0d22 0x13641b645ed841e 0x161c2c2851f11f6 0x14642e985fa89b3) (w 0x60404c852a8a3f 0x14ae1de86dc8303 0x12bc25681f70bd9 0xaf401e4587852e)) (q (w 0x8fc4518311007b 0x16f22e9c2eb133e 0x3ac49045ed89a6 0x19042648391024a) (w 0x1b741e086e10f8a 0x17ee1c8890681d7 0x190407580e701ca 0x1b741e086e10f8a)))) (q (q (q (w 0x39e1de86de81cb 0x39a072c6dd01ca 0xf0437080e507be 0x1c1418840e58dba) (w 0x20f431140e789ee 0x1984098813d0572 0x1b5406181c71242 0xbc421982eb0cf6)) (q (w 0x240c07340eb8d2e 0x13e4233837706ca 0xa435d80eb09ee 0xd2c22a843d0722) (w 0x1b8c266848b0dca 0x1b741e086e101cf 0x394375852b0dbe 0x205c0a285fa838f))) (q (q (w 0xeaa1b2c6410cc2 0x5543bc867b0962 0xbac36a46778262 0x19dc45d83130f1e) (w 0x120c22a83650efa 0xf14320834b03de 0x14ac36f81c70722 0x1b741e086e10d2e)) (q (w 0x19ea0e3c0e50dd6 0xd941d580eb10a2 0xff2075c3910c82 0x11f40aa82370536) (w 0x13dc27c83130622 0x1bc19181e883df 0x4841cd840306ce 0x1db429d87ab0b6a))))) (q (q (q (q (w 0x1d8c1e485af0b4e 0x9bc4b2889d112e 0xbac11b867b08c6 0xafc17282f10866) (w 0x157c311814d03de 0x1b8434b86e50db2 0x1b52037c6df0722 0xd8a090c0bb0faa)) (q (w 0x2254037877d045e 0x1b7c1a584cd0242 0x267c32086e3077a 0x1bac0e386e9078a) (w 0x1b741e086e101ca 0x1b82037c2fd0d2e 0x1ba418a80e702ce 0x13dc241847f0412))) (q (q (w 0x3ac37040e585de 0x1b7c34b80e50efa 0x19ec1f5862281cf 0x59c1fa86bb107a) (w 0x16bc29780e7056e 0x3943be806f0ec6 0x1b7c32081210d2e 0x126c31140e785fa)) (q (w 0x110c0b381650dc2 0xc4c35d846708aa 0xbac35b886d0dd2 0x134437186d5133e) (w 0x3943be806f099a 0x3ae17e81210d2e 0x64c1a282450a15 0x1dc40c0850d0ede)))) (q (q (q (w 0x12422185270a4a 0x188c374813707d6 0xfbc1f486bb0422 0xadc0ed86c1046e) (w 0x1b5415f82e50cf6 0x7e427c889b0dc2 0x3ac07383d70696 0x1b9436c86410242)) (q (w 0x3943be806f05fa 0x2482073c6970dbe 0x1b5409e80c309a2 0x188c17882eb0cf6) (w 0x1b8441e83130696 0x1df407383c302c6 0x1b7c34b839101ca 0x39e407840081cb))) (q (q (w 0x3ae30484c10bf9 0xbd2072c52b01c9 0x1b52090c1630c3e 0x2b405d80b50f6a) (w 0x190440b8145049e 0x1b741e083c50dc2 0x39433084e900de 0x1842037c52b0dbe)) (q (w 0x132c27686150a3e 0x1f141d5864081cb 0x1bc37584c90722 0x64e0e9897e8303) (w 0x1fa43c384d90859 0xeac3b2867a838f 0xf7c264839106ca 0x1f141de86410dbe)))))) (q (q (q (q (q (w 0x1bc37586970dba 0x1e54117877c83b7 0x55434b81db03d3 0x13241c883ab0cf6) (w 0xf7c3e283650c82 0x1bac36e83bd0dbe 0x223c31141db80de 0xd9432085ed1152)) (q (w 0x1bc37583df0f8a 0xef436f81810cf6 0x1a5c0ed86e90dba 0xf3c313406f8252) (w 0xbec36a41819012 0x76e05a80bb0cf6 0xbe200bc14f002d 0xe441d541eb83d6))) (q (q (w 0x826269891e83df 0x145404f87fd1055 0x8be2db87ab0b82 0x81a045c0970115) (w 0x19a20f6c29703da 0x81e36f864d0126 0x1561e283bf00a9 0x1ad2122c1cb0b21)) (q (w 0x27c2f540138026 0x1f24334429b8f92 0x1f2433342f58dbe 0x1d041c883388697) (w 0xd643e543638ce2 0xc3418484e703f6 0x13a0fdc8d711b2 0x67c136404f819a)))) (q (q (q (w 0x78427040cd84d6 0x244a0cfc2ad060e 0x99a0f0c92f0406 0x99e1c880bb0b4a) (w 0x4a156c8e30025 0x9fc2a040f981f2 0xc36268834e860f 0xb5a1a7c4cb09b5)) (q (w 0x13443e742d784fe 0xd96266846a86b3 0xa6a0f6c1ed0b0d 0x74c3c0429b8566) (w 0xeae140872486cf 0x8e2166c4d10599 0x13441cc42398502 0x3ae26780ea8733))) (q (q (w 0x1e820efc43f03bd 0xa243db43c9899e 0xfa604a824e879f 0x1bea0fdc8d303f5) (w 0xfae226844b0eba 0x23f21f7c23d0391 0x135427143f5888e 0x38c40083ac87fb)) (q (w 0x11a41b689110c22 0x24821b6c3df0992 0x20d2216c14f0176 0x9f412181e70582) (w 0x7c35785090552 0x31405f87ab0736 0x101448389210b6e 0xa0412c40bf8722))))) (q (q (q (q (w 0x9a40de41e78486 0x111e159878c84d3 0x192c0848857049d 0x26c1c888708897) (w 0x158c3f1882688c7 0xeb40dc83690bba 0x1dbc3b6826d011e 0x1cfc12184d10722)) (q (w 0x1cc423180f3008e 0x16e2047c09b0176 0x90c04d808f0ab6 0x1b721b4c6dd011f) (w 0x1a8c15b86670672 0x5dc185446b8722 0x1dec162821d0b9e 0x5de2978583063e))) (q (q (w 0x11e023809901e5 0x1b32143c28706d1 0x1b7404d82a902fe 0xd4c34180b50272) (w 0x4cc22541398d8a 0x208c2e986670c52 0xda437981390e0e 0x1b1435180e1016a)) (q (w 0x1bca099c68306a6 0x4e61a986c506d2 0x1cdc09c87fb0265 0x4e611d84108267) (w 0x90c13588b304b1 0x37c16f898c84d7 0xf4216fc0051122 0x115a083c10707a6)))) (q (q (q (w 0x102185c195099e 0x62a1b4c1a70a26 0x22c41f78025037e 0x1a403b4025847a) (w 0x1de23b802080d3 0xf4635284f30b45 0xc943b682cd0ec5 0x1c42dc87d70ab6)) (q (w 0x90c1c886ab09a2 0x6e42ee43d382fe 0x16bc297851501e6 0x2ec04d87630a9a) (w 0x6e612184d10722 0x12a1f7c3250155 0x12e0e081bd044a 0x21ba0dec2eb0481))) (q (q (w 0xfdc27c41c1851a 0x10c604d84308823 0x13a060c0c110b5 0xec18f404f82b2) (w 0x2644a086a5008a 0xe741e8886e8077 0x1ef40ff82010076 0xd142a787cb043a)) (q (w 0xf741c8828f029e 0xd6c36a403b87b2 0xf5c1ef81770dd6 0x266c20288d90cf6) (w 0x1eac3f185b70c0e 0x53c36c86e50b46 0x1b7c1c888c7051e 0x1b8c4948946808b))))))) (q (q (q (q (q (q (w 0x17941e6858f0eb2 0x16d42dd80ff0eda 0x1bac16582030b6e 0x237c10987bd080a) (w 0x140c2ab821d0a62 0x14bc46b831f058a 0x53c36c86e50b06 0x23404a8045051e)) (q (w 0x23641c8839d0132 0x80c49440958dbe 0x1ba446b87bd0f96 0x1b8c29684f50b02) (w 0x140c3a7821d063e 0x237c37583450a9e 0xf5c1ef83dd07b2 0x16bc2e085e9080a))) (q (q (w 0x1b6437288d9012a 0x234022828f029e 0x1b7c1c8839d0132 0xc7c0d28404812b) (w 0x1824303852f0f66 0xe740468099012a 0xa3c0a786d90dca 0x25602286df0722)) (q (w 0xe9c1a2894101e1 0x236401d83dd07b2 0x181c46b831f080a 0x1f8c2c1852f0b6e) (w 0x11404a85a30f56 0xa3c0a786d90dca 0x13bc07b403b8dbe 0xf64394404581e2)))) (q (q (q (w 0x4f42044095880a 0x13541d440ff8702 0x5de1ef828482b3 0x1b5c1d2803b0251) (w 0x134133412980de 0x13626880bb0ee2 0xf5c0bb88c30dd5 0x2ec0a783e9017e)) (q (w 0x134403786d710b2 0x69636c86e50daa 0x140c04a803111dd 0x23fa04ac5530ab2) (w 0x15ea100c2a10492 0x6643de83371256 0x13404a821b0336 0x18341ee808d0132))) (q (q (w 0xe441f480bf10de 0x13440a78201002e 0x1b5442c81290176 0x1b9436c806f0dae) (w 0x140c1628018812b 0x9940cf85530aae 0x10942a8824b0492 0x1dd43d5819d0336)) (q (w 0x1b840d280948033 0xb3a04ac6df0fee 0x25ea094c3e10d32 0x13341ef82ff084e) (w 0x1b5405687b48333 0x7bc1c8842d1242 0xa40a78199099a 0xf14320803b0d76))))) (q (q (q (q (w 0x1fdc370806f0dae 0x1b9436e83bd0dbe 0x264046804c8337 0x1b5442c886f002e) (w 0xe9c27c82bf05f6 0x1b64214819b07ae 0x13340f7867b0722 0x1aec01481990dd6)) (q (w 0x19040a786e50076 0x1b741de86df078a 0x1bc36b87f70dc2 0x14bc4628018802f) (w 0x169c13385830a32 0xebc36a88590b5e 0x13e415f81db05f6 0x1bac0f7867b0db2))) (q (q (w 0xec35d80290332 0x5c3d783d70dca 0xf14320814f0722 0x1b7c266806f0dae) (w 0x1fdc37086dd077a 0x2ec4b686d4802f 0xec35d86df015a 0x1bc36b83c50c82)) (q (w 0x1fdc37086dd077a 0x25200cc0170dc6 0x1b741e28641077a 0x176c0c4896e8053) (w 0x25b417c827501a6 0x1aec34b82fb034e 0x1bac00b86e30076 0x19040a783911092)))) (q (q (q (w 0x64094867b078a 0x1b8436e83bd0dbe 0x6603786d70fee 0x1ba4026c3d709e9) (w 0x1b5401484d1085a 0xe4442486eb0032 0x19040a783bd0dbe 0x1fdc37086dd078a)) (q (w 0x5c371806f0dae 0x1ba402686ea8033 0xa42688177085a 0x190403786d70daa) (w 0xe443fb86e1078a 0x1b8c36e83bd0dbe 0x6419487b1002e 0xec35d80170dc6))) (q (q (w 0x1b741de83c50c82 0x1bc36b87f70dc2 0x6638e82c2802f 0xa615781fb0811) (w 0xee11f838d00a5 0xadc026c1810379 0xa60a4802880a7 0x1be3a185210f31)) (q (w 0x63c28c83b104d1 0xbc440e8684811b 0x1bd402480ed057e 0x3a400b409585d6) (w 0x1eac24786128133 0x2042076c39d1052 0x1eac159882b0976 0x1a0a094c4090b6e)))))) (q (q (q (q (q (w 0x3d44424177878a 0x26720c4c3c50d46 0xbac4928763015a 0x181c00b89850b52) (w 0xe742cc87e30eda 0x1a8c07a86670312 0x1f641e287350722 0x212c233830a81eb)) (q (w 0x267c090872f0422 0x7a43b241898d46 0x16a41268683031f 0xce433381630312) (w 0x1a8c07086310a22 0xf1439a87d90722 0x30434141898486 0x1a8c131834b019e))) (q (q (w 0xbdc0bb40c18486 0x16a409087cd110a 0x5c0c4823d0182 0x1e441e287350d46) (w 0x1cba060c7d909a2 0x132426685a9133e 0x1cd406086f301ea 0x1a32060c3c50fb2)) (q (w 0x3d605680b510ce 0x77a090c3c10e69 0x5de12185b907de 0xa0426880bb04d5) (w 0x19c44c287568313 0x62437f8997023e 0x3d41f441998026 0x1bfc0c08671028a)))) (q (q (q (w 0x145428c80130312 0xe443a5839d0b46 0x170c319809b0e82 0x181c0cc86d10bb2) (w 0x1f8c28c852f0a2a 0x26c1c8839d0b46 0x1d2c32b83bd0e82 0x5c06087350242)) (q (w 0x1f9410582f281eb 0xa5c0f6834101a2 0x8f407c8315062e 0x1d0c0a6885e8333) (w 0x66e31586850dea 0xd220cec4d30b41 0x6720cfc68f0276 0x114c0cd819f0992))) (q (q (w 0xbb410785210952 0xafc173843303ba 0x1e5a0cec29d052e 0x67e27485210d3a) (w 0x1bd20d2c4d301cd 0x6941ef82f50486 0x67e15f819f05d2 0xbc444385e30e85)) (q (w 0x221a08bc2bf022e 0x9bc49683e10ee6 0x2cc04a41a5857e 0x1a1437a873b040e) (w 0xbac0d2862b0d8e 0x1a742ec8521133e 0x19a41178402812b 0xd2411c8886837b))))) (q (q (q (q (w 0x2540de82bf0136 0x119c0cf81170d3a 0x67415c81f70952 0xa740f68379071a) (w 0x6642ec8315062e 0x26c1274095877a 0x10c208bc8eb029a 0x24620cec67d0276)) (q (w 0x45c264819d11da 0xb8c0cd826f0a42 0x176415f82e105ca 0x66e04d8566822f) (w 0x8fc08b8313053a 0x6642ec8095046e 0xaac34d4095877a 0x168c28c85150312))) (q (q (w 0x254353809b108a 0x46415d4095877a 0x49413683ad104a 0x2ec26889190562) (w 0x14641c8824303ce 0x1db42d185150a5e 0x45e04d88450b32 0x5da08cc56509bd)) (q (w 0xac443941898136 0x14943e9876f0ed6 0xb441ca83250a4e 0x21bc36d890505aa) (w 0x90c09d80b3115e 0x30404a419d8136 0x159a04ac0f5002e 0x220439b419f8502)))) (q (q (q (w 0x1f443f686670d06 0x1cda0dec6a31062 0x67c37941db933e 0xc5c1e3829d037a) (w 0x67e04d83ff047a 0xc8c4c383e310ed 0x134c27689130726 0x119c1ce83a30996)) (q (w 0x1e1c3f186090e6e 0x158c28a899f0042 0x5dc2ee872f0ab6 0x5fc04d87310e2e) (w 0x20c414d8666837b 0x1b142ec81bd0de6 0x30404a86a3033e 0x261a04ac0f5002e))) (q (q (w 0x65a0cfc07d0f46 0x201c1cc80a105a6 0x103c21f81770a8a 0x65e121817f032a) (w 0xb7426e808d0989 0x9b405580c30bee 0x107c1e484610142 0x103c21f830702ee)) (q (w 0x90c1c8817f032a 0x267c32840ab89a2 0x18fc32982fd0156 0xf20dec6590332) (w 0x1f6c01ec91d05d6 0x14440de41dd9062 0x18f432c81dd0c86 0x243c22241bd8332)))))))) (q (q (q (q (q (q (q (w 0x6ec198898906d6 0x67c355858b032e 0xdc4121851107a6 0xf7c26484d30722) (w 0x67e14e834c832f 0x190c41887db102e 0xef432681bd032e 0x192c0cc863f02fe)) (q (w 0x30404a863d0ca6 0x18b204ac0f5002e 0x1a1c09b804300d2 0x1e94446861d01e6) (w 0xce41eb84630cd6 0x26c05d83910372 0x1aa43a686c90e72 0xa040cc83c1077a))) (q (q (w 0x11ac09940698486 0x1cb439b83bb0e56 0x90c3c9828100d2 0x1a600b80f5012a) (w 0x20c43ed87ed0079 0xf635187370de6 0x664175803303b9 0xf043a640338146)) (q (w 0x3d4034803d0066 0x1d542c64033812a 0x1ce441883910cd6 0xef435486c902fe) (w 0xf60cc85d90782 0x1e4c01e83c10ded 0x1a600b80f5012a 0x1402099c09b10f1)))) (q (q (q (w 0x16c29e85bf00fe 0x54c11f838d0076 0x1cfc07980490c5a 0x118c33580470c3a) (w 0x26c1c886870672 0xef439c80bb0dce 0x1a412183c10d92 0x6642ec803d0632)) (q (w 0x3d404a879305fa 0x199a01dc033002e 0x1b9c19c8683031e 0x1a8c1dd872b0722) (w 0x3d43c982430502 0xec3968033002e 0x5fc2c6403d812a 0x12a2023c6c50bb2))) (q (q (w 0x8f40f984af056a 0x168c2298515008e 0x1cac1c8882b0b5a 0x199c15e84d30776) (w 0xf437988310fb6 0x13a401d86a30e5a 0x3d404a87930066 0x2d40994033802e)) (q (w 0x1a0c395873707e2 0x102c0af83bb03f2 0x23e41da87368077 0x1cb41e387d10d06) (w 0xacc0f386f30076 0x1cda01dc0930262 0x2cc341898507f2 0xa041d580f10e56))))) (q (q (q (q (w 0x14b428a86090126 0x242c254403d8ac6 0x12ec2728453082a 0xe8c1ce818d096a) (w 0x1bcc1b4872f004a 0x1f8c30482b3007a 0x156c2b185150fd2 0x24c11e81310076)) (q (w 0x217c0ed872e8077 0x1cc438b8281033a 0xafc1f28766807b 0x1df447083110e6e) (w 0x26c01e86f306ce 0x1a0c396823d0d46 0xec333816702aa 0x176414d403b8262))) (q (q (w 0x1eac2b8403d8076 0x18a42e185270fa6 0x199c0b381650e5a 0x1764362809b007a) (w 0xee06080330076 0x1b2436381170d79 0x574312403d8bb2 0x704297826f0b86)) (q (w 0x45c42283910b46 0x11e09882fd0136 0x1a140aa89850cd1 0x267c3a1405b84f6) (w 0x1dbc304873b00b6 0x26c2ad851502ee 0x1bd4441824310ba 0x118c30e405b8bb2)))) (q (q (q (w 0x1d440e040698262 0x16c04d8391008e 0xef401985d90262 0x59c32f40478076) (w 0x1b1c1c8803d0672 0x1af412185d905fa 0xcc01d8047077a 0x2d44338678807b)) (q (w 0x26c1c8886f015a 0x1012023c5d90d8e 0x1f542db88670a42 0x211443787ab015a) (w 0xfa202dc39105fa 0x1a1c4568867015a 0x7e43a6407f8262 0x16e43c183d707e2))) (q (q (w 0x149c29287d30eda 0x16c03f80b501e2 0x1ee202dc09b0262 0x241443785270986) (w 0x219c290407f8136 0xafc17587430ece 0x1ce403f80ad04f2 0x4c404d805b1106)) (q (w 0xef4023805b8bb2 0xec098803d0782 0xa041f4403d8066 0x4c405187390ea2) (w 0x14540f386f4808f 0x11c4c286090b62 0x11e09880930566 0x19a442f81550d09)))))) (q (q (q (q (q (w 0x22b204ac1310dea 0x4c417e811710be 0x26c2fd40f58502 0x25407a80a307be) (w 0x17ea023c131008e 0x25e43f2409587be 0xb9c2d781bf0a5e 0x2d41f888891266)) (q (w 0x2543a288ad0cd6 0x13a407c81310136 0x1ba07ac3c1004a 0x131c0aa8889057e) (w 0x3d439c873b0cd2 0xef407c83c10262 0x12a2012c02509d2 0x1192037c4af1316))) (q (q (w 0xe241a084a30d02 0x4e4174816881eb 0x11940fb81bf0622 0x3d42568489068e) (w 0xf04012810900de 0x144c11e836709d2 0xef411e83c1008e 0x15c0c587e4804b)) (q (w 0x30401240478006 0x9601d803d0066 0x221c02180b501dd 0x7dc0df83110fca) (w 0x12b4244834708ca 0xd9c1b4806f01ea 0x168c297861d0e02 0x8f43a1809b108a)))) (q (q (q (w 0x49c0b4406f877a 0xbac0fc877d04f2 0x18402b81b311c2 0xd7c1a140578782) (w 0x2234232804706e6 0x83402b87e503ea 0x8f407a88dd095a 0x11e4cf83bd01f2)) (q (w 0xe143be841102d1 0xe34219818b0622 0x28c0d2889680af 0x24b415f809b0ee6) (w 0xa040ce40a384de 0x1bd439e87390e76 0xc6417880a30d0a 0x15c0f888e10622))) (q (q (w 0x12a41a0847f0fca 0x1bc4cf8047095e 0x8f407c83bd004a 0x30401d803d0782) (w 0x9c2012c0330262 0x18e406183e100d6 0x190c15f82f10486 0x15c0f888e10622)) (q (w 0x11fc06887e5031a 0x12bc25484cd0682 0x18f44cf80470ca2 0x19341e0864f047a) (w 0x23d440f403b877a 0xf7c26484d30b62 0x193c326803b0cb2 0x4c41e0823d077a))))) (q (q (q (q (w 0x80c01b88a68077 0x28440f82b10546 0x16c44bd89210122 0x254264884909a6) (w 0x2aa01ec39107be 0x24ec32140478a22 0x19644cf8651008e 0xef43c9864d007a)) (q (w 0x192c329837105fa 0x94325803b0c7e 0x5c01981310182 0x18cc0ae868c804b) (w 0x17640e085c3016a 0x168c297811f0da2 0xe4404a88450eae 0x195c01981310136))) (q (q (w 0xee00b80c1004a 0x1cd401d83c10e95 0x2b403f403b804a 0x15e1de8740808f) (w 0xee01287350076 0x5c01d80690dfd 0x9401980c10cae 0xce012873500ae)) (q (w 0xeba01dc3f3020d 0x3541224057853e 0x5fc2fa406981b6 0x145c2ba82da80d7) (w 0x256074864280df 0x2112051c0e90cad 0x53403f40ab8136 0x1e1c2bb407f8c56)))) (q (q (q (w 0x3561ba865c81a3 0xcfc4b981eb12d5 0x1ec421c851306ea 0x44a06dc1a70026) (w 0x36c3d8896d076e 0x204249876281b7 0x1bec1ef84c909a6 0x36c38086f70dfe)) (q (w 0x3d61de86f281df 0x36c07780f98dea 0x19f41eb87a481df 0x20fc37681ef112e) (w 0xf14321890901d2 0x115407a86f50de6 0x1bfc37b80ef002e 0x26432140ef81b6))) (q (q (w 0x1bb437983c501eb 0x1e94380410781b6 0x20a2089c3d707be 0x38e269897701c6) (w 0xd5c3b6837b02b1 0x20fc42687211052 0x1c043d28909096e 0xe44137811301c6)) (q (w 0x190c37983bd0dea 0x115407781070dde 0x1bdc37f86fb0846 0x21e06d808701b6) (w 0xb6206dc5cb002d 0x5c48480ab0bb2 0xef437a80e10d7a 0x1af422184550de6))))))) (q (q (q (q (q (q (w 0x190a077c6ff010e 0x17fa077c0ef0dde 0x59c0c041078b96 0x7141e087070c52) (w 0x110c0bf86c30a8e 0x21c1a980ef0026 0x115408385ff0136 0x14a083c5d7010e)) (q (w 0x41c00b405382ce 0x44e30084e4820f 0x199a08fc3530535 0x5c08f81278782) (w 0x97a083c087020e 0x41c090411f9342 0x4860198712820f 0x56600b813381d2))) (q (q (w 0xf7c49783510c1d 0x17c44168757057e 0x57638982a90e96 0xaa44a983510b6d) (w 0x22640ae868d07c2 0x56432b80330e26 0x41c00b86d10e96 0x1a320acc08701de)) (q (w 0xf7c1f087570f4a 0xefc051415d87ae 0x1c4c0ac8741002e 0x172c38341598066) (w 0x46425d842e82bf 0x110c04d84550233 0xef4362416982fe 0xefc325418f810e)))) (q (q (q (w 0xef43254199877a 0x5c04d8766834b 0x9e415f813b07ca 0x26741de87370d06) (w 0x6ce0cc80ef0fa2 0x5641de815f002d 0x11a0d9c1b3031e 0x66404385d902fe)) (q (w 0x11e0d98017031e 0xef4023813b0d05 0x66407781b301b2 0x3660b28180808f) (w 0x91c15986290cce 0x5fc38384550be6 0x21c00985d901b6 0x6063af815901de))) (q (q (w 0x15dc3b1803708dd 0xde1ef84c9102a 0x58c01b804d0e6d 0x183c04880a1110a) (w 0x11542b9842f0b4e 0x1cac32580130722 0x57e3af815f02fe 0x57a0c7c5cb0e11)) (q (w 0x3bc0ac80470302 0x3b4068415f810e 0xe44055809b0b32 0xda068c4d307be) (w 0x169c30780910142 0x11541c88573085e 0x3b60ac817f0886 0x18ac415888f0cd1))))) (q (q (q (q (w 0x24a427582250a42 0x12cc25f802108ce 0x180c3dd85c7083a 0x15cc0b885e10c1e) (w 0x3b40c7845509a6 0x5fc221801309d2 0x16aa076c159008e 0x17640cd807f00b6)) (q (w 0x267405683c50c9a 0x41c0098743031e 0x564023815f02fe 0x16e076808701de) (w 0x18dc494877d1329 0x6ac01083c508ce 0xf1432c407f85d6 0x564077801300fe))) (q (q (w 0x6061e2864480ff 0x178404d809f00fe 0x110c1c88573085e 0x172c02d80ed02fe) (w 0x16e0ac815f08aa 0x22a433c85e70c41 0x20fc14e85b703de 0x26c0cd88130f56)) (q (w 0x115431881010156 0x21c009805b0d8e 0x11e00b804702b2 0x16e15981130b19) (w 0x18b402d80d90cd5 0x1b0c2b28547038a 0x1e4432785f90bb2 0x4c2e584550e16)))) (q (q (q (w 0x1b2400b817f0886 0x41c023815901de 0x3a43c94047810e 0x16c012870a80b7) (w 0x16e00b80470916 0x19741a383870f09 0x21e023843700ff 0x452076c8330ccd)) (q (w 0x2420683d500da 0x3b2036c03b02ae 0xf0400b84d30bbe 0x3cc323864c81db) (w 0x17f4297876d0f0e 0x1e448d86750c12 0xf5c0968453094a 0xe2c20683d506c2))) (q (q (w 0x224013802b0046 0x55c03687070012 0x11e407688230076 0xeec06e808708ce) (w 0x1405683c30782 0x134c2ef8003000e 0x1fa011c047002e 0x8c0d7802781aa)) (q (w 0x8e0da8003008e 0xf041dd81f30d89 0xaa42b340238046 0xf0c1dd80de8057) (w 0x8e00180050046 0x1b4c0d383c10081 0x267c111403b933e 0x12aa011c0470046)))))) (q (q (q (q (q (w 0xcc38a82a90f3e 0x1d0c32c868f0136 0x15fc065877f02fe 0x122c01d899f0bbe) (w 0x44402380170046 0x9a01dc0470846 0x3d43764027807e 0xf0c023848b004a)) (q (w 0xcf4341406d80b6 0x9438340798722 0x1e61e0848b00f2 0x2b403c80d30af1) (w 0x10ec0d6872b0782 0x1b41e080270776 0x16c02380230076 0x13b403586148047))) (q (q (w 0xafc43387070552 0x9e04d84d304f2 0xd4c013855d00f1 0x132445a808708ce) (w 0x267c4b687370e56 0x5c1e080230776 0x1b143c9804700b6 0x16c01183c112da)) (q (w 0x1d4c00c402380da 0x1f8c3b687870c0e 0x134c1c8839b0b32 0x233a00cc4c907be) (w 0xc944bd80b10172 0xbfc00c814f1242 0x1bcc1e286430722 0x13241ef80330dda)))) (q (q (q (w 0x6403b87008033 0x8c023848b0846 0xb7c0c5401981f2 0xcfc11987e712d6) (w 0x1044b6803f066a 0x69c02a843b06d2 0x1c2200cc0470032 0x3a404d8715024a)) (q (w 0x21143058576804f 0x3a404d87150e12 0xaa4091860e8077 0x191401fc17f0aee) (w 0x1efc31f86590c9a 0x5c24580330076 0x84233899f0032 0xfa020c0470046))) (q (q (w 0x1c1c39b87d90512 0x1041e280250d8a 0x267c00c80170916 0x11c011802108ce) (w 0x8e24580248033 0x1c1c01fc0e90c95 0x5c1de83bf0046 0x38a00cc019008e)) (q (w 0x9c01d8721071e 0x13a41d2809b0722 0x204c31f402787be 0x3a43f581168077) (w 0x1d3400b865904c2 0x1cdc00c83c1078a 0xef439b40418e86 0x8a40e440418082))))) (q (q (q (q (w 0x252421040478346 0x23c202dc17f0b72 0xc42035c4550566 0x12743e082110766) (w 0x1c414e87191176 0x30c062890109ce 0x244050822b08aa 0xe4414d884507d6)) (q (w 0x1eac3ba876d0bca 0x16dc2da85bb0a32 0xab413083190b82 0x5c12184d10846) (w 0x1b601084670032 0x22ec31c813112d1 0x1c631b877d0a36 0x1c41e280c70695))) (q (q (w 0x108c156806d0536 0x6400b8243020a 0x5c159859c80db 0xf1406386670722) (w 0x139a03cc423055a 0x1eac3ba884504a2 0x16dc27e807080ff 0xe4403c845500fe)) (q (w 0x5c21182ad00da 0xa64097406d820a 0x1f3411d87c300e6 0x225c05688b710b6) (w 0x31c0d48671013e 0x1b432b815d00aa 0x267c01081050902 0x108c1568261002e)))) (q (q (q (w 0x1cd202ac01909a2 0x195a036c3c5133e 0xda036c06d133e 0x1eec186839b003e) (w 0x17f4301876d0f0e 0xe4444984df003f 0x10426983df0032 0x74284403788aa)) (q (w 0x96415282c1018a 0x206c136869104ae 0x98418c85190a2a 0x76268827d0486) (w 0x193402a80370065 0x224c1c8801e806f 0x1e742bb401f87be 0x20424a848d088a))) (q (q (w 0x134c00f88d309be 0x1f6400c80550082 0xde3c98033006e 0x193c02ac3c50e59) (w 0x20420b839a80e3 0x145441287bb04ae 0x5bc30485fd0c06 0xaa431a804100da)) (q (w 0x64268824304fa 0x1e4c036c0170722 0x1f641e280370e0e 0x2a4209884480e7) (w 0x183c15483030f56 0xf7c4ad8635017e 0xe4426882610632 0xdc036864480f3))))))))) (q (q (q (q (q (q (q (q (w 0xde3c980730c9a 0x22944b984350325 0x1ce0d2803680db 0x1ca036c06d090d) (w 0x25d201bc037077e 0x2341ac807d042a 0x16c2e685190a2a 0x115413083190bde)) (q (w 0x16e268817f0486 0x6da039c99f0081 0x132c0b582430506 0x1a2c025407d8552) (w 0x151c01783250122 0x16c21782b10546 0x11540bf85f30ae6 0x134413083190886))) (q (q (w 0x1c3c35f804b8722 0xdc28887090e26 0x1c1a02dc0170032 0x1c2202dc05b077a) (w 0x10438383bd032e 0x16c3878019133e 0x5c3c980370d7e 0x1fe03b804080b7)) (q (w 0x90200fc01f02e1 0x2060ad82f10bce 0x4c409e883d0c51 0x1a0c1f080c31242) (w 0x1a8c273829d0102 0x212040c4d10916 0x223c442408589a2 0x1f3410884a110c2)))) (q (q (q (w 0x179442280850d06 0x180c302876d0f76 0x7c02080810bfa 0xe4424584a70ebe) (w 0x1a8c01986310fb2 0x1e4c01b8019078a 0x12c326401f80b6 0x6400b878f077a)) (q (w 0x192c01b863f0ca6 0x7c32280330097 0x16e03b8792803f 0xb24269863b00f1) (w 0x7c41c86530f26 0x1cc01b801904c2 0x12e02586570c9a 0x15ba039c3f709e9))) (q (q (w 0x4fc00b824302fe 0x1b1c1418793058e 0x1de00c801f006e 0xd74256836f0b25) (w 0x84427a807308ee 0x1b1c03e83cf0082 0x90c03b8685006e 0x1ce00f82a90032)) (q (w 0x1e4c00c82c900fd 0x1cc00b4077803e 0x36c3a0407380ee 0x7c01b86c700e6) (w 0xf142e5873480e7 0x172c31840798da2 0x7c01b801700f2 0x18d4020404b8096))))) (q (q (q (q (w 0x1cc3c9801900b6 0x12c00b801f0552 0x18fa02dc3bf0097 0xdc00b805b0b96) (w 0xefc32b405b803e 0x18fa02dc04b00b6 0x5c025807d077e 0xdc00f805b00ee)) (q (w 0x267c02d401f8032 0xdc00f8040806f 0xde3508632803f 0x12e36283bd0d8d) (w 0x16e40ff80310d9d 0x14bc28a856101e6 0xac415185af0a32 0xe440ba83af10d6))) (q (q (w 0x1d1c26880bb0136 0xc614082430e72 0xa0402dc0e9022d 0x1de221811880e7) (w 0x1e600b80e9003d 0x17742b187e30155 0x12ec3b0803280fb 0x1f404c839d0e12)) (q (w 0x158c28a87e30c12 0x7c00c809b0bba 0x1f600b817f077a 0x13440c6887f075d) (w 0x1fe00c801f0176 0x79c0c182a30d9d 0x7fc2a1808b04b6 0x146428a8919019a)))) (q (q (q (w 0xc64211807f0b5e 0x5c140824304c2 0x7c05d84d100fa 0x16c01840818032) (w 0xf0400f82810846 0xc600c8017077a 0x1fc04083eb0b4d 0x98426880310072)) (q (w 0x4e431540318032 0xe62ee88a902f2 0x1eac01985150b6e 0x26c1ce87090b46) (w 0x6439c86c701d2 0x5c1de83c1003e 0x1eac04d839c80ff 0x2ec018826d0ad2))) (q (q (w 0xa04121807f09a2 0x1f400f8019002e 0x14543d980388063 0xcc3b086090c0e) (w 0x1ce436380e90e12 0xf0400b801f0032 0xc425d807d077a 0x1fba018c0310722)) (q (w 0x540008533052a 0x43405980af016e 0x14dc07b80f1021e 0x111c15985630a5a) (w 0xa0412182610632 0x51400b80930032 0xeec3964039803e 0xe4018872b00fb)))))) (q (q (q (q (q (w 0x1fe45084088073 0xc400b87ad003d 0x26c0bf80768103 0xa0401984550d8a) (w 0xc400f8019002e 0x26c253884c80ef 0x2b41dc40878ede 0x10ec0c6808704da)) (q (w 0x384036833306ee 0x132c1ff82810486 0x11e129804680db 0x5c00f806d0031) (w 0x11a036c0410062 0x11e0e981a30452 0x86011806d0041 0x1b62e1875b1151))) (q (q (w 0x1fa010c02100ed 0x4c40b280b310c2 0xa741fc88bb0d06 0x1b14019809b0ace) (w 0x6400b82810cce 0x84156801f0062 0x6d403b40218846 0x8601c80810042)) (q (w 0x1cac010803100f9 0xa0402d80218062 0xc43968019002e 0x21540f34039803e) (w 0x141a02dc28101e2 0x23a023c0470efa 0xa1c00c40778502 0x1f60108031003e)))) (q (q (q (w 0x11c02080cf0d05 0x1e4383834b08d6 0x8400b82810486 0x122c0098019003e) (w 0xe4018807d0d8a 0x7c01987ac8027 0x4e0098031002e 0x122c01980e91219)) (q (w 0x661ff8793002e 0x1cc41dd88210e55 0x6439a80130e5e 0x234200fc3c10033) (w 0x1fc2010c95d0566 0x5a018c40f087a 0xdf40e340398516 0x10f43b084970bfa))) (q (q (w 0x103c263846908aa 0x106269866f09a6 0x134c1c8836d1125 0x1e61c8839a808f) (w 0x1b2c31880470095 0x1b442ff86c90026 0xa7442840478046 0x5c14d819b0cbe)) (q (w 0x18c40f7867905e2 0x4c3658101099a 0x11c36985ff0d92 0x1e240b840478096) (w 0x12ec48840418082 0xdec1ee84008097 0x11c498803a80fb 0x11e26a88468077))))) (q (q (q (q (w 0x104203fc37d0eed 0x54284408185f6 0x3dc08780b7015e 0x14bc29c822101e2) (w 0x210200ac1430b06 0x742043c5a30c12 0x152c10d82930236 0x183400a83050612)) (q (w 0x14e4086852f0b06 0x43a00ac2af0286 0x3ea043c0870a72 0x4aa01ac315006a) (w 0xb5c32a408b840a 0x21f2047c24304da 0xb4c0474097812e 0x5f40bd82811032))) (q (q (w 0x2663ef8484811f 0x1bf2054c3911229 0xa9c47f40af8962 0x175405740b38486) (w 0x1d02057c56d01ca 0x1043a14025804a 0x30e1e2872a817f 0x2be0ca80af1019)) (q (w 0xd2012c0250e11 0x85c2364035815a 0x336159850e8197 0xacc04980bb00b5) (w 0x11a44bd405b828a 0x432067c4c707be 0x48a06ac4050a6a 0xaa40b6859b0832)))) (q (q (q (w 0x62439740db8eea 0x4c14080190d8a 0x12e02589068033 0xda06ec1cf0075) (w 0x104397403790c2 0x18bc07f86888083 0x38e009847a81bf 0x199c25384f10739)) (q (w 0x101c1e280c7110a 0x304245801701c2 0xacc0bf834c818f 0xec00b88850cce) (w 0x1464432831281cb 0xe742b385a3053a 0x2342f480ca81db 0x95441e8553006e))) (q (q (w 0x122c14e82b10546 0xd2046c2430882 0xec4406826d057e 0x14a404689910a32) (w 0x65414880ed0112 0x13437982430a22 0xdc439880e502c6 0x133400b80e1080e)) (q (w 0x31c01d84410916 0x30407183910f22 0xf7c0ea4035878a 0x2362f9803a809b) (w 0x11ec01a804d0b51 0x1f643c880c10026 0x7c1a9808c806b 0x23615984e6803f))))))) (q (q (q (q (q (q (w 0x30630b814f0c59 0x3040a581510c9d 0x31e21e83648183 0x782065c44d07e9) (w 0x9fc0bb40e58992 0x25e146809681db 0x2ba077c09b0381 0x9f405940af84fe)) (q (w 0x3c614681688167 0xea07ac2310075 0x8ec01d40f78452 0x17e02f803a81f3) (w 0xea030c0610075 0x14401d405980b2 0x3fe0d0803a80a3 0xea02ec05d0075))) (q (q (w 0x6d40d8403b839a 0x41603088e48203 0x72c01980e90b11 0x1df2083c37f0b66) (w 0x41c00b40ff81fe 0x194401a870c820f 0x1fd4110410d8026 0x24083411184fa)) (q (w 0x192a004c011001a 0x324083400d8aba 0x3260c6803a8023 0xe602a80390c9d) (w 0x44e1c8817f023d 0x45623081830839 0x3c003800b020d 0x2e191841a800f)))) (q (q (q (w 0xff42c7845b09cd 0x1eac3ba8840801f 0x3f607c80fc822f 0x18407e80ff0075) (w 0x18406e403b81f2 0x3dc10c406181f2 0x235206ec167062a 0x16412240fd8546)) (q (w 0x1a413c405180a2 0x3d4173405985d6 0x79a034c0071012 0xac42a940ff8fe6) (w 0x1c17641198546 0x47e00387648237 0x8d2091c0070ef9 0x1c44d4125800e))) (q (q (w 0x36600380d88257 0x14a096c0071079 0x1c0454053800e 0x37600380dc8117) (w 0xc4a003c0070075 0x47c0aa80f50236 0xf9409d804a8077 0x1c5c39880408097)) (q (w 0xfc0908013074a 0x4a2020c3bb0e5a 0x10439b40f5828a 0xdc10888528083) (w 0x1bcc17580d90622 0xa7401d8683033a 0x1cc438b834b0ace 0x213c21e80e90e0e))))) (q (q (q (q (w 0xb208dc09b0e6a 0x2184031817900a2 0x3d4043834d0642 0x29c33382b30742) (w 0x1439a864b0136 0x1ddc0b98852800b 0x16400280d9006e 0x46c14086f305d6)) (q (w 0x10f432580e90e0e 0x1a0a002c40f0e6a 0x129c002813b07f2 0x192c39780e90e0e) (w 0xeec39680410026 0xed407686f2800b 0x1cbc04d80e90e0e 0x10400280130c96))) (q (q (w 0x59c03480dc800b 0xef41df8004805b 0xf8c1ed84fe800b 0x23c378854901d6) (w 0xc64121825b012e 0xb4c267819504c2 0x4642208469015e 0x9fc269856b01fe)) (q (w 0x19bc05b832e806f 0x1fa43c38355043e 0x161401b855b0ede 0x11a426784410232) (w 0x134c07f827f0ad6 0x140118706806f 0x106009872e800b 0xefc1de803f0009)))) (q (q (q (w 0xcac1f68458800b 0x24dc401895c807f 0x1ba028c39107e2 0x1e1c3cd892f01ca) (w 0x54a02cc3e70eda 0x11602281c300ea 0x1f8c30384550119 0xe4404d839d00c7)) (q (w 0x1be1c885ac80d3 0x47c01d80f70245 0x1d634a851c8077 0x16dc303807d001d) (w 0x3e03c859b0fc6 0xb02047c80509d5 0xa7c3e980b3054a 0x61c46f854f0afa))) (q (q (w 0xf6413e82430292 0x274088409787ba 0xa9c12180970a9e 0x154a04bc3dd07b2) (w 0x1d426b821b053e 0x29e3068847089e 0x1c6421584d50aa9 0x314166801d066e)) (q (w 0x1f420086090c06 0x16dc0b68763106e 0x90c06d84550b4e 0x28404882a90722) (w 0x1cda00ec27d0056 0x1cac1ef86670412 0x22fa03ec737000a 0x1d3439c866b0566)))))) (q (q (q (q (q (w 0x514325409180e2 0x14048866700fa 0x1c1c0a4807c8123 0x24401a80550cce) (w 0x1cac02d864a80fb 0x129c03f809680b7 0x1cd415987310e2e 0x4c39784cd0292)) (q (w 0x33203fc0350e0e 0x236c05385b7013a 0x1cac398871700fe 0x9f40a487350566) (w 0x1402d80350e0e 0x1824014405b8cce 0x33400a857d0b6e 0x1a0c3d287070516))) (q (q (w 0xf5c1ec83dd07c2 0x1cd4398871709d2 0x6c00040158126 0x14e4299825d021e) (w 0x2e405a81030a2a 0x170425e84d70162 0x11c493807501aa 0x24c0a2801510d2)) (q (w 0x1439587170c96 0x17c434140018566 0x129c046401587c2 0x52420285b70eea) (w 0x400a80350e0e 0x1cac333805b0de6 0x6396807d000a 0x193437a82810335)))) (q (q (q (w 0x5600282b30186 0x1cf438d80bf0e81 0xa600280130e76 0x16e00281f90e11) (w 0x1406180e90c99 0x16c1eb892280eb 0x51400a802900ea 0x5600280c30c9a)) (q (w 0xa632980350e1d 0x16e38a80350cb1 0x482010c3df0041 0x794032406980d2) (w 0xe041be87190036 0x1f741cb8087069a 0xa400dc2b3013e 0xc6409080690053))) (q (q (w 0x6c23a86fa80cb 0xd8a034c3190722 0x1a437f824304fa 0x19600a8065000a) (w 0x48404f80631089 0x18e00a80650292 0x21b40fc83770131 0x123c18d872280cb)) (q (w 0x6c25884b9092a 0x181c4698983011a 0x1f7408b87e30ba2 0x48404982b30156) (w 0x482034c0e90026 0xa603483710052 0x6c3f186070195 0xbf41b8809f108a))))) (q (q (q (q (w 0x6c1e286568037 0x5400080690052 0xfec11688f28037 0x13e40a38639062a) (w 0x16c0c0803505d6 0x4d4090810d0042 0x6c09881450292 0x4009801500c6)) (q (w 0xf5c44384f8802b 0x33c2fd81ef0ce6 0x4c33684cd0136 0x19c4074866500e6) (w 0x861e286368037 0x1433480010036 0x1cc31b401b802a 0x5e40cf4029806a))) (q (q (w 0x3e4030809b061e 0x4b2030c0350c6e 0x3440cd8673053a 0x198c1748061051a) (w 0x53432d86190052 0x4c401a86370276 0xa443180208053 0x5433486710036)) (q (w 0x2a2000c001000a 0x32200ac5270f56 0x1dbc1aa826d01f2 0x10c31684470ab6) (w 0x541d580f30282 0x24c12182810176 0x1c2c0098745099a 0x103c21e81e2802b)))) (q (q (q (w 0x1fa4175886d04ee 0x2a445f85990e9a 0xacc0098745099a 0x5638580150dee) (w 0x19ac00a80390535 0x4038874b0e72 0x143954001800a 0x34041874e802b)) (q (w 0x135435983450d06 0x1ac037800b030a 0x129c207843d018e 0x1c5c398872f0e6e) (w 0x1db43f485c90c0e 0x22fc2cc859f0fc6 0x38400983910152 0x48400a87070566))) (q (q (w 0x30c326400d8002 0x13841f684508037 0x18244ae8749069e 0x9642ad85150f0e) (w 0x134c23482430ad6 0x1c1c01a864a8043 0x7a006c00d0053 0x1cd40068001054e)) (q (w 0xe6291810c801b 0x3600083c10019 0x600681270001 0x3618a82ef0245) (w 0x402021c2e909f1 0x18e2030c27701ae 0xf5c1f086450256 0x19fc01a863880c7)))))))) (q (q (q (q (q (w 0x1407083c680d3 0x42037c02900d7 0x1a0c07d804f00ce 0x24d4167808902f2) (w 0x1ecc02f8161108a 0xc8431487bb0b8e 0xc411386030c0e 0x115421e864b02da)) (q (w 0x1c403780010082 0x172c002806b0036 0xec342401180de 0x1c6c0008281033a) (w 0x14009873b0e7a 0x18ac2de88a8809f 0x12c34282e9000e 0x1e26384d308d2))) (q (q (w 0x1bd400380650e85 0x4c39d8001009e 0x11ca003c0050136 0x4940eb81d900c2) (w 0x12c37a868505d2 0x1d0c2638469006e 0x18ac14e8165025a 0x1c146806d0336)) (q (w 0x1cf439d87090136 0x400980050e72 0x16dc06f40078022 0x1be43d5803b01b2) (w 0x4c38680730156 0xc5407c861a806f 0x12e44388cb0076 0x11243e581fd0931)))) (q (q (q (w 0x10f448081150016 0x12c3818455081e 0x1d6445488d301fa 0x17242f285b70c0e) (w 0x1eac3f1876d0fd2 0x2ac0f785990b3e 0x13341c8807301a2 0x3c40038001006e)) (q (w 0x20a422d87f88017 0x15ac15182b1112e 0xe4426684d30042 0x3e4006812c8043) (w 0x1d3409881370c5a 0x84437803b0d0e 0x1d1c38f82810176 0x4c3a280e10bf2))) (q (q (w 0x17e43e3400d8722 0x1d32010c39101c2 0x3437b802100ca 0x14fc022400d8026) (w 0x16424f8191068a 0xc742f284910ff2 0xa8c29783b10f0e 0x167c22e845b053a)) (q (w 0x20a42b385a30b32 0x144456803f073a 0xe4426684d308d2 0x862918441051a) (w 0x22c1eb80ad04e5 0x42434388ad0086 0xbac0098745099a 0x2d409b80ee806f))))) (q (q (q (q (w 0x3643168049006e 0x148c37b80210e9a 0x17e41c8800d051a 0x1d1438f87470e16) (w 0x4c07080070016 0x1922003c0010212 0x225c2d387751156 0x2e1f088c9010a)) (q (w 0x10f400580650c85 0xd401d806908aa 0x60408684cd0026 0x434026805b0002) (w 0x1ea005c0050036 0x18c20085b70ed2 0x190c06c86170702 0x16c00080350072))) (q (q (w 0x434002801b009a 0x1c038800b0302 0x34c08340078022 0x3a4003400b8f52) (w 0x4c1e28650801b 0x1ea406b800a806b 0x1f8c303816e8017 0x1400d8007108a)) (q (w 0x239c00e4037801a 0x9f41488529001e 0x13341c882a90486 0x19c2e385c4801f) (w 0x89c19086030c2e 0x115421e803102da 0x25431c800b00ba 0x3c044804d0cb2)))) (q (q (q (w 0x6c0008035006e 0x341b8800500e2 0x441e28011000e 0x3c1e28652801f) (w 0x14038801b0b2e 0x172c0088007001a 0x360908007800e 0x28c1e280070e69)) (q (w 0x1bca003c007001a 0xa4383802d0032 0x1c1e080070002 0x5403b86f2801b) (w 0x8439b400f801a 0x1cc438b870700a6 0x26c00a8041001e 0x1c1ff80010212))) (w 0x1c1e08029001a 0x3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131948979159093),(2,1761333),(3,16107962421),(4,14631420108),(5,140200014766212),(9,231),(11,52),(13,14362001432),(15,123702641918005),(17,1974465),(18,117655261069376),(19,72844864753516197072773145),(20,13422297112),(21,35737886433300),(23,8437774580403647658882075254358023),(25,1581168),(30,38387305919405099762229280),(35,436900847008841760),(42,15033639008),(43,8052963399303106139849132658319364),(46,110510113595432),(56,15033171992),(57,436896996302168089),(60,22817726532),(64,140202430881951),(71,314473646569911885051556675654),(74,819738699427659829),(82,35666890738840112227147798),(96,1008889889078911009),(109,229252536926261),(113,1253478),(115,549492487162036284),(116,4362510361),(130,8892235975917911023656),(133,262474421489161483201370275844),(137,3210003715592986894356),(142,1715941284936245342),(153,131948911960089),(359,1585320400987365407),(383,572010484829044801),(413,1035945575865442438),(440,548888),(449,831929559901757939104627564577),(450,1085487370991116421),(463,187473980825653),(485,7084117225690567483415),(637,1148550410023714975),(642,35666890738840112562970655),(660,1787965339506745350),(724,17046904958),(760,140200014766233),(765,436900846740176916),(940,12618036870511105556559),(950,3383639),(965,14056991008397483294782),(989,3449173),(1023,711652310518341665),(1118,25502408764),(1120,15100739608),(1135,119687567288493311217205314),(1140,14610325754071686414352),(1158,15101067328),(1177,1540287703718486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4154801f000d 0x195a006c1330003 0x1c000800d0786 0x1424580248003) (w 0x2003c0e90002 0xbec33f400d8046 0x24cc1eb83e109f2 0x1bb438a876d0796)) (q (w 0xe7403980270b32 0x26c1c880010e16 0x4c006870d000e 0xd0a003c00d121a) (w 0x174004833b064e 0x2c1c284fb0006 0xe009808105f6 0x23a003c0e9000d))) (q (q (w 0x13241f684710656 0x2e1ec80468013 0x1e2006c0071181 0x180c08287bb0642) (w 0xf445e83290182 0x194c1b8807105fe 0xcc32282a90c96 0x1c00d80010916)) (q (w 0x192c32c83c1000a 0xe0c200400f800e 0x462ca88df080a 0xc8c22f839f00f1) (w 0xcb402b8642802b 0x4431c85290006 0x16dc0508759059e 0xdc406d802b0b4e)))) (q (q (q (w 0x133432586530722 0x5400780130ca2 0x424580330c8a 0x6600280070036) (w 0x17ec05e80a10215 0x2c1f080a50a0a 0xc3ff86390017 0x5400c827d012a)) (q (w 0x192c329839100e2 0xaa40098651099a 0x6c24580330c8a 0x40078005000e) (w 0xe003864b0782 0xbc3ac85290021 0x5406d85a70b6e 0x10fc0bf84cd0722))) (q (q (w 0xc14486530226 0x122c01986450552 0x1944002801b0002 0xe00383710026) (w 0x1c001800d00e1 0x22f4180878a8007 0xdc426983df007a 0x14003801b0552)) (q (w 0x1c1e28028801b 0x38c001400f8006 0x54429488e88033 0xf419680e70056) (w 0xbfc1ef8009001a 0xe441b8848b09a6 0x15400780150552 0x6c26680030002))))) (q (q (q (w 0xa004c005000e 0x474004400d8b52 0x133400683df117a 0x15400782a90032) (w 0x14003801b0006 0xcb402b86f28013 0x4434185290be2 0x16dc0508759059e)) (q (w 0x122c06d802b0b4e 0x3c00a839106e2 0x1cbc266873100aa 0xc0008009078a) (w 0x14003801b0026 0x1a0c09f800a8003 0x413e86f30be2 0xf143978731099a))) (q (w 0x5415483910026 0x6c0018055001e 0x60048005000e 0x5c00083c30005) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h42 h46 h50 h62 h64 h92 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u44 := (R u108 Z2223 108)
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
  have u128 := (R u124 (R u122 (R u108 Z3090 108) 122) 124)
  have u116 := (R u124 (R u122 (R u108 Z3092 108) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1143 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3875⟩,⟨(R u1 Z408 1),Z1397,Z2849,Z3968⟩,⟨(R Z643 u5 5),Z1612,Z3319,Z4064⟩,⟨(R u50 Z899 50),Z2031,Z3618,(R u50 Z899 50)⟩⟩,⟨⟨(R u1 Z45 1),Z1197,(R (R u50 Z2567 50) u58 58),Z3900⟩,⟨(R u42 Z479 42),(R u62 Z1504 62),(R Z2885 u64 64),(R Z3993 u36 36)⟩,⟨Z749,Z1712,Z3412,Z4086⟩,⟨Z967,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3713,Z967⟩⟩,⟨⟨(R u65 Z130 65),Z1231,Z2654,(R Z3923 u90 90)⟩,⟨Z530,Z1554,(R u57 Z2927 57),Z4020⟩,⟨Z788,(R u108 Z1862 108),Z3491,Z4129⟩,⟨Z1013,(R u124 (R u108 Z2266 108) 124),Z3764,Z1013⟩⟩,⟨⟨Z186,Z1341,(R u62 (R u50 Z2771 50) 62),(R Z3944 u90 90)⟩,⟨Z565,Z1580,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4041 u90 90)⟩,⟨Z814,Z1957,Z3568,Z814⟩,⟨(R u21 Z1080 21),Z2389,Z3827,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3879⟩,⟨Z459,Z1405,Z2858,Z3974⟩,⟨Z671,(R Z1629 u64 64),Z3325,Z4069⟩,⟨Z921,Z2049,Z3645,Z921⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2604,(R Z3906 u36 36)⟩,⟨(R (R Z509 u90 90) u106 106),(R u62 Z1513 62),(R (R Z2907 u116 116) u128 128),Z4000⟩,⟨Z762,Z1765,Z3434,Z4102⟩,⟨Z972,(R Z2191 u44 44),Z3719,Z972⟩⟩,⟨⟨Z158,(R u57 Z1248 57),(R u37 (R u21 Z2716 21) 37),Z3927⟩,⟨Z539,Z1560,(R u57 Z3011 57),Z4025⟩,⟨Z793,(R u101 Z1890 101),Z3510,Z4136⟩,⟨(R (R Z1037 u92 92) u116 116),Z2276,Z3780,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z287,Z1363,Z2811,Z3951⟩,⟨Z576,Z1585,Z3211,(R Z4046 u90 90)⟩,⟨Z825,(R u37 Z1969 37),Z3574,Z825⟩,⟨(R u21 Z1085 21),Z2395,Z3832,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R u50 Z2547 50),Z3883⟩,⟨(R u42 Z469 42),(R u21 Z1449 21),Z2863,Z3981⟩,⟨Z708,(R (R Z1654 u92 92) u128 128),Z3333,Z4074⟩,⟨Z943,(R u57 (R u42 Z2067 42) 57),Z3668,Z943⟩⟩,⟨⟨(R u1 Z91 1),Z1219,Z2618,Z3913⟩,⟨Z516,(R u62 Z1518 62),(R u57 Z2919 57),Z4007⟩,⟨Z777,(R Z1788 u36 36),Z3445,(R Z4108 u36 36)⟩,⟨Z985,(R Z2195 u44 44),Z3735,Z985⟩⟩,⟨⟨Z173,Z1300,(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨Z546,Z1565,(R u57 Z3015 57),Z4030⟩,⟨Z797,(R u101 Z1898 101),Z3519,Z4153⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2325 u105 105) u125 125),Z3786,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z331,Z1367,Z2823,Z3957⟩,⟨(R Z588 u44 44),Z1589,(R Z3235 u64 64),Z4052⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),Z3579,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),Z2401,Z3840,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1190,(R u50 Z2560 50),Z3896⟩,⟨(R u42 Z474 42),(R u85 Z1481 85),(R Z2881 u64 64),Z3985⟩,⟨Z734,(R u37 (R u1 Z1666 1) 37),Z3341,(R Z4080 u36 36)⟩,⟨Z953,(R u57 Z2080 57),Z3707,Z953⟩⟩,⟨⟨(R u1 Z104 1),Z1224,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3919⟩,⟨Z521,Z1540,(R u57 Z2923 57),Z4016⟩,⟨Z783,Z1813,Z3458,Z4124⟩,⟨Z992,(R (R Z2222 u105 105) u123 123),Z3760,Z992⟩⟩,⟨⟨Z179,(R Z1311 u58 58),(R u50 Z2766 50),Z3939⟩,⟨Z557,Z1572,(R u57 Z3117 57),(R Z4036 u90 90)⟩,⟨Z808,(R u37 Z1908 37),Z3525,Z808⟩,⟨(R u85 Z1066 85),Z2383,Z3792,(R u85 Z1066 85)⟩⟩,⟨⟨Z402,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2838,Z3963⟩,⟨(R u108 Z598 108),Z1597,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4058⟩,⟨Z883,Z2011,Z3613,Z883⟩,⟨(R u21 Z1130 21),Z2427,Z3866,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R Z2457 u44 44) u46 46),Z3876⟩,⟨Z429,Z1399,Z2850,(R Z3969 u36 36)⟩,⟨(R Z644 u5 5),Z1618,Z3321,Z4065⟩,⟨(R u50 Z901 50),(R Z2034 u36 36),Z3619,(R u50 Z901 50)⟩⟩,⟨⟨(R u65 Z63 65),Z1200,Z2594,(R Z3901 u90 90)⟩,⟨Z480,(R u62 Z1507 62),Z2888,(R Z3994 u36 36)⟩,⟨Z751,(R u50 (R u42 Z1729 42) 50),Z3424,Z4089⟩,⟨Z969,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3715,Z969⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u50 Z2660 50),Z3924⟩,⟨Z531,Z1557,(R u57 Z2928 57),Z4021⟩,⟨Z789,(R Z1867 u116 116),Z3500,Z4132⟩,⟨Z1014,(R u124 (R u108 Z2268 108) 124),Z3775,Z1014⟩⟩,⟨⟨Z247,Z1347,Z2795,Z3945⟩,⟨Z566,Z1582,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z4043 u90 90)⟩,⟨Z815,(R u37 Z1959 37),Z3569,Z815⟩,⟨(R u21 Z1081 21),Z2390,Z3828,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R u108 Z2468 108),Z3880⟩,⟨Z462,Z1406,Z2859,Z3976⟩,⟨Z683,(R Z1631 u64 64),Z3327,Z4070⟩,⟨(R (R Z934 u90 90) u114 114),Z2051,Z3651,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1215,Z2610,Z3908⟩,⟨(R (R Z511 u90 90) u106 106),Z1514,(R Z2909 u128 128),Z4003⟩,⟨Z763,Z1782,Z3436,(R Z4104 u36 36)⟩,⟨Z980,(R Z2192 u44 44),Z3721,Z980⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1251 57),(R u37 (R u21 Z2719 21) 37),(R Z3928 u36 36)⟩,⟨Z541,Z1561,(R u57 Z3012 57),Z4027⟩,⟨Z794,(R u101 Z1892 101),Z3512,Z4137⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z2296 37),Z3782,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z290,Z1364,Z2812,Z3952⟩,⟨Z577,Z1586,(R Z3232 u64 64),(R Z4049 u90 90)⟩,⟨Z830,(R u37 Z1970 37),Z3575,Z830⟩,⟨(R u85 Z1103 85),Z2398,Z3833,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1187,(R u50 Z2548 50),Z3885⟩,⟨Z471,(R u21 Z1461 21),Z2865,Z3982⟩,⟨Z718,(R (R Z1655 u92 92) u128 128),Z3337,Z4075⟩,⟨Z944,(R u57 (R u42 Z2070 42) 57),Z3670,Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1221,Z2619,Z3914⟩,⟨Z518,(R u62 Z1519 62),(R u57 Z2920 57),Z4009⟩,⟨Z779,Z1797,Z3446,(R Z4109 u36 36)⟩,⟨Z988,(R u108 Z2201 108),Z3756,Z988⟩⟩,⟨⟨Z174,Z1302,Z2753,Z3934⟩,⟨Z550,Z1566,(R u62 (R u57 Z3106 57) 62),Z4033⟩,⟨Z801,(R u101 Z1901 101),Z3521,Z4155⟩,⟨(R u85 Z1060 85),Z2359,Z3787,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1384,Z2824,Z3960⟩,⟨(R Z589 u44 44),Z1591,(R Z3236 u64 64),(R Z4053 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),Z3598,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),Z2412,Z3841,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1191,(R (R u50 Z2562 50) u58 58),Z3897⟩,⟨(R u42 Z475 42),(R (R Z1496 u89 89) u125 125),Z2882,Z3986⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),Z3351,Z4083⟩,⟨Z954,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3708,Z954⟩⟩,⟨⟨Z113,Z1225,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3920⟩,⟨Z522,(R (R Z1548 u90 90) u126 126),(R u57 Z2924 57),(R Z4017 u90 90)⟩,⟨Z784,Z1817,Z3467,Z4126⟩,⟨Z1010,(R u124 (R u108 Z2255 108) 124),Z3761,Z1010⟩⟩,⟨⟨Z180,(R Z1312 u58 58),(R u62 Z2767 62),Z3940⟩,⟨Z558,Z1574,(R u57 Z3118 57),(R Z4037 u90 90)⟩,⟨Z809,(R u37 Z1911 37),Z3563,Z809⟩,⟨(R u85 Z1068 85),Z2385,Z3823,(R u85 Z1068 85)⟩⟩,⟨⟨Z404,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2839,(R Z3964 u90 90)⟩,⟨(R Z612 u92 92),Z1598,(R (R Z3261 u125 125) u128 128),Z4059⟩,⟨Z894,Z2019,Z3614,Z894⟩,⟨(R u21 Z1131 21),Z2428,Z3868,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3877⟩,⟨(R u65 Z434 65),Z1400,Z2855,Z3971⟩,⟨Z647,Z1627,Z3322,Z4066⟩,⟨(R u50 Z903 50),Z2043,Z3620,(R u50 Z903 50)⟩⟩,⟨⟨(R u65 Z64 65),Z1201,Z2598,Z3902⟩,⟨Z496,Z1511,Z2889,Z3997⟩,⟨Z756,(R u50 (R u42 Z1732 42) 50),Z3432,Z4092⟩,⟨Z970,Z2170,Z3716,Z970⟩⟩,⟨⟨Z149,(R u57 Z1242 57),Z2700,Z3925⟩,⟨Z532,Z1558,(R (R u57 Z2929 57) u58 58),(R Z4022 u36 36)⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z3508,Z4134⟩,⟨Z1015,(R u124 (R u108 Z2269 108) 124),Z3776,Z1015⟩⟩,⟨⟨(R Z270 u5 5),Z1352,(R (R Z2804 u114 114) u126 126),Z3946⟩,⟨Z568,Z1583,(R u62 (R (R Z3183 u46 46) u58 58) 62),(R Z4044 u90 90)⟩,⟨Z817,(R u37 Z1961 37),Z3570,Z817⟩,⟨(R u21 Z1082 21),Z2392,Z3829,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R Z2485 u128 128),Z3881⟩,⟨(R u42 Z463 42),Z1408,Z2860,Z3977⟩,⟨(R Z694 u46 46),(R Z1632 u64 64),Z3328,Z4072⟩,⟨Z936,Z2056,Z3663,Z936⟩⟩,⟨⟨Z87,Z1216,Z2615,Z3909⟩,⟨Z512,(R u62 Z1515 62),(R (R Z2910 u116 116) u128 128),Z4004⟩,⟨Z768,Z1785,Z3437,(R Z4105 u36 36)⟩,⟨Z982,(R Z2193 u44 44),Z3722,Z982⟩⟩,⟨⟨(R Z164 u36 36),Z1293,(R u37 (R u21 Z2720 21) 37),Z3930⟩,⟨Z543,Z1562,(R u57 Z3013 57),Z4028⟩,⟨Z795,(R u101 Z1894 101),Z3515,Z4140⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z2299 u46 46),Z3783,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z291,Z1365,Z2813,Z3954⟩,⟨Z586,Z1587,(R Z3233 u64 64),Z4050⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1974 37),Z3577,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),Z2399,Z3835,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1188,(R u50 Z2553 50),Z3886⟩,⟨(R u42 Z472 42),(R u21 Z1467 21),Z2871,(R Z3983 u90 90)⟩,⟨Z719,(R (R Z1657 u92 92) u128 128),Z3339,Z4078⟩,⟨Z945,(R u57 (R u42 Z2074 42) 57),Z3691,Z945⟩⟩,⟨⟨(R u1 Z102 1),Z1222,Z2639,Z3917⟩,⟨Z519,Z1521,(R u57 Z2921 57),Z4010⟩,⟨Z781,Z1799,Z3452,(R Z4110 u36 36)⟩,⟨Z989,(R u108 Z2203 108),Z3758,Z989⟩⟩,⟨⟨Z175,Z1305,(R u62 (R u50 Z2764 50) 62),Z3935⟩,⟨Z554,Z1570,(R u62 (R u57 Z3111 57) 62),(R Z4034 u90 90)⟩,⟨Z806,(R u101 (R Z1904 u69 69) 101),Z3522,Z4161⟩,⟨(R u85 Z1061 85),Z2370,Z3789,(R u85 Z1061 85)⟩⟩,⟨⟨Z371,(R (R Z1388 u89 89) u92 92),Z2829,Z3961⟩,⟨(R Z590 u44 44),Z1592,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4055⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3608,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1109 85),Z2418,Z3854,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R (R u50 Z2563 50) u58 58),Z3898⟩,⟨Z476,Z1500,(R Z2883 u64 64),Z3987⟩,⟨Z743,(R u37 (R u1 Z1677 1) 37),Z3380,Z4084⟩,⟨Z956,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3710,Z956⟩⟩,⟨⟨(R u65 Z128 65),Z1226,(R u50 Z2648 50),Z3921⟩,⟨Z525,(R (R Z1551 u90 90) u126 126),(R u57 Z2925 57),Z4018⟩,⟨Z786,(R u108 Z1849 108),Z3470,Z4127⟩,⟨Z1011,(R u124 (R u108 Z2257 108) 124),Z3762,Z1011⟩⟩,⟨⟨Z183,(R Z1313 u58 58),(R u62 Z2768 62),Z3941⟩,⟨Z560,Z1577,(R u62 Z3167 62),(R (R Z4038 u36 36) u90 90)⟩,⟨Z811,(R u101 Z1934 101),Z3564,Z811⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2387,Z3825,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z405,Z1395,Z2840,Z3965⟩,⟨Z619,Z1606,Z3317,Z4060⟩,⟨Z897,Z2025,Z3615,Z897⟩,⟨(R u21 Z1133 21),Z2430,Z3873,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R (R Z2460 u44 44) u64 64),Z3878⟩,⟨(R u65 Z443 65),Z1402,Z2856,Z3972⟩,⟨Z648,(R Z1628 u64 64),Z3323,(R Z4067 u36 36)⟩,⟨Z904,Z2045,Z3644,Z904⟩⟩,⟨⟨(R u65 Z66 65),Z1202,Z2600,Z3905⟩,⟨(R (R Z508 u90 90) u106 106),Z1512,(R (R Z2906 u116 116) u128 128),Z3998⟩,⟨Z757,Z1751,Z3433,Z4096⟩,⟨Z971,Z2188,Z3718,Z971⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R u37 (R u21 Z2710 21) 37),Z3926⟩,⟨Z533,Z1559,(R u57 Z3010 57),Z4024⟩,⟨Z792,(R u101 Z1889 101),Z3509,Z4135⟩,⟨(R Z1036 u92 92),(R u108 (R Z2271 u106 106) 108),Z3778,(R Z1036 u92 92)⟩⟩,⟨⟨Z284,Z1362,Z2806,(R Z3949 u36 36)⟩,⟨Z571,Z1584,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z4045 u90 90)⟩,⟨Z819,(R u37 Z1962 37),Z3572,Z819⟩,⟨(R u21 Z1083 21),Z2394,Z3830,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),(R u57 (R u50 Z2490 50) 57),Z3882⟩,⟨Z465,Z1411,Z2862,Z3980⟩,⟨(R Z697 u46 46),(R Z1653 u92 92),Z3331,Z4073⟩,⟨Z941,Z2059,Z3665,Z941⟩⟩,⟨⟨(R u1 Z90 1),Z1217,Z2616,Z3911⟩,⟨Z515,(R u62 Z1516 62),(R (R Z2911 u116 116) u128 128),Z4006⟩,⟨Z771,(R Z1787 u36 36),Z3439,(R Z4107 u36 36)⟩,⟨Z983,(R Z2194 u44 44),Z3724,Z983⟩⟩,⟨⟨Z172,Z1294,(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨Z544,Z1563,(R u57 Z3014 57),Z4029⟩,⟨Z796,(R u101 Z1896 101),Z3517,Z4149⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z2317 101),Z3784,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z305,Z1366,Z2814,Z3956⟩,⟨(R Z587 u44 44),Z1588,(R Z3234 u64 64),Z4051⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3578,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),Z2400,Z3837,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1189,(R u50 Z2557 50),Z3895⟩,⟨Z473,(R u85 Z1475 85),(R Z2880 u64 64),(R Z3984 u90 90)⟩,⟨Z724,(R (R Z1658 u92 92) u128 128),Z3340,(R Z4079 u36 36)⟩,⟨Z946,(R u57 Z2076 57),Z3696,Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1223,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3918⟩,⟨Z520,Z1529,(R u57 Z2922 57),Z4015⟩,⟨Z782,Z1808,Z3456,(R Z4113 u36 36)⟩,⟨Z990,(R u108 Z2205 108),Z3759,Z990⟩⟩,⟨⟨Z177,(R Z1310 u58 58),(R u50 Z2765 50),Z3936⟩,⟨Z555,Z1571,(R u62 (R u57 Z3112 57) 62),(R Z4035 u90 90)⟩,⟨Z807,Z1905,Z3524,Z4164⟩,⟨(R u85 Z1062 85),Z2382,Z3791,(R u85 Z1062 85)⟩⟩,⟨⟨Z372,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2837,Z3962⟩,⟨(R Z591 u44 44),Z1596,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4056⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),Z3610,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1111 85),Z2424,Z3861,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,(R (R u50 Z2565 50) u58 58),Z3899⟩,⟨(R u42 Z478 42),Z1503,(R Z2884 u64 64),Z3988⟩,⟨Z746,(R u101 (R u65 Z1698 65) 101),Z3401,Z4085⟩,⟨Z959,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3712,Z959⟩⟩,⟨⟨(R u65 Z129 65),Z1228,(R u50 Z2651 50),Z3922⟩,⟨Z528,Z1553,(R u57 Z2926 57),Z4019⟩,⟨Z787,(R u108 Z1853 108),Z3475,Z4128⟩,⟨Z1012,(R u124 (R u108 Z2259 108) 124),Z3763,Z1012⟩⟩,⟨⟨Z184,(R Z1314 u58 58),(R u62 (R u50 Z2770 50) 62),Z3943⟩,⟨Z562,Z1579,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4040 u90 90)⟩,⟨Z813,(R u101 Z1937 101),Z3566,Z813⟩,⟨(R u21 Z1078 21),Z2388,Z3826,(R u21 Z1078 21)⟩⟩,⟨⟨Z406,Z1396,Z2841,Z3966⟩,⟨(R Z639 u5 5),Z1609,Z3318,Z4061⟩,⟨(R u50 Z898 50),Z2026,Z3616,(R u50 Z898 50)⟩,⟨(R u21 Z1140 21),Z2435,Z3874,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
