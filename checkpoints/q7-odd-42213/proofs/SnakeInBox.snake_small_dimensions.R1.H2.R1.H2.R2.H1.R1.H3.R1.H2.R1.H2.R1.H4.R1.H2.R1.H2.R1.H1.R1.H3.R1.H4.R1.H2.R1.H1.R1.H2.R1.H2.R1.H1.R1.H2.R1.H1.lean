import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3375425) (lf 141838207991812) (lf 141838207991812)) (lf 35736342700049) (lf 11806208975238779502624) (lf 128108474179749)) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 7449731087) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 119311441649815) (lf 16980549845)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 4094124059) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 55531042086981) (lf 1612349146718060582)) (node (node (lf 927837191354310790) (lf 3416479) (lf 927837191354310790) (lf 927837191354310790)) (lf 1417261) (lf 132506252353743) (lf 141303419347121)) (node (node (lf 7822230220957885309060) (lf 116559507521576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8855301943827497320616) (lf 136904298930329) (lf 1153058410180968664)) (node (lf 51129237069845) (lf 35738221977645) (lf 6376087583) (lf 3522835))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 14362927238) (lf 136905372803241)) (node (node (lf 3422724115) (lf 105562780467216) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488437388) (lf 14430150867) (lf 2023669)) (node (node (lf 118207768879239) (lf 116561118134336) (lf 118207768879239) (lf 118207768879239)) (lf 33538661720085) (lf 53332555817045) (lf 14020088509751603462204)) (node (lf 34636831121431) (lf 106115557138589) (lf 1843297) (lf 3522847))) (node (node (node (lf 92918464454791) (lf 3391845) (lf 92918464454791) (lf 92918464454791)) (lf 3154452519) (lf 15906513101) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 121510599237781) (lf 2007157)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 135252682260630) (lf 105181121531399715726917660) (lf 141304224751841)) (node (lf 8191210140627843072142) (lf 4228243487) (lf 9445746397716005191840) (lf 3227955)))) (node (node (node (node (lf 9798992004) (lf 3547567) (lf 9798992004) (lf 9798992004)) (lf 87045020344130017658339344) (lf 141300197744817) (lf 8707908163813707907236)) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (lf 128104447385737) (lf 14027448463) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 105563719991326) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 9076770979996205891734) (lf 16443416757)) (node (lf 120407060603027) (lf 12685107355) (lf 9298154428528259072156) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 125908377247941) (lf 7047258153)) (node (node (lf 44533509398541) (lf 3539325) (lf 44533509398541) (lf 44533509398541)) (lf 4094009381) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 3557187603) (lf 1117015867454570648) (lf 8389615675)) (node (lf 88521223397525) (lf 68723839311901) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 1794255) (lf 1941613)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 14430134419) (lf 2007219)) (node (node (lf 10671546503) (lf 131954281152576) (lf 10671546503) (lf 10671546503)) (lf 1098981675319574692) (lf 51133398294557) (lf 9445872513900345131228)) (node (lf 86441664369572614550798350) (lf 139101174472861) (lf 12986944728738600452128) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 3408231) (lf 92919001325701) (lf 92919001325701)) (lf 11342766215) (lf 13758931085) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 136349643374616) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 9002984002601856041108) (lf 8121131061)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120705077) (lf 123709890977949) (lf 141304224555201)) (node (lf 53328528793629) (lf 12953575599) (lf 827491) (lf 3391797)))) (node (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (lf 123705863954589) (lf 141300197630113) (lf 7449944135)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 1044928033423917192) (lf 14966972559) (lf 62129722499121)) (node (node (lf 117108525670533) (lf 123155906297886) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 136903762043093) (lf 2039929)) (node (lf 120409073901723) (lf 12550824091) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 125358017388676) (lf 66528037642341)) (node (node (lf 7674566190327676371080) (lf 3441023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686285) (lf 1080987069898670224) (lf 1007733)) (node (node (lf 10256777027746147745798) (lf 116560312827956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550840499) (lf 6241869851) (lf 16980598971)) (node (lf 6936696433977169445004) (lf 95507501207548606221221916) (lf 123710025097375) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 6241787981) (lf 68727060930637)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 51132995510293) (lf 2023603)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 1098981675319459988) (lf 53332555767837) (lf 9335178535360133824700)) (node (lf 105014166282395) (lf 139100905906333) (lf 1585320401323032608) (lf 3457321))) (node (node (node (lf 756688309946753158) (lf 3260777) (lf 756688309946753158) (lf 756688309946753158)) (lf 26940786663461) (lf 1695823) (lf 1135037413527748780)) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 47834326425623) (lf 7852564565)) (node (node (lf 972865490711117960) (lf 138552827412566) (lf 972865490711117960) (lf 972865490711117960)) (lf 4362412057) (lf 123709890928845) (lf 141303419248833)) (node (lf 53328528793617) (lf 12819226783) (lf 59930430971973) (lf 3326265)))) (node (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (lf 106113677910161) (lf 9445602264933595480224) (lf 7449665575)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 7822122132367603810436) (lf 138549069316126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 136903762043033) (lf 1153058410315284712)) (node (lf 981886983818403986) (lf 35738222026781) (lf 53332689936415) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (lf 8265006124671490523280) (lf 1468220762757849094) (lf 13282196226605860028456)) (node (node (lf 7674638256168252833928) (lf 83572547584016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 6107603027) (lf 1007667)) (node (node (lf 87421443301511) (lf 131953475846196) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 14967070931) (lf 14020088513050675347548)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1008928926708973726) (lf 3293467))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 5167947789) (lf 13429734148748914294828)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 12544308434414017740820) (lf 1859795)) (node (node (lf 119307280507029) (lf 2031736) (lf 119307280507029) (lf 119307280507029)) (lf 104465551376534) (lf 51132995575837) (lf 210014908956734)) (node (lf 87421577519247) (lf 4362592315) (lf 141302345474265) (lf 3244331))) (node (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (lf 89464347790445215167578120) (lf 6375989319) (lf 7584211023)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 1540282755446259734) (lf 16712114405)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 1405189058732654632) (lf 123709890863261) (lf 1157561459784024256)) (node (lf 53328528777241) (lf 35738356260913) (lf 107598678076773038304034852) (lf 3211583))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (lf 53328528744465) (lf 106115691421857) (lf 130307497435301)) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 14027448519) (lf 16108085454)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 97318524493969) (lf 9076798002144061571270) (lf 16980549813)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 4228341811) (lf 139103053652125) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 55531042021381) (lf 1908841)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 1117015867454570708) (lf 2056315)) (node (lf 33537319477269) (lf 35738221977629) (lf 6376054863) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (lf 10773132750418941878276) (lf 181425459019852) (lf 131957033566376)) (node (node (lf 1812127763) (lf 1179664) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 14698586323) (lf 2056437)) (node (node (lf 14429659287) (lf 117660629778496) (lf 14429659287) (lf 14429659287)) (lf 93091568025196665124454420) (lf 68725987057755) (lf 141304224768189)) (node (lf 34636696870935) (lf 139101174472885) (lf 53332690051153) (lf 3244321))) (node (node (node (lf 92919001325703) (lf 3424613) (lf 92919001325703) (lf 92919001325703)) (lf 1324083581899038726) (lf 14027432077) (lf 139104396091597)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 9003002018649834406084) (lf 8389599349)) (node (node (lf 119307280490633) (lf 131955623329876) (lf 119307280490633) (lf 119307280490633)) (lf 1107989973884518550) (lf 105181121517887267174711324) (lf 141304224751809)) (node (lf 1318945) (lf 11732417495893935505438) (lf 9445746397716005126304) (lf 3309875)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 88521357631641) (lf 141300197744801) (lf 9003056068993060733092)) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (lf 792726454291169416) (lf 14966972615) (lf 62129856913489)) (node (node (lf 117108257235077) (lf 1294366) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849681) (lf 9076798002144061472918) (lf 16712130775)) (node (lf 120409073885339) (lf 16845873339) (lf 1826911) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 125908377182341) (lf 8121098345)) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315365933) (lf 1080987069898670284) (lf 9445818464107209818288)) (node (node (lf 47830836371475) (lf 138549740404776) (lf 47830836371475) (lf 47830836371475)) (lf 3959840787) (lf 1117015867454554264) (lf 1007707)) (node (lf 103914654638235) (lf 68723570810925) (lf 123710025195679) (lf 3293463))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 14631420108) (lf 68727060930661)) (node (node (lf 10403094675) (lf 125353990062096) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 14698569875) (lf 2056439)) (node (node (lf 14429708439) (lf 136352327729216) (lf 14429708439) (lf 14429708439)) (lf 1098981675319574676) (lf 68725718605853) (lf 9445872513900345131196)) (node (lf 86441664369572614550765582) (lf 103915996946589) (lf 1585320401457348640) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (lf 11745419399) (lf 15906611405) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 9003002017000365523092) (lf 8389566565)) (node (node (lf 972865490711134356) (lf 125358687682646) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557105689) (lf 139103053766869) (lf 141303956250849)) (node (lf 35736342749209) (lf 12953575583) (lf 1868003) (lf 3424565)))) (node (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (lf 88521357598865) (lf 869299194305052832) (lf 7449944103)) (node (node (lf 96216999387271) (lf 3473785) (lf 96216999387271) (lf 96216999387271)) (lf 1044931881915957384) (lf 8781650092566125265038) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 125354929586206) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 119311441764505) (lf 206716307144808)) (node (lf 837756402579759250) (lf 9224227824150620029082) (lf 6510338135) (lf 3547567))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 1630279) (lf 62129454227497)) (node (node (lf 7674638247921714299016) (lf 3473791) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 1080987069898653840) (lf 958547)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 104576584825608357357961242) (lf 138555311210682)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229436549) (lf 7315529805) (lf 68727060930605)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (lf 7449468943) (lf 12544308438262509879364) (lf 2056419)) (node (node (lf 18143619768341) (lf 1835104) (lf 18143619768341) (lf 18143619768341)) (lf 12819161239) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 88521357582479) (lf 9298023808194401632412) (lf 123710025212065) (lf 3522857))) (node (node (node (lf 756688309946753156) (lf 3309933) (lf 756688309946753156) (lf 756688309946753156)) (lf 2751782949) (lf 5436465223) (lf 1957999)) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 1540282755446358086) (lf 7852564533)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 8120705065) (lf 139103322218709) (lf 1157563659344281824)) (node (lf 53330676293663) (lf 864796144299262110) (lf 107598678076773038304280644) (lf 3391803)))) (node (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 123705863954577) (lf 1153027620231053472) (lf 1612349146718289990)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (lf 1532077) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 7822230220957885309074) (lf 98967321215016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607913) (lf 136904298930389) (lf 1153058410315284696)) (node (lf 981886983952621714) (lf 68723839311931) (lf 6510338079) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (lf 1351717) (lf 118211393151111) (lf 136905372803301)) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (lf 12684992653) (lf 5704933395) (lf 811091)) (node (node (lf 10671562903) (lf 136351522422836) (lf 10671562903) (lf 10671562903)) (lf 33538661834773) (lf 14967070875) (lf 14020088513050675347516)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 1008928926708908190) (lf 3326235))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1026919682362613892) (lf 7315628109) (lf 13429788191944442740780)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (lf 11879702671) (lf 102762974726246480931749908) (lf 1859763)) (node (node (lf 88520954929289) (lf 2064508) (lf 88520954929289) (lf 88520954929289)) (lf 135252682358950) (lf 68725718556701) (lf 210014103650366)) (node (lf 7010483411371519295630) (lf 4362592303) (lf 141302345441489) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 7449731143) (lf 7584210991)) (node (node (lf 117108257235091) (lf 123155772080156) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 12617996332616565440534) (lf 16712114389)) (node (node (lf 32437673615379) (lf 131956697071716) (lf 32437673615379) (lf 32437673615379)) (lf 1531963) (lf 139103322218653) (lf 3162371)) (node (lf 35736342732817) (lf 35738356260897) (lf 128108474425509) (lf 3244351))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (lf 53330676293657) (lf 141300197744829) (lf 9003074085041039229124)) (node (node (lf 918828892453732493) (lf 3424627) (lf 918828892453732493) (lf 918828892453732493)) (lf 128104447402121) (lf 14966989007) (lf 16040706222)) (node (node (lf 99516339658901) (lf 92369580261406) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 8191327264458147414166) (lf 16443547861)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 8265136760400524181660) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 1459212463857246212) (lf 7584161893)) (node (node (lf 44531361898505) (lf 3473789) (lf 44531361898505) (lf 44531361898505)) (lf 4094042157) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 123156577386536) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 1008925627905638552) (lf 1024123)) (node (lf 85837127537679366701088780) (lf 68723839311925) (lf 6376054815) (lf 3326229))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (lf 99517413531813) (lf 1695949) (lf 136355080077480)) (node (node (lf 3422740499) (lf 116557896908816) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 14295916691) (lf 2007267)) (node (node (lf 10671546515) (lf 123158187999296) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 53332555816989) (lf 141304224522429)) (node (lf 34636696838159) (lf 106115557073053) (lf 53332690051105) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3457381) (lf 84122371432581) (lf 84122371432581)) (lf 11745435815) (lf 14832738501) (lf 139104396091565)) (node (node (lf 46731190542357) (lf 125354526933016) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 8117540287063797563540) (lf 8121131109)) (node (node (lf 119307817394313) (lf 136353669906516) (lf 119307817394313) (lf 119307817394313)) (lf 4362510377) (lf 123709890978005) (lf 141304224686305)) (node (lf 18144022470673) (lf 12953575611) (lf 9445746397715736690848) (lf 3326259)))) (node (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (lf 88521357631633) (lf 106115557105825) (lf 9003074083391570215076)) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (lf 1044931881915957412) (lf 16040714439) (lf 62129856716849)) (node (node (lf 117110136316053) (lf 116558836432926) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 9076798001593970114710) (lf 2040055)) (node (lf 102815008776339) (lf 12819325083) (lf 53332690034775) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 125358554316997) (lf 7584161833)) (node (node (lf 82209907429028706310520840) (lf 3383707) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879686309) (lf 1008921229322190992) (lf 9445818464106941382832)) (node (node (lf 47830836371463) (lf 105565196386356) (lf 47830836371463) (lf 47830836371463)) (lf 1378133375302656018) (lf 1794139) (lf 1007675)) (node (lf 86322065875085) (lf 68723570810909) (lf 123710025162959) (lf 3326231))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 1679437) (lf 62129722662989)) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (lf 3154436111) (lf 981902380739747986) (lf 2023651)) (node (node (lf 14429642887) (lf 138551351017536) (lf 14429642887) (lf 14429642887)) (lf 1098977826827436180) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 88521357615255) (lf 139100905971885) (lf 12986944728738600452128) (lf 3326247))) (node (node (node (lf 684626317392527492) (lf 3457383) (lf 684626317392527492) (lf 684626317392527492)) (lf 95668787273862) (lf 14832738445) (lf 1080994217999302828)) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 9003002018649834291348) (lf 8389566549)) (node (node (lf 972861642219094152) (lf 131955757547606) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120606761) (lf 121510733455517) (lf 141303956250817)) (node (lf 53328528793625) (lf 106115691307167) (lf 1876069) (lf 3506485)))) (node (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (lf 106113677910169) (lf 1153027620231151792) (lf 7047012391)) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (lf 1044931881915941000) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 131951999451166) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 136904298930391) (lf 141303956185305)) (node (lf 981871590655615122) (lf 1548349) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 1543626759) (lf 3490133) (lf 1543626759) (lf 1543626759)) (lf 8264866511433774596240) (lf 5839118407) (lf 66527500738601)) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992677) (lf 1728595) (lf 1007715)) (node (node (lf 10268893331) (lf 123157382692916) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 14967087323) (lf 2072701)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 122609976598687) (lf 3244315))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 6241755205) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91277957943850287122137102) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 10330320810210796666888) (lf 1867876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16577454247) (lf 68725987057693) (lf 210014909087838)) (node (lf 122606352326807) (lf 9298010295745849426076) (lf 141302345490649) (lf 3162411))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 3288670247) (lf 6376005711) (lf 925807)) (node (node (lf 83417800140907063963435012) (lf 1277980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605713) (lf 1540282755446358038) (lf 7852433461)) (node (node (lf 17044376608787) (lf 131956428636256) (lf 17044376608787) (lf 17044376608787)) (lf 8120705049) (lf 123709890928797) (lf 1157563659344150720)) (node (lf 18143888220177) (lf 1581121) (lf 107598678076773038304280612) (lf 3178813)))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 1153027620096835744) (lf 1612349146718289958)) (node (node (lf 927828394321764486) (lf 3375485) (lf 927828394321764486) (lf 927828394321764486)) (lf 1532079) (lf 12396644407632502292496) (lf 132507192107217)) (node (node (lf 7822230218758660702340) (lf 105564391079976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030800529) (lf 123709622493337) (lf 1121531563521933528)) (node (lf 1286173) (lf 68723570860085) (lf 6376087639) (lf 3326223))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (lf 55528894308389) (lf 14362984647) (lf 132506789388457)) (node (node (lf 1543675923) (lf 86871082516496) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 6107619411) (lf 679987)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 9224371956933029675162) (lf 14020088513050675216444)) (node (lf 1302559) (lf 139100906021021) (lf 1008928926440472734) (lf 3522845))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1026919682631049348) (lf 14027432133) (lf 139104396091621)) (node (node (lf 29139004465171) (lf 1245208) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 12544308438262509764628) (lf 1728691)) (node (node (lf 119307817394327) (lf 117661971955796) (lf 119307817394327) (lf 119307817394327)) (lf 135252682358934) (lf 68725718491165) (lf 1720442135247568958)) (node (lf 8191075032088930599054) (lf 4362592287) (lf 9445746397716005191888) (lf 3326251))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 5302181903) (lf 909391)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (lf 62125695639569) (lf 119311441748119) (lf 16712114357)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 139103053717709) (lf 3187075)) (node (lf 53328528777233) (lf 4362592305) (lf 130307766132933) (lf 3309887))))) (node (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 106115691323553) (lf 9003074085041039229092)) (node (node (lf 918828892453707908) (lf 3506547) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121808009) (lf 16040730831) (lf 1974385)) (node (node (lf 117108525703317) (lf 98966650126366) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 9076798002144061571222) (lf 16443547829)) (node (lf 102814874558611) (lf 12819341499) (lf 9298167940976811278492) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 1459221259950268420) (lf 8121032805)) (node (node (lf 44533509398543) (lf 3506557) (lf 44533509398543) (lf 44533509398543)) (lf 7315267629) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 1117012018962530456) (lf 8389615707)) (node (lf 85837127663781805736230924) (lf 68723839311917) (lf 6375989279) (lf 3211543))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (lf 125905692598437) (lf 1794253) (lf 136355549880488)) (node (node (lf 82814444134824463330082835) (lf 117657408552976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 14698602707) (lf 2007251)) (node (node (lf 14429642899) (lf 125357211287616) (lf 14429642899) (lf 14429642899)) (lf 846776247694688404) (lf 68725718605909) (lf 139104127525053)) (node (lf 86441664369572614550798358) (lf 139101174472877) (lf 1585320401457348688) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3359079) (lf 92918464454789) (lf 92918464454789)) (lf 96218610196615) (lf 15906480325) (lf 132507057627309)) (node (node (lf 29138736029701) (lf 131951596797976) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 9003002018649834406036) (lf 8121131093)) (node (node (lf 720660063086346376) (lf 138552693194836) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362510361) (lf 139103322218715) (lf 141304224686273)) (node (lf 35736342749213) (lf 106115691405471) (lf 9445746396616225063072) (lf 3375413)))) (node (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (lf 106113677910173) (lf 141300197728417) (lf 9003074085041038983332)) (node (node (lf 9961593105863934074886) (lf 3424633) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560081976655523119240) (lf 16040845519) (lf 62129722695761)) (node (node (lf 99516339626117) (lf 117658348077086) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 123709622509781) (lf 2023639)) (node (lf 120407194820755) (lf 16845889723) (lf 6510338139) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 116561924366468) (lf 8121032745)) (node (node (lf 6493974569610265067656) (lf 3408255) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (node (lf 10256524826167014998022) (lf 1474612) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482931) (lf 6376104027) (lf 16980599003)) (node (lf 121506840682645) (lf 68723570745373) (lf 123710025162911) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 5436448837) (lf 62129722662957)) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 1744981) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 1736788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002857884217955877012) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 88521357615247) (lf 139100905971869) (lf 1585320401457250336) (lf 3375401))) (node (node (node (lf 756683911430455428) (lf 3506535) (lf 756683911430455428) (lf 756683911430455428)) (lf 1384489) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 46731190509573) (lf 92369446043676) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446959) (lf 1761367) (lf 8389566517)) (node (node (lf 972865490711134344) (lf 136353804124246) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120606745) (lf 139103053766813) (lf 141303956119745)) (node (lf 35736342749201) (lf 12819325087) (lf 59930162520133) (lf 3522869)))) (node (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 1153027620231151776) (lf 7449894983)) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (lf 163831125229612) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 6641530511650192507012) (lf 136350046027806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 123709622509721) (lf 9445854497302812360920)) (node (lf 981886983952629915) (lf 35738222026805) (lf 6510338127) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624773776) (lf 5839052807) (lf 66528037642281)) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11611185293) (lf 5839167571) (lf 1007699)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 1466515) (lf 14832853147) (lf 68727732019293)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 1008928926708973774) (lf 3277083))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (lf 1026919682631073957) (lf 7315497029) (lf 68726792429613)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 12544308438262509879316) (lf 2056371)) (node (node (lf 88520954929301) (lf 1966192) (lf 88520954929301) (lf 88520954929301)) (lf 16577257623) (lf 68725718556749) (lf 210014909087806)) (node (lf 122608365609119) (lf 1564735) (lf 141302345490593) (lf 3195179))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (lf 7046832169) (lf 7449747535) (lf 7584211023)) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 1540278906820018198) (lf 16980582645)) (node (node (lf 32437673631771) (lf 136354475212896) (lf 32437673631771) (lf 32437673631771)) (lf 8120508441) (lf 139103322218701) (lf 1157563658807279808)) (node (lf 35736342732825) (lf 4362592317) (lf 107598678058756990325784612) (lf 3309885)))) (node (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 1613893) (lf 1612345847780524070)) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (lf 12483674284) (lf 12396716465226540220432) (lf 132507057856721)) (node (node (lf 7822230220957683957892) (lf 1376296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607889) (lf 136903762026649) (lf 1153058410315186392)) (node (lf 33537319477275) (lf 68723570860061) (lf 52232909938719) (lf 3522833))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (lf 55528088969221) (lf 13826056326) (lf 136904835899561)) (node (node (lf 1812111379) (lf 98965710602256) (lf 1812111379) (lf 1812111379)) (lf 15906218125) (lf 5839151123) (lf 13651140117477859147826)) (node (node (lf 10268893319) (lf 1572928) (lf 10268893319) (lf 10268893319)) (lf 4094074901) (lf 1810525) (lf 114852565098911132447113276)) (node (lf 34636831121435) (lf 106115557138605) (lf 1004422578034032798) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3375461) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 14832771277) (lf 132507057823949)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 11745419407) (lf 121510599237829) (lf 9224480056518695862450)) (node (node (lf 119307280507017) (lf 123159530176596) (lf 119307280507017) (lf 119307280507017)) (lf 135251876954262) (lf 105180088500219139439820828) (lf 141304224751857)) (node (lf 8191210140627843104918) (lf 4228341791) (lf 8302034753247350751392) (lf 3457327))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 7449862223) (lf 909359)) (node (node (lf 117108525670547) (lf 131951865233436) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446929) (lf 122610110881943) (lf 16980549861)) (node (node (lf 10404369013426501148690) (lf 138553766936676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124083) (lf 121510330736797) (lf 3195139)) (node (lf 53330676293661) (lf 4362575921) (lf 130307766132901) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17c4c3c0650011 0xd6436883609313 0xd1c364835086b3 0x43c12783cb068f) (w 0x262e197835c86c3 0x26360878249068d 0x13d24c7c7250eb1 0x1adc2694991896e)) (q (w 0x1adc3ac49938e72 0x265e4508860932b 0x1b0c3a7499990f2 0xf041a5474f8ea6) (w 0x266e45688388ea7 0x214c4cec8a1113d 0x26862e58739133f 0x183a4d1c6550aa6))) (q (q (w 0x1d5a304c6090d8a 0x254059460f8cea 0x10c204ac44b010e 0x138c273865d005a) (w 0x130c380872f0e92 0x6a40658192934b 0x6ec1c4819a8353 0x16ac22549a78366)) (q (w 0x1b1c27249a98b62 0x12dc26b44e589da 0x3e4084800889db 0x26b645688aa9357) (w 0x1cf43ac89af913a 0x142a4d8c7250b4a 0xd2a282c5050d9e 0x267443c49b38d82)))) (q (q (q (w 0x26de34a8739136b 0x1d6a3aec6b50eb9 0x26124dcc7951156 0x1d224ddc6fd0e06) (w 0x87448c49bd8d96 0x5ba4dfc979129a 0xfb414f49c1842e 0x8540b743e787ce)) (q (w 0x27162f4861a9387 0x25644e3c51f129d 0x254a4e5c8dd1393 0x23744e6c9590a42) (w 0x22ac456888a939f 0x274e08684e693a3 0x20b24dcc9b91001 0x252a4eac839115a))) (q (q (w 0x275e4bb8917043a 0x1c7a3aec75d0c35 0x244238fc7210d82 0x5bc390c22f042a) (w 0x276e456885093b3 0x277e2e789dd9156 0x27863ca88810d7d 0x253a4f1c6f70e2d)) (q (w 0x25424f2c9530a3a 0x27a64a989e78a2e 0x24224ecc9d91289 0x5bc4ec822f042e) (w 0x21b443f883e93b3 0x27b6450882e93d7 0x276c41c49ef90a6 0x1f9a4f8c4f313b7))))) (q (q (q (q (w 0x216c42c47e78f2a 0x27ce387835c90b3 0x1c6a4fac7250ea9 0x224441849f78dee) (w 0x27ee35b875493f3 0xa7a4e9c70913a5 0x22b440049fd848a 0x2806398839293ff)) (q (w 0x23ca501c62712e5 0x28160b789c30416 0x2424503c22111d9 0x2272502c16f140a) (w 0x1e9c0974a09915a 0x23c408688f69417 0x283e186829e941b 0x772508c31b0839))) (q (q (w 0x11bc3a84a138416 0x285e086892e942b 0x22b443b4a19929e 0x1c7250ec8671437) (w 0x4344b24a1f8e1a 0x19743a74a219276 0x1e1e3c387aa9447 0x1eae36486d70e95)) (q (w 0x289637b870112c9 0x289e38187011261 0x2082514c8510b9d 0x110c515c7db109e) (w 0x1c2c38d4a2d852e 0x28c64ac8951145f 0x1c6a519c26906bd 0x1bf44974a358e1a)))) (q (q (q (w 0xd2a51cc959146f 0x28f60808a3b8666 0x105251fc1010011 0x9141a34a418636) (w 0x29161eb835c9487 0x1c0c523c3c30e99 0x135435984dc9493 0xa5c3c587dc89ab)) (q (w 0x1c74363850889bb 0x292e26084e68fbb 0xfac526c26906b1 0x14e1348052949f) (w 0x29461e787030e99 0x1ea2529c731053d 0x41c49847a99112 0x139a506ca0d020a))) (q (q (w 0xd2a52ac5810e02 0x1e2c3d64a57865e 0x2966156829e8f5b 0x25423f4c8a10fd1) (w 0x20ca52dc9590a32 0x16ea52ec86510fe 0xf3c1a54a5f8a76 0x298e132835894c3)) (q (w 0x20d24ffc9ff1155 0x153c4754a6590b6 0x24d4117892c94cf 0x257c117894094d3) (w 0x29b618d829494d7 0x2442537c5d70e99 0x223a538c2230416 0x27b44464a739122)))))) (q (q (q (q (q (w 0x29de2d7850494eb 0x1d6253cc8ad10cd 0x1b741af4a7b8e56 0x1ae43ac4a7d8d9e) (w 0x2a06397853c94ff 0x22aa3edc7db052d 0x2a0e3ab8a1b9436 0x1d22542c57b14a1)) (q (w 0x62429e4a878d92 0x29d438941898996 0x29d618d841a8997 0x27fe20089ff0c1d) (w 0x2a26110810502e1 0x2a2e0a081370011 0x2982546c70f06bd 0x22547c32f0e06))) (q (q (w 0x2a4e09f8a91826a 0x2a5611083c90839 0x28fa54bc8911145 0x1bec38e4a3f822a) (w 0x2a6e2aa873c9533 0x1cea54ec7250e79 0x26bc39d4a9f8e4a 0xb7416b84129543)) (q (w 0x2a9607b80089547 0x40c0b84aa78206 0x2aae2c984f29553 0x2352556c0c90011) (w 0x224441e4aaf83e6 0x13cc559c8b11563 0xf7c1f08296956b 0x2ae64448780956f)))) (q (q (q (w 0x19ba55dc0010fb2 0x2af6302860b0572 0x2afe1dd83cd053d 0x110c0008ab91039) (w 0x1e3444f873c9573 0x2b064cf873c913f 0x27f41a64ac38ba2 0x2b1e444881c958b)) (q (w 0x2aaa564c32f0699 0x2b2e41687951072 0x2b360c2856f0a79 0xef61de83d1053d) (w 0x173c1e8c9dd0eb1 0x1e22567c3dd0b36 0xccc06a47898f16 0x134c35d85f28f17))) (q (q (w 0x1e363c6882f10c2 0xd2c1f782b5053d 0x2186197898b069a 0x2b4608780fd0011) (w 0x2b4e45a88590b8d 0x210256ac99b1139 0x3f451d4ad790b6 0x2b6607e8a8e9477)) (q (w 0x2b6e1eb87230eb1 0x2a3a56ec335053d 0xfec4c74adf821e 0x227445885cb0e7a) (w 0x20f43ca878f10a2 0x1c9425b84f31072 0x1ce21fdc54f0dda 0x3c426b47958e4a))))) (q (q (q (q (w 0x1c62570c6f50aa2 0xf9420b4ae38dfa 0x27c64f885ca95cb 0x172a573c9ef0b95) (w 0xacc3524ac19582 0x276c2e54ae98d5a 0x1a94574867093b7 0x1ece3c987b28d4b)) (q (w 0x107420d83c507cd 0x126c2e74ae9841e 0x2bb607288f095d7 0x135a577c9f91145) (w 0x20d4578c73d0d6e 0x1fb43c787911146 0x1e0400047918fd6 0x1bb43c847838f06))) (q (q (w 0x1e3c41884d68f23 0x1fae37c86048f1f 0x20c625b8acb09ad 0x20d616e82d70829) (w 0x19c2565c6f90e31 0x2bce35386ad08c2 0x255a57ac18303bd 0x243a57bc9550c96)) (q (w 0x1ce257cc5930b36 0x35c26a4afb88ae 0x2bfe197834895fb 0x1f4a580c38f0dbd) (w 0x60c0db47d38f26 0x1e4e3c987ee9607 0xa5a3f7c42312a9 0x192439c4abb9576)))) (q (q (q (w 0x2c1e1288afe960b 0x135a3ecc7d9052d 0x110a584c73915de 0xecc14f4b0b903a) (w 0x2c3e1e08a56961b 0xa7a588c23b068d 0x23cc589c3cb0772 0x1b5c1c58ac4962b)) (q (w 0x2b1635b873c8717 0x215c43ec87f10f9 0x2c5e2e8869b10af 0xd2a58cc0e511e9) (w 0xad41a54b1b8056 0x2c7e3af8718963b 0x2c8637b87630e31 0x230a576c0eb15d9))) (q (q (w 0x19ac3034b238936 0x8140fc88f2964b 0x1df43bd8000964f 0x1df61f584128ef7) (w 0x172a594c4b71555 0x164c1fd4b2b8aa2 0x2cb62c989f087f7 0x22597c5110e39)) (q (w 0x164c2e54b31805e 0x2cd60c081b49667 0x242a59bc07b0169 0xc5c05a4b39824e) (w 0x2cee0c080d4862f 0x21445994b3d81fe 0x20c2599c1f90aaa 0x250a418c6f50aa2))))))) (q (q (q (q (q (q (w 0x2c2491c92306ca 0x3c44184b3f80ca 0x6040c383f29063 0x2a6628f8a989683) (w 0x2dc05784630955 0x2d0e2c084e688c7 0x29762fa8a5d09ad 0x1bbc1d681e91581)) (q (w 0x2d1e3258738968b 0x1cea5a4c4c10a0d 0x2ba5a5c6530756 0x1e459f4b4d85be) (w 0x27e16f809e967f 0x2c325a7c6fd0e39 0xad41e94b0d877e 0x1d5450d869696a3))) (q (q (w 0x2d562908b4e96a7 0x217a5abc4c109d1 0xf743ac4b59915a 0x4ec1ae4b5b8b4a) (w 0x2d7e577873c96bb 0xeb4078855b09da 0x1bec5974b618dde 0x2d8e16f80a0965f)) (q (w 0x43c5b2c2ad04b1 0xf041a58349083a 0x2a0c34b4b678452 0x2da633a864b1507) (w 0x4625b5c36b125d 0xac064825116ce 0x2c3414f834b15fe 0xfa438d851b065e)))) (q (q (q (w 0x2db6386876f07ca 0x13dc5b7c6bb0c35 0x2dce2ad84ec96e3 0x1b443a585ff0691) (w 0x1bf438f871b0d96 0x2dde064811896eb 0xd22517c515145d 0xacc3a586d7055a)) (q (w 0x2dee5af84d696f3 0x2dfe3928b7d8ab6 0xac4d94b818dda 0x2e0e360832f15fe) (w 0x1c945c2c6750ea9 0x2e262ad84d6970f 0x5de0bb81791459 0x1a62455cb591155))) (q (q (w 0x2e2e3aa8b599436 0x28ae2218a2b156d 0xd6a55bc8911161 0x146c38d4b8d96da) (w 0x1dac38c4b8f8df6 0xa6414d83f29723 0x2e561f4829e9727 0xc0a74b9787ca)) (q (w 0xad452b4b99800a 0x2e6412d82590dfa 0xad6364835a84b7 0x1bf45cdc76f145d) (w 0xcbc5c6835e973b 0x2e7e54b8862971b 0x28bc4a84ba18e76 0x2c6c57f4ba38ede))))) (q (q (q (q (w 0x14225d2c32f1637 0x2e9e38781470992 0x1ce25d4c1470011 0x3945bf4bab8d6a) (w 0x13140044bad8dda 0x128c253844a975f 0x135a5d9c0b11763 0x230a4eac99113aa)) (q (w 0x1694476405980b2 0x5544a7899101ca 0x1f4443f87b1107e 0x2b2411d805904f2) (w 0x8c4091814f0192 0xd741e081e3043a 0xb5c16e88350836 0xcbc277825f02a2))) (q (q (w 0x1c6c28d8ae30c46 0x9b4386876f0dfa 0x94414f405984de 0x2bfc1a5811916ce) (w 0x1bf438d851b065e 0xf94586870d0ede 0xc026826b1316 0x5441378059000e)) (q (w 0x216c43740598e1a 0xa7a3d8c8410c42 0x219a5b3c3b5078a 0x192c30e873b1412) (w 0xd22504c6eb0bd2 0x2ed614d833104b2 0x2e3637e870d1719 0x1bf45c680591745)))) (q (q (q (w 0xd7a02cc15104de 0x17725d1c04f00a2 0xac00445898b12 0xcbc1a58aff0192) (w 0x26043198b68976f 0x28b2319c7250ee2 0x25625b4c67d0cfe 0x1665b5837700b2)) (q (w 0x21ac34b889110f5 0x16602c893e90f7 0x10fa5b5c2dd04d9 0x2eee2838bb98916) (w 0x21ee325887b0c39 0x2daa5dec04302dd 0x14241af835d1746 0x88c08f4bbf8286))) (q (q (w 0xc021816f02da 0xd7416e826d000e 0x19d45044bc186be 0x19d443d4bc38e4a) (w 0x841a6487b8bd2 0x1a5a5e2c10902e2 0x2f1e2fa89999332 0x1c442e089cf0e3d)) (q (w 0x186a5e5c76f1793 0xfa45b34bcd8cea 0x2b925e7c41b083a 0xc54184829f16ce) (w 0x19d434b4ae5979e 0x19d43d884f297a3 0x2f4e35a861a8f63 0x1cfa5eac1790a65)))))) (q (q (q (q (q (w 0x195426d8bd795de 0x218a26dc6eb0842 0x9cc5e348639122 0x17a443d86eb0c96) (w 0x2adc4354bc78cea 0x2e2e3928b8a956f 0x105c20e831507cd 0x21b643f886c97b3)) (q (w 0x2f6e25085ad0bc9 0x9b414f83e506b5 0x2da25eec309062a 0x1d7435f8655064e) (w 0x21bc443873f17aa 0x216c44e88491162 0x20f442088ad1122 0x1c942f484fb1072))) (q (q (w 0x123c34244fb8b4a 0x2202247c5e50d56 0xca435f83430fce 0x207444487810002) (w 0x1294225852d0886 0x123c21a84370942 0xa8415e84db09f6 0x23d414f855b01e2)) (q (w 0xf5c1f283e9072a 0x1c9420d841d179e 0x12dc485800b17ba 0x48c09d8a93027e) (w 0x8f45df8bc112a2 0x28e44ad89550bd2 0x8bc311871104de 0x1bdc37086c90d8e)))) (q (q (q (w 0x1bec4a786fd0df2 0x190c290876f0e36 0x1dbc38d86f904de 0x4fc136448f8a42) (w 0x136e1ad835d05ae 0x123a0bbc08b02ed 0x2f2c46e84fb8e1a 0x1cea296c93f00b2)) (q (w 0x1be4321473f8c96 0x35c5c0475d8e36 0x25c42d289188f03 0x10c00f806e8fcf) (w 0x20760b7816b06be 0x5aa41cc87f10c9 0x1c7241ec16f003e 0xe1c5a848418df2))) (q (q (w 0xd1a42dc34d0696 0x3e44c44865820a 0x2206116816f02d6 0xf9a5a8c2d70835) (w 0x2f2e20b841d0626 0x1d345eac6d70695 0x134c26c853f01ae 0xfa418a829e97bb)) (q (w 0x2f7e20b841d07ca 0x223a5f0c30916cd 0x2a5e389873d152e 0x222a5f1c6e30e4a) (w 0x14fc5f14be59336 0x2fa62ad8be297cf 0x13d24e8c9d10e25 0x12dc5f2c71317ca))))) (q (q (q (q (w 0x2fb61f2829e97d7 0x26425f7c1830725 0x27444c74bf19566 0x225fac5a517e7) (w 0x142c0678ba39746 0x841a3450b8a0e 0x1341364bf7803e 0x16602c88dc97f3)) (q (w 0x21c234846f0c09 0x176c058864717f7 0x12402186cd1102 0xcbc13684db027e) (w 0x41408482590646 0xcbc57f834b055a 0x104c20b877104de 0x2c325fec22f1546))) (q (q (w 0x9ae5fe89ab04d6 0x22444518af70e75 0x1c943718713111e 0x2a4c129862f12b6) (w 0x8bc16b841b0ee2 0x2ffe1e18395161a 0x1c4c37186e712cd 0x9e43e8887f1126)) (q (w 0x59c28e80550c5e 0x8ec12f822f02d6 0xf0c197834d17fe 0x2a4c4e7816a8fa3) (w 0x18b45e1897d04a6 0x1dc44c0832f069a 0x261458682d70836 0xe541e1826b0fa2)))) (q (q (q (w 0x97c11785c117fa 0x1da431989848fa3 0xab4128841d12fa 0x2bfc1f2829f0c67) (w 0xb7458683d7045e 0x2ffe26584ec97fb 0x1072600c65d0e95 0x2c34601caff14b2)) (q (w 0x300e1178c02980b 0x300a603c0431355 0x19d44b14c03961a 0x20bc3ab8b891813) (w 0x223444888a11162 0x1b8c3928713111e 0x23e45fa88ec9817 0x1872605c6e31816))) (q (q (w 0x22b443389570cea 0x302c35d87131116 0x145c317895b0dc6 0x4344d5804302de) (w 0x101452b80d7020a 0xf9460187690ee2 0xb741a98bfd07d6 0x8bc12f87d107ae)) (q (w 0x25c45e3896c8fa3 0x10744b587690ee2 0x2c3457f82ad04a2 0x219e1f283e9053e) (w 0x17044f384b713c9 0x30143b4895a93cf 0x2ff61f483e5045e 0x35c0828b8911d9)))))))) (q (q (q (q (q (q (q (w 0x2284586882f0696 0x1c4c2d2888d121a 0x14745fe86e317e6 0xfa41f583d7065e) (w 0x2c343198afe97fb 0xfa41f283d7053e 0x18cc3178bfc8c67 0x2fa447a4633845e)) (q (w 0x300e4f2895b17fb 0x25844bf8be911f9 0x273c3178c029817 0xd2c3a983950786) (w 0x1704319835902b2 0x18ce3e8832f13ce 0xcc44f3c2d914b1 0xd4620e834b06a2))) (q (q (w 0x18ce2e0863313d1 0xd7c387862f10cd 0xcbc1178a9306b2 0xf943b48c0490cf) (w 0x300e4ad8a5987d2 0x23b4450882f1711 0x2fcc38985a5111a 0x2432417c6e7096e)) (q (w 0x20bc3718bf597ea 0x35c1f583d71806 0x8bc0b5810d020a 0xcbc5e288670c5e) (w 0xcbc5e28a93045e 0x4342744867845e 0x30163738bea9807 0x2f144338a9306b1)))) (q (q (q (w 0x1ce2433c22f065e 0x2c442fc4c0d95de 0x30462d28bea981f 0x304e36286db0691) (w 0x305636286db0699 0x305e38484c11805 0x105a3c4c7890001 0x2c3260cc39507ae)) (q (w 0x2d441ad4c1b8612 0x14b44ac4b5187d2 0xd5c4334c1d87ea 0xf944f34c1f8d82) (w 0x105c20e83471843 0x5ac60f8b51161a 0x219a60fc32f045e 0xfd429681510fa2))) (q (q (w 0xc4c549881c8fa3 0x105c20e83e5053e 0x9bc60f8b0d0212 0x30743e886c116a2) (w 0x23fa40ec22f065e 0x1cd46058be9178e 0x18dc31a897a90cf 0xe541e088669817)) (q (w 0x2fdc54948679816 0x2f1c4b14c1f90ce 0x5c460f8bc792c2 0xd7a60fcc0b02d6) (w 0x2a4c603c16f180e 0x307c611c32f0212 0x1c1c384881d0ee2 0x307411787d10d82))))) (q (q (q (q (w 0x302c4178950983f 0x30945fa895c984b 0x302c1a380d7020a 0xf5c1f583e513ce) (w 0x2c3420b841d17be 0x1b041978b510dc6 0x11245b14b518e0e 0xc8c1c980b1032a)) (q (w 0x104c1ad8aa3053e 0x93c01381bb172e 0x219c5b1c32f068e 0x4fc0af81351526) (w 0x9b2433c26f0276 0x309e16e8bf58086 0x219c1af898b02ce 0x3092433c32f04de))) (q (q (w 0x5644c583d707d6 0x219e43380d7020a 0x176c4338c0b178d 0x1c1c5a887710bb2) (w 0x145c31986c10d86 0x54460e8c1f0a3a 0x219e1fa852d045e 0x1da41e18a59082d)) (q (w 0x256a52cc9851376 0x54440e86330e06 0x20761fa852d10ce 0x50c3f38beb12e1) (w 0x5aa5a8c1230276 0x1c244b38b51180e 0xcbc3e886c10dc2 0x1da43b889830c6e)))) (q (q (q (w 0x14b44338a59103a 0x1d6a3e8c22f07ea 0x1f9c4588bc78cea 0x223c1eb83eb1122) (w 0x1b845a887131316 0x145c31989670d82 0x260c31b87d10a3a 0x296440e87690ee2)) (q (w 0xfd40a8852d10ce 0x1bf451a4633845e 0xecc1df8b948fa3 0x5c240ec41d0836) (w 0x4fc09a89ab1312 0xbf446788679102 0x20743b787711302 0x2e2447c2eb045e))) (q (q (w 0x57c549834d004e 0x223a52cc32f02b2 0x18cc0a885c1139e 0x2e56117881c911f) (w 0x232a5f5cbe911fd 0x232e5f582fd1786 0x232c4b08bc312c5 0x1941ca83c117d7)) (q (w 0x5ac0b88a9317ee 0x1b0438387091846 0x302e611816a980f 0x223c388826b06b1) (w 0x262417e88c684d7 0xbf44624c1d92da 0x307441789631312 0x1c3c13583d707d6)))))) (q (q (q (q (q (w 0x41407c810d1816 0x2a4c0b5816f01ae 0x9d41178c07178a 0x223c5ca8771065e) (w 0x262631982eb04ee 0x260c17e886711a1 0x2e543b487711312 0x219e31982eb045e)) (q (w 0xd6c16f80b71195 0xe541e08405161a 0xcbc175826f16c6 0x1b0409a813f0276) (w 0x57c0ac87070d86 0xbac40e8a9313ca 0xe541298bea9197 0x29643a9834b069a))) (q (q (w 0xcbc0ac8a931196 0xfa45fa415985d6 0xcbc360898b06be 0xb7c5fd80b49197) (w 0x1b34037864704da 0x9641ac898b0086 0xd341df84050042 0x59c46587530696)) (q (w 0x20bc4f448cb865e 0x25742d2890c905f 0xfac3718bf3105e 0x1b044c5882f87ae) (w 0x9aa4c4c10501ae 0x35c0828989105e 0x9bc2e081591196 0x17643b8871104ea)))) (q (q (q (w 0x147428b881d0bb6 0x18cc1758277111e 0xa7a0acc867045e 0xf943608349056e) (w 0x24c1ac835f161a 0x26ac05c80b70092 0x2d4446888cb02c6 0x260c4b382fd0dce)) (q (w 0x1da43b885db02b2 0x1c44433851d103a 0x8bc137832f111e 0x24e319827705d6) (w 0xfca0acc09703c1 0xf744d8426b870e 0x18ce010825884ef 0xd2c1a3816d0e0e))) (q (q (w 0x219e14e83d2905f 0x223e38382530699 0xd6a465c4950bc9 0xb741af498985c2) (w 0x100252cc32f1316 0xa7a4dcc6751372 0x2d8e365873114b2 0x9aa5cac5e90c39)) (q (w 0x2e225f5c98b14b2 0x2fd637384b70996 0x25640498373127d 0x2c7658e834c97f7) (w 0x26e2603c2fb1371 0x2fea605c5a507ba 0xf5c1ac4c1d8fa2 0x308e3ad8c1f84be))))) (q (q (q (q (w 0x85c5f58b93105d 0x20be4c5832f02d6 0x142c02185d702dd 0x2302285c1091356) (w 0xe545884c2585fa 0x1c3c285835e9623 0x2332285c143065e 0xd6a17cc2fb05f2)) (q (w 0xf4c14e838704da 0x1c343b0826f0446 0xcbc1a58b1d027e 0x2f1454943d38dfa) (w 0xf4e37e832f07a6 0xea42ad86ed04ed 0x4fc4d583d29853 0xf4e5fd8c1d0126))) (q (q (w 0x14b44a488811849 0x309660e876b0126 0x23d4615c3a91701 0x258c1d48c0a985b) (w 0x256c6168a0d121a 0xe3c2fd86df096a 0x2e4c1f9834904b2 0x5bc4e081e317d6)) (q (w 0x26ac440804305f2 0xd7c37e871d0672 0x35c4c58a59065e 0x20bc0868109020a) (w 0xf4c612826f0e1a 0x30743b587610126 0x7ec4ff438f97f6 0xbe446383a90e4a)))) (q (q (q (w 0x220447c897112da 0x30941eb81050a16 0xe3c1e9898b105e 0x2fec3b0876b0e1a) (w 0xbe660e809304de 0x7821c7c809100d 0xf4e1f8835905be 0xb5c1ac450b842e)) (q (w 0x24e049893e8bf7 0x201e0a885c1139d 0x16945ad8ab309e9 0xab4190482f8e4a) (w 0x24c1b988069103 0x21845f5409385f2 0xbe6197834b14b2 0x201e08c800704d9))) (q (q (w 0x23724b8c14d1751 0x27fe04989c186ee 0x2fee38689cf0e35 0x307637e876f1469) (w 0x2562579c64515e5 0x30964ff893f183a 0x30b64ab82fd1185 0x3241a6825b0c76)) (q (w 0x13410e8231029e 0x14545b68ae30836 0x1bf43b78b8d0e1a 0xbac1378c2512b2) (w 0xcbc4ff809300b2 0x12dc5d6425b927e 0x10c02480ae96db 0x10741148806984b))))))) (q (q (q (q (q (q (w 0x146c5868ba50696 0x2e343868c1d14b2 0x24fc4ac86fd0ede 0xbac137832f04b6) (w 0x1664ff809300b2 0x96e10e83e70835 0x201e00380030231 0x1d6a4ffc04d06b5)) (q (w 0x22444354b8d956e 0xdc404988dc90d7 0xdc446e405980b2 0x2dce3718b728127) (w 0x139a617c5211839 0xdb44974c318ae6 0x10c0044c3380b2 0x30de02c892e986b))) (q (q (w 0x30e61e383b7053d 0xcdc28480450011 0x2fca61dc70f0dba 0x20f461a4bf38dc6) (w 0x3c45c44c3582de 0xa741ea4c3d8dea 0x30cc4ac429d8532 0xfa42fd841a87ab)) (q (w 0x275625b89d48bf7 0xd741ac83371869 0x30d601184e89867 0x2d8261fc3eb06b1) (w 0xd9449f4b618e4a 0x4ec41789069883 0x12dc37b893d0246 0x1c3438d86fb1262)))) (q (q (q (w 0x2f0402c83d50a42 0x1b2402c826f125a 0x1484386871b0df6 0x1c7a621cc4107aa) (w 0x310c1ea852109f6 0x1f0640487c089f7 0x5aa550caa1131d 0x310461b4c438276)) (q (w 0x13ee1ea84fb0ede 0x28bc36386c9177d 0x2f02622c70d0a42 0x148428386dd0982) (w 0xd7a5e0c1430e1a 0x20f46198c3b184e 0x31145e085d702de 0x16413789330286))) (q (q (w 0x13ec1ea870d0a42 0xd7c02f8b6a984f 0x30cc17e8c3b1182 0x175c4a4816f107a) (w 0x50c6228bc10ed6 0x309c1b289230a5a 0x1c34290805904de 0x1c7a02cc4fb07aa)) (q (w 0x1c3402c876f091e 0x24ea02cc3d50a42 0x23a21eac8d906ee 0xf561ea836d06d6) (w 0x30dc247c36b11b9 0x1c945ad405980b2 0x256c1d488f489f7 0x110c563880c8a5b))))) (q (q (q (q (w 0x306c5ef45d7884e 0xc5420e481d903a 0xd4420b48c1877e 0x2e244c143518786) (w 0x16944c7492391fe 0x9c15b8258958f 0x27e024809e856f 0x262a5b5c6fd15fd)) (q (w 0x1bf45644bc18e1a 0x306e3868ae29593 0x305a597c70b165d 0x4143a94c178a26) (w 0x26ce36889b28ea7 0x2c92527c149149d 0x1c345ae4b258dfe 0x2cfe10f8b3e96bb))) (q (q (w 0xad2601c7091805 0x1bb45c442b58d82 0x2de61e68b789713 0x2f2a1c5c6c30715) (w 0x189443d4bcb8432 0x2f0e3128bc290f7 0x268a608c6e71821 0x15545a249a38dd6)) (q (w 0x2c263768b08968b 0x2822430ca5910c1 0x1b9c5a84a098c4a 0x2f763818bdc96a3) (w 0x23c2c7850001 0x1e8406340018efe 0x1dfe3ea8296818f 0xb5214bc7d7052d)))) (q (q (q (w 0x1f8419642d58fbe 0x1f563f1832c8f43 0xe12196c7e50659 0x206422143858fe6) (w 0x1f7e40d84428faf 0x110a3f0c81f0885 0x208c22147e39042 0x1f9642285328887)) (q (w 0x14ca3f9c8470a65 0x220c35f45339092 0x206e44286be9033 0x1efa35fc8870d7d) (w 0x22b43f247bf915a 0xe1645083848fcb 0x20623f9c8a10fe5 0x21fc16a48199142))) (q (q (w 0x206e448881a85ab 0x1e7a3dec8090f79 0x2024063479f9012 0x202644c8810818f) (w 0x1f5a3bfc8990efd 0x226c00047d79132 0xa5e44d82968003 0x1e5a3efc89b0fbd)) (q (w 0x22243e447979112 0x2036444880c8f93 0x1e82408c8891029 0x21d443847a19112) (w 0x1f8643a87e0902b 0x205a3dcc84f0f71 0x213c4144817909e 0x1e164278784903f)))))) (q (q (q (q (q (w 0x1e723f1c84f0fc5 0x1ffc3dd479d8ffe 0x1f363ff87cc8f77 0x1e923ccc7ff0f31) (w 0x1ffc3f847a58ffe 0xcb63ff832c8fe3 0x2de23ffc6fd1749 0x111c4d248218e06)) (q (w 0x20a60f98ace9047 0x252422c70f177d 0x18d44aa40958006 0xd3458e8632908f) (w 0x21264cb85f48c67 0xd6a39fc6eb0e7d 0x308c5ca484f90b6 0xaf43a648718cea))) (q (q (w 0xccc1a648758cda 0x42c004487f8496 0x1b944b0488381f6 0x115c51648858dce) (w 0xa9e2fa85f7054e 0xd32443c6751271 0x224619788898492 0x18c44aa48998e06)) (q (w 0x258431889629137 0x22b613480089143 0x274a43ac8750e91 0x1ba449b49a5975e) (w 0x5dc0e54acf8dca 0x5de0e5808d038e 0x2de64ab82ff1185 0x105c183831317d9)))) (q (q (q (w 0xfa420d4ba5883a 0x2e9461c8307177f 0x308e20f84ea97db 0x1c3c0a68c2506bd) (w 0xcc40158348984f 0xb6414f8bb5976a 0xd4420e84171042 0x30de40584249867)) (q (w 0x30ee1a382b70375 0x265c4ce8bab0be9 0x12e455c4bab8dd6 0xae43364c458976) (w 0x1d2c3a6834908d6 0x294a623c6cb0da2 0x294e3a7874d0566 0x1c2c37d85110e35))) (q (q (w 0xf0c3818c329893 0xac15c82589867 0x1d3436b83490696 0x2ed41a54c4b8e9e) (w 0xc1c14f4bb58662 0xf5c20943138626 0x313e2c78a7a989b 0x314624b84990885)) (q (w 0x2b32629c6d50a11 0x16ce39785b3098e 0x196e3f188730cb5 0xd72566c9dd0b95) (w 0xcbc62ac14b07d6 0x316648b8c578e1e 0x172a62dc54109a5 0x135a62ec5410b1e))))) (q (q (q (q (w 0x21444f689ad132a 0x278262fc5cb10a6 0x1cc43a64c618bde 0x319608984e698c7) (w 0x2f32633c11509cd 0x1ec0574bcd8bd2 0x12642e84c698122 0x31b61ef875898d7)) (q (w 0x17ca637c6750d29 0x1c9439f4c718c96 0x31d64b3896118e7 0x2eaa3fac7f50761) (w 0x1cf263bc64b0a9e 0x31ee1cf8c798e52 0x31f6375864b0f29 0x31fe16382c90ead))) (q (q (w 0x320616382c90eb5 0x320e24f87d71049 0x642128789101d 0xe0c3d087d8990b) (w 0x321e2f488188f43 0x322632a84210f19 0x187a63cc39b18f1 0xb145ca4c8b807a)) (q (w 0x11fc30d4c8d8592 0xf04481447f88f2 0xf0c52b4c8f8786 0xec6454c918e06) (w 0x324e2f485f29917 0x325638183c315fd 0x325e1a786d70e99 0x32661ec872d0eb1)))) (q (q (q (w 0x17ca642c4d11909 0x1c0c64b4c9b88b6 0x32763848966992f 0x278264fc6490e91) (w 0x199412c4ca18bd2 0x32962cd85ca9947 0x3272653c59b17e5 0x1c3c4c54c9d8e06)) (q (w 0x32ae1eb87589953 0xd8e1b180510a19 0x1e32656c23b0bf1 0x1d5a3c6c44f08a6) (w 0x11942c34caf8e5a 0x114c4c94cb189d2 0x21cc32c4993889e 0xe9c55d46598fc6))) (q (q (w 0xbb417887da90e7 0xbc61f5841485db 0x141a659c3951539 0x245a65ac70f12e2) (w 0x44c52b4cb78296 0x17ca65cc7090782 0x11942184b9f973e 0x40465dc4e709d2)) (q (w 0x1cc43a54cbd800a 0x134c2f88738997f 0x2b36566898e8be3 0x962660c59b1231) (w 0x330e37e8aff0ffe 0xa7c55f86650e95 0x331e3928ac0998b 0x2e4c6614cc98b36))))))))) (q (q (q (q (q (q (q (q (w 0x2c2a5f5cbc117d6 0x317a665c5970b1e 0x316a666c55101ca 0x14442734c5b8972) (w 0x153c2e54ccf8982 0x256c2a78c5e99a3 0xc54184829e99a7 0x335e112841c99ab)) (q (w 0xd1a2e4c8530b91 0xc2c05a4cd98782 0x3376393873899b7 0x172c66fc9ef09ad) (w 0x2e54138869699c3 0x1d52671c87d0bea 0x19d44eec5cb13ba 0xc2c04b80b499cb))) (q (q (w 0x44c589834a8617 0x33a604880ae99cf 0x1d2c58d8ca30691 0x10c2651c6cb0da2) (w 0x11fc2e74ceb88ce 0x33b601f843888ff 0x33be23b84730c35 0x7405a447f88fe)) (q (w 0x16642e74cf1816e 0x33ce132835a8b33 0x1c4a54bc6b7152d 0x172c67ac85514e6) (w 0x33e61d2873a99ef 0x1c6a266c0d30999 0x225267dc70b0a32 0x4341a54cfd90b2)))) (q (q (q (w 0x34060828a8e99ff 0x340e0fc85551341 0x2982682c76d0e3d 0x341e36886c1020a) (w 0xd2a684c1ff1655 0x1c945a94d0b820a 0x1d844fb4b538cea 0x22bc4ce873e93ef)) (q (w 0x343e37d84e89a1b 0x2a0e32587251505 0xd42688c5a513a9 0x344e3b483518e06) (w 0x1d222e9c5d314dd 0x345632e8a6f8eca 0x148468bc70d13ed 0x346e2b984e49a33))) (q (q (w 0x2efa68ec65d0e91 0x2f7c1db8c3919aa 0x34863868b8e9a3f 0x1c7a691c9ad0c1d) (w 0x5aa692c5210ede 0xfac20b4d278286 0x34ae022843e9a53 0x34b628385090b5a)) (q (w 0x2a62690c76f1a41 0x266c27a4d2f8e1a 0x34ba699c8511a63 0x267c2e64d358c46) (w 0xd7c021816c933f 0x192c5cf87409a6f 0x172a5cfc6f3074a 0xcd41f94d339a66))))) (q (q (q (q (w 0x34ee0a185069a73 0x2d162cd87251689 0x263c392889f115d 0x69a44fc555075a) (w 0x1adc560445988b2 0x27b437a8c3d075a 0x34f62a785cb10a6 0x5c268fc7671a3d)) (q (w 0x1d8c38d4d3f80ca 0x40c0dd4d418dee 0x1bdc3af871a9a87 0x351e1ee8bc69a8b) (w 0x35260a18a7d0a11 0x2c5e17f849b162d 0x1c2c2648bbb0a11 0x84c09c816e9a97))) (q (q (w 0x166c5e34d4d80be 0x21444d68d4f87ba 0x189c4934d518ba2 0x355667a8b2a9aa7) (w 0x2dd4651cca3188d 0x34ca5bacd410786 0x43452b4d578a7e 0x9626adc7091ab3)) (q (w 0x5c26aec02f0c02 0x34ca6afc16b0082 0x109a6b0cac10d6e 0x9626b1c77b1016) (w 0x9b26b2c34d163a 0x1ec05c4d6785be 0x19ec3968a2c9ad3 0x13cc3ad875908f6)))) (q (q (q (w 0x13aa6b5c99b135a 0x1b8c67a4d6d8986 0x359e0248d669adf 0xd2a6b8c1e106b2) (w 0xf142094d738e12 0x7cc2ca85ce9aeb 0x35e631d87189aef 0x35ee04b82d7015d)) (q (w 0x224c4c2e51311 0x35fe0a28d7d8292 0x2f026c0c4c10a11 0x360e197870d13fe) (w 0x34c26bcc75f1af1 0x173c41488510d6e 0x192424a86aa9053 0x1bac3188cf49a63))) (q (q (w 0xed41898ae899eb 0x361e1e885ca9b0b 0x1d526c4c7631891 0x1bec2924d8b8cf2) (w 0x186a6c6c7190e3e 0x2e124f5c4f913d6 0x363e2e78851135a 0x35e26c8c70d0e31)) (q (w 0x26f637c865d137a 0x31c62f486eb18e1 0xb8c12c8bf70165 0x365650d86949b27) (w 0x2f2a6cbc675170a 0x2c746ae4bcb9b0a 0x266c53c8b709abb 0x34460938d1096e3)))))) (q (q (q (q (q (w 0x9b26c2c1271821 0x308457f4d9985ae 0x1d3a610c417083a 0x2acc5c24d9b8ae6) (w 0x8a42c44ab389ea 0x2fb61188bec8b13 0x223a6cec3cb160d 0x348c44e4d9f821e)) (q (w 0x36860a68d809a47 0x17d2691c7251a45 0x34ca6d1c5e90c4a 0xe344f34da5897a) (w 0x139a6d3c41d082e 0x1bec6d4c4e3005a 0x36b60348aa89b57 0x2cc26d7c1f90ba1))) (q (q (w 0x36c61a3834b0666 0x154426a4db389d6 0x164c6844db581ca 0xb9e17381e09a13) (w 0x36de2ca81e91a65 0xd1a4e9c51d13a5 0x1c1c43f4db98496 0x36f61e4874e9b77)) (q (w 0x5aa6dfc31b1529 0xf243a64dc1842a 0x369e6d383469b87 0x30c26e2c42b09d5) (w 0x1d845424c318e02 0x371e10e8416950b 0x3726283848b0a11 0x372e38585110a0d)))) (q (q (q (w 0x3736284848b0b75 0x1ac0b34dcf8a0e 0x11942744dd18426 0x32c42734dd389ce) (w 0x37560f985ca9963 0x141a6ebc6fd0695 0x7226ecc503009e 0x14446ec4ddb83c6)) (q (w 0x1c5a6eec70b0982 0x1c5e38585150ed6 0x14226efc65d0c0d 0x18c1494de1809a) (w 0x37961018aea9bc7 0x2d0e38081071685 0x172a6f3c3e70825 0x172a6f4c53f03c6))) (q (q (w 0x1bfc68e4deb83da 0x37b618d86ae9a3b 0x3e419984c901a9 0x197465f4def826e) (w 0x2a062d48a80997f 0x3002523c769148d 0x1b543a44c018dfe 0x117423084e31be3)) (q (w 0x85c2df4df38e02 0x2f363128bcc8b7f 0x37d63b586410e3d 0x1d6a6fbc56710e9) (w 0x1a0435349df93be 0x37ee13786449bf3 0x140a6fec5950b95 0x4140da4dff887e))))) (q (q (q (q (w 0x132c2694e018442 0x4342898a4a9c07 0x35e637c8d789497 0x21fe38380f910fd) (w 0x34b2702c33706bd 0x1c344204e078992 0x34de09f8d369c13 0x382e37d851f0e35)) (q (w 0x17ce2f9853f193d 0x16ea58fc6f7163d 0x14421f4c9f8a6a 0xd72707c48b1c1b) (w 0x1c042714e118dba 0x1c241a64e138ae6 0x1146a44e15821a 0x16ea70bc70f0086))) (q (q (w 0x1c3c5a44e19888e 0x382e3868e0a9693 0xd3270dc10d1921 0x59a70ec32f0e0e) (w 0x6341c94e1f8446 0x38861258e1c831b 0x1c3c31d85191081 0x92c19883489c47)) (q (w 0x283e1808a0e9c4b 0x154457081e915cd 0x153c39289a095cf 0xf3c4794e278dda) (w 0x38ae39289dc9c53 0x7cc45e4e2d8a9e 0x8145574e2f840e 0xf243b3874e955f)))) (q (q (q (w 0x38407987889c63 0x1314080878a9c67 0x159c2638a809c6b 0x6661c681989503) (w 0x27271bc387053d 0x27c1ac80470276 0xac00f828a808f 0x27e0cc81dc813b)) (q (w 0x66639283ad1535 0x5aa54dc3ab0e79 0x11743544e398a46 0xea45604e3b8862) (w 0x4244474e3d8aaa 0x390625b882e9c7f 0x33ca721c2af0139 0xf5c5ae4e4587d2))) (q (q (w 0x392628f8c029c8f 0xd2c1ca8be709d5 0x22225f3c709021a 0x28ca725c709022a) (w 0x42444c4a33829a 0x393e36380d49c9b 0x2ffa728c3e914c5 0x27ec27a4bff8dce)) (q (w 0x394e70b816e93f7 0x1d2a72ac6dd0699 0x105a72bc5770cda 0x4241a34e59842a) (w 0x2e365c6861c9cb7 0x10ba72ec6fd19f5 0x162c5c24e5f88ce 0x1c942c98b849cc3))))))) (q (q (q (q (q (q (w 0x1c942c987549cc7 0x13b62a784ec9ccb 0x38926f3c2151bcd 0x59a733c7070766) (w 0x39ae09f8e6980c6 0x1c7a6fec1ed1bf9 0xafc3364e6d8a42 0x153463542bf88de)) (q (w 0x39be2c985c698d7 0x106a738c57b0e99 0x12142f34e738456 0x158e22885629ceb) (w 0x142273bc33517dd 0x146450f4bb99772 0x1b1c36488449cf3 0x39ee37b8cfa908b))) (q (q (w 0x5c273ec3e906b1 0x121c3424e7f80d2 0x2e12740c6a70d5e 0x102c1ac4e83956e) (w 0x1bec6674e8582de 0x372e2608dca999f 0x2e52525c7091495 0x1c1c6ce4e878c4e)) (q (w 0x37ce22f8df29b3b 0x368265fc6ff197d 0x1d7c4de4da18e1e 0x291e3818a46937b) (w 0x28ca633c70918cd 0xf047004a338e1e 0x38963838e249c03 0x32f2411c56b1045)))) (q (q (q (w 0x1c3c6a44cbd8e12 0x352e0038d4a9a93 0x311a0ccc6ef0331 0x1bb46444c478d82) (w 0x1e36378878c9913 0x132a673c70919cd 0x1acc54b4e898dc6 0x328e3608ca2952f)) (q (w 0x36ca625c7031895 0x1da45f64db38e12 0x33163818cc497db 0x33324c9c6ed1325) (w 0x1b8c67b4ccd83f2 0x20a62c9882899ef 0x1c6038800300e5 0x1ce25984450961))) (q (q (w 0x46e08d80050241 0x4862dc84490b79 0x32f2258c373123d 0x155c64444b3898a) (w 0x16f6228878c8b73 0x227a3c6c5571325 0x1c345f5489f8dde 0x2fae1228c949327)) (q (w 0x32262a0854d0885 0x17a411e86f30bed 0xf3c5ea8a50847b 0x294638085810226) (w 0x6ea65ec62f123d 0x1b5c53042bf857e 0x3a2e2bd88f294c3 0x1b7a746c641163d))))) (q (q (q (q (w 0x119c3a74e8f8bd6 0x300c6ae8e149d23 0x43438d86cf0da2 0x19046c84d5d8a3e) (w 0x3a5629385e09d27 0x10c274bc1091525 0x18066e9802f0c02 0x239274cc0630011)) (q (w 0x1d3a74dc3771c36 0xa4274ec665079a 0x297a74fc06304d2 0x122e28485070916) (w 0x297e3898cfd0ba1 0x49467ec4351571 0x134a750c99109e6 0x1e246b184430a8e))) (q (q (w 0x155c57d84d29ac7 0x21ca57dc99d13da 0x135c269873d0032 0x3d2439c99d13da) (w 0x34fa3bdc77b0f46 0x3e40b547a38212 0xcbc7254d3f826e 0x147411781709d47)) (q (w 0x3a9e2aa8be29d4b 0x13aa754c58709d5 0x226c4ab4eab8862 0x3ab67518a929137) (w 0x103414582671619 0x3abe004806302ce 0x3a8c086887f0496 0xccc7574eb19d5a)))) (q (q (q (w 0x3a8c0868709069a 0x2413383589d5f 0x59c2018ea3161a 0x3aaa759c10d1d5a) (w 0x38d40cb84470a6e 0x8547598eab898a 0x3a8c086870902ce 0x3ac475683c10766)) (q (w 0x3aae3848eaa9d67 0x1dca754c4311d51 0x16dc1734eb58786 0x117c75a82e78d52) (w 0x3ad6222841b08d6 0x119c22e82e70ee5 0x3aa42228eb509d6 0x3aac0c783e70836))) (q (q (w 0x18c00484c51c6a 0x283c75981650512 0x3ab47588eaf161a 0xefc1e183b30782) (w 0x144c751810d0e12 0x4343848a570a3e 0x99e133828a831f 0xfa4132815d06b1)) (q (w 0x18c09f816c85cf 0x22754c18f021a 0x5c2755cea31bc6 0x3aaa756c40d050e) (w 0x63c756824b0966 0x99c14f4eab821a 0xccc0048063141e 0xd1c1a683bf0766)))))) (q (q (q (q (q (w 0x99e751810d0e12 0x92c75184b30011 0x99c13e816d009a 0x2a42756c18f021a) (w 0x3aac144816d1d52 0x63c1338ead1ab6 0x23b20c7c10d1d46 0x22ea133c8bd03fa)) (q (w 0x99e13381e903e2 0x17826adc49b12ad 0xb3c34c4e759cea 0x1adc6c54ea9858a) (w 0x3aae2878e129b17 0x6d417182bb1c6d 0xaee0ef8a130366 0x284e0808dbb0965))) (q (q (w 0x38de02680510a09 0x3ab602080450a09 0x28b25accb590eb5 0x17dc2fa84570c9e) (w 0x1cac2ce875488af 0x77610d81dc9d5f 0x3ac62ce85a31459 0x3ace36286d909d5)) (q (w 0x3ad62e784510b95 0x278e385875f13c5 0x25ba6a2c70b1a89 0x238275bc8e90a26) (w 0x3ade75b85110a3e 0x28b441382f5093d 0x1a3423b8eb98fbe 0x3aee16485cf1d6a)))) (q (q (q (w 0x19e426e8c890b99 0x3af616482f70d1a 0x3afe03182690525 0x21644018ebb0801) (w 0x1d6c0f987ed0fd2 0x166c3ac872d189e 0x146446f47e987ba 0x322462f47ed92ba)) (q (w 0x259c3af89629d77 0x3b0437d8a1e9d83 0x3aec4e58ec38e3e 0x263c0f98d4f0cfa) (w 0x13741b383690d62 0x1d64396875b0592 0x255a75dc3dd0b36 0xa8c75d86411a9e))) (q (q (w 0xd9448f87e90686 0x166c3ac86b114fe 0x26e44ab4ebb87ba 0x166c1b2891f0c82) (w 0x3b160f983dd1d76 0x3b1e473851f12c5 0x23ac764c75f1d25 0x3642765c6fb0a3e)) (q (w 0x3b2c4b38ec10dee 0x26e4760cec31d8e 0x247c1b3898f1d8a 0xf740f9859b06ca) (w 0x1d7c6c84ec39d76 0x263c4ad89570dee 0x203412084269d8b 0x13645858a2d0036))))) (q (q (q (q (w 0x3b1433d86791d6a 0x1cb4627875b132a 0x200c4f687590d62 0x200e200880510b2) (w 0x26e44bd824116d1 0x100440288591d6a 0x3b0c40186410c7e 0x1cb4627875b1d76)) (q (w 0xd9448f87e90686 0x1d643588a7f03e6 0xda44ac83dd0b36 0x72401a87888fd3) (w 0x3b40d080dd038e 0x71c01a81c881bb 0x38cc076c17d006b 0x3742b180e10343))) (q (q (w 0x110c3eb87bb1096 0x172c2e78eb508ee 0x201442c88010f7e 0x158e1b4895881bb) (w 0x98a400c365123d 0x322c3e5c7850f96 0xdc3e54803817a 0x200c0e381cb017e)) (q (w 0x15ac6e640378c26 0x110c3dd81a0817f 0x5f409881c68343 0x1e0c00087b50f4e) (w 0x1e9e32089568263 0x173c75a84770341 0x210c4cd87c110a2 0x32220d0c0e101e2)))) (q (q (q (w 0x21442e585cf08ee 0x3c471981310f7e 0x3ae2098c0f301c2 0x72a23bc5cf1d6a) (w 0x18e4645861f0072 0x322426980370842 0x1edc3dd88150fc2 0x27b453c803502fa)) (q (w 0x217442988510f82 0x19f416481f308ee 0x1c4435a86b10262 0x1cb407980e101e2) (w 0x1d6c0f98c4f0eb2 0xd61ee859b132a 0x5f417a808f0391 0x1e6c3da87d90f82))) (q (q (w 0xf423b878310ba 0xd455584f508f6 0x38407882c9132a 0x1d6439681a101e6) (w 0x166c0f9875b189e 0x3b43c2403587ba 0x21743ed87c10f72 0x3cc01a8ebd05ee)) (q (w 0x313c0f980f101c2 0x1d6c16487590e5a 0x1fb201ac59b07ba 0x3b0201bc7111d6e) (w 0x100401a8d4f0f4e 0xd9c1b2880101ba 0x313c4c7875b03e6 0xf742cd87590e5a)))))))) (q (q (q (q (q (q (q (w 0x321201ac5630fd2 0xe142e6834302f6 0x1a44326872d064e 0x1f1c2fa85f7052e) (w 0xfc14582630476 0x19d40358b9504be 0x17a45e682ef05ee 0x25544ab8b790de6)) (q (w 0x22bc4cb87930b36 0x22d442c88b110d6 0x188c1b2840105d6 0xe3c400863f0c82) (w 0x7cc1ee8035116e 0x237201cc36711ba 0xdec1f940dd86ce 0x4d42a0835d145a))) (q (q (w 0x125c00489cb066e 0x287c4ab82ef05ee 0x1c344ad86f7163e 0xa4c132826907ea) (w 0x17a45c640ed85d6 0x4c6346869312aa 0x4c44ab8b1f12b5 0xa4c12f80ed049a)) (q (w 0xd9c2e58369052a 0x173c75a870d037a 0x3742cd88b510b2 0x100417588010072) (w 0xf7401a88b7071e 0x2c7c5bc40ed83e6 0x1c34076806b12b6 0x1004400803901ba)))) (q (q (q (w 0xf7401a88b7071e 0x153c4a740ed83e6 0x21642e580ed0263 0x37454c859b116a) (w 0x1c340f980350072 0xe634286a8806b 0xd61b4803512b1 0xd7c076c265053d)) (q (w 0x5ee36586d70e62 0x17a433a86251719 0x1f643e482628343 0xbd637b8ec88593) (w 0x3822193c51513ed 0x150467043858c7e 0xcec3bd43f38b1a 0x17bc05e803d1032))) (q (q (w 0x13cc4c880190346 0x135c269873d0e72 0x22c44f6899d1562 0x1c947168e65115e) (w 0x11de2c986f1096e 0x158e2c1856f0895 0x132438781470a0d 0x18e62328e908adf)) (q (w 0x1d2c3a7872f0b09 0xa4c010828c8d23 0x1e6e36b8a868f27 0x23da1eac3d5123d) (w 0x2d223d3c0eb01c6 0x10fc28247b58286 0xaf415984188f6f 0x1d5423a86948567))))) (q (q (q (q (w 0x21f444589ad0cf2 0x450547b99126 0x1efe05e877a8003 0xd641ae826515b9) (w 0x45427547c78e1a 0x49c27a47cb8e12 0x50c1af47d98b4a 0x1fb60a08e528fd3)) (q (w 0x1432401cb690ead 0x1c9430748058d8e 0x205633a8a82901b 0x1d5c4c785a116d1) (w 0x2a1e12f835a9417 0x2f32329c6531459 0x2fe41ae4b498866 0x42c7524b7986b6))) (q (q (w 0x3216085817097f3 0x59a645c70d1a81 0x16448f4dcd8206 0x3a4607d816a9ca7) (w 0x5b2026c04d1779 0x5ba5dec13701f6 0x2d0406a4eb98286 0x3aae2608eaa9683)) (q (w 0x15cc38084c11b51 0x3af653e85069d77 0x17d2760c13b06b1 0x59a154c2a90556) (w 0xb445164ec3827a 0x205631288149d8b 0xd626ffcdd91bfd 0x1b441a44ec98286)))) (q (q (q (w 0x34ac0b44ecb8d82 0xa0413641698a12 0x1446f042818086 0x37863258da280a3) (w 0x338a766c54316d1 0x228c4528a7910c6 0x1d5a671c5e9113a 0x343633a87251a1a)) (q (w 0x1cfc34b83f90c1d 0x21b44ce88771166 0x19d4325886914f2 0x41c0b543f98e4a) (w 0x3b462c58e369d9f 0x10fa55acab51709 0xac12a404b8096 0x165c33e875484ab))) (q (q (w 0xcdc0a28b3c9da7 0x108c2fb4b3d898a 0x5c2fb423f847e 0x3b5e1ec8cae9dab) (w 0x16f632685bd0d35 0x3b6623a86790d31 0x3b6e602815317fd 0x49609281290f11)) (q (w 0x1ca6394839d0e75 0x1a6a76ec54f19ed 0x114434a469b88a2 0x22344ce86510e72) (w 0x1f6a228c89310fa 0x106a76fc3db07b2 0x12dc57d4ee187d6 0x1da42bd8dbc95f7)))))) (q (q (q (q (q (w 0x3b8e1d68be89b7b 0x1872772c1051c71 0x19d45c28ee78d6a 0x3732775c25f1dd3) (w 0x8c2174dcd80d2 0x3b3e1108ece9ddb 0x143259dc3371675 0x153c5f14eef808a)) (q (w 0x3bce21f850c9de3 0x1efa3dac5130f69 0x10dc27b4ef5807a 0x39c277bc1250f12) (w 0x134a77cc765079e 0x27d264dc4211936 0x168c2798efb88f6 0x1f8442685609dfb))) (q (q (w 0x10d4757864b0ac3 0x29e45e6867517a2 0x224c43e888b135a 0x11cc2a08b0a8fc3) (w 0x173c2798eb50b96 0x195c39d484d896e 0x38a61e18e289dff 0x462780c3830fa9)) (q (w 0x3c0e6488c950056 0x3c161e187691895 0x8a43b4857b1d29 0x3c1e1bb891e9d2b) (w 0x1df420e87691221 0x1c8c5c24f098786 0x3c3661f89189e17 0x3c3e10782291221)))) (q (q (q (w 0x110a788cc9112fd 0xf8a77dc5471df6 0x27d45f9837d05a2 0x1f5277dcefb17c6) (w 0x2bec2214f138f0a 0x3c562ce85a30e4a 0x328278bc3a71dfd 0x11ec2218789018a)) (q (w 0xf44d689f50e4a 0x9c61388b94818b 0x328608283c11875 0x1072062c5470189) (w 0x23ca78cc3c30ed2 0x24b478dc94d1a02 0x1d9c43888e69e3b 0x23ac64785ed1896))) (q (q (w 0x153c29f812311b2 0x8846504f1f8aa2 0x323c62589031943 0x3c8e19787529e43) (w 0x3c96110822b1175 0x1d441eb86cb16f1 0xa8415c888b1ad6 0x96438989750532)) (q (w 0x32546258b1b0ece 0x156c4bc87030786 0x328447d85490ab2 0x238c25b86e70a7e) (w 0x2ffc793c32f1e0e 0x3c2c4ba4f298bda 0x3c2e1e18a231492 0x307e7748c1f178d))))) (q (q (q (q (w 0x26b4785876712ea 0x4fc389888b14f2 0x25e464880f90012 0x38fc373853f0ab6) (w 0xcbc383875311f6 0x3ca44b98bff1e17 0x3c1c49a88e3128a 0x3c6e78d88da9e53)) (q (w 0x240c3b3887111fd 0x3c6c78f8ca11e42 0x15442a7853f0bda 0x1e246444f1f8246) (w 0x1d6c483847b0256 0x3c8601e83d707d6 0x105c3b388711271 0x23c41e482211e42))) (q (q (w 0x3c7c1ea892d127a 0x26b426c84f30846 0x48c4f6899b14f2 0x1c4c602888d1116) (w 0x3c1c25b86e70e22 0x12c479485510a9e 0x23f2438cbff00b2 0x340447a4f1f9942)) (q (w 0x1c1c79189029e43 0x3c1c46e8f1f1e42 0x3c6c2a785510a7e 0x15442a788711e0e) (w 0x3c8602c84b11e52 0x2b6e3a68adb082d 0x1b2c3918cab06b9 0x3cae5cb835c9957)))) (q (q (q (w 0x19245e882751dd1 0x9d637f8cab0ea2 0x19ac14f8aa31cf9 0x9d436b83350ea2) (w 0x21f456d87671272 0x224c0918a79135a 0x8843898c051116 0x24dc47886ff0792)) (q (w 0x3c841ea892d127a 0x1c4429f854f0aa2 0x1642588f290dce 0x32b213acbff10e2) (w 0x21c63a78c970c92 0x240c650870714ad 0x11ec34a4adb991e 0x3c2c7934c9788e6))) (q (q (w 0x16425888e3128a 0x1b044c54cab9e0e 0xe541eb812314ae 0x2f8c5f98c05195b) (w 0x12c44a28c9112f2 0x9d406b8cab00b2 0x1cb46364cab8672 0x11ec395844298db)) (q (w 0x24d273ec75b0eb2 0x32ae655805906da 0x2cac07781e90001 0x3c6c4964b2b817a) (w 0x3c6e64888d89e17 0x1d54780847b0fc5 0x173a53fc6b914fe 0x3c0673e84730382))))))) (q (q (q (q (q (q (w 0x3c86396837d0eb1 0x3c062a68f011911 0x4bc23d87ad1911 0xf43968c6d0eaa) (w 0x82464080ac9e4f 0x1ea43fe87c307c6 0x11f409785cf0f0e 0x32247808e7d08e6)) (q (w 0x2b6793854d007a 0x23aa104ce391e35 0x9e223ec93d15b6 0x822167cc81059e) (w 0x9e23c3c08f1bb6 0x1f6c3c382f30c32 0xb3e2e0875b059e 0x82678d8f250411))) (q (q (w 0x7143ed82f30155 0x1f8c16783e10382 0x173a055c03d0246 0x82405581f108e6) (w 0x1eb40be812f08fa 0x3c9c056879d0f76 0x14fc2a6854f1e16 0x4c00b84d318b6)) (q (w 0x2f43bd800d0032 0xdb413a8b2b01ae 0x2164279803d0962 0x1e7c4f6899b135a) (w 0x225409187d30f82 0x301444b888d1116 0x1c4465585c10e26 0x12dc27786e7099e)))) (q (q (q (w 0x151c585400d9e0e 0x15ec47a40138aae 0x3a2c4a240ab92a6 0x13cc00c8ef4815b) (w 0x222c4f6899b09a6 0x1b9c3898c05111a 0xf459541c5896e 0x22544cd885909e6)) (q (w 0x1b9c3898c051116 0x23b2104c1c5096e 0x1d9c4a24275842e 0x116c34d42cf8eca) (w 0xbce76c852f0ac2 0x25e44a28c951269 0x11f62c9800c88b7 0x784048809b008d))) (q (q (w 0x4fc488872107d6 0x324407c80090b4a 0x238c4bc8945126a 0x342c58f0708fa) (w 0x38fc258805906da 0x3c1c4718973126a 0x24d2297c05906da 0xdb402c852f065e)) (q (w 0x1812297c00d0b26 0x9bc23e46058da6 0x1a6e05e800088fb 0x23ea3c3c1330011) (w 0x295c3a9839517d2 0x24d44a28707065e 0x3c1c02c88e312e6 0x11f406b826f06da))))) (q (q (q (q (w 0x238c10e88d48f3f 0x8bc47d47ad8e42 0x2c3c47d47c38442 0x2b6e3b8881c8fa7) (w 0x1e7c2974b0f91fe 0x394c4a2479f84de 0x9bc00685931657 0x32062a78bfe98b7)) (q (w 0x35c2655cd6703c1 0x3c8c476813b07d6 0x359e29f8f1f0e0e 0x238a6b8c14906b1) (w 0x1eb41378d671ca6 0x104c1588d429acf 0x1245b3829f0012 0x78416f81830302))) (q (q (w 0x4ec1f5835903be 0x359c46c88f1120e 0x1d4a158c53f0f5a 0x2fd415847538e0e) (w 0x162c1b68f0717fe 0x16942c98c5b0f3e 0x9bc297826f001a 0x1d02158c26f0962)) (q (w 0x3182297cbab1622 0x1c9478a8795065a 0x27b44ce84d318f6 0x12dc389888d1116) (w 0x9bc1b6800d0dce 0xec2196c0df0562 0x3044f043b18552 0x1e543d285ef01ea)))) (q (q (q (w 0x134c21187251e2a 0x223444589ed133a 0x3437384b70e26 0xac41378f0706da) (w 0x23ea196cbff065a 0x238c49a89451942 0x1cde39b8c608f3f 0x1e7a3fac77f0fe9)) (q (w 0x14fc2a7855b1ca6 0x9bc783836d065a 0x9bc25882b10bda 0x25e46488934865b) (w 0x1e7c06b8bfe8f3f 0xdb402c847d128a 0xac5b2447d865a 0x3244782845b1e12))) (q (q (w 0xfac6558f0c8f3f 0x1e7c47589190276 0x30e420b479f8f5a 0x1da409d83eb0bf6) (w 0x24d446c893d120e 0x169459587ad0f3e 0x162c1b68f070b26 0xac42f6826f001a)) (q (w 0x12c423e853f065a 0x83c47f400d84de 0x5d406342b19292 0x22344ce852e818f) (w 0x96a196c64b0e26 0x11f63b8831b1182 0x3c3c47d821d11d9 0x1e7e1328b0c8a5f)))))) (q (q (q (q (q (w 0x18f412386610c0d 0x91c33086089183 0x1a414a4b118c7a 0x283c2094b2b885e) (w 0xedc5074bab87ce 0x281e10a8a0698b7 0x294c73387311cad 0x28441808821141e)) (q (w 0x284638183c31e32 0x107420b83e5141d 0x30e45078bbe98c3 0x17d25dfcc61076e) (w 0x27c0f04c7b8bd2 0xc204dc1390136 0xe943a0409f80f2 0x32ae03588c28e83))) (q (q (w 0x350e31e865d0c11 0x23626b3c5e90bed 0x2bb657688d301e2 0x376e49b80eb11c9) (w 0x1d4403d807d0cd9 0x9d447d4e578376 0x192c2fc427594e2 0x29c604b80ae8bf3)) (q (w 0xa7a526c13f1499 0x2422745c3050622 0xa7a503ca070416 0x6ec0da807b0306) (w 0x293c0044ed9877a 0x24ac48c894d1deb 0x84411489089257 0x1c1c1258afe9e03)))) (q (q (q (w 0x26cc1228f2a9e0b 0xfbc14f4f0b868e 0x3c7e6ce8f1987e2 0x3c8e11483c918c1) (w 0x395a62dcc5b1dc1 0xd2c1a386d70496 0x82272bc703079e 0x8266408edd1db6)) (q (w 0x1a6a6bac30d1ae9 0x1b245f7469b81e6 0x172c0ff81c497df 0x71637384b709ae) (w 0x21642e581e31c71 0x1c4c5ff889501ae 0x1b9c38884ef099e 0x3b6e60281230b82))) (q (q (w 0x22344f683690389 0x1b9c389889510b2 0x3b761228afe838b 0x3c9649a8e2112e5) (w 0x234a793c1810575 0x1c9c3f94f2995a2 0x18c0c080089e5b 0xaee0b382bb00d2)) (q (w 0xa2a063c329018d 0x3945b943298082 0x3cbe2a78eda96e7 0x17ee63085fb1871) (w 0x8262c9854f0411 0x23aa798c00d123d 0x110a78dc8db1e36 0x317475a812508e6))))) (q (q (q (q (w 0x164c0a980e90b9e 0x3ccc1048f1a9e67 0x21642c98c0501ae 0x222c4cd8aab112a) (w 0x82625b86e70e26 0x36e478884231d41 0x23ca750c4b7191e 0x3a8479ac94d151e)) (q (w 0x3bd44854ea19e36 0x256c0938adf01fa 0x3a8446e893f11ea 0x222c4cd8aab007a) (w 0x11546408593180a 0x135c2a8854109b2 0x22344f684b70412 0x24bc79886e70e26))) (q (q (w 0x20c36b8a148413 0x6ec1a58e57048a 0x28564c68703068e 0x2d1c1ca84d1181d) (w 0x2394473864b0e7e 0x23543d68e2108fa 0x303e06b86e711c6 0x266c25b8ef71e29)) (q (w 0x303c07480db1116 0x3cc43928997133a 0x8243738713111a 0x3a477b4c0f8b4a) (w 0x303c46d8f1501b6 0x222c4cd888d096e 0x1df2607c6e70e26 0x32061e08183141e)))) (q (q (q (w 0x244c56d8de11229 0x6d411d8c811222 0x16941e08db9068e 0x1b9c389888d132e) (w 0x20341be83b09903 0x23f41d8c73f0bd2 0x23ec56d8e211246 0x320429787250e6a)) (q (w 0x26b44ce89971e62 0x1fdc26b853f1116 0x168c4f684b70fc6 0x1c94389888d15f6) (w 0x1694297859d0dce 0xec448a4c8197ea 0x3bd4488891315b6 0xf0407e810f1e0a))) (q (q (w 0x26b44ce89971e62 0x168c3f187f71116 0x1c94389888d15f6 0x1694297859d0dce) (w 0x23f417587e08763 0x2ab23f0cf050efa 0x283c1328c3f013a 0x248c3f083b3161a)) (q (w 0x23ec4768adb149e 0x1cd47988c810762 0x12dc26b872515f6 0x1b9c389888d13da) (w 0x2fd42d282090a5e 0x60c5d543b1981e 0x240a48a588fc3 0x9140c18181053e)))))))))) (q (q (q (q (w 0xd1c4d9898d036a 0x3ac41958ef68fef 0x1cec16187370cae 0x108c3fb8395162a) (w 0x1b9c25b8e21128e 0x242429f899b0e4a 0x3b2a195c8f30b4a 0xfbc58a829f048a)) (q (w 0x5241af835907e2 0x3f4087800904d2 0x23cc780832f0656 0xec44a288db1212) (w 0x136426b8bf51e2a 0x82479884b7181e 0x2bec4ce89ed0b4a 0x1c4c4458725111a))) (q (q (w 0x1f840da432b8dce 0xcae195892e8763 0x104c23683190105 0x1f841f383b10362) (w 0x244474a87e68763 0x240a39bc58b0762 0x92439b88fb1a26 0x323c2978347048a)) (q (w 0x23ac3d68d128e6f 0x133c39b80e511c6 0x3be450a473781ae 0x23cc1a58f010dae) (w 0x3943818e29015a 0x1cdc4a288db129a 0x32444df40ad81ae 0x1fde3b48a108e6f)))) (q (q (q (w 0x25e2491c8e311d6 0x5144954a119922 0x344c48c832f1e56 0xd1c4d982450492) (w 0x1b04444892a9757 0xcbc786835b028a 0x2c3448c83e904ca 0x2844444cbab0786)) (q (w 0x1cde00687371757 0xf9c61f839301d9 0x324065817b1216 0x133c1978beb1e06) (w 0x3b64df83c31e1e 0x2450780cb1401 0xcbc78483c30492 0x25e422d8a4f07d6))) (q (q (w 0x2e0c54349bf9222 0x2ec33a81191d0e 0x4940aa80570f12 0x108c221819d03ea) (w 0x21f426c85bd05e6 0x23443d989ed14f2 0x225c446888b1126 0x1c4c5ff82eb0632)) (q (w 0x25fc4c183eb0efa 0x133c3fb8adb1232 0x16742d286e7096e 0x3c1419789230b46) (w 0xaf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1106912743459221716996),(6,544992735355641897),(9,1783494178157273166),(26,436884902009806879),(27,1121515609998917656),(28,72846488539933675269521582),(35,927845987111796879),(37,13826056335),(38,972869339471618183),(40,9076770979996205637767),(41,7305671843998910709895),(43,11299966350948410565929545988576188096716658784159889109983252),(44,1843241),(56,92369178460297),(57,131956429430928),(73,10201079849),(74,4422080338314117699579800034803847),(77,4503234736435614099234905578946695),(78,792726454291046533),(79,59243416400319521383055493),(85,139103052759068),(86,2765583716401093101103144656589048168763867157),(95,344406633628672050464643844893978744045718),(98,4605274043955888842970944533696984877157769220),(99,1072080858955935917306779172883),(110,10201079861),(118,262728064474495013169810673256677029445662),(141,954862087519273109),(144,123160269340830),(146,1842020078028251140),(152,116556621946973),(172,67102393539577835217404049),(180,4990007617582793573196550827589780),(187,47521807583999111658370392702410997777),(189,1139548705978130582),(196,9224371956933029240979),(198,75564874335441879278280851),(199,8265100717857529208985),(204,1711436584387518493),(208,508962289538809894),(212,837758051981418645),(226,2454429082889943008314411484454936),(238,68010268423848631332905102),(260,376370345786158610431770886196),(286,13134550210372348321833),(287,881448370657337264749968433157),(298,810742502202318997),(301,9445746381770133438623),(307,711654512695975969),(309,864796144500588702),(312,108202919607635417109962789),(314,725163659088871452),(315,37783211921961261162004511),(320,97318457368713),(331,216057927548972),(334,1135011022027219100),(339,484581366410975945541715262895598315356196),(340,107598678058756990325727277),(344,8855162322339282550812),(345,9445800424966601416864),(346,16443228326),(347,125355601207437),(349,4503239676710975954417577771581588),(351,594282856124500891624589729940),(356,2140029502325107515398),(359,1157564208629153856),(362,128452426897000134244352014),(371,8006756218936638054553),(374,1819489987478298665),(376,1153027620096835743),(378,139104932995241),(380,9076897068139441995924),(389,72845455265533977341075596),(393,106115355779217),(395,72845455256526777146785932),(403,1139547611433017559),(404,6494015113553259978887),(405,3083235781338718643508370158911540),(406,3671482606295977316798508206694492),(419,103366241058964),(424,9445872482560035258516),(428,12752044182),(432,99517413433477),(433,609133602644441519251971555463),(450,136904567357609),(453,9261116804849248575636),(455,3547457),(472,3914970570949589658394512000712836),(478,139100905914525),(488,194071990353982),(489,999895335282401430),(490,136351522816152),(499,106115691282591),(505,287231408923033159851550441492),(508,13245325257006266490945),(509,4612122915425703477313),(545,224306412503116),(552,933444573054567718107344601165),(555,484581366593525060521805575663115454234660),(556,703177750449056501326776868884),(557,8264880003536931782708),(561,594278926303732231058777817224),(571,309518259008063673663643885592),(574,72846082535908822301802655),(575,108211847831765446487040032),(581,609134207144267343705889005718),(583,10200981545),(600,11275280449),(601,1026939476591943827),(613,187474853658728),(614,981902380739747991),(618,1531274456545656852),(621,9076653866062714306713),(622,224854020571180),(626,990910679573102740),(630,102763306875732796166021140),(637,1720443782971269151),(642,999917878962077846),(645,8302034728504513470614),(662,138548934615101),(663,869283245211238428),(665,126941712488478997090025498),(688,37480242601799905253621788),(689,139103053660317),(695,122060287959187),(708,348491018973000083529987739477332681302177),(716,12986944721041146249247),(729,1139531116677685405),(732,15385147564608570695757),(735,68010305583082145873928345),(740,15348127970173423058976),(745,76473782561664169179316385),(747,3689754181594427990020),(760,63145226128570631869835850936364998738),(761,484604630923350162772048779752244475830340),(764,881451091183207301929778053156),(765,9445872482559229952150),(768,604185167070210948325298184340),(770,9261364533069216522436),(772,1062977070777794724),(775,210014909112382),(793,73752887527039391577047177),(796,1153060606586691772),(809,309519165997544756920166334510),(812,33853944789827131569438764),(813,37480722248671019093557292),(840,5192923329947888899567644306800796),(845,25691629156803867679301638),(850,633901471333153050184327495884),(863,15790962430028167135282),(907,9187577559523157352663),(911,140754200363224),(912,869283249036984350),(916,14020088509751603191861),(923,2152268304174799407229136145014827264917372958),(927,14020088513050473963580),(928,114852565071885135562416181),(935,1153060608667254972),(937,8449478080004806123673),(942,77380440041902439904510120),(957,15717068780756244143063044),(958,869298093987987615),(959,213858904293420),(960,5497692730653615292445),(961,218254266122244),(962,222652312633348),(963,716156463525970052),(964,224851335888900),(965,7748447747163028619411),(966,14021056788617746849869),(967,15532680978203457241108),(968,11400650838089163833364),(969,1044931881915957381),(970,1711436585663037532),(971,3252489),(972,3350793),(973,1153060608667254963),(974,3350799),(975,869298644079419559),(976,2324523968508660645906),(977,7969808679346279424133),(978,3350805),(979,954848886466486293),(980,3252503),(981,1153060608666992819),(982,869283245211238424),(984,34155991750266805004320806),(985,3547417),(986,122060220833945),(987,8191327264457878585478),(988,13909394532861196697679),(989,3350811),(990,3547421),(991,15717068780757343856017412),(992,3547423),(993,869283249036984348),(995,1121500772364001430),(996,3252519),(997,8117526774614708363397),(998,3350823),(1000,140754200232117),(1001,73752740007131645353918492),(1002,1819486138784964626),(1003,213861052039244),(1004,1540278906819698713),(1005,222105241501740),(1006,75264709114048806460637334),(1007,216060075294796),(1008,477901681024119831346986328219),(1009,222657145061452),(1010,124826092304153396034289690),(1011,1135024764445753439),(1012,1108003717779865753),(1013,9187541525778134745284),(1014,972895727750684807),(1015,125350030385157),(1016,3350841),(1017,126035018123768025208995866),(1018,19345063877848428137775132),(1019,9335065917328211648672),(1023,136901815607429),(1024,11274821685),(1025,115456917184116823381458988),(1026,9076901588234025877654),(1027,954848893111279751),(1028,3187015),(1030,210015110438974),(1032,3252551),(1034,563012082606784560),(1035,3318087),(1036,15385134060406556999730),(1037,15532708012996233412658),(1038,1153054008711487648),(1039,3318097),(1040,1153060604975915181),(1041,9445872508950864920789),(1044,29319661219447289413885974),(1047,4612077876679308206102),(1048,3579060210201176481821),(1050,1153027620096827559),(1052,3481957),(1054,972865490711134341),(1056,1121531562716602584),(1058,1103500670391353497),(1059,125352446599209),(1060,126034796825896133218549796),(1062,980554909204157112351554445344),(1063,5111776360371108715396042048372884),(1067,3023201),(1068,3514721),(1069,623995531359238162279860240532),(1072,9076897062090651648148),(1073,3449189),(1074,846776246755106969),(1075,9298023808193663434908),(1077,3449191),(1078,3481959),(1080,484604630923275869447128457227154668429380),(1081,4649875535350175317282579530438710212998348806),(1082,633901773896676373164203933900),(1085,563012082606669862),(1086,3481969),(1087,1031423831812808851),(1088,8855301943827497287845),(1089,117108257235078),(1090,125358553636981),(1091,131953475838004),(1092,37388452334689640938622477491920764958),(1095,1031423832416747653),(1096,1098977826223325317),(1100,1139510222869659781),(1101,131956697145449),(1103,4612122919272450531357),(1104,8855464092651978825812),(1109,3137893),(1110,92919940923524),(1120,9003096601389706879145),(1125,9445746397715736297553),(1173,76167713679534486024683550),(1208,14429642884),(1219,689131017068421254),(1220,135255970693295),(1221,135252682383510),(1222,846776247090651269),(1223,210015110283326),(1224,1540282755446382614),(1225,75264044851098923214028950),(1226,210013029818430),(1227,3416421),(1228,13171484235866900856880),(1229,3383639),(1230,3416445),(1231,14056855885013754445856),(1232,309521886338974382107604516896),(1233,37783433323428041827393568),(1234,66498890031610683836121220),(1235,544759509646406076895413289100),(1236,123710025072799),(1237,99516071190662),(1238,3383679),(1239,3137917),(1240,37783211921961260960677919),(1241,135802303979668),(1242,3121521),(1243,2535603292889062664220725840937040),(1244,34155622684767196247621664),(1245,134702322122872),(1246,1139547611097506012),(1247,304925072058093784715378730689829049630750),(1248,10201538601),(1249,7969862721992052097160),(1250,1612349146718314566),(1251,136903761535060),(1252,119307280253012),(1253,119305065365528),(1254,119307280253024),(1255,119305065463832),(1256,210564597842024),(1257,8302025742199402438809),(1258,35062317171089103640510484),(1259,9150310206077084893214),(1260,65287639638491247896166430),(1261,1544788004811014176),(1262,4501501003276764282912),(1263,4058720597062372016160),(1264,15237560107816880586802),(1265,9335174030110970544343),(1266,119307280056404),(1267,105015844151461),(1268,119307280056406),(1269,33249297403574080259014678),(1270,3416405),(1271,2892117),(1272,29319919527919614859722784),(1273,118210252128406),(1274,210015110414430),(1275,1139547611433017560),(1276,3449173),(1277,14094852763866106617878),(1278,837769048171552933),(1279,1107989973884395655),(1281,1026943868463816800),(1282,65287639638491245748404252),(1283,5940558740992907526172),(1284,37783433377478384651042854),(1285,945823973447241348830204362783),(1286,689132662241525788),(1287,106115355779241),(1288,8265010639265697071200),(1289,972894629648474259),(1290,5132043907440586469611377580548244),(1291,117108257234996),(1292,84122639433780),(1293,3137905),(1294,3023207),(1295,136905574121688),(1296,9150274193224595308596),(1297,9445872508951536042172),(1298,139104663568468),(1299,139104663273524),(1300,1855536379099480096),(1301,3320765255824324263967),(1302,3320765255823988736044),(1303,1153058410180911319),(1304,1153055659521933398),(1305,118209446748295),(1306,140754200461528),(1307,16712114228),(1308,16442654772),(1309,1098981675319402643),(1310,1098995419684708499),(1311,117110136283270),(1312,9445818439365111021737),(1313,846776247359185044),(1314,135251876823103),(1315,9335178524913699397813),(1316,9445872513898734166197),(1317,990910129817165977),(1318,104464947290247),(1319,106114214781063),(1320,1153060607123431581),(1321,77380587606836832189685934),(1322,9335025395928627650708),(1323,134153036538004),(1324,135252078354582),(1325,119307280253014),(1326,19275996696640531701791571590420660244),(1327,36574286156395326885986336),(1328,9335183038956069691540),(1329,104465350074518),(1330,3514709),(1331,9297843613625530097688),(1332,6641553030194527731764),(1333,7822144650911939199040),(1334,8892375584755768656008),(1335,76473782561672966145056988),(1336,53199193144132843315757192),(1337,3449209),(1338,9445818439365110866080),(1339,8302007728899599098006),(1340,3383655),(1341,210013029883966),(1342,14161330326),(1343,945814603091547719684088815634),(1344,1139534415481462938),(1345,37783101322570960462135344),(1346,9335178538108174377117),(1348,7969862734086948462728),(1349,118207768879236),(1350,118209446723734),(1351,139100368904340),(1352,84122774061188),(1353,10268893316),(1354,9445872482559699689625),(1355,4612231011163079073852),(1356,1121531562716471449),(1357,114852565098911131373051949),(1358,1711436585662906428),(1359,1711436585663037500),(1360,37783433390988083551780924),(1361,869298093920936096),(1362,707149264137011332),(1363,86321931657350),(1364,7969714102104837128325),(1365,1540284404713799750),(1366,83023128215684),(1367,711652310518341665),(1368,3449175),(1369,4501514512425909108758),(1370,4501514512425909108806),(1371,3137895),(1372,3320765255821304053764),(1373,2140029502323630850052),(1374,623995533130310267332200071364),(1375,139100905971886),(1376,309521886338924840862301519904),(1377,309521886338924839761984585760),(1378,14020088509750529646652),(1379,1720443782971244575),(1380,136901345706132),(1381,1153058410315186405),(1382,4612122919274463871008),(1383,125356406153333),(1384,99516339626118),(1385,1724931989905834064),(1386,3121495),(1387,3514711),(1388,139100368904339),(1389,1085491218207908000),(1390,12013912236),(1391,139100368904325),(1392,12544222866021097578525),(1393,1153058410315186357),(1394,1153054008711315613),(1395,29319919496391666742583325),(1396,1153027619291390109),(1397,12987016787982039646225),(1398,810733705034899477),(1399,3121493),(1400,940937193163764738970586939412),(1401,5192920855276920678921649775804584),(1402,67102393593621030745907350),(1403,131956697178221),(1404,117658348167263),(1405,126035128930346450903801933),(1406,1531305793096949828),(1407,134153036538020),(1408,74357940935336641831592114),(1409,66497856896837421320347788),(1410,14020592917858611003484),(1411,1099004215777730733),(1412,37783433354950489835978772),(1413,217709342736460),(1414,106115557138606),(1415,68009198611774846918328348),(1416,1085493417432424617),(1417,103915996954781),(1418,7084401004151520624668),(1419,279807093712985204192258031633),(1420,85767611424789),(1421,1098981675319574661),(1422,1098977826827509908),(1423,1139547611433148648),(1424,1139547611433074881),(1425,79172421296209),(1426,9335097462319832473764),(1427,864776896871931929),(1428,1540284404713824326),(1429,574468258824014910867908100249),(1430,3579082729299630407712),(1431,136904768676053),(1432,108312969494662),(1433,15200680120022244499481),(1434,66497856775239681491239059),(1435,62870636653085369849487502),(1436,86867257270295),(1437,7748348669620493910163),(1438,117108659953811),(1439,7674552683927042113669),(1440,4259781443474712086255924619149459),(1441,9335025395928627650713),(1442,563003283292282909),(1443,114852565098911132782731356),(1444,196825936961637),(1445,114852565098911132782338093),(1446,53199193175658590463164552),(1447,1121531562716496053),(1448,76167972019519914704175189),(1449,4612194984565888761904),(1450,9187586561774139646105),(1451,9002984003701568995476),(1452,34156213156235533949059120),(1453,1720442133703827487),(1454,1121500772766572697),(1455,12581242475301330190396),(1456,562997787881807901),(1457,1139548706582134934),(1458,1026918033095172228),(1459,106115557081245),(1460,499949041762123820),(1461,136901815607460),(1462,4612077878328240087065),(1463,1612349146718167110),(1464,15237506058023544078358),(1465,102763306898245296610058265),(1466,633901773859782871820296167592),(1467,7822122132367738052740),(1468,1107989973884584104),(1469,309521886338902317915691253780),(1470,309521886338870791067555569684),(1471,37783211890433314655543316),(1472,4612068869479717904404),(1474,210014909112414),(1475,210015110439006),(1476,12544348966810663755796),(1477,37783101322570959992520752),(1478,4058752124459726389286),(1479,1153058410315129045),(1480,9187586568372283572449),(1481,105565935476894),(1482,1612349146718314534),(1483,12953575596),(1484,963857191877664901),(1485,1121530462735098049),(1486,1121520016703365301),(1487,2535581006341135292622127065735221),(1488,13171538285660035973180),(1489,1107994921686679684),(1490,1153027620096704657),(1491,118761685827731),(1492,118207634522244),(1493,32071296932921452158188942817312964638),(1494,4612068869479717904409),(1495,117112149426308),(1496,123709689569425),(1497,68010120854394692944625800),(1498,9003038032051945513128),(1499,1098981675319353478),(1500,74357166127052299810553990),(1501,74356907868128918732193926),(1502,7969961830870668173448),(1503,1153060605781156000),(1504,136901949825174),(1505,563012082606768166),(1506,73752444805181622010978437),(1507,210014304976958),(1508,1153058409375604760),(1509,1153027618150523025),(1510,196820165500998),(1511,1153027619291398301),(1512,1657386792527921200),(1513,1612356293946572870),(1514,1130537659506532500),(1515,103065538357668497993728060),(1516,9445818439364976574623),(1517,77380144799408473029337248),(1518,6896653167013176940455133813817412),(1519,1153054008711544992),(1520,1085473625753395357),(1521,563016480854868028),(1522,36574286156393677283016726),(1523,4320673239638349344212589275455592),(1524,4612231011162609123357),(1525,1139516820744937641),(1526,139103321989265),(1527,75566903486297736943493277),(1528,1724930340168572950),(1529,563016480854884414),(1530,37783396443445195127889940),(1531,103366240837765),(1532,8301994206003068993669),(1533,9445854496194978119704),(1534,5755947167478234914876),(1535,4464580490782332067860),(1536,9445872513900143747260),(1537,7969952822025031950489),(1538,4464580491881843695638),(1539,34155622684767196247564320),(1540,131955623321684),(1541,34155364430349063996833823),(1542,12581242475301330321500),(1544,4464580488033418338326),(1545,124807187701924),(1546,124806717800596),(1547,968391031027835033),(1548,1153027618216861757),(1549,140754200363189),(1550,1121520016770474165),(1551,14094924843451652309086),(1552,9445831950163858858144),(1553,9003002017000365129797),(1554,6494006103054195196039),(1555,64986330637898063820193927),(1556,4612077878328575647773),(1557,4612068869480053448724),(1558,131951059410985),(1559,1121520015226871961),(1560,9335065929974743187604),(1561,77380587534764394274947232),(1562,73752444949314401467441285),(1563,1747442840008957956),(1564,139101174472878),(1565,564567155771003225575670390932),(1566,12544348966810663952413),(1567,106114013454486),(1568,12885336105),(1569,972865491113812116),(1570,3136320334185749331972),(1571,77380587620358628872519861),(1572,140754200223957),(1573,77380587534779238151790760),(1574,869298093987987519),(1575,210013231210558),(1576,1837530776884428881),(1577,9261373529272213880982),(1578,1108003718786597023),(1579,118210453479583),(1580,9150553440594842026014),(1581,77380587377136207488352415),(1582,1585320401255964704),(1583,287231409033736142290602426388),(1584,1153027620096778400),(1585,9445872510600199241915),(1586,73752592536779443454517405),(1587,8117540287063797440645),(1588,435807185773826451725500874887),(1589,12987016787981436035104),(1590,210013029621791),(1591,1657386792527921232),(1592,13134644792564009181252),(1593,1711436585461653564),(1594,114857251049340192068108348),(1595,1032479775865302696979031826468),(1596,14020088509750529499195),(1597,13134604257418583777316),(1598,1711436585461653596),(1599,210014908588079),(1601,4132476041012858945552),(1602,7969952794534355206277),(1603,15385134060406758326322),(1604,1837521980522930254),(1605,139104932790465),(1606,1612345847981678639),(1607,869298644079050780),(1608,139101174407316),(1609,13134604257418583777348),(1610,139101174407332),(1611,13577312604388730724423),(1612,210013029670971),(1613,7221379653189394876021174654615629),(1614,134702322122836),(1615,1008928926910234782),(1616,68916889154720540321357977),(1617,77380587620352029118341288),(1618,1585320401322639391),(1619,4612231011163414446111),(1620,118210252152982),(1621,92919001325584),(1622,815232900642873367),(1623,210014103388219),(1624,5111771402567281864138860839272596),(1625,1711471770639171676),(1626,999917878962176132),(1627,1117010915222290462),(1628,117110941851805),(1629,73752887684684622807072900),(1630,11275280489),(1631,9445872508951535780027),(1632,1134993975838253151),(1633,9187505472788638302376),(1634,77380587633869974691815598),(1635,37783211944483109401493536),(1636,37783211944482007742152735),(1637,217709812637772),(1638,35062427860559644097486873),(1639,1121517267924459668),(1640,12987070831177568526368),(1641,623956842227692218193256120340),(1642,132504104681649),(1643,9445602263833278390417),(1644,869294244891959444),(1645,72845455265533976401526924),(1646,14020088509751603462235),(1647,13023923784178958221332),(1648,287231409033736142291944603668),(1649,943345372953688209717176606761),(1650,4501514514075646394400),(1651,959366238379032733),(1652,53198639737299335484866695),(1653,130307430326404),(1654,1468220762757849127),(1655,1612345847780614223),(1656,7674638256168252850309),(1657,1107989973884592297),(1658,1589839396059619429),(1659,37783396443450693290524704),(1660,114852565098911132446892085),(1661,1153058410180829337),(1662,27204041017110587443822596),(1663,9002970478057132277913),(1664,139100368904345),(1665,309521886338974382107604000793),(1666,1121528813937426625),(1667,1139546507558756505),(1668,12986944724889839869981),(1669,9002857884217955819673),(1670,563012082606784572),(1671,9187451443338951557268),(1672,35062243361593707529969684),(1674,76473782561672965675294940),(1675,139104932864216),(1676,139104932864153),(1677,9335065929974743072916),(1678,9445872513900143747292),(1679,139104395731104),(1680,136904298897601),(1681,209465354625086),(1682,1121523865665151129),(1683,972895727750684820),(1684,1153027620096704671),(1685,13826056329),(1686,74357239914028594648760457),(1687,136904768659609),(1688,9445818464103182475345),(1689,29319919527919614859411478),(1690,136903493099625),(1691,9076770959651415163015),(1692,864796143829500062),(1693,9076798002144061571225),(1694,37782510954692559136620573),(1695,7969961813278951940243),(1696,1139547611432943809),(1697,9335137994714465509540),(1698,1139547611097399511),(1699,1720437186371264543),(1700,972895730300928153),(1701,1121515068900688019),(1702,972864940955279495),(1703,1720437186572591135),(1704,34155733486838724383997983),(1705,1026913082138239016),(1706,299616552193190518949847236637),(1707,66796730625444760787353622),(1708,1098995419684708505),(1709,131947905556497),(1710,633900564749446275208052015257),(1711,972865490711117959),(1712,2535588431865492539136796390588438),(1713,462804790552917577344853717486894535720964),(1714,73752887527039391577047172),(1715,13134604255219358924836),(1716,62870636653085369849487496),(1717,8376914969170095947767647966838828),(1718,9003002020299101733012),(1719,194072191901800),(1720,104464746012807),(1721,959370086871089300),(1722,7121298991500185829533),(1723,12986944724889504325663),(1724,1139547611433148645),(1725,52896666541324006669254792),(1726,87421309042820),(1727,10671546500),(1728,9076770979996407218326),(1729,136901949825159),(1730,4464580488033418338329),(1731,4501442454832206561312),(1732,1139547609352544449),(1733,1720437186371412047),(1734,77380440041898041254002840),(1735,4501514514075646296096),(1736,140754200461544),(1737,2542568099300901199494519804879232591740412044),(1738,14130714927699797540944),(1739,4501514520123631452240),(1740,97318054715526),(1741,9445872506202488479932),(1742,125906229502109),(1743,1031423832416821381),(1744,972895731307823239),(1745,13134604260167631282212),(1746,29319919527921814218211350),(1747,77378373745324965554774164),(1748,9003002018649834406021),(1749,9187469459386929922181),(1750,7969754636151019479173),(1751,12986944727638283100185),(1752,9002898420463094104198),(1753,66498779337639292866560134),(1754,12544222866020157857817),(1755,29319845718422569682706454),(1756,1031427680908943508),(1757,1031423831812767891),(1758,1139540463197888669),(1759,77380587593311188625367193),(1760,7969862721992052097172),(1761,77380587633871626241056925),(1762,73752924596187168735658117),(1763,9445746381771073093791),(1764,9076770979996205965462),(1765,1121518367436087446),(1766,6235720159176139391109),(1767,609134207218058826352623337622),(1768,6235715653377287422097),(1769,9002984002601856114836),(1770,12986944728738600329247),(1771,1121499673456427156),(1772,9076798002144061571207),(1773,8412526029114077519893),(1774,1121518367436087431),(1775,76473561187228334476247204),(1777,8560081976655523029127),(1778,12987016787982039588881),(1779,7121289985950399848601),(1780,1585388575674605662),(1781,12986944728738600050713),(1782,77380144848956864553558185),(1783,968373436022988947),(1784,9445872510601273245907),(1785,9445872495206566863053),(1786,1121528813467664553),(1787,5192923331761572848961158962176204),(1788,77380144848956864486310063),(1789,136355080077353),(1790,12986944727638752878617),(1791,9076798002144061571278),(1792,8117436686676624883865),(1793,36574286156392577637171268),(1794,135251071516819),(1795,74357239914028590622204041),(1796,136904768790744),(1797,140754200207513),(1798,13826056359),(1799,14966907047),(1800,135254091743382),(1801,9335065929974743187652),(1802,959366238378950809),(1803,972895727280791687),(1804,1008928925903593630),(1805,1139527816666587289),(1806,125906229428372),(1807,8301741982433502462088),(1808,125906229469332),(1809,1121528813736091801),(1810,1031427681311695017),(1811,4612172460519766794272),(1812,1139514621720789020),(1813,4612181467719021592608),(1814,4612181467719021535264),(1815,711647912471830561),(1816,9335137998564367016093),(1817,1842018980395655174),(1818,959366236768223379),(1819,999917878961823879),(1820,614085967227608350223638904980),(1821,596759038729728526199278665860),(1822,309521886338924840860489351197),(1823,1031423832416788613),(1824,4612077878328575647766),(1825,6973648475517619445893),(1826,1107991623152033961),(1827,1121494174421688383),(1828,9187437930889862357145),(1829,959366238378991749),(1830,1139510222869700741),(1831,9039706321523815121043),(1832,106114617516182),(1833,1843368),(1834,1098994319703179412),(1836,9445602264933595340953),(1837,846776246755074181),(1838,1153058408234393753),(1839,130306356584580),(1840,210021687181425),(1841,1720443784716361815),(1842,1720443784515035223),(1843,1031430430090764457),(1844,6235720156976914792583),(1845,761196308224704647),(1846,1153058409375604889),(1847,1585320401323090000),(1848,77380587633871626576560285),(1849,9445602264932789985425),(1850,9445746396616225054880),(1851,9224227824150619873437),(1852,1121530463204860057),(1853,1153060609539629209),(1854,15054263590886797008958),(1855,7969754636150751002757),(1856,9445818463007429492910),(1857,197370525392990),(1858,77681453772965764817666184),(1859,1612355194434920486),(1860,187475122135144),(1861,132503634845865),(1862,1139547611433148585),(1863,9224480056518830080178),(1864,7969952794534355320979),(1865,1153058410181042345),(1867,99516071207061),(1868,761192459464155268),(1869,626466576509302722604189909033),(1870,9445872508950931742893),(1871,1044928033289609351),(1873,117110136447109),(1874,8301994206003069091976),(1875,4612231011163414429725),(1876,13577312602188096593959),(1877,1139534415213011140),(1878,999917878961578119),(1879,210014103625815),(1881,1022438075987951764),(1882,1585320401457225760),(1883,977398225181523992),(1884,972895727750684808),(1885,9335065929974877429893),(1886,9076798002144061210774),(1887,1044931881915850887),(1888,104464746012825),(1889,7932820615056929751176),(1890,33551012259561783922475052),(1891,9187559531922454118424),(1892,118210252030105),(1893,135802303979684),(1894,37783027477041821476405292),(1895,7969952812676565639318),(1896,972895728220299359),(1897,210014908981327),(1898,881448370657337264748827418629),(1899,210014103412795),(1900,626464157218668824716580651153),(1901,378846225864729374830329782357),(1902,1098981675319533737),(1903,222105711403052),(1904,1153027619291398303),(1905,4612231011162609066013),(1906,5030592243528567699611490844876950),(1907,1612356293946572838),(1908,14094924823110083133478),(1909,14094924852797501145182),(1910,116561924366473),(1911,74357129229057799958372487),(1912,4612231011163414634556),(1913,74357129229057803716575366),(1914,869287647486558340),(1917,4549872024796250748109246017492486037661286430),(1918,14094852772111974023247),(1919,114852565098911131977089069),(1921,76472380379406792505098386),(1922,125906699329705),(1923,11275280409),(1925,58337607587426972902539412),(1926,9298028299147228971038),(1928,8412584591855373484132),(1929,2140056527769685770244),(1930,126045569801002969929015381),(1931,114852565098911131977130029),(1932,12819202207),(1933,5608476799326570840088),(1934,7084238843221471821852),(1935,1031429330176303261),(1936,210013029638203),(1937,9445872500153026683037),(1938,8264902534729476866100),(1939,4503239673990855957787116230049939),(1940,6678405983748827086872),(1941,1107991623152009366),(1942,126035128804232467466305562),(1943,378847435417769814812422496341),(1944,756671264831758421),(1945,871539107318149682114599247893),(1946,7084364957209204359196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c3404e80c91255 0xecc5868a0f04ca 0x344df87f700ae 0x1c44056873701da) (w 0x8242d2832b09de 0x51400440579e62 0xfc46bf8358813b 0x226452b8abf04ca)) (q (w 0x9a46b840ad8e06 0xbce06581de83eb 0x318202bc057127d 0x1da42dec21d18b6) (w 0x24b449e890711a3 0x8247988057126a 0x26ca02bc32b0b4a 0xd644c58265161a))) (q (q (w 0x48c5f983d701ae 0x14bc444432b980a 0x3244481452f9422 0x248e0938c049113) (w 0x3478d80e50a5e 0x15c104832b01ae 0x185c4f0432b9e62 0x26b43aa83830a5f)) (q (w 0x29fc29743838e4a 0xb4437383e30256 0x1d5423d87e30ffa 0x12dc4cd84f3135a) (w 0x151c4cd84f30706 0x2ffc602888b0aae 0x12dc3928bf30e26 0x3bac61f452f8dce)))) (q (q (q (w 0x222c0918a79135a 0x260c48c8713180a 0x3b44df8adb0fee 0x3cc410486e70e6e) (w 0x3b602b832b0a5e 0x1c0c1e18bd51491 0x1d564918f1a8e6f 0x17a429f864914b9)) (q (w 0x23940bd8a470e96 0x3c0c782823b0192 0x1da47918c9517d6 0x238c47587030786) (w 0x3b43aa8923099e 0x82479886e7096e 0x3b602b832b0a5e 0x262c1328b151365))) (q (q (w 0x30141eb812306b2 0x35c0728f3517e6 0x32c1c9829e8657 0x7d41ac800904ca) (w 0x2c6c1228f1902f6 0x2b4381832f15fe 0x2afc78c8a6282f7 0x5ee0bd83cd0eab)) (q (w 0x2422500cc050246 0x14bc4a68a011246 0x3cc407688db0656 0x1fec77d40ed80ae) (w 0x266c4d6878309e6 0x4a4093812515f6 0x1c4c602888d1116 0x49637384b70e4a))))) (q (q (q (q (w 0x24f4195c7691e45 0x2bb406d80e9024a 0x241a074c8d9125a 0x14bc49e88d11b0a) (w 0x24d449688d901d2 0x3cc4104805701da 0x3a65488f2a80af 0xd1c4d982450492)) (q (w 0x192c58740ed865e 0x2fa439d88fb11fa 0x388407683950782 0x164c2d287211cd6) (w 0x1c4c446899d0e4a 0x35c5d581258dce 0x164c2d28721001a 0x2452788ec8413))) (q (q (w 0x49408280f90212 0x49610485a517ea 0x1694390800d1755 0x24aa104c1250b26) (w 0x3e408489bf0fee 0x3cc439081250412 0x16942c9800d00ae 0x18c09c8166824b)) (q (w 0x1e0e0998f268413 0xa02092c125127d 0x3b04209816704ca 0xaea140c3eb0276) (w 0x2f8c478853f0276 0x162c140839517d2 0x3cc42d28907125a 0x4942c9805714d2)))) (q (q (q (w 0x107418683e68577 0x283c12d47fb9cb2 0x1da43fd83c7076e 0x40c07b8ef49247) (w 0xaec06b8bf511e2 0x24b44838923127a 0x1694092893514d2 0x49602b8f310b26)) (q (w 0x3b6c79785511111 0x32b460842bb8442 0x1c845088bf317d2 0xaee11782bb0f86) (w 0x3b6c3e1c55111e9 0x2e5c52648898442 0x244bc892b97d6 0x4242978889137f))) (q (q (w 0x8bc15d80d701f2 0xaee09280571e62 0x3e4084892b0011 0x48c7728e391206) (w 0x3b6c7978c050aa2 0x1c4427784cf0b82 0xd1c14384129113 0xe541e08bfc850f)) (q (w 0xf5c0918167050e 0x49415d8bf3180a 0x3a2143cf3100ae 0x26cc19780e99cd6) (w 0x24ae1a38249048a 0x2c341f48b5114c5 0xaec143892b0786 0x26fa143cf3100ae)))))) (q (q (q (q (q (w 0x1fdc4ad48899112 0x3e4084852f1112 0x3cc415d828701ae 0x24bc49f812500ae) (w 0xa4c31e825c80af 0x1b0467941258516 0xd841a68b131e32 0xa1e1978249131a)) (q (w 0x295c58e8d7f0ea9 0x1f5215dc7031132 0x1e542f789e10182 0x6426885d718f2) (w 0x14be3f187250dce 0x15ec50a876517b9 0xaec475457b879e 0x2a3c47e42bb865e))) (q (q (w 0xaec46a45ef92fe 0xd1c0c189fc8577 0x8441e98b13036a 0x60e71088fd1226) (w 0x15c3aac37511b9 0x1fde33d87568fab 0x2bec4ce84b70a5d 0x321a297c7250dce)) (q (w 0x5c6b340c18182 0x38844aa80c101ea 0x156c3928151132e 0x222c25b852f09a6) (w 0x168c2ce8f3113da 0x22343ea8f150f4a 0x30637380570e26 0x3c94489813b0305)))) (q (q (q (w 0x4ec48540f59c42 0x59c03480088307 0x10dc3c480bb0306 0x13dc73580f50846) (w 0x2205dc275096e 0x23d448580f58f06 0x48c0b3806900c6 0x2fd429f82750176)) (q (w 0x3c540608bff09b2 0x266c44689ed096e 0x162c37387131116 0x1f5479885a50b26) (w 0x30678c8ec08177 0x2c7455f82651216 0x256c381832f14ae 0x1f542d280bb09ef))) (q (q (w 0x2fd447a40bb9e62 0x2bfc1228f188a5f 0x298a3d2cabf149a 0x1c0c3d2488987e2) (w 0x256c0048a4d07e2 0x42429787a59216 0x2ec06b810501f2 0x2ee3ea8f310b4a)) (q (w 0xf6c3d4801310e5 0x13ec3928bf3025e 0xf44d68c99111a 0x222c4cd84b709e6) (w 0x10d460286e70e26 0x9d471c857b12b6 0x400c80ef11ea 0x27b438884ef099e))))) (q (q (q (q (w 0x13cc01e8123111a 0x1c4c445899b096e 0x301405e81510dce 0x15ee71089548a5f) (w 0x110c3c480191da9 0x1d6c23d857b1936 0x2d6c1ee86b50e56 0x22344cb89ed0a5e)) (q (w 0x13cc01e8f31135a 0x1c4c445899b096e 0x2ec60280bd0dce 0x36e42f7401980ae) (w 0x17dc0538401072a 0x5f424f86b50392 0x209c6a78b5b07ba 0x32243ef812f0f76))) (q (q (w 0x173c42684730f52 0x1efc26881e3002e 0x3cbc2a685411c72 0x642e08d09038a) (w 0x1c4427784cf017a 0x265c44b87c1071e 0x326444a8859111a 0x13cc01e8123135a)) (q (w 0x1c4c445899b096e 0x15c05d8c050dce 0x31200ccf3102a2 0x1e2473e40a78dce) (w 0x29c27b83dd0256 0xf44d6857b0846 0x11544cd84b709e6 0x27b400c8bff09b2)))) (q (q (q (w 0x1c4c44584b7111a 0x15c05d8c050dce 0x156c3d240199e62 0x1c0c68a40a791ea) (w 0x254c4ad895712aa 0x39f43c48423178e 0x2d6c1ee812b0e46 0xf44d680a709f6)) (q (w 0x222c4cd84b709e6 0x14fc60286e70e26 0x342447a40a788aa 0x2ffc26c80a7018b) (w 0x35c08280f90212 0x216444689ed0032 0x12dc05d8f31112a 0x6637380570e26))) (q (q (w 0x265c4f685e91935 0x15c00c8754814f 0x85c4914019925e 0x59c03480f480af) (w 0x39ac47a890b0276 0x35c07882750177 0x4be468893e81eb 0x12dc07a84cb09b1)) (q (w 0x164c2c580190dce 0x12dc701853f0b4a 0xda400c41c58dce 0x136407588dc8997) (w 0x12dc389888d13da 0x247c0e280190dce 0x1dc457241c5801a 0x3c6457a829e89a3))))))) (q (q (q (q (q (q (w 0xfac3b88a7489ef 0x15ee1b4893e8a5f 0x40c07b8009149e 0x14fc2ad88f50176) (w 0x132c09740bb842e 0x162c00c80bb12b6 0x2ee2d2890b0b4a 0xe9406b8281127d)) (q (w 0x645f18bff072a 0x3c405580f4825f 0x85c097895b17fe 0x16942c9858b0032) (w 0x2ae2d2890b0176 0x2a9c52783691289 0x30f413a88fb1c72 0x133c389888d13da))) (q (q (w 0x1b9c38884b709de 0x2ac488813b0032 0x47a05dc5930b4a 0x1c841f5806905e6) (w 0x148c4a289d91b82 0x1c4427784cf0996 0x4ec2c580190672 0x6742c985a51222)) (q (w 0x168c2ce84550ac2 0x9d471c40f58b26 0x3d45ff80d701e2 0x2ac488813b0176) (w 0x6438884ef099e 0x2ae0e285a50b26 0x2ee46e836f0031 0x2ea07ac67b0d2d)))) (q (q (q (w 0x2ae006891f0156 0x23d407b818701a9 0xd7414f86cf0012 0x2f7a097ca4d14c6) (w 0x298c1148b670ee2 0x4bc47188d311ce 0x1e24192800b127e 0xa84093812b1032)) (q (w 0x1f6c1f18b870c2e 0x110c3fc838306d2 0x151c2a787df0fc6 0x1c9457d812307ae) (w 0x27d423d82d1187a 0x266c279803d135a 0x4be25b86e713da 0x3c8407080f31575))) (q (q (w 0x4bc5f184d71536 0x13cc4fa803d05a2 0x27b44ce899b135a 0x1c4c602888d1116) (w 0x1b9c25b872517e6 0x24fa097c0ab0032 0x236a0e2c95b0bf6 0x3ac57688eb0656)) (q (w 0x1da449f42818672 0x24fa0e2c95b038a 0xda40e282f3845e 0x2ac00c8c050246) (w 0x1bfc30241c5825e 0xc9668e863d0cba 0x2ea195c36f11b9 0x97414640bb838a))))) (q (q (q (q (w 0x1d9c6df41c58f26 0x24fc4ad895711ea 0xe0c57089528707 0x26b41b48c1f096e) (w 0x222c09189ed14f2 0x1b9c3898c05111a 0x2ec09780ab0032 0xc6c3b384148997)) (q (w 0x1d9c574890a8bf7 0x255c49f81270636 0x154446e895b11ea 0x4bc1b4899112a6) (w 0x1b9c389888b1336 0x6405584cb0176 0x48c4d68a79183e 0x1c4c445899b1322))) (q (q (w 0x2c2a05dc0ab0dce 0xa02302c2630f92 0x307c24f428186d2 0x171c0f88473089e) (w 0x20ac14088e30b96 0x13cc01e8e330d36 0x29e44d6885909a6 0x225409189ed1336)) (q (w 0x30145ff888d1116 0x4bc05586e70e26 0x12dc00c80bb06de 0x36006891f0996) (w 0x31845e7830116cd 0x2f5a055c2210033 0x2ee61e855b075a 0x60452b86c70f15)))) (q (q (q (w 0x1a449d80091626 0xf4c0b581670a42 0x4be1118e6b0276 0x2d54564828902e1) (w 0x245c483870d0a42 0x5aa097c223025e 0x213a140c13b042e 0x2b2413f844f865e)) (q (w 0x241c38686fd16aa 0xfd44e68281122e 0x2182097c12f0e6a 0x1c3437e84cb8276) (w 0x4bc4bb89351222 0x2c4c78c8cf2825f 0x1c3437e834b163a 0x3c644c54721865e))) (q (q (w 0x2c4c1a382451366 0xa1e1438d7f07a6 0x162c3c5c211125e 0x394474479381ae) (w 0x9246bf47a59202 0x1c3437e8ac910c2 0x242c3c98aed0f4a 0x162c2c985a5025e)) (q (w 0x23ea3c9c00d01ae 0x2444471872101ca 0x4bc3c98977126a 0x164c2c5800d01ae) (w 0x2a3c48c412f8b4a 0x2b44bc4793920e 0x1e4c3c58935015b 0x35fc2858abe8f17)))))) (q (q (q (q (q (w 0x26ec1a589850f4a 0x2f02285c32f01ae 0x9240fa850b013a 0xcbc58e834d1e32) (w 0x24f2285c0d71376 0x1ea649d8aed1a32 0x23b468c80e50575 0x1ea428589171232)) (q (w 0x2b4488450b81ae 0x4bc3c5850b126a 0x35c00685930b4a 0x14840b540ad8b16) (w 0x215c34c412f8446 0x1e2e00689588a17 0xd6c1eb898f12b5 0x1c345478b1304ca))) (q (q (w 0x35c19786fd0696 0x242c6c1809c8f53 0x12dc39a882f10b6 0x48c1978ac90492) (w 0xfd438686fd05f2 0x13342238df6813b 0xbd43b085eb0dbe 0xcbc267872312b6)) (q (w 0x23b2266c6fd0e1a 0x3946c18009028a 0x2d6c3ac82bb07ae 0x13bc04e8a93099a) (w 0x1ea456482491c42 0x48c4c88ad7116a 0x35c38686fd05f2 0x153c47d409d87ea)))) (q (q (q (w 0x25e215dca9d0ab6 0x2442266c9031a12 0x238a3dfc8ed1a12 0x10023eac8fb01ca) (w 0x2abc6bb88ff0d1a 0x1efc54987d51a12 0xd6c1eb83f10eb6 0x133417a8abf04ca)) (q (w 0x22d43d4809d0576 0x2b5c1c7899d10a2 0x2644421883b1336 0xbe412483950246) (w 0x1c3437e8ac90696 0xfd406b832f0f16 0x13ca04ec92f015a 0x2b5c42c89911e66))) (q (q (w 0x34c00440ad896e 0x3b215dc5eb0dbe 0x293c3d28ec10f3e 0x252c48b828707d6) (w 0x2422076c0d713ae 0x1bf41a587210782 0x30742274287865e 0x34645aa852104fe)) (q (w 0x113e56486fd0e1a 0x25144888d7f1e55 0x23b407288d4899b 0x1a346bf88608d1b) (w 0x92414384cd089e 0x1c3437e8ac9163a 0x162c2c985a501da 0x1d62076c32f01ae))))) (q (q (q (q (w 0x26441eb8ad7116a 0x994392812306b6 0xf04589894d05f2 0x113e197834b151e) (w 0xcbc58e8f2b05f1 0x2b241248a92899b 0x23cc3cf835a8d1b 0x1cf44c7855b07ae)) (q (w 0x1ea61ca832f0e4a 0x3c6c0728c8f11e5 0x267445a868d0f52 0x48c4c8883b15ae) (w 0x1bf41a5844f099a 0xcbc07689590e1a 0x1dbc00c40ed81ae 0xaac3fa47a98452))) (q (q (w 0x35023edc2d10f7f 0x3b449747f58a4a 0x209e7228b0c81db 0x276006809d01d9) (w 0x3b72076c127105d 0x20ae1f88f191626 0x12dc684855119bd 0x120435a82a6909b)) (q (w 0x1c941d48b7c909f 0x9245498a5890e7 0x4146858ac91626 0x241e37e870d065e) (w 0x248e25b882f1215 0x31b43ad8531109d 0x10040e381cb16b6 0xe3c3e08997116a)))) (q (q (q (w 0x7ac421883b15ae 0x1f9c3c989d51322 0xf5c49188eb12fe 0x2c4c161826506b6) (w 0xd2c390823b072a 0x13bc7108a8f1592 0x241c37e870d065e 0xb64194814e8e43)) (q (w 0x2c4c132835b1056 0xd1437e870d065e 0xd1607e84ef0653 0x12dc4178d7d1215) (w 0x19e422b47938246 0x1d6c35a872b0cf6 0x265c45a8b5b18da 0x239c4c8883b15ae))) (q (q (w 0x239446a82f50b4a 0x29404747e791d6 0x110c2b0879d1052 0x14c4169848108aa) (w 0x71c0e584d90eb6 0x1f044f688b502aa 0x210c41d8ad70f66 0x16940f589d51322)) (q (w 0x1f9c485808f896e 0x53c0198d8307ae 0x3c1411d87931afa 0x3f4087834516d6) (w 0x27427781230e42 0x2963c58907033a 0xd7c1348ad10999 0x1bf4386832f014a)))))))) (q (q (q (q (q (q (q (w 0x3f419440a58f16 0x16945f88b5a8653 0x17ac36f87231216 0xcbc37e8e210e1a) (w 0x48c277814f01a6 0x5d42408ab881a7 0x72c26c875b0022 0x27b445a8155038e)) (q (w 0x20ec56b87b30f82 0x26442ac85491086 0x16940f5808f13aa 0x1f9c06980331216) (w 0x12dc1eb8f191246 0xcbc58e8e210246 0x1a34564823b0dfa 0xaea047c09d0f16))) (q (q (w 0x360c1ad82650716 0x2b241a58249011e 0x1bf4386832f1c42 0x390c78c408f8f16) (w 0x21cc47a40d386a6 0x2afc0bac95b096e 0x2e64069835b04ca 0x32474b81190ffe)) (q (w 0x27427784cf011e 0x2943c5870d065e 0x34e07c8008811f 0x1b7a0e3c76b1d25) (w 0x9142f580cf16c6 0x1ffc5b58f050232 0x13344d58175157e 0x23c52c835f04d2)))) (q (q (q (w 0x1c34197809d099e 0x23e052878b0dfa 0x324001813f0231 0xd2c55f885a814b) (w 0xaee1978f0a82eb 0x1c3414385a5089d 0x35f40a742878dfa 0x13bc49f8b971b06)) (q (w 0x13bc1948b6b048a 0xca608780fd020a 0x43c19488ad06bd 0x1e2c386828701fa) (w 0xaea143c08f065e 0xa7c004839301a2 0x2e5c1ad826504d2 0x26cc36182450492))) (q (q (w 0x229c6598a57068e 0x26142ad8b8914ca 0x25f215dc32f1922 0x11f47828981168e) (w 0x229c4bb89d71966 0x2e244ea8a650b26 0x6f44c287250ab6 0x240848b991e06)) (q (w 0x133c09180c9014a 0x252c48082bb09de 0x298a194c4b7001a 0xd161df8b0d172e) (w 0x20b448b89ad158d 0x262c5c483d707d6 0xe2e25b86c11376 0x9a41c980cb0011))))) (q (q (q (q (w 0x1b2c5318359053e 0x2bfc1228f2b172e 0xca41a2838b1636 0x12dc4a589010576) (w 0x33ca15dc32f001a 0x375c58e8b0d172e 0xca637e870d065e 0x221a2c32f104d)) (q (w 0x32405283450ffe 0x1c34267893f0652 0x2dfc4a643298576 0xe2e25b8395157e) (w 0x17ac0678b01053d 0x2dac7828009048a 0x23cc0ba838b0ffe 0x9a452c8bc10dfa))) (q (q (w 0xcbc15d870d06be 0x3cac1228b6a819f 0x1c3419480cf068a 0xcbc04782870576) (w 0x39aa047c92f013a 0x1d84738409d8416 0xa1e74f8008819f 0x1d842928e4d10fe)) (q (w 0x18fc1258c1b0e3a 0x1b84277895512b6 0x1bb437889590e1a 0x2c9215dc4cf001a) (w 0xaec4974329848e 0x26d439f408f811e 0x263452183b08577 0x393c1a5438b8782)))) (q (q (q (w 0xec619980fd0302 0x1aaa227c4a90bcd 0x2afc3a383050d02 0x12060308c6888ab) (w 0x2f4a298c7651a39 0x18f430345618cea 0xf3c43246818cba 0x304c592829e8d1b)) (q (w 0xa5416b8abf1c4a 0x89420947218522 0x1e4e0348e988e8f 0x1e760828b13068d) (w 0x11842f385bf0bb9 0x21d43a48445088e 0x1c8612587208b7f 0x3d23f3c6411721))) (q (q (w 0x2984542482798fe 0x1bf406b80e511ea 0x119c3f3866e9057 0x182c30386d1057a) (w 0x1bf460a834d068e 0x397a337c24b0c7e 0x1f9e3058607005a 0x213e36686d1069a)) (q (w 0xd2c1a3833113f9 0x1206187848090b7 0x194a432c1ed1a65 0x15e422546538ca2) (w 0x165443245798ad2 0x21ce35a845690cb 0x17ce37885f309a5 0x23c647883c91259)))))) (q (q (q (q (q (w 0x37d2483c42f1579 0x8a400c49238a42 0x115625084548033 0x21fc31e87930e41) (w 0x24f629a85849257 0x206426c833d0bed 0xcf637a89ed132e 0x1d024dac36711d1)) (q (w 0x30f42ad8a65114e 0x3dc74c49bf8dea 0x1484140890a93af 0x22744d680d716b6) (w 0x31ba4f0c3a50e7e 0x26442c585df092a 0x5ac4eb88f48bbf 0x177c091816f107a))) (q (q (w 0x26fc2e084fb04ea 0x2c2429f84b7011e 0x12dc325852113c2 0x21f444e89ad1336) (w 0x23c1d2873f114a 0x3d617780f489f7 0x13ee39284fb12ad 0x13ee27d80dd011d)) (q (w 0x10d44f545df8ed6 0x177c4ad49bf8b46 0xd9c04745df8f16 0x177e2ef895493af) (w 0x18fc4f0c9cf143d 0x170400689d70df2 0x1f1e78c87c693fb 0x177e3c589fd0bbd)))) (q (q (q (w 0x264224fc207093d 0x153c2c98a9d15aa 0x1bd41d2895313fb 0x228c34d878e9403) (w 0xfec01a8a9d007a 0x153c1d286f5096e 0x23c50089530f1f 0x27f2508c1511403)) (q (w 0x177c508478f8f1e 0x28462ca8dd493fb 0x238a521c207162d 0x177e4fe85df13ae) (w 0x1e3e1d286f50f1d 0x1e3a4fec23b1b45 0x177c047878f86ce 0xb4e1698a2c8bbf))) (q (q (w 0x297637a80f11099 0x37322efc5df12b5 0x1dbc49f4a618416 0x29a62ef878b12a6) (w 0x2eb2420c63f1081 0x35d43e34a7f875a 0xe546264a8587d6 0x2a6e39e898f150f)) (q (w 0x20ec56b899d116a 0x34cc4c8831b03c6 0x12dc39285930ee6 0x153c4a585c10dea) (w 0x177c0478123130a 0x2a6a55cca69001a 0x20b453289ad114e 0x133c71c80d709ae))))) (q (q (q (q (w 0x2a6e39284b709de 0x78c1108d3d1201 0x1dcc2c9831b1536 0x26142a785c10dea) (w 0x252c534808f11d2 0x2a6e55c800d0bbe 0xf5c1ca81e30825 0x263c18d873d19a2)) (q (w 0x17043b987250b26 0x214c41689ad1296 0x135c53288a713da 0x12dc4c2854f01d6) (w 0x177c0478a9b0dea 0x24fa54dca69001a 0x1db44ab4ab98bbe 0x2af665581669577))) (q (q (w 0x2b5656b88b5170d 0x2c2257ac5931322 0x12dc3928e650d12 0x26b442985c70a9e) (w 0x1a2626b882d13da 0x135c07080f31ac5 0x22bc01e89ed15f6 0x2e1455a843508ee)) (q (w 0x2bd42c987250cea 0x23c37a84b71576 0x29a42a78a9b1572 0x153c25b86889577) (w 0x2aee55d895a8d13 0xac447f81231509 0x24542c9819913aa 0x153c26b8a65114e)))) (q (q (q (w 0xac637a84b701d6 0xac4344c5930d11 0x135c4f688531bfa 0x3ac37a84b70a9e) (w 0x1db455d895b0563 0x177c0478a9b1572 0x22d460f45df94d2 0x29a641f8ad710da)) (q (w 0x179a542c2151dc1 0x19cc6984a9b894a 0x164c73287390b8e 0x344e74ab98e4a) (w 0x2bd61b3893e9577 0x1e2c2e08df51576 0x1be46c84abb811e 0x13ec4aa4afb8c7e))) (q (q (w 0x1e2c57d8abb127e 0xa141af44fb8bbe 0x13ee27d895a9577 0x13ee27d8a01127d) (w 0x13ee27d89d7127d 0x256a4ebc63f1595 0x1b2455d44fb89f6 0x1484117871b02de)) (q (w 0x1e02500c70d1a4a 0x31840b888f5072a 0x280454980691b5a 0x273c4a988dd045e) (w 0x28b23c0c00d096e 0x177c3c04a018482 0x2ae23c0c78b09f6 0x153c23b4ab98636))))))) (q (q (q (q (q (q (w 0x23d41108ae488ef 0xc6c542890b168a 0x255c33a8476950b 0x23c3c088dd150a) (w 0x1a1223bc5df09f6 0x29fc47a47818942 0x23c4a984b70f52 0x29fe23b878b09f6)) (q (w 0x26b427d85df1571 0x229c4f68853105a 0x29fc2a784d714ca 0x1bd425b847701d6) (w 0xfd41584a85811e 0x11dc53f878b09f6 0x2552158ca85011e 0x1e2c2ef847795f6))) (q (q (w 0x18fc38f42b18562 0xac6158895a89f7 0x18122efc43719f9 0x26fc75784370596) (w 0x29c5e68bc71dd2 0x9bc25b85e90cea 0x21b441d808f0dea 0x264456b88b5107e)) (q (w 0xb2e24d8698814f 0x102652684091d7d 0xd2302c13b122d 0x316c3fd4a7f867e) (w 0x1b4c3404a85842a 0x2efa55cc6ff0a62 0x2e5c20a4abb845e 0x254a580c31b0cca)))) (q (q (q (w 0x2c3e3c582b10ec2 0x2c960538b178b26 0x307a575c20715d5 0x22d441f886d0276) (w 0x149450f483f95ae 0x20fc6ed863f16a3 0xce427784cf164a 0x1e2c3b086f7011e)) (q (w 0x242c58b89910562 0x1e2c158875f12ae 0x23c587833f006a 0xac43c58763127e) (w 0xf401d87b0907f 0x12dc4ab8a7f0d36 0x2c3c158878b0ebe 0x24fc41f808f162e))) (q (q (w 0xee158878b0ec6 0xac43c5875f12ad 0x1d6c24b82d28d37 0x20a463683a10396) (w 0xb4e0f9803507ba 0xb4c46e818314d1 0x27542a0854d0d36 0x22d442187c1161e)) (q (w 0x1bd458b899115ae 0x1d8c49f803b011e 0x3a7a0c1c2b10f16 0x5bc38a8ebf055a) (w 0x391c5ac42d380c6 0x2424d82ff066e 0x2984105809d157a 0x3dc1698008813b))))) (q (q (q (q (w 0x1f1c1058a61013a 0x297458b867511ea 0x2763c5808f161e 0x1374211865b01e9) (w 0x173c62884970f12 0x20b4428887709b2 0xe841cb854d1ad6 0x4b409583f318be)) (q (w 0x12dc0f9803507ba 0xac439a808f0dea 0x242a07acb17161e 0x142c575409d813a) (w 0x2372096c49b05fe 0x1d7c4ab80f5013a 0x48c01d82b10f16 0x1e2c3b1893f0306))) (q (q (w 0xee04783670562 0xac404ec763127d 0x255a01dc78b0076 0xac43c580f585ea) (w 0x341b38bfa8307 0xac43c586f7011e 0x24469c42d38076 0x9a4029835f05c6)) (q (w 0x373407b8009149a 0x1ac10f8433157a 0x4b453488c31652 0x29c47a86750246) (w 0x2bec38d89550a4a 0x1bdc27784cf0e1a 0xfd401d82b10f16 0x29742c985c10306)))) (q (q (q (w 0x17ca053c08f05a6 0x27b44cb833d0e46 0x1a5442b85ce8307 0x1bdc0068bfa8563) (w 0xb8e2928a3485a7 0x16544f68d5b0b91 0x242c2a88ae11186 0x2a1447a81e30456)) (q (w 0x149449f80ab177e 0xb4c2e08e93146a 0x1bdc25b84ef099e 0x30e2169c03b011e) (w 0x107420d86ad05ca 0x33842e381e3092a 0x10743988a0e867b 0x1bdc1e48229019e))) (q (q (w 0x13662de890a819f 0x31c0c187ef0bbd 0x15642a488431076 0x275427a89eb11ea) (w 0x17a409385a5019e 0xb8c4aa867509b2 0x13bc2678afb01ea 0x1bd401d86f7096e)) (q (w 0xb4c04780eb02a2 0xb6452940c7927e 0x133c02c8524819f 0x3d6277870d1a82) (w 0x26b427a8123183d 0x238a0c1c99b14f2 0x3d446b42d380b2 0xf241108bde81eb)))))) (q (q (q (q (q (w 0x1bdc6c888f50c86 0x21dc591869885c7 0x8840c182eb174a 0x23d433a83c9152a) (w 0x3644171863b12ae 0xb8e25b85930dee 0x136607880c701ea 0x136438689cd1a81)) (q (w 0x136606380f50e22 0x177c39581790fc9 0x108410a890b0256 0x190c11e823f1a3e) (w 0x20b44198839123e 0x1544570883113aa 0x12dc2f685e905c6 0x36442c986f5018e))) (q (q (w 0x60c4ab412b8dee 0x2b8441689550c76 0x12dc6c8812b05c6 0x3d42c980c70dee) (w 0x322a07ac4d9018e 0x24fc07a8711139e 0x4ae648892e81eb 0x24bc0b083c31841)) (q (w 0x1c3437b8d410256 0x27449f80f511ba 0x8f61b5891e81eb 0xb8e13680c906bd) (w 0x2e9420d83b70625 0x1fd226cc3eb0432 0x31c27784cf1ca6 0x31e38680f502a2)))) (q (q (q (w 0x3d63b183c31945 0x15061ad883516f1 0x2c82063c0c7127d 0x31e49f80c70c46) (w 0x1d2c20a866507cd 0x1656137823c8ab3 0x34a2063c70d018d 0x31c4ac45bd842a)) (q (w 0x172609184f4818f 0x1d6433d867910e5 0x10522f9cc6d0eb6 0x18d44b9465b8602) (w 0xdb448f469b924a 0x1ec637f8dde8f17 0x1f9649c86371235 0x3ba23fac0d71e21))) (q (q (w 0x1aba418ca79135a 0x1974511869108be 0x1fd449b445f8dfe 0x25cc2a88ae719c2) (w 0x242c2d2845f11fa 0x2a5420e81e3045e 0x1cd425b84cf0636 0x2a1400686230dce)) (q (w 0x117e46e891f12ae 0x117c3fac76712ad 0x34317862b0c4e 0xe0c477445f818e) (w 0xcf2419c3c90e6a 0x164c2a88ae113de 0x3431186e7096e 0x2aec4a9433d81e2))))) (q (q (q (q (w 0x255c66a833d123e 0x117c46e8833076e 0x31c006862b0c5e 0x1fd422f83c3125e) (w 0xcf6063800d0c56 0x1b21dbcbeb172d 0xdbc497445f8082 0x20ce315800c8feb)) (q (w 0xcf20e2c2650389 0x3241dc0c70fea 0x255241fc0c70c4e 0xddc41f891f1e0a) (w 0xf0c063833d1076 0x32fc66a40c79076 0x31e063893e867b 0x31a41dc62b1291))) (q (q (w 0x199414f483f86e2 0x215e16b86a69087 0x31a439ce77053d 0x31ea46bc92f06ca) (w 0xb8442b491b8c52 0x215e0fb88fa85c3 0x368a46bc8d7123d 0x4ec0b749999332)) (q (w 0x19ac78c887293df 0x2a4c0b748738ea2 0x2a1610f816694d3 0xc9a55dc53b0335) (w 0xcbc71f43278e16 0x2b5e2878eba957b 0x2ef2503c19d140d 0x1b8c3ca4ae78a26)))) (q (q (q (w 0x1a0637f86808f2b 0x3572587c62b17a1 0x18941fc4b178df6 0x2c963878ebc87f3) (w 0x2d2a11fc6f1047d 0x1bac2fc4b4b8dde 0x134611484d08bf3 0x1d025aac6ef19f1)) (q (w 0x1bac5a347418dde 0x20a60f98828968f 0x2ea04dc0070135 0x8543fd40bb8dde) (w 0x213e360884e8ff7 0xfca580c7671601 0x1bc464d43f3897a 0x1f8610787e096b3))) (q (q (w 0x115250ac3cf1429 0x18944cc44558eca 0x2df63168ce29333 0x5da439c6ff10e5) (w 0x1b94196417783ca 0x36cc0018cea865b 0x1d4436e84eb0c06 0x1c0c2c0834b0dae)) (q (w 0x180e1e78113068e 0x1c7c2fe8dab0861 0x146c36784e308ce 0x2e3c36585730e92) (w 0x12022fec7610dee 0x112404d4481841a 0x11f610e847c8137 0xe2a3c1c0f70f05))))))))) (q (q (q (q (q (q (q (q (w 0x49c432438b841e 0xef61de887290cb 0x2132196c6310659 0x21ce4aa88f50de2) (w 0x27dc4a94b7f9a02 0x34225c1c83f139e 0x23725c8c18310a2 0x2e425bfc0c716fe)) (q (w 0x34044ab88f50c5a 0x20fc5bf8d7911ba 0x1c3406384b70b26 0xa6400382e2907f) (w 0x1ffc1a58cc30232 0x2e0a171c32f0e1a 0x247c46b870d107e 0x2dfe15c874a907f))) (q (q (w 0x29a5c1c6250075 0x1cc44214b918c46 0xa7a421c74d0e9e 0xef436987310652) (w 0x2eae1b380c6877b 0x2eb637b87611b21 0x18225d5cbab125d 0x91c3358583085e)) (q (w 0xa643128955077a 0x255c09d8a610f8e 0x14c00443bd85ea 0x373416a80f70112) (w 0x10cc091861502ce 0x22cc5588aab09ea 0x1d6c035821f1162 0x1a2c34988c3145a)))) (q (q (q (w 0x21446bb8aeb092e 0xfcc670854d1ad6 0x7cc1ee83a1072e 0x29c1de890b006a) (w 0xbd446e88f512ae 0x2eac5c884b7099e 0x31c52e85930dea 0x1bdc5d589e1125e)) (q (w 0xb56063883f1722 0x13bc267815116a1 0x31c5c88bad0dee 0x13340b187208743) (w 0x287c6808a9310e6 0x278446e8e4d0e1a 0x31c5c886f70742 0x351a0b1c83f05aa))) (q (q (w 0x159c2df42d58b4a 0xdc447443a18e5e 0x3c640ac84f687e7 0x58e0b1895882b3) (w 0x31c072837111dd 0x34ca2a6c0d7151e 0x153446985930aa2 0x153606b8a8f096e)) (q (w 0x160e0ff820511a5 0xbe409187d50a9a 0x1bdc06b870d151e 0x58c46b80c707ea) (w 0x266c42880c48a9b 0x12dc2778af909ea 0xbe409d81231a02 0x1bdc38680c707ea))))) (q (q (q (q (w 0x235c062c95301ae 0x24a22a6c54d02c6 0x10022dfc0c707e6 0x1e141ee8c6d05da) (w 0xe3c4d6803d0002 0x21744288b2d1a66 0x34240ff8551072a 0x24041a580ef01be)) (q (w 0x35c25b8d01065e 0x544063859302c6 0x25dc2df88d70e06 0x2ed2000c54d1252) (w 0x237201ec7030776 0x3c449740df9632 0x394c00040ef91ea 0x2374075892e8003))) (q (q (w 0x188c6c842ed82c6 0x29fc485454d814e 0x3bc5c880a7077a 0xbb400084cf12a6) (w 0xef64978163018e 0xef43b08b911cd9 0xbb600082ed018e 0x1bdc26784ef16a1)) (q (w 0xef600080c71722 0xef417680c502c5 0x2e444158bc8818b 0x1d8417680c702c6) (w 0xa4a000c001018a 0xeec55f8e8b04ca 0x1372062c70314ae 0x216a0b1c2f705de)))) (q (q (q (w 0x44ac42ed957e 0x241431a89128003 0x16fe3178924877b 0xd72345c8471aa5) (w 0x31a349c6cd0db6 0x31a390c0010962 0x13ca3c2c00106d2 0x1e1449747c78c22)) (q (w 0xbb638182ec8f0b 0x23f23eac62711c9 0x1f54680882b8c4e 0x31c373884d06ea) (w 0x20fe000800d1406 0x1f5407286270bdd 0x8dc71c45ef81ae 0x17bc060806b1526))) (q (q (w 0x2c741a680c504fa 0x20fc06b8899151e 0x133c39a84ef065e 0x31c1fa86230e22) (w 0x343c287030e42 0x32452c40c58002 0xf3c55f802d0232 0x350c3668f051c42)) (q (w 0x314495824b0d02 0x3163c28721099e 0x1c0c55f8c63053d 0x9f63138954818f) (w 0x112a2f7c001001a 0x15dc3698c0108aa 0x92c55c86810ace 0x1e1406287650bde)))))) (q (q (q (q (q (w 0x18ac4ab40c58e42 0x4062800d08ab 0x247c1b888d88003 0x142c2e740c59002) (w 0x3fc2628a548a17 0x17be01584e48aef 0x6ea340c47b1d89 0x2eca390c0790222)) (q (w 0x7820ecc18503b2 0x1e162d880998132 0x33e20b80cf0839 0x15ae2b5857d0895) (w 0x76216cc2d9053d 0x14ca0ecc0790422 0x8462ce84bd0e56 0x22299c45d0861))) (q (q (w 0x3fc59a459d81fe 0x10a6214844a81ff 0x13d241fc1890895 0x83476c4847897a) (w 0x217604880b0909b 0x208c439c4a50895 0x14742b985e71cea 0x2c5c38f48998eca)) (q (w 0x236607d800891af 0x494477c0fb1d31 0xd6a482cda909ce 0x2efa494c6cf0dba) (w 0x9141a442e785ce 0x15641f386d713c3 0x29561e1831b1482 0x2c6c410833d04b1)))) (q (q (q (w 0x295464a832f05e2 0x19a422548218786 0x1c0428f8a3494bb 0x298411e88dc94c3) (w 0x1c042c08dc294c3 0x26f426f87ea94ff 0x1cbc21449bd8cba 0x235a192cd1d064a)) (q (w 0x364c11a48d78a3e 0x156466286650d3e 0xd1c36b82b70e96 0x335427084151bae) (w 0x3d401e8c4b15c6 0x2dd446b8a511866 0x26f207ac7010786 0x3d431d8d790d9a))) (q (q (w 0x3d6380893f16ea 0x25da270c22f1131 0x13aa2acc9350f16 0x96212ac60d04aa) (w 0xf0c1978c951636 0x1d2e1bb88e28c1b 0xf0c60086d719fe 0x308c43849bd8e02)) (q (w 0x292436a83c30e02 0x210e61c884290e3 0xca47458df9053d 0x18f432e86d30e62) (w 0x2e6422f81248653 0x2fb45cb826514c6 0x49614c831b11a2 0x346c36e8e4b0861))))) (q (q (q (q (w 0x15cc28e89d3021a 0xca619483248e63 0x179c1d08df30895 0x15cc380851d045e) (w 0x14741178e748743 0x92c36b8348951f 0x45a555c3c31492 0x2a3c1d04ab98192)) (q (w 0x19b46cd43a18ae6 0x21d436b83c313c2 0x1c7a547c7010ae6 0x1a143554aeb8a3e) (w 0x29746f88e128d0b 0x10a62b987010852 0x27f252ec62d12ad 0x347a58bc28b132e))) (q (q (w 0x37a46194b198456 0x234a438c10d10e2 0x14fc2e58dfd03d2 0x183452888711d3a) (w 0x1c04497890b127e 0x225442c888d132e 0x164c48f86350e26 0x236a306c78b0dca)) (q (w 0x208449f487186ee 0x1e2c380860d125e 0x251470d874a8c1b 0x1834492874b926a) (w 0x249a306c4b10f16 0x251a410c9371d36 0x1e2c30688210962 0x208625889448c1b)))) (q (q (q (w 0xf542158a931e55 0x1c041e383c304aa 0x2d8c55e8a9284ab 0x95449688db1d3a) (w 0x1e6c36586d30daa 0x95632e8d1d1446 0x1e2c3cdc3c3125d 0x172c1eb83d0924f)) (q (w 0x33540f183d1882a 0x32fc39185931a3e 0x95429f89271802 0x1c443c5891f06ee) (w 0x956258860d127e 0x183438889bd0ab1 0x9544108255124a 0xace159866c84ab))) (q (q (w 0x39ca2acce2911e1 0x221c285460d860e 0x183445f849b05fa 0x24e43f28b971872) (w 0x164c388878b07aa 0xbf61e183c7123e 0x22fa3f2c13b187d 0x2e5c0fe8c390c1a)) (q (w 0xbf43c583d50ab2 0x95438883c70786 0x2e1435b818284ab 0x156625a85c885fb) (w 0x24ba12ac255127d 0x247c1bb88dd1c36 0x356446d45c98f16 0x24743c58377125a))))))) (q (q (q (q (q (q (w 0x12c438082550b92 0x132e08684ca84ab 0x24943c583730e95 0x13c44fd425584aa) (w 0x266c33a8bcd0306 0x59a0c1c9ad14f2 0x10d44e244f180be 0x1d9c49f45c98cee)) (q (w 0x16342a285ca8c1b 0x208625a8dc48e97 0x12c42e0860d04a9 0x221e3c5892e8c1b) (w 0x1c444438e1b0ef1 0x9562e082550c1a 0xcbc36589ff16c5 0xddc12a88dc8c1b))) (q (q (w 0x15146284255923e 0x37423bcc5cf0b96 0x4ec46188f5020e 0x23d40358a84910f) (w 0x4ec6e848bf9186 0x2476461890b11e3 0x23c645d88f111d9 0x24fc492c7671bd9)) (q (w 0x22493c63d0cba 0x6d407f87e10102 0x41c1e482090376 0x23d2040c90b11ea) (w 0x208427a40ff8b02 0x6d60b381231526 0x29341458247172d 0x42c07d800904d2)))) (q (q (q (w 0x1ac1158319036a 0x249c49f8d5b1186 0x220a0dac4950e02 0x24fc485891d149e) (w 0x2a4a3f0c1e903fa 0x22fc0dd88c300f2 0x7c447a81070792 0x24fc3f080ff0102)) (q (w 0x63c49f408183c6 0x156448240ff925e 0xb9c13283e906b2 0x1d9c42182990636) (w 0x60c4aa42e78e02 0xce412a82e712ae 0x172c29f888b1336 0x1ba4389889510b2))) (q (q (w 0x172c29f81b5127e 0x22544cd88590b9e 0x60e37487131116 0x60c12a85c101fd) (w 0x1b944aa40ff84aa 0x31b415384008307 0x242c1eb85e908fe 0x3041ac874b0476)) (q (w 0x23d41ca8a931c2a 0xcbc14c82c304ca 0xbb43018a571d46 0x44aa892f1432) (w 0x29e407f83690e02 0x265c44b838f135a 0x1c4c44a8859111a 0x1c4a060c2550306))))) (q (q (q (q (w 0x306060888b0306 0x3044978a191c41 0x95400080ff06d2 0x81c443890a8183) (w 0x30404081f303fe 0x1e22040c59304aa 0x2952060c0e701b2 0x20446e40d98ece)) (q (w 0x39e37287128103 0xbf207fc36f0101 0x3fc4974183935a 0xf0c1db85fa81ff) (w 0x49c0bd8908836b 0x6d449f417b8246 0x2122153c25501fe 0x1c4c3a8888d0c92))) (q (q (w 0x2437285e90c1a 0x3c14080823b12f6 0x32445f583b7192a 0x14fc15389490786) (w 0x95475187010b96 0x3c144bd42a781fe 0x13d40bd83c3036a 0x29cc38986b30dca)) (q (w 0xa9c42888551336 0x5ee07f808104aa 0xa9e38981831115 0xa9c35886b31565) (w 0x48c456835885cf 0x32441db810105ce 0x24fc12a80ff1d46 0x164c040837502f6)))) (q (q (q (w 0xb9e1258c9482f7 0x2c9c4768a4f147d 0x3fc714860314ae 0x5ec10281f903da) (w 0x20612a87010102 0x20207fc627128d 0x15f4256417b84fa 0x2c643538487064a)) (q (w 0x197418d8767124a 0x9542e0817b127e 0x1fd2176c0810c46 0x95407f87d5036a) (w 0x112a17ec2ed0102 0x1a9c4118df3090e 0x197418d8767124a 0x188c3888529127e))) (q (q (w 0x170427782ed05fa 0x24ba176c08104aa 0xa32176c2ed06d2 0x2afc74582fd84ca) (w 0xbb41258f050776 0x204311825502f6 0x956065811682f7 0x2060bd84550101)) (q (w 0xbb6729817b92a6 0xe82192c6b51709 0x100c67943a18ed2 0x121e36e86cf1872) (w 0x492256c4e1127d 0x15cc380884309de 0x236c04082cf036a 0x4960bd82ed095a)))))) (q (q (q (q (q (w 0x49427783a1127d 0x22092c8dd02f6 0x2fac52381010c1a 0x24bc64883b71d46) (w 0xbb40bd857306de 0x24ba092c93f024a 0x1c8c53786630e62 0x15cc3808b5b06d2)) (q (w 0x242a1d0c88b135a 0xbb41d08899042e 0x34dc4d243a1824a 0x274c1978ea30d9e) (w 0xe843898acf021a 0x237428e857305da 0xb544ab43a182f6 0x23bc0b744ad935a))) (q (q (w 0x85c09d8281107a 0x222c256851d1216 0x23744aa86e50e26 0x5ec09282ed0742) (w 0x10dc27c43a184fa 0x10dc5b844ad8252 0xdd41d041298252 0xca42984125824a)) (q (w 0xb3e16783298ae6 0x15e49f80571215 0x255c02b85a50305 0x49416787131116) (w 0xa9a02bc08105da 0x239c46888d50b4a 0xb3c374805711b6 0x204176812502f6)))) (q (q (q (w 0x5ee3b2832880af 0x254a02bc36900ad 0x3c920bdc45502f6 0x17b44718935021a) (w 0xbb4092817b00ae 0x39544e942cf8102 0x44978a190496 0x2040bd80570e02)) (q (w 0xbb409282cf0ae6 0x5ee3b48aaa80af 0x116a02bc05711b9 0x1cd41b789350496) (w 0x24ba040c3750102 0x1c041b7893f02f6 0x49402b80810ae6 0x15e02b837505da))) (q (q (w 0x252a040caeb12b1 0x2562092c75f0ece 0x15c040809d813a 0x2004697893a8103) (w 0x28d2040c0570102 0x1914321851f0ebe 0x2982040c7010102 0x2041ea8057013a)) (q (w 0x20604080c5125e 0x139a062c3711295 0x2d3c36789b30e8a 0x5ee380810d0a3e) (w 0x306a07ac37101e9 0x3d448f42cf8c86 0x15c4ac88d711ba 0x15c4ac8081059e))))) (q (q (q (q (w 0x190c0bd809281eb 0x247c07a809d0ebe 0x394c040805712b2 0x7fc10388ba8103) (w 0x27653d85f28127 0x5c46af80230011 0xc0c5a6828a81eb 0x87c03c82490f3a)) (q (w 0x14643ee417b80d6 0x38341ac42cf8e1e 0xc0e27e8a7c85db 0x141a194c115111d) (w 0x162c3ad43a19c22 0xf561ac8b2507ae 0x186a22dc9890d55 0x1b1c28144e18866))) (q (q (w 0x9ee13d841489fb 0x2b02298c64b1c4d 0x16d421f4559875a 0x2fba2bec5070a12) (w 0x6ac0c945f38d86 0x17ee0e680d10712 0x111c2248823095d 0x12bc34f871e8c1b)) (q (w 0x1bdc3a484470892 0x2564322c72f0ace 0x159c2f0821b0bba 0x198e1ba89408cbb) (w 0x1a7e000805711be 0x1aae4a1837511c1 0x141470682e9053d 0x1a8c34e86ab0892)))) (q (q (q (w 0x7340e881cf095e 0x1a7c22384490322 0x86c10e82170cba 0x1d3415e85dd0bc2) (w 0x64639785670e92 0x1a7c0c88a810d55 0x178410e82170cba 0x141c35541918ace)) (q (w 0x1b04363853d039a 0x85c32e869f0322 0x159c2f0872f043a 0x7361b789328323) (w 0x64c2828007087d 0x10fa0e7c3890bf6 0x1b046ff41d19bb2 0x73e0e785078e9a))) (q (q (w 0x64432ec4c71502 0x1cbc22485e10446 0x1a7600089510ace 0x131c54081ab0a0d) (w 0x159c39785e10892 0x141e00086aa8357 0x6442f082330356 0x159c2ee84a90d3a)) (q (w 0x112432e88e08467 0x8a439780010322 0x1a742b385e10466 0x1cbc224865c8d3f) (w 0x159c2f082290322 0x8cc524869f039a 0x8ce00085670e5e 0x8c4113865d0a0d)))))))) (q (q (q (q (q (q (w 0x112434e8233095e 0x17842ee872f088e 0x73a119c1910ace 0x159c2f0872f0892) (w 0x6ac54084c70322 0x73e25486448357 0x73c3368afb1ca5 0x1bdc3a68749057a)) (q (w 0x1cbc22381ab12de 0x8cc00085670bba 0x8ce4918e52839f 0x8b4283c60d129d) (w 0x73c2b385dd0bc2 0x250402b89428c1b 0x14f41dd81a88c8b 0x15c2618c311266))) (q (q (w 0x237a1ddc5670e5e 0x289c3a683bb06ea 0x141c11886450e5e 0x17842ee81910c1a) (w 0x6ae0e781ab0ace 0x14f21ddc36f11bd 0x130c6188da904aa 0x6ac19c83bb0e02)) (q (w 0x1cbc3068507044e 0x73c2b385e10bba 0x14f41c481a88357 0x159c39784c31862) (w 0x6a468b89648353 0x1cbc0d58a250e9a 0x73c0c885670bc2 0x6a61b789308323)))) (q (q (q (w 0x298a0d5c0a1015d 0x73e2018c390bf6 0x64c12ac0d11de5 0x1bfc519866d0536) (w 0x1d343a78b010d92 0xd8a261c70f039e 0x95c0188009029a 0x2143a686ff085a)) (q (w 0xa6c1c683890722 0x1c3c39784470326 0xf1c3a74031898e 0x1c12a40858cca) (w 0x1c3c22480710062 0x1cbc524811b098e 0x143c28b8a8117da 0x2efc2d485670322))) (q (q (w 0x12c28640318ed2 0x11241f5814b03c2 0x1062025c4c70e1e 0x1c666a8665172e) (w 0x7c1f480030355 0x19b403d8313023a 0x1c425782bf0566 0x36f40c5874d0dfe)) (q (w 0x12c01881890792 0x1cbc52484470892 0x64428785171502 0x16a42b387690bc6) (w 0x8a42618e528063 0x131c2d48031043a 0x111c22487691502 0x149a018c5670e5e))))) (q (q (q (q (w 0x73c3a686f70e02 0x1cbc3b4853b0322 0x394c11780310ace 0x1b1c243874c8097) (w 0x24c4000893280e3 0x23841b7896e8237 0x41dd8964823b 0x1bdc380811b023a)) (q (w 0x8bc0188a490ba6 0x1da472980710a7a 0x12e02585670e5e 0xa4c14585ff04b9) (w 0x2e6415a874908be 0x103461c826514c6 0x292402583c70806 0xc43b4872f0ace))) (q (q (w 0x394c1178231043a 0x1da45df8e528063 0x2562018c0310097 0x253c2fe807180ae) (w 0x2b5c08b8c308237 0x10a20c4c4c10a1e 0x143c56b8cb50b5a 0x6464b7818b8982)) (q (w 0x62c47082e70399 0x46c01887690322 0x4720c5c5fd1ca6 0x46c49985fd0236) (w 0xedc32d80c6823b 0x1da408e83c317d6 0x2a3a063c5731ca6 0x1da41e181b50c72)))) (q (q (q (w 0x100c31c844a823b 0x51c2b7835d0b5a 0x645df8189066e 0x1c3c2878eab023a) (w 0xc43b4818b018e 0x6a44b240319ca6 0x51c79540c7864e 0x4761978beb1e06)) (q (w 0x237c3878019018e 0x46c729803112ba 0x1c3c08e40318ed2 0xc9c3fa8958818f) (w 0x133c3b48019018e 0x254200cc8dd0062 0x6401880c78002 0xc641a835a8033))) (q (q (w 0x394a08dc3e10fed 0x8bc02540198032 0x1b0427e40198032 0x4763658c528097) (w 0x141428485390b75 0x62e28084408313 0x21fc1258abd050d 0x17d20c8c62304fa)) (q (w 0x22c44cb886b04e2 0x2e1c33a8b53115e 0x64e32586eb0bd2 0x27ca0d4c7131395) (w 0x344a141ab87d6 0xea4506834a839b 0x13320e7c339072a 0x2072118c15d02c2)))))) (q (q (q (q (q (w 0xe8c01a42558eda 0x9763b68ae484af 0x972138c3a50069 0xcd466a425d8442) (w 0xace5bc841b050f 0xafe1148b67082d 0x28d2173c0c9029d 0x87429743638eda)) (q (w 0xede28a8df48723 0xe6222845d0071 0xeee000805712bd 0xcbc1a289e1172d) (w 0x18ec56543e19952 0x50c5dc87b48833 0x10a628984c10e1e 0x135a216cdd30861))) (q (q (w 0x18a40c944418976 0x117e54b84d68327 0x1cca243c9d113e9 0x33b430d44bb8892) (w 0x150c66e44c38c3a 0x14062ba84e489fb 0x19d439282bb0d2d 0x117a15dc64b0c4a)) (q (w 0x2674639445f8dce 0x1c2c28a85028a0f 0x145c09e8a768a4f 0x14e6387850c8a5f) (w 0x2bfa29dc5111a1d 0xcbc1a2835b04f6 0x2c2c40884c284f7 0x105c4f3841c8acf)))) (q (q (q (w 0x16ee1a28f048ae7 0x174e37d857509c5 0x1c2429f8a3f09d5 0xebc4138a2c89d7) (w 0x178e2ae854b073e 0x26a280c51d0a01 0x376204dc5b1042e 0x16a46ec45b18b5a)) (q (w 0x437689848bf7 0x18363848d6c8bff 0x137432983af0e75 0x1ee42f1873e89bb) (w 0x267432587250f2a 0x21f444589ad111a 0x4346b945e39126 0x18ee0828e1e8c73))) (q (q (w 0xd0c35c86bd16f5 0x1c4a1a1c6ed0f22 0x1d0c1a546458c6a 0x392232dc7030dae) (w 0x10b628f86fb085a 0xa6415682b91d01 0x13a630084e88573 0x2ba2f7c02f0bdd)) (q (w 0x894244c0b90912 0x1c343b684188c03 0x19b61838b668cbb 0x1304017802b0a75) (w 0x14ee56e8f2a8057 0x15fc2b686010895 0xf8638783e08adb 0x33da2bfc5711535))))) (q (q (q (w 0x1dc4520460195f2 0x32406881b08d3b 0x14de29b819a81a3 0x2d3a34fc20b0f05) (w 0xc6c14646a38a32 0x140608385008d57 0x1eda35cc51f02d5 0x17f44ad46bd8b5e)) (q (w 0x1cc60318e528dff 0x8c5d7473382de 0x14046af817109ce 0x1aba280c2230aea) (w 0x331a39fc65f0c7a 0x159422547438b26 0xaec60c88148e93 0xf5c691873a8e97))) (q (w 0xbac20e841b072a 0x1c94375864b0e96 0x1d9631f8e6c8e97 0x113a3b4c8ab1019) (w 0xfe45e6422d845a 0x1e0e172829e889f 0x1f7c665872b1709 0x3c4c8131022)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(6,66527433515093),(9,1783494178157273166),(12,16980385985),(21,1121514519010779269),(24,77380329122719726585659567),(26,436884902009806879),(27,1121515609998917656),(28,72846488539932025398100142),(29,1157518019946799189),(30,1139536062601142440),(35,927845987111796879),(37,1103503968993730758),(38,972869339471618183),(40,9076770979996205637767),(41,7305671843998910709895),(43,139102516093015),(44,1843241),(56,139104865656919),(57,131956429430928),(64,1139536064345866327),(66,9445872508950931841197),(71,761165517469425716),(73,702640713217089569),(74,4422080338314117699579800034803847),(76,67103020796430335752716433),(77,8301967165713808564359),(78,63477857623784878031817731975785250847),(79,59243416400319521383055493),(82,954848893044170887),(83,761165517469425729),(85,1153027618821611673),(86,129660873245405478073344021),(93,37783433354946641343717405),(95,344406633628672050464643844893978744045718),(96,1842001386330562566),(98,1116998268757549081),(99,16980295765),(103,77380587606836832525320352),(104,6936696433976968110220),(105,815235655193903236),(108,76473561187206890777813151),(110,10201079861),(111,85772108210197),(115,206716307046501),(116,4989950661157020495085797463195780),(118,4612077876679308206105),(119,98966516178965),(122,7969880736940317376658),(127,1026926276277772352),(141,1720442135448510495),(142,1130522268155822230),(144,123160269340830),(146,1157564208629350464),(148,15237506058023543709703),(149,139101174136884),(150,34156213156237184156049425),(151,9187491944945446731924),(152,116556621946973),(172,67101729389236637372956817),(177,1842034374364053553),(180,4990007617582793573196550827589780),(186,604172774658078561908974387348),(187,5801001902343641559859117187842065),(189,6678482549341814923397),(193,1860048775491076183),(196,609134207144267341509550129302),(197,119310367514758),(198,75564874335441879278280851),(199,8265100717857529208985),(200,815244451555254377),(201,563012082607046697),(204,1711436584387518493),(208,508962289538809894),(212,13872928888327376633880),(213,968380034703417494),(218,1139543209829376169),(226,70126110063690805383889065),(227,1121530463808921769),(230,7896071221203576725568),(231,604169449632333145829630550077),(232,74357129233564152391909575),(236,557121078272726585324201902213),(238,68010268423848631332905102),(250,104464947339399),(260,6235720160275651002503),(264,1891562427138105370),(278,77380144799410672119259281),(280,9076897081883337433241),(281,136905372737689),(286,11274723353),(287,107598235323386772274356229),(298,1121528811319894176),(299,436884901539864605),(301,9445746381770133438623),(302,1121528811319697561),(307,711654512695975969),(309,864796144500588702),(312,563003284097769503),(314,725163659088871452),(315,37783211921961261162004511),(317,77380329352404956983238825),(318,15301812329),(320,1013428674085724308),(323,132504104624305),(331,216057927548972),(334,1135011022027219100),(339,4464634545523873529943),(340,107598678058756990325727277),(344,279807698323500492044639010848),(345,633899657944220943163965374624),(346,16443228326),(347,125355601207437),(348,1153054011328667813),(349,563012082606768176),(351,9445746381771072979101),(356,2140029502325107515398),(357,111225344864159682556985361),(359,9187523502031695454358),(361,83569326497816),(362,1720437185901502495),(364,105015844151468),(368,9445818463007429484711),(369,5050924174965031185434379174510744),(371,7895918115861831000198),(374,113263053881494),(376,1153027620096835743),(377,123705863905344),(378,139104932995241),(380,9076897068139441995924),(382,1044931882318635172),(385,119311441748134),(389,72845455265533977341075596),(393,106115355779217),(395,72845455256526777146785932),(402,210014305017950),(403,139104932864215),(404,1031441424804364421),(405,10201538613),(406,54709354136824269641654364),(414,77380587593330981445533873),(417,37782326446705681499455508),(418,1107991623890280617),(419,103366241058964),(424,9445872482560035258516),(428,12752044182),(432,99517413433477),(433,1121530463808848065),(449,6235688615834053771292),(450,136904567357609),(453,7121258456903845126292),(455,3547457),(456,1085491218207809695),(464,9076798002144061407382),(472,6936791010669057196179),(475,1121528813467656361),(477,1139533859148005463),(478,8412471989218493407262),(488,5192774760215999110610611526664224),(489,999895335282401430),(490,14094285368042250748014),(496,9002979488005166014614),(499,106115691282591),(505,1116976278525190185),(508,1616860993286873153),(509,4612122915425703477313),(516,9482671395114474217607),(524,1153058410315260133),(532,118211795427462),(534,616563056195096241600810090628),(544,12544308438262509371411),(545,224306412503116),(551,563012082606850113),(552,933444573054567718107344601165),(554,16107118697),(555,484581366593525060521805575663115454234660),(556,703177750449056501326776868884),(557,633899657944414607843815456943),(559,841837010110502034875311685652),(561,594278926303732231058777817224),(571,140754199847012),(574,8892344059559182409887),(575,108211847831765446487040032),(576,6383334645262242160775),(579,4612231017761356972126),(580,7637744768020833730696),(581,609134207144267343705889005718),(583,10200981545),(591,831929559901757939104627564577),(598,1540282755445891079),(600,11275280449),(601,1026939476591943827),(605,138555311120570),(609,108210888628098509956628558),(613,9076897079684314161305),(614,1108019660899664020),(616,132506252222621),(618,1531274456545656852),(620,1153060605781074065),(621,9076653866062714306713),(622,556765093148058402619106362725973642035229),(624,1612398075388428386),(626,990910679573102740),(628,73753072152125359902728340),(629,7859258839086304116829),(630,102763306875732796166021140),(632,5903647236803349586055),(635,67101803230256677629698198),(637,1153058409174204585),(638,14020088509751603503195),(640,73752777004220176993034388),(642,999917878962077846),(643,1878069771674361916),(645,279807698175895012607363776544),(659,9187491980683735875782),(662,138548934615101),(663,1013428126947205273),(664,37783101282034715055530016),(665,125358352932996),(667,995397782834733202),(668,999917328870719638),(669,1107991622883573910),(672,77380329122719726585659560),(678,77380440032856198188015681),(684,2535603292888472296343973581291549),(688,1612356294147899462),(689,139103053660317),(691,886398317425735848708941660236),(693,139103053717710),(694,547233879785268492816664854664),(695,122060287959187),(697,9445602263833949544608),(699,1139529467276009619),(700,123709890871453),(701,12885893173),(702,74356907868128916047839366),(703,77380144799408472895103136),(705,702645111263600673),(708,348491018973000083529987739477332681302177),(714,3557105689),(716,12986944721041146249247),(718,959353042293014660),(728,74357239914028594649227399),(729,1139531116677685405),(732,15385147564608570695757),(733,1108011415368016041),(734,1153027620096696473),(735,1008898683628757088),(740,13208377720715315175503),(745,75263934278738467018539165),(747,3689754181594427990020),(751,3320805788221507256324),(753,113945870729694911402909725),(759,990910679572848773),(760,63145226128570631869835850936364998738),(761,9039760383413524357277),(764,107599010140684363212816420),(765,74357239927539943622721671),(766,139104932864213),(767,1116958686137999445),(768,529886093996248546672640753696),(769,139102516584605),(770,1116976830361829406),(772,1062977070777794724),(774,8117553797861740028052),(775,210014909112382),(793,73752887527039391577047177),(796,959370086871089305),(797,8301850071023783952520),(802,1693419988130242601),(809,37783101318059662709833774),(812,33853944789827131569438764),(813,1157564209300938900),(814,136905372770497),(817,954868682239672345),(822,869298643810885777),(823,76171514145718367237251220),(832,33551012250551835888664620),(834,77380144848943670279667886),(836,37783212016542352371523604),(837,125355600846953),(838,1139510222534189209),(840,5192923329947888899567644306800796),(841,15235268758),(845,8412724196295184293984),(846,8892344059559786545321),(847,8191345248066774179987),(849,9187586561773468557465),(850,633901471333153050184327495884),(853,8892375584755768672420),(860,9187437903399185727636),(862,68010047315149913857376390),(863,15790962430028167135282),(895,136904298897532),(907,9187577559523157352663),(911,140754200363224),(912,66498779238544706290983045),(916,14020088509751603191861),(920,123705326903431),(921,8302007698660009361543),(923,9445872497404247711892),(927,77380144817418472820965545),(928,14020088505352482988085),(929,37783211944482009554321440),(931,7121298999746992775313),(932,1013431426489106636),(933,9445602248436692688997),(935,1153060608667254972),(937,8449478080004806123673),(938,10201538625),(942,77380440041902439904510120),(946,9445854487955687940249),(948,196271215091774),(956,123323420617480157859676189),(957,15717068780756244143063044),(958,869298093987987615),(959,213858904293420),(960,1085498916937015470),(961,131404458836140),(962,68009715161141307633746065),(963,716156463525970052),(964,14094785211521164755020),(965,11275280437),(966,14021056788617746849869),(967,4612122915425703436341),(969,92919001399433),(970,1711436585998581852),(971,3252489),(972,3350793),(973,139101174472756),(974,815247201072816281),(975,869298644079419559),(976,2324523968508660645906),(977,7969808679346279424133),(978,9150287705672744869909),(979,954848886466486293),(980,1121520015226773661),(981,1153060608666992819),(982,869283245211238424),(984,9335137996365948010660),(985,3547417),(986,122060220833945),(988,13909394532861196697679),(989,3350811),(990,3547421),(991,32945590042491546430193692),(992,3547423),(993,85768417288277),(995,12618072903706640834642),(996,3252519),(997,8117526774614708363397),(998,3350823),(1000,140754200232117),(1001,73752740007131645353918492),(1002,1026904286045216792),(1003,213861052039244),(1004,1540278906819698713),(1005,274855634311405921422960656412),(1009,222657145061452),(1010,106114013454489),(1011,73753035317191154599231637),(1012,1108003717779865753),(1013,9187541525778134745284),(1014,972895727750684807),(1015,125350030385157),(1016,3350841),(1017,126035018123768025208995866),(1018,12080586777),(1021,9445602263832808644761),(1023,136901815607429),(1025,115456917184116823381458988),(1026,9076901588234025877654),(1027,954848893111279751),(1028,3187015),(1030,210015110438974),(1032,3252551),(1034,563012082606784560),(1035,3318087),(1036,15385134060406556999730),(1037,15532708012996233412658),(1038,1153054008711487648),(1039,3318097),(1043,115465993126336620609208367),(1044,3579060207452061687830),(1045,1026906485068472348),(1047,4612077876679308206102),(1048,1860048775491076134),(1049,66528037494869),(1052,3481957),(1053,1080969471806218304),(1054,972865490711134341),(1055,75566055071188231870718099),(1056,1121531562515169449),(1057,77380587606848379209392302),(1058,1103500670391353497),(1059,1540282755714834454),(1062,76472675441731484377055377),(1063,9113736533434378395812),(1067,8264843959344669401113),(1068,3514721),(1069,9002857884217687482516),(1070,62870046294216368882516103),(1072,9076897062090651648148),(1073,3449189),(1074,3579082729299630088217),(1075,9298023808193663434908),(1077,3449191),(1078,3481959),(1080,864774699459543081),(1081,1085491219885859022),(1082,633901773896676373164203933900),(1085,563012082606669862),(1086,3481969),(1088,8855301943827497287845),(1089,117108257235078),(1090,125358553636981),(1092,96218610131094),(1095,1031423832416747653),(1096,1098977826223325317),(1101,131956697145449),(1103,4612122919272450531357),(1104,8855464092651978825812),(1120,9003096601389706879145),(1125,9445746397715736297553),(1131,9445854479156642119833),(1132,959350843269759108),(1144,51082871952001188873076752),(1155,5111771407403501709985383521550468),(1165,13134604257418381959204),(1166,761192459597496336),(1169,1121528813467279513),(1172,14161526950),(1173,9335137994713458876569),(1182,8265145769249046364316),(1208,14429642884),(1219,689131017068421254),(1220,135255970693295),(1221,135252682383510),(1222,846776247090651269),(1223,210015110283326),(1224,1540282755446382614),(1225,75264044851098923214028950),(1226,210013029818430),(1227,3416421),(1228,35063018228440243842187300),(1229,3383639),(1230,3416445),(1231,14056855885013754445856),(1232,309521886338974382107604516896),(1233,37783433323428041827393568),(1235,544759509646406076895413289100),(1236,123710025072799),(1237,99516071190662),(1238,3383679),(1239,3137917),(1240,37783211921961260960677919),(1241,135802303979668),(1242,1116976278525190197),(1243,2535603292889062664220725840937040),(1244,34155622684767196247621664),(1245,134702322122872),(1247,4058752124459256766486),(1248,10201538601),(1249,7969862721992052097160),(1250,1612349146718314566),(1251,136903761535060),(1252,119307280253012),(1253,119305065365528),(1254,119307280253024),(1255,119305065463832),(1257,8302025742199402438809),(1258,35062317171089103640510484),(1259,1153058410315161769),(1260,65287639638491247896166430),(1261,1544788004811014176),(1262,4501501003276764282912),(1263,4058720597062372016160),(1264,9002857884217955950761),(1265,9335174030110970544343),(1266,119307280056404),(1267,105015844151461),(1268,119307280056406),(1269,33249297403574080259014678),(1270,3416405),(1271,972865491113812104),(1272,29319919527919614859722784),(1274,210015110414430),(1275,1139547611433017560),(1276,3449173),(1277,14094852763866106617878),(1278,13134824938198975479909),(1280,250091091644622525645818544165),(1281,1026943868463816800),(1282,65287639638491245748404252),(1283,725165861937610782),(1284,37783433377478384651042854),(1285,945823973447241348830204362783),(1287,106115355779241),(1288,12986944727638753157151),(1289,972894629648474259),(1290,626470203544961933733667250324),(1291,117108257234996),(1292,84122639433780),(1293,3137905),(1294,3023207),(1295,136905574121688),(1296,9150274193224595308596),(1297,9445872508951536042172),(1298,139104663568468),(1300,1855536379099480096),(1301,3320765255824324263967),(1302,3320765255823988736044),(1303,1153058410180911319),(1304,1153055659521933398),(1305,118209446748295),(1307,16712114228),(1308,16442654772),(1309,1098981675319402643),(1310,1098995419684708499),(1311,117110136283270),(1312,9445818439365111021737),(1313,34156139369260889183625233),(1314,135251876823103),(1316,9445872513898734166197),(1317,990910129817165977),(1318,104464947290247),(1321,77380587606836832189685934),(1323,134153036538004),(1324,135252078354582),(1325,119307280253014),(1326,16106987561),(1327,36574286156395326885986336),(1329,104465350074518),(1330,3514709),(1331,9297843613625530097688),(1332,972865490711019652),(1333,7822144650911939199040),(1334,8892375584755768656008),(1336,53199193144132843315757192),(1337,3449209),(1338,9445818439365110866080),(1340,3383655),(1343,9445872513898264404125),(1345,37783101322570960462135344),(1347,869291495843684413),(1348,7969862734086948462728),(1349,118207768879236),(1350,118209446723734),(1352,84122774061188),(1353,10268893316),(1354,9445872482559699689625),(1356,1121531562716471449),(1358,1711436585662906428),(1359,1711436585663037500),(1360,37783433390988083551780924),(1361,869298093920936096),(1362,707149264137011332),(1363,86321931657350),(1364,7969714102104837128325),(1366,83023128215684),(1367,711652310518341665),(1368,3449175),(1370,4501514512425909108806),(1371,3137895),(1372,6641530511650326749316),(1373,1004404982089474194),(1374,125906229338245),(1375,139100905971886),(1376,309521886338924840862301519904),(1377,309521886338924839761984585760),(1378,14020088509750529646652),(1379,1720443782971244575),(1380,136901345706132),(1382,4612122919274463871008),(1384,99516339626118),(1385,1724931989905834064),(1386,188574633697374),(1388,139100368904339),(1389,1085491218207908000),(1391,139100368904325),(1392,12544222866021097578525),(1393,1153058410315186357),(1394,1153054008711315613),(1395,968391028141875336),(1396,1153027619291390109),(1398,810733705034899477),(1399,3121493),(1400,940937193163764738970586939412),(1401,5192920855276920678921649775804584),(1402,12885336089),(1403,131956697178221),(1404,117658348167263),(1406,1531305793096949828),(1407,134153036538020),(1408,9335137999112310849705),(1409,66497856896837421320347788),(1410,14020592917858611003484),(1411,1099004215777730733),(1412,37783433354950489835978772),(1413,217709342736460),(1414,106115557138606),(1415,1657391190910009392),(1416,1085493417432424617),(1417,103915996954781),(1418,7084401004151520624668),(1419,8458200610699815830946651061452901),(1421,1098981675319574661),(1422,1098977826827509908),(1423,1139547611433148648),(1424,1139547611433074881),(1425,79172421296209),(1426,999917878961815702),(1427,864776896871931929),(1428,1540284404713824326),(1429,574468258824014910867908100249),(1431,136904768676053),(1432,108312969494662),(1433,15200680120022244499481),(1435,62870636653085369849487502),(1436,86867257270295),(1437,7748348669620493910163),(1438,117108659953811),(1439,7674552683927042113669),(1440,4259781443474712086255924619149459),(1441,9335025395928627650713),(1442,563003283292282909),(1443,14020088513050473963612),(1444,196825936961637),(1445,14020088513050473570349),(1447,1121531562716496053),(1449,4612194984565888761904),(1450,14020088513050138124341),(1451,9002984003701568995476),(1452,881516070503235683983752314957),(1454,1121500772766572697),(1455,12581242475301330190396),(1456,562997787881807901),(1457,1139548706582134934),(1458,1026918033095172228),(1459,106115557081245),(1460,499949041762123820),(1461,136901815607460),(1462,4612077878328240087065),(1463,1612349146718167110),(1465,102763306898245296610058265),(1467,7822122132367738052740),(1468,1107989973884584104),(1470,115154464471885767787716649),(1471,77380587633871624093409445),(1472,4612068869479717904404),(1473,9482387624352920821845),(1474,210014909112414),(1475,210015110439006),(1476,12544348966810663755796),(1477,37783101322570959992520752),(1478,4058752124459726389286),(1479,1153058410315129045),(1481,105565935476894),(1482,1612349146718314534),(1483,12953575596),(1485,1121530462735098049),(1486,1121520016703365301),(1487,2535581006341135292622127065735221),(1488,13171538285660035973180),(1489,1107994921686679684),(1490,1153027620096704657),(1491,118761685827731),(1492,118207634522244),(1496,123709689569425),(1498,9003038032051945513128),(1499,1098981675319353478),(1501,74356907868128918732193926),(1504,136901949825174),(1505,563012082606768166),(1506,73752444805181622010978437),(1507,210014304976958),(1509,1153027618150523025),(1510,196820165500998),(1511,1153027619291398301),(1516,9445818439364976574623),(1517,77380144799408473029337248),(1519,1153054008711544992),(1520,1085473625753395357),(1521,563016480854868028),(1522,36574286156393677283016726),(1523,4320673239638349344212589275455592),(1528,1724930340168572950),(1529,563016480854884414),(1531,103366240837765),(1532,8301994206003068993669),(1537,7969952822025031950489),(1539,34155622684767196247564320),(1540,131955623321684),(1541,34155364430349063996833823),(1542,12581242475301330321500),(1545,124807187701924),(1547,968391031027835033),(1549,140754200363189),(1551,14094924843451652309086),(1554,6494006103054195196039),(1555,64986330637898063820193927),(1556,4612077878328575647773),(1557,4612068869480053448724),(1558,131951059410985),(1559,1121520015226871961),(1562,73752444949314401467441285),(1563,1747442840008957956),(1564,139101174472878),(1565,564567155771003225575670390932),(1568,12885336105),(1569,972865491113812116),(1570,3136320334185749331972),(1571,77380587620358628872519861),(1572,140754200223957),(1573,77380587534779238151790760),(1575,210013231210558),(1576,1837530776884428881),(1578,1108003718786597023),(1579,118210453479583),(1580,9150553440594842026014),(1582,1585320401255964704),(1583,287231409033736142290602426388),(1586,73752592536779443454517405),(1587,8117540287063797440645),(1589,12987016787981436035104),(1590,210013029621791),(1592,13134644792564009181252),(1593,1711436585461653564),(1594,114857251049340192068108348),(1595,1032479775865302696979031826468),(1597,13134604257418583777316),(1598,1711436585461653596),(1601,4132476041012858945552),(1602,7969952794534355206277),(1605,139104932790465),(1606,1612345847981678639),(1608,139101174407316),(1609,13134604257418583777348),(1610,139101174407332),(1611,13577312604388730724423),(1614,134702322122836),(1615,1008928926910234782),(1616,68916889154720540321357977),(1618,1585320401322639391),(1619,4612231011163414446111),(1620,118210252152982),(1623,210014103388219),(1624,5111771402567281864138860839272596),(1625,1711471770639171676),(1627,1117010915222290462),(1628,117110941851805),(1629,73752887684684622807072900),(1630,11275280489),(1632,1134993975838253151),(1634,77380587633869974691815598),(1636,37783211944482007742152735),(1637,217709812637772),(1638,35062427860559644097486873),(1639,1121517267924459668),(1640,12987070831177568526368),(1641,623956842227692218193256120340),(1642,132504104681649),(1643,9445602263833278390417),(1644,869294244891959444),(1645,72845455265533976401526924),(1648,287231409033736142291944603668),(1650,4501514514075646394400),(1651,959366238379032733),(1652,53198639737299335484866695),(1653,130307430326404),(1655,1612345847780614223),(1656,7674638256168252850309),(1658,1589839396059619429),(1661,1153058410180829337),(1664,139100368904345),(1665,309521886338974382107604000793),(1666,1121528813937426625),(1667,1139546507558756505),(1670,563012082606784572),(1672,35062243361593707529969684),(1679,139104395731104),(1680,136904298897601),(1682,1121523865665151129),(1683,972895727750684820),(1685,13826056329),(1686,74357239914028594648760457),(1687,136904768659609),(1689,29319919527919614859411478),(1690,136903493099625),(1691,9076770959651415163015),(1693,9076798002144061571225),(1694,37782510954692559136620573),(1695,7969961813278951940243),(1696,1139547611432943809),(1698,1139547611097399511),(1699,1720437186371264543),(1700,972895730300928153),(1701,1121515068900688019),(1702,972864940955279495),(1703,1720437186572591135),(1704,34155733486838724383997983),(1706,299616552193190518949847236637),(1707,66796730625444760787353622),(1709,131947905556497),(1711,972865490711117959),(1712,2535588431865492539136796390588438),(1714,73752887527039391577047172),(1715,13134604255219358924836),(1716,62870636653085369849487496),(1719,194072191901800),(1720,104464746012807),(1724,1139547611433148645),(1725,52896666541324006669254792),(1726,87421309042820),(1727,10671546500),(1728,9076770979996407218326),(1729,136901949825159),(1731,4501442454832206561312),(1732,1139547609352544449),(1733,1720437186371412047),(1734,77380440041898041254002840),(1735,4501514514075646296096),(1736,140754200461544),(1738,14130714927699797540944),(1739,4501514520123631452240),(1740,97318054715526),(1742,125906229502109),(1743,1031423832416821381),(1744,972895731307823239),(1745,13134604260167631282212),(1746,29319919527921814218211350),(1747,77378373745324965554774164),(1748,9003002018649834406021),(1749,9187469459386929922181),(1750,7969754636151019479173),(1751,12986944727638283100185),(1752,9002898420463094104198),(1754,12544222866020157857817),(1755,29319845718422569682706454),(1757,1031423831812767891),(1763,9445746381771073093791),(1764,9076770979996205965462),(1765,1121518367436087446),(1767,609134207218058826352623337622),(1768,6235715653377287422097),(1771,1121499673456427156),(1772,9076798002144061571207),(1774,1121518367436087431),(1777,8560081976655523029127),(1778,12987016787982039588881),(1779,7121289985950399848601),(1781,12986944728738600050713),(1783,968373436022988947),(1786,1121528813467664553),(1789,136355080077353),(1792,8117436686676624883865),(1794,135251071516819),(1795,74357239914028590622204041),(1796,136904768790744),(1797,140754200207513),(1798,13826056359),(1799,14966907047),(1802,959366238378950809),(1803,972895727280791687),(1804,1008928925903593630),(1805,1139527816666587289),(1806,125906229428372),(1808,125906229469332),(1809,1121528813736091801),(1811,4612172460519766794272),(1813,4612181467719021592608),(1814,4612181467719021535264),(1815,711647912471830561),(1816,9335137998564367016093),(1817,1842018980395655174),(1818,959366236768223379),(1819,999917878961823879),(1820,614085967227608350223638904980),(1821,596759038729728526199278665860),(1822,309521886338924840860489351197),(1824,4612077878328575647766),(1826,1107991623152033961),(1829,959366238378991749),(1832,106114617516182),(1833,1843368),(1834,1098994319703179412),(1837,846776246755074181),(1838,1153058408234393753),(1840,210021687181425),(1841,1720443784716361815),(1842,1720443784515035223),(1843,1031430430090764457),(1844,6235720156976914792583),(1845,761196308224704647),(1847,1585320401323090000),(1852,1121530463204860057),(1853,1153060609539629209),(1855,7969754636150751002757),(1857,197370525392990),(1858,77681453772965764817666184),(1859,1612355194434920486),(1860,187475122135144),(1862,1139547611433148585),(1863,9224480056518830080178),(1864,7969952794534355320979),(1865,1153058410181042345),(1868,761192459464155268),(1873,117110136447109),(1874,8301994206003069091976),(1875,4612231011163414429725),(1876,13577312602188096593959),(1878,999917878961578119),(1881,1022438075987951764),(1882,1585320401457225760),(1883,977398225181523992),(1884,972895727750684808),(1889,7932820615056929751176),(1891,9187559531922454118424),(1892,118210252030105),(1893,135802303979684),(1894,37783027477041821476405292),(1895,7969952812676565639318),(1896,972895728220299359),(1897,210014908981327),(1899,210014103412795),(1903,222105711403052),(1905,4612231011162609066013),(1907,1612356293946572838),(1908,14094924823110083133478),(1910,116561924366473),(1911,74357129229057799958372487),(1912,4612231011163414634556),(1918,14094852772111974023247),(1919,114852565098911131977089069),(1922,125906699329705),(1923,11275280409),(1929,2140056527769685770244),(1931,114852565098911131977130029),(1932,12819202207),(1934,7084238843221471821852),(1935,1031429330176303261),(1936,210013029638203),(1940,6678405983748827086872),(1941,1107991623152009366),(1942,126035128804232467466305562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fe635847f0acd 0xf5208bc003022d 0x2c921eacee904be 0x1414219862104be) (w 0x21ca1eac3d50b16 0x17842f385a90942 0x18861ca85408acf 0x1abc35682bd0f05)) (q (w 0x15fc3a446ad870e 0x159e287856717b6 0x193c58782a31b45 0x1bb44ea457f8dca) (w 0x189464947498b26 0x1bb425b8ce08f07 0xa1c20a47918a9e 0xfac0a583a08f6f))) (q (q (w 0x1f763868c548743 0x26b43c4c7890985 0x2f845ec47df94f2 0x2f3c3368ba48fc3) (w 0xc2461c833c8cdb 0xcf60a585388613 0x117a29cc70f1a75 0x1d9c184445f9d12)) (q (w 0x1fde09e89c28613 0x20062cd81ed0b9d 0x12d435d84e10a05 0x11fe62e847e89c3) (w 0x27d2409c4451c31 0x26744d687390fb6 0x2f8c446888b06fa 0x1f6e392871317e6)))) (q (q (q (w 0x1c3c19b814706bd 0x153c25b88649043 0x20d60858c349047 0x2126115831f0171) (w 0x312234aca1d0d29 0x18944e248558eee 0x4442ce486587f2 0x37745568dca8223)) (q (w 0x21ce31e86a88b3b 0x1f6a2b8c5710895 0x166c6f5487f83f2 0x172c102887e910f) (w 0x1b8c389889510b2 0x28b41d383e290ff 0x1d644fa82d11e42 0x1f8e3f187fd0e4a))) (q (q (w 0x21fa3fec5e30e25 0x1c08b48998aaa 0x22ae3718a9e822f 0xc1c1898b671605) (w 0x36ac2ce8cce860f 0x1562456c4c10a22 0x156639285550dde 0x21a45fceb709cd)) (q (w 0x2ce05980b7043e 0x10ba468c2151c71 0x2372014c02908d2 0x10be49788f5020a) (w 0x11a66a38ab71799 0x127421c88091049 0x2d4c01f847305fe 0xfe430e88651b2e))))) (q (q (q (q (w 0x1c942f486750c4a 0xdd44b244398c96 0x7c0208008893b 0xabc16c40c98192) (w 0x34ac28442af870e 0x7fc71e42d99b92 0x184c59481a88a13 0x184e5588a730c32)) (q (w 0x5c05e837f1e25 0x135c40d873d0682 0x12dc4c8854f086e 0x164c39281a90c36) (w 0x29cc457899d13da 0x22c4309886b1562 0x185459489ca802f 0xcec78943418c4e))) (q (q (w 0x1cf421180bd06fe 0x10dc2fb84d71036 0x5c25b89910a9e 0x184c1a081a90c36) (w 0x27b42c986eb0e4a 0x29cc457899d132e 0x17a4458886b1562 0x108c0d1877a802f)) (q (w 0x134c39e80bd0676 0x153c21b84d71036 0x187c25b8cd11322 0x26744f686eb0352) (w 0x21ac5588a73115e 0x17a445a88591162 0x12dc2a785f08347 0x5c0d186271396)))) (q (q (q (w 0x27b42c986eb0e4a 0x13f200bc8af133a 0x4421241a38dd6 0x242c61488f48023) (w 0x16ac0ee41a9927e 0x2c3458341dd830a 0x31219dc707172e 0x7bc48840c586ee)) (q (w 0x151c79643419192 0xcd44f3437f8972 0x109638484ca8847 0x13c2265c37d0f7d) (w 0xccc00444f18272 0xd1c38382530696 0x34b4264800889fb 0x85c29089ee8a8f))) (q (q (w 0x17de37385fe8be3 0x62a2ffc7631cf5 0x1c2c351404f809e 0x184e3848a3c8317) (w 0x1e1230ac3bf13c1 0x854104421b8436 0x186637787288413 0x6aa167c143059d)) (q (w 0x131c2fd41ab8296 0x174e28d85d2898f 0x210a19dc3e90675 0x18c407345fb8ece) (w 0x187e15786ac81cf 0x26fa322c6e50c89 0x8340ac46a38cfa 0x71614c81c482b3)))))) (q (q (q (q (q (w 0x10b201cc4670071 0x894183442d821a 0x5a66e48168860f 0x178a171c6fd05c5) (w 0xb6c05044678c62 0x24ba16dc0b90162 0xda43aa81918322 0x222f1ce53001a)) (q (w 0xd1c1a48bf7019a 0xa54021879f0e0e 0x188c7338a0f051a 0x2dca066ce530496) (w 0x1c442fb855b16be 0x2c5418282fc8bef 0x3c1441d83950bee 0x188c000894d0e4a))) (q (q (w 0x34066824b001a 0x20aa066c5e31ca6 0x1c942fb42fd8782 0x341ca82fd12b6) (w 0x2fc456342fd8002 0x242c1eb85a5024e 0x256c44d847d0d3a 0x34729800105fa)) (q (w 0x33407f88dd019a 0x3362f1800d11ba 0x33407fc32b125d 0xbf62f1893e819b) (w 0x11f61238b2b1621 0x107430f84a5172e 0x8bc3b8831b0836 0x115413e8e530c46)))) (q (q (q (w 0x3426780cd05fa 0xbf63e389f4819b 0x1e522f1c1850895 0x1b8c32984dd0abe) (w 0x1f5c42584430e4a 0x2564778895289bb 0x17de31789208abf 0x2b8a30fc29910cd)) (q (w 0x2582329c6410eda 0x2ac427a46ad8002 0x2e144ee88b102a6 0x38e20a9c5930cea) (w 0x2e5c1ad47298276 0x250406689428ef7 0xf5c40147859296 0x26b44ab8e530d3a))) (q (q (w 0xe7c1d7888b08ce 0x1c945f18713072a 0x13542108b890972 0x1b8413e819d01be) (w 0x9f438944678e0e 0x1b8423389ed111a 0x2da44fa44678e0e 0x1b860fe88c28d3b)) (q (w 0x1d944a78e4b0859 0x1b3c3888a31011e 0x188c37e871b0da2 0x10b649785210e3e) (w 0x2e54219825f1a91 0x18fc4aa83f9089e 0x24fc04789510316 0x19d43b0895b0ede))))) (q (q (q (q (w 0x1dac4ab892f0a42 0x2554125884e8e37 0x1c6c31186250e3a 0x1bf43b58957129e) (w 0xb2238dc521125e 0xbdc01f89ad1dae 0x113c177c89d05de 0x25546398a090576)) (q (w 0x434280866f0a5a 0x148413786750e36 0x1dac4ab876f127e 0x1bf43b0895b0e4a) (w 0x394a337ce53125e 0x15c2216c66f085a 0x11435e45658aca 0x14bc28b821702de))) (q (q (w 0x12a466d452f827a 0x10ac759860a8ae3 0xa7a215c705049a 0x1a4c531860b9182) (w 0x1b6c19a860a8cdf 0xd6c1328b128c17 0x92c1978f05109e 0x7460e8804a8d27)) (q (w 0x14f235ec6410e2d 0xa3229ec1850ad2 0x15a61258e67141e 0x1ac46c347178c7a) (w 0x1d961f58b5c8e37 0x14923dfc36b11d5 0x1b745e247c782a2 0x8472a4803906a)))) (q (q (q (w 0x436384810d106a 0x202665885350f69 0xcbc08480f91745 0x13c610984f09037) (w 0x2a32412c6c71ca9 0x2d1c213482b865e 0x195c15488aa884f 0x1f6a154c99d132e)) (q (w 0x8442e58be3033e 0x225442c8a730a86 0x1f5c61b419f8b26 0x1f6e4c48b788423) (w 0x742246c48d0d49 0x166c6c341d18d8e 0x6c2352c3dd03e6 0x132c39e483b88da))) (q (q (w 0x132e39286e30f2a 0x36ba18bc07b062d 0x20f400448438aaa 0x219633088729097) (w 0x154c2e384530e71 0x5bc41e854688a7 0x101439f45478fda 0x11f4014845d0582)) (q (w 0xc6c33082471622 0xccc07c8dd68053 0x1cfe3588c5e880b 0x1c0c1848bb519a9) (w 0x312a184c31b0786 0x29d472948679446 0x23be586892e90e7 0x256a482ce67125d))))))) (q (q (q (q (q (q (w 0x9441a3492180ae 0xfb61f683e7161a 0x131e26385b10895 0xbe22d8c55112cd) (w 0x1ab2492c6c70d9e 0xc1c53846ad80ae 0x15c4a8430796ce 0x2e12496c959124f)) (q (w 0x56c40145618ac2 0x3852401c70902be 0x5742664931865e 0x35c077881d0dfa) (w 0x974386876d138e 0x207437e82309267 0x24ba118c70d0eda 0x299445382310332))) (q (q (w 0x97447a893309ae 0x153c3768957096e 0x273452d800112b6 0x2ba2499c9c70e22) (w 0x5c4c747e18fc2 0x24d602c8952802f 0x28e43b2890b168a 0xd8c47a895b0d92)) (q (w 0x247c388825d1916 0x24cc3b6871f0c82 0x55c4c5436392ae 0xcbc205840f1bae) (w 0x3592499c70d0fa2 0x9544ab40d381a6 0xf0c184841c84ab 0x95612a892e926f)))) (q (q (q (w 0x2a8249cc54f09ad 0x2d14485493b8e4a 0x2b943ee88f512f7 0x1bdc4ad86c90eda) (w 0x17043b686411b1a 0x25ea4c8c23d0d82 0xa744ad82b307d6 0x2f7c7498d1f11ea)) (q (w 0x1db419c870d15ca 0x255c12a83631322 0x2752159c36311ba 0x37d411e497b81d6) (w 0x1abc3c086a69323 0x192411e831b0c82 0x14544a884b70176 0xa744a787251322))) (q (q (w 0x2f7c5c7895b11ea 0x254c386801915ca 0x255c3b682b311ba 0x2ee1b182550672) (w 0x25442d2812712f5 0x253c10e83b71216 0x9563b68e930df6 0x1f7414eccc91215)) (q (w 0x156c12a89531b1a 0x3a4c36486fb129e 0x19040f183ad0e1a 0xbd44ad42558eda) (w 0x1db423b86f304aa 0x1c2c53f852484ab 0x1db438f8b1f0d96 0xf5c2cd8c5e8567))))) (q (q (q (q (w 0x275c0e28b67082a 0x1494075854f0e16 0x1c7c18d8339129e 0x256c37789530eda) (w 0x3a4a0e2c6410566 0x83c48581c50df6 0x78c12a88f50452 0x2ec1b1823d0eda)) (q (w 0x8f62c98790838b 0x7161b181c511b9 0x164c69986b71b0d 0x2b041eb862084ab) (w 0x1c942aa86eb1b0e 0x23d44aa808112b6 0xcbc65c865d1d26 0x146c4a985930e1a))) (q (q (w 0x2063b686fd03c6 0x3442159c76d0fa1 0x23d406f890b0ab6 0x256c3768229043a) (w 0x2044a785250002 0x24bc27788dd0566 0x2061b180bb038a 0x6bc1eb886719a5)) (q (w 0xf0452b854101ae 0x256a0d7c32f03c6 0xace1ca83c31992 0x6bc47a82e30aa2) (w 0x1bc462b890b0b36 0x10644a9894f12aa 0x1c2c5ce8c490ca6 0x1db437e81e312a2)))) (q (q (q (w 0xd8c0e2892f0102 0x2ee4ab80818176 0x258a0d7c5ab0a79 0x220e2c0570002) (w 0x8243c342e39abe 0xede1a3824911a2 0x14f63848db116ad 0x260a2b4c79f0ad1)) (q (w 0x12440ed41c5838a 0x99415a41df83be 0x15063db85408923 0x23da235c46b0ce1) (w 0xd622d5c8f9019a 0x1a12310c0430082 0x2e5c1f48cd50cce 0x28b2333c44507ca))) (q (q (w 0xe4472946858552 0x2c345cb8a408723 0x24bc19787090c2a 0x1a12353ce5106de) (w 0xf7c446855d0a96 0x2fcc3898be30d46 0x1c5c4aa827d0bd2 0x2c341ab82c30b4a)) (q (w 0x2e5c20a827b072a 0x1b8c19787090c2a 0x394c35387f50636 0x49c00c895b0ee2) (w 0x87447a890b11ba 0x8764a8822f0452 0x1dc410e881d01fd 0x1cc400440ff92ae)))))) (q (q (q (q (q (w 0x20f40b7816b01f6 0x8b446181770246 0x22dc29f855d0f82 0x242c2d2898f1362) (w 0xf5c5cb83eb0542 0x279400c895b0dc6 0x134447a85c1099e 0x21cc3b88bdf072a)) (q (w 0x1dc44a8821d01fe 0x319c3fa40ff92ae 0x112c2d4856f0012 0x143c38784c70aca) (w 0x3a8c3fa41778982 0x16b42b780091ca6 0x143c38784c702ee 0x159c11788dd0982))) (q (q (w 0xd143fa41778ee2 0x1c3c18d8667082a 0x23740bb84a51ca6 0x1dc407f8567045e) (w 0x119c30a40ff92ae 0x255a0bbc55b065e 0x5dc5cb421d89a2 0x16ec1a28955082a)) (q (w 0x2544387801912b6 0x394c18d87f5019a 0x1dc446e821d11ea 0x5de07f894f12ae) (w 0x8bc0a185170a8d 0x3344a8870f02ee 0x256a07fc0ff129e 0x35c07787251922)))) (q (q (q (w 0xf5c2cd8c5f1b0e 0x107420a890b03c6 0x23d42a886e70b7a 0x2c4422e847c82ef) (w 0x117c311827d0d5e 0x256c49780ef0f16 0xe541e383bf057a 0x1544267831502ee)) (q (w 0x166c485417791ea 0x29d40f182151a7a 0x2e5c47a892f0f16 0x85414e421d82ee) (w 0x1b9c10e881d03c6 0x8761ca88f50aa2 0x25440a18e510f15 0xf0c0008c39125e))) (q (q (w 0x254210ec21d12b6 0x32f42a0800d0e1e 0x5dc5cb821d1482 0x242c25b8db682ef) (w 0x48c0a1813b12a2 0x9f4653421d8aa2 0x6ac1eb80291216 0x394429d84cf06ba)) (q (w 0xeb422f422d8e1e 0x182c49780ef04fa 0x9ee47a86c9065e 0xf5c4858623194d) (w 0x9ec1ae81ab045a 0x1c3c47a85511ca2 0x242c2cd898e845b 0x32a462b89ad07ae))))) (q (q (q (q (w 0x1e2c389892f1116 0x8b6373822d197a 0x6445708aef0331 0x254400684b7197a) (w 0x5dc3b3895b045a 0x38e20bbc8f5043a 0x36b4549800901ee 0x343118cbd0812)) (q (w 0x88426789510a46 0x188c014827c8323 0xfac485859b17e6 0x2d9c29d841307ae) (w 0x347c4ad831b1ca2 0x6fc1bf40298442 0x3c842e584530d3a 0x26b4392859b17e6))) (q (q (w 0xaac44a88591116 0x1c4c446899d0f2a 0x104a0dfc54f0dce 0x242c1f581ab050e) (w 0x32f42af8395037e 0x64438781430052 0x2b9468f895b099e 0x2ec4a981770442)) (q (w 0x5b2014c0ff12ae 0x144c2608143106a 0x5de0858701125a 0x5dc0c8cb4512b5) (w 0x50c05f87b482ef 0x17ec38785130982 0x227c4ad8701125a 0x254c1eb83e90b36)))) (q (q (q (w 0x88447a82151216 0x24526878a817f 0x5dc549835d066e 0x88447a82151216) (w 0x1c3c496819082ef 0x23d410a890b02ee 0x2fe4a980bf0442 0x1f6c5498abd15e5)) (q (w 0x18020bbc32f06ba 0x10342aa81770e1e 0x2c744ad840f0806 0x1c2470d8639197a) (w 0x24bc50c832f031e 0x85411088f5017e 0x2fe4a7895303c6 0x5de47a83951d4d))) (q (q (w 0x63c65c8639197a 0x253c4a9892f065e 0x177a0c8cd1f12b6 0x2be427c84f5097e) (w 0x50c09d800b12a2 0x642005c1231526 0xa405d80bf0f16 0x2d9a10ec95701fe)) (q (w 0x266c47a800b1ca2 0x222c2a985550a86 0xe54371871317c6 0x10ac549866e8017) (w 0x155447a8107076a 0x21a116c7050a7e 0x247403588490216 0x77c0ed81fd008e)))))))) (q (q (q (q (q (q (q (w 0x242c5b3838911ea 0x70432f8e510cde 0x13e435488650246 0x39bc3398611092a) (w 0x26b442c8e65131e 0x1d0c44e88a71336 0x9f4382822d0e7a 0x25442c9800b0c46)) (q (w 0x104c52683950852 0x256c392831b0dc6 0x1864516400b9a3e 0x21e0458659008f) (w 0x172c0e484710a86 0x137c0f88173107e 0x2476788c301aa 0x8c01c835300f6))) (q (q (w 0x1b6435582c1052a 0x91c58886610da6 0x484382860b1182 0x10a4311827d0c4e) (w 0x216473584530e26 0xf143e0899d14e6 0x22bc45888b5020e 0x227c3ac88f5116e)) (q (w 0xfa4150890b0b36 0x2c1eb8b9707d6 0x64410e831b0e4a 0x2fc68f895b0dc6) (w 0x255c05d8029129e 0x24ba005c0ff12a6 0x23d41b780239972 0x361c2a78555129e)))) (q (q (q (w 0x166c0f683d70e4a 0x24ba014c3eb1216 0x361c1b78723198a 0x19941e3874f0a7e) (w 0x166c014895b0ece 0xfac1f4890b03da 0xa61eb83e5172e 0xdbc48f81b5125d)) (q (w 0x219a045c8dd06ee 0x2fe3b381b50786 0x242a090c00b0655 0x9f4107855f037e) (w 0x254c18d8f050826 0x3c1c65c894f0782 0x9f2014c9530052 0x164c1ca887f1e0a))) (q (q (w 0x64649786e30e86 0x242c13e859b1131 0x25443878c570b76 0x15541bb891f0322) (w 0x24bc01488f503f2 0x2374045895b0242 0x255c05d89530016 0x15a4782400b81fe)) (q (w 0x13140a784cc8053 0x3552045c7090d9e 0x114c34e40ff8dce 0x67c4ce89ad10b2) (w 0xe7c446888b112a 0x1b8c5f18713075e 0x396a090c5550e4a 0x2a1c5f14191849e))))) (q (q (q (q (w 0x155447b419f97e6 0xeec4b441b58a9e 0x77e356896a8383 0xf8a10ec5531d99) (w 0x24ba116c2970ff2 0x44b4424f86ce 0xa1e4ed84f884f7 0xa5e393858d1341)) (q (w 0x23d214ec993125d 0x4d44c342bd84ae 0x87c35c81711abe 0x35c2161c1070a3e) (w 0x2294639432b87d6 0xe7e0fe855886af 0x238a1dac6ed0d11 0x165446943bb86e2))) (q (q (w 0xf1e2ca88da8787 0xf8e37686eb12c1 0x13b21f2cad111ed 0x1026000895b0dda) (w 0x138a215c58d108d 0x117637d84c10a22 0x119e497811319b1 0x257a023cb4b008d)) (q (w 0x14f4497427b84f6 0x34fc5fb82e288e3 0x88454481050782 0x11f66eb892e85c7) (w 0x2c22252c7250d49 0x2db225fc55b01ca 0x17bc72a44c78752 0x12ba268cc67022a)))) (q (q (q (w 0x6ce2f181b300f2 0x12be4a080011285 0x369226fcd5b1199 0x2542276c58d0a8a) (w 0x24fa27cc94f0a22 0x1db43f0450f8176 0xc6466b453d841e 0x1c4451c8a308a8b)) (q (w 0x253c28d83848a8f 0x1cf4639855b12aa 0x157e39286ef075a 0x1c344eb85d50709) (w 0x84600d82108acb 0x17d4047854b0aba 0x1bac63e85c90f06 0x255457b86250bd2))) (q (q (w 0x26744cb855f0aca 0x2e14458886b115e 0x23e2c589570e4a 0x156c2a58c970421) (w 0x31f45e687830bea 0x2bdc31285e90dd6 0x1134420895712aa 0x14542d485ad0896)) (q (w 0x21f404789510e16 0x22cc4cb899d10d6 0x1c945c288af1162 0x23e2c5895711ea) (w 0x8465c389af18e5 0xb22047c08f12b5 0x2552162c03f058a 0x2e1c2b288af0a0e)))))) (q (q (q (q (q (w 0x11364ab895b0b16 0x8ec4cb86eb18f5 0x22bc4aa8af70c46 0x2e1c2b28a1f16d6) (w 0x24bc1ca86fd0b16 0x255c4ad844d074a 0x25442a6894e8a0f 0x141c28a851b0baa)) (q (w 0x11341d2892f0dfa 0x1ea449f444d92b6 0xb161628b528a0f 0x23e047844d0a0d) (w 0x17f419380c7129d 0x28e2047c08f018f 0x24fc0e3844d86ce 0x1a1c49180bb11ba))) (q (q (w 0x3a4a047c711011e 0x1dac05d893f089a 0x170438889cf0d0e 0x93c78f8692889b) (w 0x189448588f512aa 0x29c07684c70c46 0x11da053c94f096e 0x255c053893f0ede)) (q (w 0x253c000895b089a 0x1c444e7851512a2 0x23d223bc51b0b82 0x192c3a584bf0452) (w 0x29c49f876f08ee 0x256c392844d12ae 0x25444a78001096e 0x1c4428a851b139e)))) (q (q (q (w 0x8a43a5444d8b82 0x29c25f893f11ea 0x11346fa895715ee 0x256c39284b70bda) (w 0x255a053c94f0002 0x11346fa80a71706 0xa8c76f40a7929e 0x20346d18697102e)) (q (w 0x26b4431887d0986 0x227445188a519de 0xfe42f48c7d136e 0x1c94312864b0cea) (w 0x130c40880128547 0xa8c2ab843908f2 0xfe422786750c4a 0x1d8449f895712b6))) (q (q (w 0x1bc42e0876f0ed6 0xd9c2a340138bd2 0x162221cc44d0026 0x1d2c22284490906) (w 0x2e6c4ad804b03a2 0x255c21c893f1a82 0x2544385844d011e 0x10e64a780a70026)) (q (w 0x74422284a10919 0x190435e89e30096 0x254438580130872 0x253c226808f014e) (w 0xbcc2f240a78bda 0x7442198483089e 0x4c3858cfb0096 0x4e063895b12a2))))) (q (q (q (q (w 0x14fc2ad82750bc1 0x17046cb89b70b4a 0x6a2025c7250cea 0x6a61178223042e) (w 0x6a401d88cb0095 0x256c3128af70026 0x237449180c712ae 0x23c2f686f1014e)) (q (w 0xe12009c94f089a 0x4c4aa803b889a 0x22bc1758b168027 0xd7c40688150082) (w 0x1bac6c1826907ae 0xcbc4aa8af70012 0x284c38683851d46 0x256c2268df512ae))) (q (q (w 0x12e12780130bfa 0x12c047cd21127d 0x8bc3a5404b8026 0xbbc15d40a78ede) (w 0xe942278b551786 0x1c9433a80a7127e 0x1bfc4ab895515ee 0x237421689230076)) (q (w 0x4e13780130096 0xee2f48625173d 0xbf2025c1f10b99 0x1f7a063c99b135a) (w 0x2d1c4db889d0932 0x17a433a864b0c4a 0x1a543c441a98e4a 0x3b4c0d485530b86)))) (q (q (q (w 0x1c9431285e9170e 0x54c1da41a98c96 0x54e392854f096e 0x26620d4c6750351) (w 0x88e17b864f0482 0x93e25b854f09a5 0x24ba13ac75d0e3d 0x2b4c5c342ef8782)) (q (w 0x9441df834885e7 0xbf646b892e85ef 0x31f21e0c62518e1 0x6a637581a9135e) (w 0x24ba219c6b713b9 0x2c6c497443989d6 0x153c0df8be2889b 0xdfe1bf8a2c837f))) (q (q (w 0x24ba089c113125d 0x2f044974105820a 0xcce199892e889f 0x21223bc7ff125d) (w 0x22a457840858ece 0x69a23cc6ed106e 0x12362ad84790f7a 0x24ba1e5c3cb125d)) (q (w 0xd244974245848a 0xd361a6892e8693 0x24ba1b0c361125d 0xd2c49744a19316) (w 0xece1d9892e8697 0x24ba1dfc3bf125d 0xd1c497434f869e 0x130e4c6892e868f))))))) (q (q (q (q (q (q (w 0x47a087c10f125d 0x3f4497411f8672 0x3e607c892e81fb 0x24ba080c101125d) (w 0x45449741098212 0x134e381892e822b 0x24ba275c709125d 0x92449745078e0e)) (q (w 0xcbe197892e8493 0x24ba198c331125d 0x92c49743b98772 0x946128892e8497) (w 0x24ba129c253125d 0xf3449743cf879e 0x151e4dd892e879b 0x24ba2a6ca89125d))) (q (q (w 0x2dac497455795fe 0x1596430892e8abf 0x24ba2b3cadf125d 0x2b2449745699626) (w 0x163660d892e8b13 0x24ba2d4cb4f125d 0x300c49745ad97ee 0x16f660b892e8b77)) (q (w 0x24ba2e1cb1d125d 0xbe449745c9957e 0x17365db892e85f3 0x24ba2eaca59125d) (w 0x223c49745df978a 0x178e609892e8bc3 0x24ba2f2cc59125d 0x311c497435186a2)))) (q (q (q (w 0x17ee6dd892e8bdb 0x24ba300c633125d 0x32a4497460b993a 0x185664a892e8c23) (w 0x24ba30cca57125d 0x315c49744b38966 0x1966673892e8c67 0x24ba32fca3f125d)) (q (w 0x30ec49746679b06 0x1a166ce892e8cdf 0x24ba344cda7125d 0x274c49746939492) (w 0x1a5e6f7892e8d2b 0x24ba34ecd9f125d 0x26ac49746a39cba 0x1aae5f3892e8d4f))) (q (q (w 0x24ba356ce01125d 0x388449746b99c6a 0x1b4e70e892e8d7b 0x24ba36cca4b125d) (w 0x63c49746fd9366 0x1c0669f892e831f 0x24ba381c7a3125d 0x1f2c49747059d46)) (q (w 0x1c26765892e8e0f 0x24ba38bcabd125d 0x3404497472796c6 0x1d2e650892e8e63) (w 0x24ba196c32d125d 0xd1449744cd899a 0x1d4e3a9892e868b 0x24ba3aec33915d9))))) (q (q (q (q (w 0x5d449747619e52 0xec61d8892e82eb 0x24ba3b8cf05125d 0x2854497478195b6) (w 0x1e263e9892e8f07 0x24ba39bc737125d 0x1e74497438b8716 0x1e7e427892e8f3b)) (q (w 0x24ba346c68d125d 0x24ac49747a39476 0x180e301892e8f53 0x24ba3dbc85b125d) (w 0x2b6449747cb9a0e 0xf601e892e8fa7 0x24ba077c33901dd 0x36449746398c72))) (q (q (w 0x5ee0bd892e81b3 0x24ba0e7c1cf125d 0x1f4449743e187c2 0x1f6e19c8ab88fa3) (w 0x24ba31dc63b125d 0x2e74497418b8316 0x196e32d892e8fbf 0x24ba309c613125d)) (q (w 0xcec497460d8c1a 0x1096212892e8677 0x24ba329c653125d 0xce408b47e195a2) (w 0xce627e892e822f 0x24ba194c329125d 0x20ac49744fd985e 0x1fe6412892e8feb)))) (q (q (q (w 0x24ba3ffce5b125d 0x206c49748119122 0x436086892e902f 0x24ba40dc931125d) (w 0xa449743b7876e 0x2076499892e8053 0x24ba412c937125d 0xfb4497482b924a)) (q (w 0x6460c8892e87db 0x24ba401c803125d 0xf9449740d381a6 0xc26184892e87cb) (w 0x24ba05fc0bf125d 0x8c44974405880a 0xace159892e8463 0x24ba045c08b125d))) (q (q (w 0x134449742e385c6 0x20d6632892e89a3 0x280217bc2f7125d 0x1b9c318809d16b2) (w 0x2654446899713da 0x19ec33c87590d6a 0x27644589ad0eb6 0x19e62d385a11455)) (q (w 0x394a33dc55b08bd 0xa1413646b58f26 0x1d660b7835f009a 0x1e4e02b80011219) (w 0x89c16b82df016d 0x147428042278ad2 0x15544cf81988a03 0xea4376873c906f)))))) (q (q (q (q (q (w 0x1acc35b8508907f 0x211e3928a0a8d67 0x1b8c005849b14bd 0x213e1b989409093) (w 0x21260da862f1092 0xd7242dc00112b5 0xd3219ac29f066a 0x2402368c6c10da2)) (q (w 0x17341f045ab8b56 0x1c3c1a2832f1466 0x9145cb841290c3 0x219e117878090cb) (w 0x394a439c1e91949 0x36b465d487f8026 0x131465d488f820e 0x22660f98d509123))) (q (q (w 0x207244fc54f0351 0x4141a542318462 0xccc1a548a5879e 0x198412886089153) (w 0x232e080834c9183 0x1842466c33b06b1 0x19d471548d192e2 0x2dbc27948d78b26)) (q (w 0x19dc21a899b14f2 0x19d44fd44f38b22 0x16464cd89ad0b26 0x26b44cd859313f5) (w 0x4862c981208cef 0x31b20e8c6c103a1 0x1c342d4491d8b36 0xfe01f82c88b53)))) (q (q (q (w 0x172414f82510abd 0x156c41f42c98baa 0x131e263885a907f 0x13821a7cafd069d) (w 0x138633a86b71cc2 0x225453c885908fd 0x237a23fc6751116 0xd2a3aec7a70eba)) (q (w 0xccc3d3c4d30f36 0x249612483469247 0x1a542f78a931055 0x2cfa2f7c81b142e) (w 0x6042db8009090a 0x6060ed81e1030a 0x220c2ce831799 0x1b042b487a3089a))) (q (q (w 0x7d419784a11112 0x2044248856883c3 0x7846bf810f0986 0x19c030800883c3) (w 0xbec05781f5923e 0x3b9c307449185d6 0x130e33a8a79135a 0x240a2dbc771123d)) (q (w 0x17422d8c1b50b62 0x39fa24dc49b03fa 0x2592307c517045e 0x145c28e896f1c82) (w 0xbd617a891e8d2b 0x161622284490b09 0x1d5a219c43319c1 0x51417347579b2a))))) (q (q (q (q (w 0x1e8e333844f0012 0x2362d3808d0391 0x161a04cc2130131 0x360429a86fd0f36) (w 0x3b3c11780451d5a 0x285c0a08d5f02da 0x1b642de84650a26 0x14d614a891e88cb)) (q (w 0x4244a9860f1ca5 0x1c04004458792a2 0xd422d3c22f0a2e 0xbbc1a345bd8ece) (w 0x244f487008c1f 0x1842444c9510b0e 0x27a4245492b8806 0x85449586fd0992))) (q (q (w 0x3e454586971112 0x25442c385a70012 0x161e19d88d08917 0x474409893d0d25) (w 0x102c308411d8a0a 0x1b1436d834a8b4f 0x2226125891e8d8b 0x254c11785170e65)) (q (w 0x122e4a8848b0282 0xd32307c1050c1d 0x2a399c0f90666 0xfa4136492b8c6e) (w 0x24b60a187f50c22 0x24b40a080430fe9 0xefc0c8492d92a2 0x10bc0f487e28323)))) (q (q (q (w 0x1e3435d84b919de 0x172c06b845f09ae 0x29e44f6858b0b8e 0x22344ce888b135a) (w 0x35bc4a786e30e26 0x285c0da8151197a 0x24e222fc48b020a 0x1c4c25a888d13da)) (q (w 0x1b8c38788170a1a 0x24ac353814101ae 0x117c4a7848b12a2 0x329a22fc91f142e) (w 0x50c308890d07ae 0x1534404478d8c66 0x13ac36c85130982 0x1cd42e0892b0f1a))) (q (q (w 0x2c8c26f46d9923e 0x1e360a1816689bf 0x242a3f1c2151d85 0x24ac3f18809837e) (w 0x2544496845f0db2 0x47222fc91f0916 0x50c30881610816 0x134c3cd8619102e)) (q (w 0x1f0c52f411d8e1e 0x254408e8d1f09be 0x133c22f895b0b82 0x18cc24582670dce) (w 0x3bbc037440b92a2 0x4f43f185b50b5a 0xadc2b181b10a6e 0x1a343e5874b0dba))))))))) (q (q (q (q (q (q (q (q (w 0x41411087d3114a 0x134c4a8803d0816 0x102e22f895b0f36 0x1d440dd86690105) (w 0x14342c585c70a7e 0x22540b38859008a 0x137c00487130282 0x196c36e825304a2)) (q (w 0x1a343e583510b7a 0x41411087d3114a 0x116373879b09a6 0x9441a8cb970c21) (w 0x178c32387e68ac7 0x3e400481410ac6 0x133c3cd84d30212 0x254422f895b0816))) (q (q (w 0x117c4ad812b0e22 0x47610a811c8ac7 0x1142b18767104a 0x122c2e089510816) (w 0x116267845f12b6 0x23d2205c7671049 0x248a2b1c90b10e6 0x94c3ff45b581f2)) (q (w 0x178e19d86108b7b 0x25442de80090282 0x117c4ad85b50f36 0xadc61380d28c23) (w 0xc4c1978557089a 0x134c4a88611007a 0x256c022822b0f36 0x1194238403d88be)))) (q (q (q (w 0x1e6c4a78a170a26 0x1164a8845f12b6 0xf2069c2210239 0xf648f80450c5e) (w 0xe5431181b517c5 0x9244928a6d0c1e 0x1162e0818f0212 0x3b4c01987ef1889)) (q (w 0x135c26a87250b72 0x3e450c89550012 0x2f8c1ca834701ae 0x223444589ed135a) (w 0x1b8c536863d0e26 0xf40c781b5008a 0x158a08ec48b0b82 0x21645f183951bce))) (q (q (w 0x6d43718713112a 0xc6c08e82450627 0x122c01e85c1031e 0xa54125827c823b) (w 0xf418d811d0c46 0x8845458166823b 0x122c022811d020a 0x3552022c951007a)) (q (w 0xe0c485859b04fa 0x1a1c1fa8885129e 0x63c3d484d301b2 0x256c20581e30b82) (w 0x1b543978dce823b 0x1a4c0b081570d96 0x11408e41578e6e 0x22022c03d0916))))) (q (q (q (q (w 0x166c1e8411d8b6a 0x1b8c392890b0566 0x4744ad85a702c3 0xc6c0f1821502b6) (w 0xc4a08ec06900c6 0xc6c1a3824504fa 0x3e42fd85c1031e 0xa54159890a852b)) (q (w 0x11bc0dd42958dc6 0x1254354846b0ce2 0xa7c172827d14be 0x61c20982450512) (w 0x17ec14a82ef0c1e 0xc6c00480f90d2e 0x11408e806900c6 0x1b8c2458951007a))) (q (q (w 0x4141c5418792b6 0x254431981868513 0xa2437088f4830f 0x20244a7428980d6) (w 0xbbc432860e852b 0xc6c0c3828904ce 0xf4022811d00d6 0x47420589510916)) (q (w 0x11401e848b12a2 0x3640ab840a808b 0x256a06cc4d30ece 0x11429f80d90262) (w 0x170401e818f12a2 0x1a2435640458916 0x16c408282ef0442 0x36629f85c10ee6)))) (q (q (q (w 0x39a208ec1050f05 0x1e6c49280090282 0x1f0c4a741578b6a 0x240a083e0830f) (w 0x134c0abc1570212 0x17040c780d90b6a 0x1c4406c80d30e22 0x34a144c5c1031e)) (q (w 0x16d40ab85c1031e 0x226c14a40d389a6 0x283c1d989050ff6 0x34c4ad87110ee6) (w 0x5820abc5c1031e 0xe543fd841d03c6 0x2f8a0b0c89b17c6 0x5843b8839508aa))) (q (q (w 0x17043b9828902ae 0x114069895b0e22 0xf62458951007a 0x11624581a912a9) (w 0x2602069c83d1d31 0x11601e80450176 0x55e28c870b1081 0x2544022850710c1)) (q (w 0x1142a38860808b 0x472022c951007a 0x25942a889010442 0x14fc2e0818f0bfe) (w 0x16c428c82e2823b 0x2544022811d01b2 0x122c2e0818f007a 0x25643858652808b)))))) (q (q (q (q (q (w 0x11601e8951008a 0x107420b833113cd 0x884307875301b3 0x5860a185e2823b) (w 0x233a144c0f91151 0x50c2ea42b38e06 0xf601e895885c7 0x190a172c12b12b5)) (q (w 0x1a8c3b6818b02c2 0xf64a88045007a 0x70c23d82d106fd 0x245c42982ab07be) (w 0x34cc4f887431346 0x33447138d8713ba 0x1bb42a781e3042a 0x1162c98725096e))) (q (q (w 0x1df20b0c59317e5 0x62e1a38b65042a 0xf4277818f076d 0x15c2918d5e8387) (w 0xcc466a87730012 0xfb41a58de7082e 0x8540c5850704a2 0x70c1a3803d09de)) (q (w 0x141c5b2877c8317 0xd1c10a818b0512 0x4ec0b3418b8386 0x256410a818b0b5a) (w 0x1b0c36b834a8317 0x258c2d8832c8387 0x32144c95f12c2 0x1d2a144c2891136)))) (q (q (q (w 0x247a155c1b10a6e 0x7a429843139082 0x24044b2897d0b26 0x141c4bb8981122e) (w 0xcbc30c847d0c72 0xa22196c2e5007a 0xcbc30c86390a0e 0xb9439a832d007a)) (q (w 0x11b42a280828513 0x1ab40d88027056e 0x4742b986890536 0x378a041c221068e) (w 0x245518d5f0e2a 0x88449287b7141e 0xcc42028a370106 0xadc155411d88fa))) (q (q (w 0x1ab2155c221068e 0x241c223819b1076 0x246af851f0e2a 0xcc408e82ab0b7a) (w 0x1dcc51b847d080a 0xa2404182210d8a 0xcbc074411d8256 0x1bf4074c245124a)) (q (w 0x66e08e822f068e 0x1764337832f0ea5 0xada041c083045e 0x2419780d10ea6) (w 0x15346af816b0042 0x8bc1a3819b0106 0x845484083823a 0xd1c6af817102d6))))) (q (q (q (q (w 0x652068c11d045e 0xc8c1c982db0892 0x104c55185db053e 0x6445cb877b082e) (w 0x4fc0af81350012 0x2820c8c32f045e 0x176c05a81970892 0x242b9806f01aa)) (q (w 0x8414d82ad0086 0x59c79585d506be 0x1b1c28382b70322 0x1bf4068832f0c32) (w 0x47411783470386 0x47411780e90106 0x632041c3470dfa 0x379c0048a0f0666))) (q (q (w 0x914492820907ce 0x28604183470386 0x20c23e8e530315 0x8400440838142) (w 0x20a050cd5f02e2 0x13ac2664083865e 0x13bc291815f016b 0x5aa068c03d0dfa)) (q (w 0x840688d5f1522 0x1db406c40d1868e 0x13ac30c40d988fa 0x36406881710a46) (w 0x20c1a3803d09de 0x2594022897c81a3 0x2124535404592ee 0x247c345800d118a)))) (q (q (q (w 0x34dc09a8009124a 0x148c283816d008a 0x1e9c31c834b12b6 0x1bf427783f5065e) (w 0x344115822103c6 0x9140374045807a 0x1bf41978d371e56 0x5940ad83470042)) (q (w 0x8c4068822b008a 0x20c433808301a2 0x23ec0f288c8808b 0x32037c2671222) (w 0x63c17e40838c6e 0x16fc0148a0281a3 0x25d2014c00d0c46 0x1c5c4b981930102))) (q (q (w 0x4d42d2891f0012 0x113c3338911068a 0xa44bb87650e1a 0xefc01e895f172e) (w 0xcbc022879b12b6 0x2060ae881c8053 0x204057806f0e85 0x1dec26d82b705be)) (q (w 0x1c342c4844f0c02 0x6d41ca8a370eca 0x23bc1df8b9705de 0x1e6c4ad86ed065e) (w 0x2564014803d008a 0x113c3338a9080df 0x2e5c037871712b2 0x2a4a037c045077e))))))) (q (q (q (q (q (q (w 0x391472886c11022 0x114477894f00de 0x9f45f1406f865e 0x1e6c4ad83950d7a) (w 0x17dc5f14081808a 0x256c0da8081072a 0x36602282ef0f36 0x247c06c80830015)) (q (w 0xa40da806f0102 0x1e6c4ad82ef007a 0xbbc0bb4029808a 0x63c65e879b12b6) (w 0x25644a980450052 0x103c09a80a080df 0x206c068844f0a3e 0x1141df8029172e))) (q (q (w 0x27340b5402980de 0x8bc2e087171526 0x18141ac406f8052 0x2f0c108825f0b4a) (w 0x1e044c0806f12fa 0xefc1ca803d172e 0x8bc022879b12b6 0x3a92037c02909fa)) (q (w 0x4d409f80091006 0x169410840818052 0x4ec0408961121a 0x1143cd895b072a) (w 0xf4014806f019a 0x59c36086008107 0xcbc0418f2b14c6 0xa45cb88ef045e)))) (q (q (q (w 0x394a022c045077e 0x11601480450d7a 0x8bc28e808102d5 0x1144b140818052) (w 0x1bc06687810102 0xa601e8029045e 0xa401e80cd1431 0x32022c4fd12b2)) (q (w 0x2864014406f8c5e 0x20e1da89528103 0x11401480d710b6 0x1161b1803d0102) (w 0x32f4031824b14d9 0x34311845504fa 0x42401e89590012 0x114040802901f2))) (q (q (w 0xf6031891e8053 0x97438680ab04e9 0x1164a9852111ea 0x164c33684df05e5) (w 0x1142a783630d0e 0x93a022c8f50442 0x27b44ce880f084e 0x10dc45784991c66)) (q (w 0x1bd455a8b8505e6 0x164c392854f096e 0xd8c01483b501e6 0x2d84022876f12a6) (w 0x352c42540458052 0x254428c81430fda 0x166c41b4045808a 0x254c47a890b09be))))) (q (q (q (q (w 0x8ac1b186870052 0x78c1178221042a 0x211438e4045808a 0x1c2c28c826f0c86) (w 0x1fdc6a580d28103 0x28628c8215027a 0x2ae28c81371a95 0x29e48880a71229)) (q (w 0x2860ab80a11225 0x216c4a885ff12b5 0x1447424045808a 0x34626081430852) (w 0x253c4ad87631c15 0x1144a740d3808a 0x230c26f804a808b 0x4cc29f806b1216))) (q (q (w 0x41c07a84e702e2 0x1fac47a82211d9e 0x216436686cf0332 0x22d4420863f133a) (w 0x164c7328955115e 0x11428f86fb0052 0x192c32486750d0e 0x884447404b81a6)) (q (w 0x22bc4ce819911fa 0x284260859b170e 0xa4025895102ae 0x192c022851f0df6) (w 0x34844b9404b81a6 0xe14069864b008a 0x12e022851f0096 0x1b3c1e0884112a9)))) (q (q (q (w 0x34c27284e7083e 0x366022851f0df6 0x14fc06c810711e9 0x217c39d8739075a) (w 0xa406986ef113a 0x18fc48940d9808a 0x4e448880a71a4a 0x25440318e6513b2)) (q (w 0x3ec085859d0012 0x11428f80d307ea 0x32ec3b784fa80c7 0x2409984c51222) (w 0x1eb473f8d5f02d6 0x11428f86fb02a2 0x13045a48502814f 0x164c4a8870b0142))) (q (q (w 0x11428f8063014e 0x2e1c2c58a790d0e 0x19d402580d9135a 0x2542031c0d30e4a) (w 0x162c03185a50f6a 0x12c06c89ad170e 0x12e0698725008a 0x18e0258e5312a5)) (q (w 0x147c0a182d901a1 0x130437d8cfb0e16 0x30b45c540a1808a 0x66447a82c309be) (w 0x39942c988af133a 0x18b403180a112a2 0xa433a804b123e 0xd8c343804501a6)))))) (q (q (q (q (q (w 0x12e0838500808b 0x101c3c582470515 0x5bc0148359172e 0x327c271843112b2) (w 0x37640288dc91026 0x5040b7822f008a 0x1c3c3fb8ae70012 0x1b245d18d8080a3)) (q (w 0x240a080510d82 0xa4448f405195ce 0x2861be8cae80c7 0xb02053c6ed1991) (w 0x2e5c2a040d1862a 0x19ea069c0851602 0x7e456140d981ca 0x5ec00440e98aaa))) (q (q (w 0x16242d540f391da 0x1c140bd824911f6 0x7ec0f388bc81eb 0x243406689168217) (w 0xacc004411d921e 0x24440f588e28273 0x7cc4764157955e 0x215c471415b83fe)) (q (w 0x33448741778b06 0x79c08e417b921a 0x147429085170b56 0x7ec03288bc823b) (w 0x22ea0c5c8ed0012 0x79c0f7800900ca 0x357c0b881350316 0x16aa0c5c1e302d6)))) (q (q (q (w 0x1fd402f870d0216 0x294026816f06be 0x4740c58a170d4e 0x2312026c1e3065e) (w 0x29646388cf019a 0x5d450b85ab03f6 0xfc41af86c10e1a 0xcbc02f86210086)) (q (w 0x26c1fa852f0276 0x12dc615410b809a 0x2440298e52823b 0x285c2d581fb014a) (w 0x10f408581670be2 0x4ec0f1809b0a5e 0x37447294053809a 0x145c2d581fb014a))) (q (q (w 0x1a9c140851d0a42 0x136026813b00a6 0x20ac59d86b50c75 0x13409d810507ea) (w 0xd7c36085c280a7 0xcbc31080431e32 0x2940f7890a8137 0x1474097805300d6)) (q (w 0x134082816b0a2e 0x4e2085ce5303c6 0x4be0f1891703de 0xcbc51b85df0011) (w 0x2940f7817a8273 0x4bc54980651006 0x4fc09a815f0272 0x14c0f1810b0286))))) (q (q (q (q (w 0x42e066894e814b 0x14740b3814312a2 0x4140f180a502e2 0x1a5448b412f809a) (w 0x5c40918521025e 0x256c02980a502ce 0x78c0268731020a 0x20bc25b895e809b)) (q (w 0x25dc398895b0a3e 0x1340f381f311f6 0x254409d81231216 0x38bc1a040538286) (w 0x1a6c5f9895a814b 0x3d40e085a507ba 0x50c0f381f312d2 0x1c0c02987170212))) (q (q (w 0x4fc09a8009014a 0x3d60f1804d0276 0x12d440d8b310d55 0xef40068be5121a) (w 0x1e4c37280f312b6 0x243c48981ff15f2 0x1c0c02980f51222 0x4d40048717014a)) (q (w 0x48c0a1813b027e 0x14e02681e3065e 0x24c46481fb11f5 0x8436885d50f3a) (w 0x78c084816700ca 0x22032c053009a 0x20ac049c09b1676 0x1332079c10502ce)))) (q (q (q (w 0x25dc07aca370e1a 0x7ec4648dd10962 0x14c03280f311f6 0x4be02683f503c6) (w 0x9ec4b4811d12b5 0x12c44bb413992be 0x4e4519851902f7 0x285c07c80091a9a)) (q (w 0x7ec464812f01ae 0xcbc48880f311f6 0x14c02683f503c6 0x54421740f380ca) (w 0x12c4480412f83fe 0x3d410381ff11e2 0x4e602980f3025e 0x81c461806b0961))) (q (q (w 0x4bc02981e302ce 0x25c0c0418b81e6 0x245c467809b07e2 0xcbc28986590316) (w 0x5ac0b38207009a 0x3cc09780f503c6 0x2204dc13900a6 0x1c3c2ea84a11682)) (q (w 0x59c197805f1c72 0x29202fc0f51056 0x4e404d805f0126 0x3cc09781671056) (w 0x14c02683f503c6 0x1ac0bd405f80ca 0x23ec082816701ea 0x6f40f381f3014a)))))))) (q (q (q (q (q (q (q (w 0x78c026805300be 0x6b4253885c809b 0x10c10d81db0896 0x1b3c36581af06aa) (w 0x7640d840538122 0x217202fc0790b5a 0x1343aa40658086 0x22e410288c88127)) (q (w 0x80410388e28137 0x157c4f38c24814b 0x3f42b4807b0012 0x175478c83ef021e) (w 0x1c3422780f506be 0x157a079c32f12ee 0x1ec2408c2516ca 0x43c3b085690d0a))) (q (q (w 0x3d41af85d51e32 0x814474870d089e 0x6740f1832f01e6 0x29404d81570126) (w 0x35ec1ad40f3809a 0x1e478c85690042 0x862e1834b069a 0x1d840048a370e1a)) (q (w 0x4be0ce832f11d2 0x28dc386810f0041 0x4bc10289771afe 0x26c0798149028a) (w 0x78c1978157014a 0x6ca010c093009a 0x15c425184a70af2 0x25c087807919e2)))) (q (q (q (w 0x52416b809b8012 0x180405840a5828a 0x78408785e100f2 0x1b2c0d78d7f1762) (w 0x2941ad82b51252 0x29619783f1012e 0x15a46bf810f00bd 0x7ac474405f814a)) (q (w 0x394c01040a5922e 0x78c02f80a50026 0x4e0108093009a 0x1d8400488111ca5) (w 0x7bc46a8149028a 0x13447488b9146e 0x4c0108093033a 0x29610088c280bf))) (q (q (w 0x394a009c01300be 0x3d41af876104d2 0x29402fc8e90e1a 0x24c0ce804d065e) (w 0x17a052c0130042 0x24c0ce804d065e 0x242a02fc0130042 0x2204057807b1e32)) (q (w 0x24021804904d2 0x3f408781e307ea 0x192057c5690abe 0x1064136829d056e) (w 0x2bc254876b038e 0xd7c2ea85690abe 0x28dc386844f01ea 0x840f183f5065e))))) (q (q (q (q (w 0x17c0f580a50026 0x26a403e885c80cb 0xc5c78c81590c42 0x112a057c4a90122) (w 0x9b40d7830b00fa 0x86c0f086cb0d9e 0x2bc25484a106b2 0xd841d880088163)) (q (w 0x3ce1f88f190ad2 0x26a057c0af0162 0x1b3c1368d991676 0x3cc250835903c2) (w 0x89c37e409b8fc2 0x12841ac862100a6 0x2a0c2a3834880a7 0x124448f8b650c52))) (q (q (w 0x1ec2408b3712fa 0xfc478c85690d0a 0x19d45d8805307ae 0x1c001809103ba) (w 0x245c05789810136 0x29402f81eb00ca 0xcbc04980210026 0x7dc474401383c6)) (q (w 0x5dc049887f1202 0x255a009c04d0026 0x3a3448f40218546 0x14e32f83e4809b) (w 0x3c7202fc3fb10b5 0x8f442d40658052 0x24e014882a8123 0xbda04dc4eb1069)))) (q (q (q (w 0x13ac26840a58a0e 0x2c65b6885a815f 0x19b2079ccd110b5 0x1e4442d40f5844a) (w 0x4be3a4885a821f 0x216a09cc6eb1e2d 0xcbc3bd41579046 0x5de376893882b3)) (q (w 0x121a0bdc70d1a6d 0xe940e741818dc6 0x63637282a88317 0x88a0c7c0790ad9) (w 0xa42f741918de6 0x2b62c980ac832b 0xc1a0cbc543052d 0xcdc5a0419b8432))) (q (q (w 0x6be31582a6835b 0x247a045c4c10115 0xc3448f41b18c82 0x706187891e8367) (w 0x247a0e1c311123d 0xc0448f41c7848a 0x76618c891e839f 0x247a0edc31b123d)) (q (w 0x18f448f41dd8c7e 0x79618e891e83c3 0x247a0f3c305123d 0x1ac48f41eb8506) (w 0x1a6034891e80d7 0x247a033c067123d 0x92448f406180c2 0x7de142891e83df)))))) (q (q (q (q (q (w 0x247a0fdc265123d 0x93448f4201848e 0x86e13f891e8413 0x247a111c269123d) (w 0xa2c48f4227851a 0x8c6149891e8457 0x9b211ec28f123d 0x9bc12c424584de)) (q (w 0x9261378320848f 0x1282125c26f0c85 0x1be473c424d8676 0x9661978638849f) (w 0xdac12ec1b1165d 0x99e0fd8b6684cb 0x52c1f583590826 0x9b60d8871e84d3))) (q (q (w 0x22137c6e70881 0x1fa213ac0691042 0x88c004427b8e1e 0x4f452d850484ff) (w 0x22d443785608507 0xa262a78740850b 0xf40fb8e050011 0x76405c41f780d2)) (q (w 0xbac60589168517 0x18841ac822b1afe 0x1a45fc428d8446 0xa4609a8e90851f) (w 0x237a149cb3911b9 0x2214bc8eb00ae 0xa9e534829d807a 0x2a92154c057129d)))) (q (q (q (w 0x884693883d0fda 0xf402842ab8286 0x88c0a68358855b 0x36046e482ec8567) (w 0x93a15bc70f0982 0x50c15b424f83ba 0x13140bd8008856f 0x7bc40d42c38dba)) (q (w 0x5ac035823685b3 0x79429a42db82da 0xb7e5dd8d8083cb 0x203441383df007d) (w 0x21e4457861b0c3a 0xb96392867510d2 0xf52175c3ad0421 0xbb633a8a79135a))) (q (q (w 0x13040018e1700a1 0xc26082ac80a3 0xbce6428a68855b 0x14e413d8e0f059d) (w 0xbde0ee8e08859f 0x42608481ef068d 0x285c40d82c309d1 0x22161c5a9146e)) (q (w 0x162217ecba31b42 0xb7a015c1150056 0xb7412242df8982 0xcdc0a3882106ba) (w 0xc0638b82c285bb 0xd641af84230461 0xc1e44486d2860b 0xd5a185c06b02cd))))) (q (q (q (q (w 0x184674430d9072 0xc16182806280c3 0xc3e1ad82af044d 0x17d20f2c06703c9) (w 0x2e8437786570482 0x90637783ab0cae 0xae2188c5930959 0x10fc402421b8436)) (q (w 0x10a42c28691127a 0x1eac236835f0446 0x2e5c042866501a2 0x50c38781db082a) (w 0x3460ed8a94810b 0xefc47781fb02b1 0x2e9c707856e862f 0x1a40b282750012))) (q (q (w 0x86c0424165807a 0x3440fd8c390a76 0x2dfa042c70f0286 0x1b5c3648b970806) (w 0x2141af8ec90456 0x347c0a1870f02ca 0x644a0408583b6 0x19840e186ae82cb)) (q (w 0x2224304421b83c2 0xa3c153427583c2 0xa4628e822f0522 0x80403d81c10581) (w 0xf40348008854f 0x7de0fb816e8633 0x155a18dc3370631 0x3e417c431d838e)))) (q (q (q (w 0x5343fa4321826a 0xf3418e43238446 0x1ac6b4431d89a6 0x7360e68940865b) (w 0xd1a0b1c1630885 0x884554434180a6 0xd5624b8598868b 0x1022165c2ff0595)) (q (w 0x19ac15342ff867e 0x107c36d834e854f 0xcfe28386090c0e 0x27b44ce8ac502ed) (w 0xabc11541778a9e 0x1d1a1a9c353069f 0x3344a8435783b2 0x106c0e782be86c7))) (q (q (w 0x118425542bf8452 0x1ec05c84890582 0x5c409983188583 0xdfe19883488267) (w 0x83403d81c10171 0x1860308aa6841b 0xe0e42681c100f6 0xce2070c0e104dd)) (q (w 0x1282137c2ef0fc2 0xa447243398286 0xa446f4385928e 0xada1c5c36d06ee) (w 0x7a448442b78a26 0x5f20adc15b11e6 0x2240e581c90186 0x10fc19e408987ae))))))) (q (q (q (q (w 0x88c181850c8187 0x242a0bec70f0876 0x153c2cd895b0b66 0x225442c8a5f0b9e) (w 0x1dcc5e543038e26 0xda4485893f0b66 0xe4e2e087110b36 0x7641ab8089016d)) (q (w 0x24741b4893f0792 0x153c4ad85b31216 0x87c3dd83930b96 0xc0c26f8c5100d6) (w 0x1f042e0844b0956 0x255c44589ad112e 0x1c4c44a885918ba 0x22044c19d0dd2))) (q (q (w 0x28143f1810302fa 0x24fc09e869f0632 0x162c2cd83691216 0x216452f85cf0a7e) (w 0x6743748713112a 0x8341f38098816f 0xda4485893f027a 0x5f6035858b0b36)) (q (w 0x222c4d6832508fd 0x2dc24a84df02fa 0x1c4c4ab84ef0112 0xe040bf40898dd2) (w 0x2e403a81a5034e 0x1ac10987bb03b2 0x230c24a8c51127e 0x384439856306d2)))) (q (q (w 0x61c077849b14be 0x216462e808911ea 0x223444a87bd13da 0x255c46e8713112e) (w 0x1d61b786e9129e 0x2a9c044c3eb0565 0x14fc34f83190fc6 0x166c485858b14be)) (w 0x2de3748369127e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(5,12953002096),(6,66527433515093),(8,1459212463857246217),(9,4362502177),(11,537303759708397200203999330328),(12,16980385985),(16,72540161385369266157174849),(17,117110941655092),(20,12953264180),(21,1121514519010517044),(24,77380329122719726585659567),(26,436884902009806879),(27,1121515609998917656),(28,8892375591354717569198),(29,37783101282031964531466293),(30,84121834545192),(31,2619698892536864374823),(34,16711688345),(35,63140865403075486146672815893079564334),(37,1099002018432000153),(38,1139547611433148456),(39,14564253847),(40,7969961830873352577159),(41,671110017394835484),(43,139102516093015),(44,1843241),(47,436896998315573313),(48,3570100279115859612756004775755816),(49,1044926384022028328),(50,689118917004001308),(51,79723788017704),(52,84121834528808),(53,84122371432488),(55,66526292647977),(56,139104865656919),(57,131956429430928),(58,39881201116560497634637436641404583968),(64,9187559537976680849449),(65,8264704357103546572820),(66,633901773564544894098639888424),(67,4237311747515499270925489475797347065483370511),(68,968380033428152360),(69,64383085132130422925344820),(70,86441110967250403264249873),(71,136904298897472),(72,436896998315261972),(73,950343644082241588),(74,4422080338314117699579800034803847),(76,67103020796429785594249361),(77,8117540287063797243956),(78,513165916182373827268998540527572626087967),(79,59243416400319521383055493),(80,210014103380027),(82,1031430429486719028),(83,37782510945685360351641631),(85,136903627317395),(86,15827743312241110491157),(87,990910679572586548),(88,391859900852183065),(89,4219246330294658315468693994274948),(90,1108002616389042228),(91,292668924754932639836370942711940516216864),(93,16711688304),(95,1139543211641413684),(96,1842001386330562566),(97,8191322758109472219270),(98,136352327082009),(99,15237573612568180351058),(100,10134659209),(102,123703179010133),(103,77380587606836832525320352),(104,77380587593311187820027944),(105,633901773749088908125840875708),(108,37783396443444093938540569),(110,10201079861),(111,85772108210197),(115,206716307120229),(116,309521886338924833163572387865),(118,4612077876679308206105),(121,12986944728738264948768),(122,140750441652369),(124,84122639949876),(126,86321663205428),(127,36573843403010710727557149),(128,117107988783156),(130,86321931657268),(132,846760851511083048),(133,123709286195287),(134,7969952790684990742580),(135,3579091736499086163988),(136,117108525670534),(137,117108525670452),(138,117107988668468),(139,702645114753835061),(141,1720442135448510495),(142,4612077878328575631380),(143,7822122130718134927413),(144,309521583664748075585808793629),(146,1157564208629350464),(148,15237506058023543709703),(149,139101174136884),(150,34156213156237184156049425),(151,3579082729299831341076),(152,116556621946973),(153,65287897933450026016735272),(156,14020088513049668362285),(169,4612194978517433884697),(171,436896998315253785),(172,1107991622749306932),(173,864778000343506977),(176,4612231011163414650942),(177,34155475169369098644045873),(178,1139534415010627648),(180,609131789255712080813857357972),(186,604172774658065048909860995124),(187,126035128903314407644692500),(189,9187451424093672472711),(192,563016481257619550),(193,1860048775491076183),(194,549501283724935238),(195,116558702321757),(196,609134207144267341509550129302),(197,73751042726502088359551037),(198,126035128925836255146295341),(199,547233879785268492816664821893),(200,4169459612147069132845),(201,563012082607046697),(202,8302025743848870977588),(203,37783211994024354503122976),(204,1711436584387518493),(205,544751954929949145337651363976),(207,477898053803740949862660423772),(208,508962289538809894),(209,14020088505353087230043),(212,4612194980717128286294),(213,118210453455007),(214,519992851986641166471959576723),(215,544999334170312791),(216,136905372803112),(217,106114751766568),(218,954848891298914397),(223,4612231011163414634527),(224,97318390079528),(225,132503030833192),(226,1080932088410931287),(227,95118829191208),(230,7896161332229927927872),(231,106114751782952),(232,1103503968993730766),(236,106114751537192),(237,132504104607784),(238,136904835899432),(239,1139536064412590180),(240,132506789388328),(242,8892375568811239186472),(243,132503030849576),(245,128104984272936),(247,90718635196456),(250,80274080735272),(251,74357535061903533606617128),(253,11745419304),(256,125905692565544),(260,125905155432488),(264,563012082607046716),(269,9445818459157528158248),(270,4612185971318581575724),(273,11208286248),(275,1044931881714614312),(277,792724804889280552),(278,2361467000100271521822),(280,1044931881714384936),(281,136905372737689),(286,8560081975006121230376),(287,107598235323386772274356229),(288,37783433336941040000999469),(290,95668719894569),(291,1026915284114505769),(292,8855301943827497320489),(293,131957033566249),(294,1108011415367761972),(295,1121522215726293032),(296,125905692565556),(297,125905155432500),(298,3579082729298287919126),(299,436884901539864605),(300,117110606078004),(301,9445746381770133438623),(302,1121528812796551208),(306,9187564034429347602457),(307,869298643139797032),(308,64986884040220276046405672),(309,864796144500588702),(310,1153058409979510824),(311,1031430428077113396),(312,563003284097769503),(314,8892393618947298459688),(315,37783211921961261162004511),(317,118209446723737),(318,15301812329),(319,91819019894824),(320,1013428674085724308),(321,67103315980363761965793366),(322,1927602769901633606),(323,29319919527919614054105110),(324,114852565035850290759737397),(325,62871263783828833340293160),(326,2765551046468569548522371915830163597957595168),(327,8301994206003068969000),(328,1013427027099983912),(329,86871619854359),(330,7822131124721572184161),(331,5608368711287790272536),(334,689131016531509288),(337,37783212016544551730331713),(339,76473007546182902513541160),(340,139096341798996),(341,972895729965310105),(342,65289927318514504312086568),(343,12819341489),(344,279807698323500492044639010848),(345,118210251776040),(346,16443228326),(347,118211795730585),(348,1153054011328667813),(349,563012082606768176),(350,702614872546254879),(351,9445746381771072839720),(352,39881383598817348051967330852317307016),(353,9187451443335125827636),(354,20771479613851007178139684412758229031),(356,76473745677185417554870324),(357,111225344864159682557124625),(359,75264192533156598463742105),(361,83569326497816),(362,1720437185901502495),(364,959350842195345448),(365,4543794599349214674518097890803752),(366,1108003715699228713),(367,9076770979996406825094),(368,9445818463007429484711),(369,1108003717578432564),(370,8437791914285055610692217034047519),(371,7895918115861831000198),(373,4612194980716926640157),(374,15237983500611168903272),(375,106115556941876),(376,1153027620096835743),(377,972894628239057032),(378,139104932995112),(379,136904567357480),(380,9076897068137361604660),(382,74356907868130566590316676),(383,12544222867120810598453),(384,9187509991783575789620),(386,9076843010648181899304),(387,125904013918248),(388,1139543209829343284),(389,5903647236803349585960),(390,1607853794032132156),(391,74357498046828092725690408),(392,1540284404713332743),(393,1121531562515169320),(395,1107991623889223720),(396,84122438541352),(397,98416559464488),(398,139099831173160),(400,9076897068137562923060),(401,118206560108584),(403,139104932864215),(404,1031441424602669108),(405,106114013454471),(406,515036255462075349807538511912),(407,1466420),(408,12550823988),(409,12013690932),(410,1107989973616132246),(412,1108003718585065524),(413,125907034955828),(414,999917328870719647),(415,6896603643066257636832965005320244),(416,6936714435726596800540),(417,37782326446705681499455508),(418,7969862720892540354693),(419,103365100077108),(420,1098981675118133300),(421,1098981675118002228),(422,1098976176620339252),(423,7047507507757093814312),(424,968380034300690484),(425,7047507506656709771304),(426,12987016787981033013279),(427,7121298999745717608488),(428,12752044182),(432,95118292983860),(433,123709420413013),(447,1098981675722113076),(449,42041297927666193464761097303090143272),(450,1026875694917255192),(453,954869231995486249),(455,3547457),(456,132506252222623),(463,4612122919271846354961),(464,9076798002144061431967),(474,4612194978517433884692),(476,103916399468596),(477,1008889885857685545),(479,106115557072948),(480,1603350194404761668),(481,702645108310614044),(483,864774695634247721),(485,103915459944500),(487,139100905775156),(489,999895335282401430),(497,125358553669749),(499,106115691282591),(505,1116976278525190185),(508,1616860993286873153),(516,1531277205459083284),(530,1108002616993062964),(532,118211795427462),(533,1540284404982276118),(534,136904298405940),(535,81917106159640),(537,287235338153339365326766473236),(540,7859258839083149664308),(545,224306412503116),(550,1098981675117879348),(551,136901949571124),(552,933444573054567718107344601165),(553,940940819941250617650820399181),(554,16107118697),(555,484581366593525060521805575663115454234660),(556,703177750449056501326776868884),(557,633899657944414607843815456943),(558,1121517267924459716),(561,594278926303732231058777817224),(563,959372834509135924),(564,4169419075902467743775),(571,136901815214132),(572,15938549880221713530900),(582,37782068079683264107937804),(583,10200981545),(590,1117009261458104345),(591,831929559901757939104627564577),(592,135252682129460),(594,563003285909807135),(598,1540282755445891079),(599,1139528367697559616),(601,1026939476591665204),(605,138555311120570),(607,37783433354946641343520793),(609,1860048775490813990),(611,391859901187727385),(613,7707625170970856638685789620125724),(614,1108019658819272756),(617,16980549684),(618,1531274456545656852),(620,1153060605781074065),(622,517249969361711969283114605550971835072558),(623,131951059804241),(624,945894397951657019323762671699),(626,990910679573102740),(629,16443416628),(630,3579078225696647258134),(632,716156463324733575),(633,15237519568823097417807),(635,67101803230256677629698198),(636,136903760986196),(642,999917878962077846),(643,16443547700),(644,37783433390982036237852701),(645,279807698175895012607363776544),(647,16711024704),(659,9187491980683735875782),(662,138548934615101),(665,125358352932996),(666,1044931881580167208),(670,1121528811319713949),(675,134698496884788),(683,134153036398644),(684,4612122919271846379549),(687,136901815468084),(690,9076897049995419746356),(691,139098758094900),(692,103915527053364),(693,139103053717710),(699,1139529467276009619),(701,12885893173),(702,74356907868128916047839366),(703,13578406986245611495469),(707,1031442525120921652),(708,136900204724276),(710,140754200363060),(712,1860048775021256726),(714,3557105689),(724,136904768684084),(725,9150598488138068492316),(728,1135023664799686749),(731,125906698272808),(733,7969952822025031721012),(737,1098976177224319028),(740,139100905914420),(742,1098981673305948212),(745,9187491975735597891741),(746,135251675496500),(747,3689754181594427990020),(752,1031422181135917108),(754,9150553440590747828254),(758,77380587620358628872519732),(761,9039760383413524357277),(764,107599010140684363212816420),(766,139104932864213),(769,139102516387892),(772,1062977070777794724),(773,134698496589876),(774,8117553797861739757620),(777,117110606028852),(778,139101174267956),(780,134153036267572),(783,1135012671898640540),(784,12751806599),(793,118210453299252),(802,206716307021865),(812,959364588843016244),(814,136905372770497),(815,117107988676660),(817,954868682239672345),(819,136901949448244),(827,1860047125753815062),(828,427883750270271519),(829,37783396443444093938540564),(832,33551012250551835888664620),(834,125905692500020),(843,968358592548855860),(846,1031422181739896884),(849,1153058408234164276),(850,549492487027695647),(851,84122639843380),(857,4612122919273859915805),(860,959351393092788276),(863,15790962430028167135282),(894,135802303709236),(895,136904298897532),(896,7969961801733610037300),(899,8117526774614707970100),(900,135802303840308),(907,125904350126132),(909,4316975014095111045152),(911,140754200363224),(912,66498779238544706290983045),(915,1139548705977974836),(916,614085967227608350224041582740),(920,139098758258740),(921,1098968479300739124),(927,304562569583731466139190165524),(929,37783211944482009554321440),(935,1153060608667254972),(938,10201538625),(939,36876406957862187805835326),(940,609136927227194823644244287638),(942,954848893110493205),(944,5608481308422950846488),(948,196271215091774),(956,123323420617480157859676189),(958,869298093987987615),(959,213858904293420),(962,9150598488138068787264),(963,716156463525970052),(964,73752740007113499922038812),(966,968361891083747464),(967,4612122915425703436341),(970,1711436585998581852),(971,3252489),(972,3350793),(973,139101174472756),(975,9113736533434378256436),(976,2324523968508660645906),(977,75263528333241715897958452),(978,9150287705672744869909),(984,9335137996365948010660),(985,3547417),(986,122060220833945),(988,13909394532861196697679),(990,3547421),(991,1134990677303009321),(992,3547423),(995,1008925627905638425),(996,3252519),(998,3350823),(1000,140754200231988),(1001,139098758209588),(1002,1026904286045216792),(1003,213861052039244),(1004,1540278906819698713),(1005,5756068781163868618805),(1006,1121514517668708511),(1007,1121520016703365172),(1008,86321663098932),(1010,106114013454489),(1016,3350841),(1017,126035018123768025208995866),(1018,118208641286196),(1020,116009483796532),(1022,37783396497502685583155229),(1024,1585320400517324825),(1027,954848893111279751),(1030,210015110438974),(1033,123160269267102),(1034,563012082606784560),(1035,1107994920008982580),(1036,15385134060406556999730),(1037,117108995465268),(1039,3318097),(1041,4612122915425703157785),(1043,115465993126336620609208367),(1044,3579060207452061687830),(1048,1860048775491076134),(1049,66528037494869),(1054,972865490711134341),(1055,14020088513048594620445),(1057,12987070831176628543513),(1059,115457027801523174005637151),(1063,954868682239672361),(1066,76171514195257415664574656),(1068,3514721),(1069,8322211925),(1073,3449189),(1077,3449191),(1078,3481959),(1080,864774699459543081),(1081,1585320401322631197),(1082,633901773896676373164203933900),(1085,563012082606669862),(1086,3481969),(1087,2040033),(1089,117108257235078),(1090,125358553636981),(1091,1585320401322631193),(1092,125905154768936),(1096,73752887684684618646315140),(1100,4169401060405117722655),(1101,131956697145449),(1103,4612194980717128237141),(1104,8855464092651978825812),(1109,1711436585998581820),(1110,1121518367771648213),(1119,604181237950603191449312477208),(1120,8892375604548789968948),(1125,9002970472558433034292),(1126,1031430428681224244),(1128,118210251751476),(1131,4612194978517769445408),(1132,959350843269759108),(1143,106115557081140),(1165,13134604257418381959204),(1166,210013230948383),(1168,117106310848599),(1171,139102583955577),(1172,14161526950),(1178,786473),(1181,4612208495364099522620),(1208,14429642884),(1220,135255970693295),(1223,210015110283326),(1226,210013029818430),(1227,3416421),(1228,35063018228440243842187300),(1229,3383639),(1230,3416445),(1233,37783433323428041827393568),(1235,544759509646406076895413289100),(1238,3383679),(1242,1116976278525190197),(1244,34155622684767196247621664),(1248,10201538601),(1252,119307280253012),(1253,119305065365528),(1262,4501501003276764282912),(1263,4058720597062372016160),(1269,33249297403574080259014678),(1270,3416405),(1271,972865491113812104),(1275,1139547611433017560),(1276,3449173),(1278,13134824938198975479909),(1283,725165861937610782),(1284,37783433377478384651042854),(1288,12986944727638753157151),(1291,117108257234996),(1293,3137905),(1296,9150274193224595308596),(1298,139104663568468),(1300,1855536379099480096),(1302,3320765255823988736044),(1303,1153058410180911319),(1307,16712114228),(1313,34156139369260889183625233),(1314,135251876823103),(1321,77380587606836832189685934),(1325,119307280253014),(1326,16106987561),(1327,36574286156395326885986336),(1331,9297843613625530097688),(1340,3383655),(1349,118207768879236),(1353,10268893316),(1356,1121531562716471449),(1358,1711436585662906428),(1363,86321931657350),(1368,3449175),(1373,1004404982089474194),(1376,309521886338924840862301519904),(1377,309521886338924839761984585760),(1379,1720443782971244575),(1382,4612122919274463871008),(1386,188574633697374),(1392,12544222866021097578525),(1396,1153027619291390109),(1402,12885336089),(1403,131956697178221),(1404,117658348167263),(1410,14020592917858611003484),(1413,217709342736460),(1424,1139547611433074881),(1425,79172421296209),(1427,864776896871931929),(1431,136904768676053),(1432,108312969494662),(1433,15200680120022244499481),(1438,117108659953811),(1441,9335025395928627650713),(1442,563003283292282909),(1445,14020088513050473570349),(1449,4612194984565888761904),(1459,106115557081245),(1460,499949041762123820),(1467,7822122132367738052740),(1470,115154464471885767787716649),(1472,4612068869479717904404),(1475,210015110439006),(1476,12544348966810663755796),(1478,4058752124459726389286),(1479,1153058410315129045),(1481,105565935476894),(1482,1612349146718314534),(1483,12953575596),(1485,1121530462735098049),(1489,1107994921686679684),(1492,118207634522244),(1505,563012082606768166),(1507,210014304976958),(1511,1153027619291398301),(1521,563016480854868028),(1529,563016480854884414),(1539,34155622684767196247564320),(1540,131955623321684),(1542,12581242475301330321500),(1551,14094924843451652309086),(1557,4612068869480053448724),(1564,139101174472878),(1568,12885336105),(1569,972865491113812116),(1572,140754200223957),(1575,210013231210558),(1576,1837530776884428881),(1583,287231409033736142290602426388),(1593,1711436585461653564),(1594,114857251049340192068108348),(1595,1032479775865302696979031826468),(1598,1711436585461653596),(1601,4132476041012858945552),(1605,139104932790465),(1606,1612345847981678639),(1625,1711471770639171676),(1627,1117010915222290462),(1629,73752887684684622807072900),(1632,1134993975838253151),(1636,37783211944482007742152735),(1637,217709812637772),(1638,35062427860559644097486873),(1639,1121517267924459668),(1642,132504104681649),(1650,4501514514075646394400),(1653,130307430326404),(1658,1589839396059619429),(1665,309521886338974382107604000793),(1666,1121528813937426625),(1670,563012082606784572),(1679,139104395731104),(1683,972895727750684820),(1687,136904768659609),(1689,29319919527919614859411478),(1690,136903493099625),(1696,1139547611432943809),(1698,1139547611097399511),(1703,1720437186572591135),(1707,66796730625444760787353622),(1712,2535588431865492539136796390588438),(1715,13134604255219358924836),(1720,104464746012807),(1724,1139547611433148645),(1726,87421309042820),(1727,10671546500),(1731,4501442454832206561312),(1732,1139547609352544449),(1733,1720437186371412047),(1735,4501514514075646296096),(1736,140754200461544),(1745,13134604260167631282212),(1748,9003002018649834406021),(1749,9187469459386929922181),(1754,12544222866020157857817),(1763,9445746381771073093791),(1778,12987016787982039588881),(1779,7121289985950399848601),(1789,136355080077353),(1795,74357239914028590622204041),(1798,13826056359),(1809,1121528813736091801),(1811,4612172460519766794272),(1814,4612181467719021535264),(1816,9335137998564367016093),(1819,999917878961823879),(1821,596759038729728526199278665860),(1841,1720443784716361815),(1842,1720443784515035223),(1852,1121530463204860057),(1859,1612355194434920486),(1863,9224480056518830080178),(1876,13577312602188096593959),(1882,1585320401457225760),(1883,977398225181523992),(1884,972895727750684808),(1891,9187559531922454118424),(1892,118210252030105),(1896,972895728220299359),(1903,222105711403052),(1905,4612231011162609066013),(1910,116561924366473),(1918,14094852772111974023247),(1919,114852565098911131977089069),(1932,12819202207),(1936,210013029638203),(1941,1107991623152009366),(1942,126035128804232467466305562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c035807d0515 0x24fc50380b7092a 0x15ea05bc3690b36 0x1f410f80b903b2) (w 0x173c24a84df00d6 0x1c4c44a8859016e 0x1d4374836f11ba 0x25c61c8de680fb)) (q (w 0x76423180b900fe 0x1ac1098369127e 0x166c24a84df1216 0x3b8c07f8a5f12b6) (w 0xdbc47a818711ba 0x1d4222807d129e 0x34203ac6e90b82 0x83c134407d8ece))) (q (q (w 0x25e005893e80ff 0x1d603a868706d2 0xc6400481030f19 0x1c3c159835d066e) (w 0x3460a588d4816f 0x230c04e82a712a9 0x166c48e81f10016 0xa5448583c512b6)) (q (w 0xf5c1f58b97189e 0x23740f18143016e 0x1ba4389888b135a 0xdbc03a8369127e) (w 0xfc41c18f18813b 0x7cc103890d118a 0x347c60440e183c6 0x1d6c4b380e11282)))) (q (q (q (w 0x78c29f85c5131e 0x1843c640e187ae 0x3c64035807b0382 0x7cc103890d118a) (w 0x1254196406183c6 0x166c0f885c7118a 0xfac5cb890d0366 0x2dc07080611282)) (q (w 0x1d446f81e30286 0x225442c888b135a 0xdbc374809d0e26 0x2760fd8c3880c3) (w 0x30a070cec90826 0x22446184b50132 0x7f4570813d07d6 0x23d446e890b127e))) (q (q (w 0x22344f6858b0b36 0x1841b486e90e26 0x307c47f409980ea 0x234c47981431a3e) (w 0x26b453c85b10aa2 0x30e37487131116 0x47c4ca83371489 0x2e406b802509ae)) (q (w 0x1c3c0a1806b0f1a 0x24fc0fe88c303b2 0x171c24a88f511ba 0x27b40f180990186) (w 0x216444589ad111a 0xda43748713112a 0x15f2012c07500c2 0x224387814b0dba))))) (q (q (q (q (w 0x2c9c29588ed0356 0x940a881ed03f2 0x18403a85c10e22 0x259c1f580e0804b) (w 0x22340ec899d0332 0x237c4868941118a 0x7a40ff81fd0e26 0x18401288f703f2)) (q (w 0x96374807503c6 0xc143c68223154d 0x1d9c22a40618e1e 0x2e5c0d98bcf12b6) (w 0x50c49f8221016e 0x256a03ac0250a9e 0x166c22a8acd00fa 0x2dc1eb83eb1216))) (q (q (w 0x1d40a1893f0442 0x1d61b488dd004a 0xfac48581f11185 0x24fc03080b700d6) (w 0x9431183690286 0xdbc46e807503c6 0x1d63b3808480c3 0x8ec0d5831b0a69)) (q (w 0x2d141d683431216 0x1544078807512b6 0x76c31185c111ea 0xda449f88dd08aa) (w 0x961b7802500c2 0x253a030c2210825 0xb441164025804a 0x1f60a180d080eb)))) (q (q (q (w 0x2ac105831913dd 0xfa04cc519010b 0xe5c43b84df1d52 0xbb410f8b8d08d2) (w 0x17a42cd83dd006a 0x242c33a81f70322 0x50c04c8e7912aa 0x237437b8519049e)) (q (w 0x255c387836712b2 0x2564385804c806b 0x39e406e4035806a 0xd44ac86f70c46) (w 0x13bc1b38eb6806b 0xadc0eb8eb88133 0x26604c8964816f 0x3ec18c80b70f69))) (q (q (w 0x139c4da8257122e 0x130451289010132 0x14fc480855112ca 0xd40c34099806a) (w 0x1f6c08b82de816f 0x5bc0eb82b68173 0x2421881411026 0x2e412780fb0632)) (q (w 0x11742888ccf1b56 0x1c2c05b84c1115a 0x170429f80350132 0x139c3608168806b) (w 0x3adc083813d0416 0xd9c26084ef11d2 0x240429f8271122e 0x26142a789650aaa)))))) (q (q (q (q (q (w 0x170442a4099806a 0x77438c40b787ea 0x2dc09840c38df2 0xd44ad80350132) (w 0x237c01b8084816f 0x9742d8890d06ce 0x26401a84ef04e2 0xcd2042c54f016e)) (q (w 0x1b2416740d19e32 0x3be38e80e18d8e 0x1c2c1b388eb0a32 0x26405b80850362) (w 0x34ba01ac365006a 0x36ac05c40858496 0x1c2c2608511199e 0x2de104823c8133))) (q (q (w 0x1e385800705b9 0x2e628c80e11cf1 0x256401a887f12a5 0x3862ca88e2806b) (w 0x3122078c26511b5 0x6c2078c0f10eda 0x250446f8d0506d6 0x2532078c03501e2)) (q (w 0x9b208bc9450a9e 0x153c07041318eda 0x3c408b81310f7e 0x132078c0351a8a) (w 0xda098c70b078e 0x34c718416986d6 0xf0a069c70b0792 0x49406981690aa2)))) (q (q (q (w 0x38429f84ef006a 0x1c2c01a8131009a 0x45c4a040d381e2 0x4c62778168824b) (w 0x384098854f0f7d 0x6e2070c0f101a6 0x7c00e80051576 0xae4111853500da)) (q (w 0x3cac1af829b078a 0x16c429e801d81ea 0x1c6436481db0a7e 0x1b63b6870b0362) (w 0x23ec29e81db0039 0x1b44af895b0ab6 0x3840d887190d92 0x13fc06981250eda))) (q (q (w 0xd429f80f10a22 0x1a1c05d401d8e16 0x34c01a812500db 0x7629f801d115a) (w 0xd42888d41127d 0xfa401840d38e16 0x38627784f88063 0x10541eb86750ead)) (q (w 0x1c8c324803114a6 0x1d343a78b230dae 0x1c6431183c901ea 0x255c0c386f70ec6) (w 0x34c49f870b0a7e 0xc64a98035003a 0x34e01a88550249 0xc4c21880891025))))) (q (q (q (q (w 0x36ac04c8111091e 0x22b422e8511199e 0x34c385853f0982 0x258a044c01d0062) (w 0x243204cc9830a9e 0x3c62cd8cc10a9e 0xa1207aca6711bd 0xb12088c831007e)) (q (w 0x192c0c28b95073a 0xc4c4b08c750c4a 0x26744358b4b01c2 0x153c5c388af1162) (w 0x19d4385895b0e4a 0x6cc27b40e18132 0x52c107826907a6 0x16c4070858b01e2))) (q (q (w 0x6ea070c0f506d6 0x1ec0fa81b70196 0xd5c5cb82010582 0x254a03dc22503b2) (w 0xc4069808901c2 0x44200ec959003a 0x2164396864f058e 0xac428589df10a2)) (q (w 0x189433a85cf1b1e 0x1e4033819a8063 0x742033c20f0e42 0x145429385dd0906) (w 0xbac47b40798d8e 0x23d2044c96312c2 0x2e5a044c0890ab6 0x8a415f8bcf0366)))) (q (q (q (w 0x1e42c580890197 0x2e3c51780c312b6 0x1454385876f1a82 0x1e629f801d12b2) (w 0x22628a870b0625 0x16401a8079127d 0x1641364079803a 0x256428a80790ed6)) (q (w 0x13bc52d401d803a 0x1a45454079803a 0x240403c82aa80d3 0x14400440798aa2) (w 0x3adc45f8da901f6 0x13bc4b28a250982 0x252c00e81510a7e 0x25dc03c8985006a))) (q (q (w 0x14600e80351296 0x740b8806902d5 0x240475b82aa80d3 0x1442a7855512ca) (w 0x740a884ef12ee 0x2362028c0351296 0x1e628b82ad051e 0x2a9c545803d02dd)) (q (w 0x25942ad89010206 0x8bc28b806900f2 0x740288019130a 0x14402c80351296) (w 0x11401a893e80a3 0x34200ec01d00a2 0x1fc0a581b3039e 0x166c67240358e1e))))))) (q (q (q (q (q (q (w 0x27420a40518e4a 0x52c1f5806986b2 0x1fe111835e80f3 0x27638785af0741) (w 0x21da069c0fb0631 0x245a070c69905da 0x13bc2c5859b0506 0xbb443b82ca81e3)) (q (w 0x19d407040fb8cea 0x40e1f3841681c3 0x5bc0b580f70631 0x4460f5835881ef) (w 0x1c640a583eb00f2 0x1e637b870b0ec6 0x7b433a859b0865 0x255c46e890b024b))) (q (q (w 0x254c3ae894f0dea 0x24fc03c85150a22 0x83c0d9810280f3 0x7b4219410395d2) (w 0x3ac09241318b36 0x1bd408188dd1216 0xf243b1894f12ae 0x254c03c893f0a22)) (q (w 0x256400e80dd0a2a 0x1bbc1d680e880f3 0x542eb8db48207 0x11d42c7849913f2) (w 0x40c4518343091a 0x6640fc83ad13ba 0x23d433a81a90e4a 0x7427788dd12b6)))) (q (q (q (w 0x14444a7875d12ae 0xd4485401592b2 0x24fc07586750262 0x14444a786f511ba) (w 0x256400e801512ae 0x14544a9807901ba 0x242a00ac48f12b2 0x350457a4035857a)) (q (w 0x256446e80150e16 0x3ae189895480f3 0x13bc03c895b0352 0x256400a870b003a) (w 0x1e646e836b12ae 0x24fc37782a301d5 0x1bec1938b9b12b6 0x3ae4ab870b09de))) (q (q (w 0x2674172809d1215 0x17a463e893f0482 0x255457b82a30c4a 0x27dc4ad87250626) (w 0x13bc075894f0dea 0x744a989570e16 0x5603c801512b2 0x5403c82d306d6)) (q (w 0x84c10f8034802b 0x50c75c80fb1186 0xa8c4ad89f712a6 0xc6428c870b09de) (w 0x1bcc022893f0156 0x255c12789550c4a 0x7600a8959003a 0x7401ac0451881))))) (q (q (q (q (w 0x3bb200ac959002a 0x80429a86090072 0x7614c81c30cc2 0x5401cc6870a1d) (w 0x3ba03cc0dd12b2 0x27628c870b0362 0x272055c045127d 0x256400a8079006a)) (q (w 0x4a4131861c802b 0x1f24023889d14f2 0x168c0c240359616 0x3232023c725086a) (w 0xd45a988b110d6 0x19d439285931cca 0x11c2f486250c96 0x169456a87d8806b))) (q (q (w 0x125c5144079896e 0x10dc02e409d89e6 0x3ae18f841280bb 0x24745b483ab1dfd) (w 0x3be37787251cca 0x10440e7840d14a5 0x2cf418c816681f7 0x40e083813b0416)) (q (w 0x3cb205bc1e1016d 0xbca092c59f02f2 0x147410b828101a6 0x4d609a83188253) (w 0x1bbc1d685551585 0x23fc2c98d8e82d3 0x256c392816911f2 0x21d20b4c01509be)))) (q (q (q (w 0xd6c34186d7088a 0x30e40e981fb05d2 0xfac07d841500d2 0x1a6088806881f7) (w 0x74c24986730ced 0x21440348123009e 0x3ec29f856b0ba2 0x1c641f581e30186)) (q (w 0x123c37d870d0ec6 0x137c4ac801512a2 0x14944a981e302d2 0x540398239046a) (w 0x1c642478068809f 0x5429286fb0ec6 0x254a034c9590e1a 0x7540eb806902d2))) (q (q (w 0x78c11a8239009e 0x1a62ac88f4809f 0x359c4f5800f00b9 0x255400886f30bd2) (w 0x1f5c3cc80c31016 0x55475a877906d6 0x13b43d7885110be 0xa4c33a8183013a)) (q (w 0x237438680e312ae 0x2be438c8623001f 0x28c0f182190ec6 0x256400a89510e1a) (w 0x17606e893e8023 0x1bec26788f50022 0x256400a804f0a4a 0x164c4a8401192a6)))))) (q (q (q (q (q (w 0x13e00a895b00d2 0x464a9801103c6 0x1740088c8b12b1 0x4402789528023) (w 0x34d4096401183c6 0x253c33a82131186 0x24fc12b89571216 0x254c47a80450b26)) (q (w 0x444a8800112b2 0x78c4a9804f002a 0x230c26c800e8023 0x188c0c188511bca) (w 0x437b87630e32 0x1c3446e81f90b26 0x254447a805d12ae 0x13c4a98959002a))) (q (q (w 0x3c0fc88dc801f 0x301a007c95311ea 0x220c0fb862107ae 0x34bc621813b13de) (w 0x164c12b890b0e1a 0x44ab89c9129e 0x11449f81ff0746 0x256400a895111ea)) (q (w 0x23d449f81ff009e 0x44007804512a6 0x544a8400192b2 0x252402288e6801f) (w 0x13e2fe894e8023 0x13a02ec1dd0e3d 0x2562027c95b10b6 0x363a000c00110fe)))) (q (q (q (w 0x78c112872309be 0x16043b180cf0e9a 0x254c4ad85930792 0x449f86fb12a2) (w 0x216c4a7801512b2 0x1a64ab801512a2 0x286c16a407386ce 0x188c48588c30596)) (q (w 0x2a64105821f0cea 0x2d0c18c86cf02e2 0x272c46e8577020e 0x2564000895110b6) (w 0x1a400a807312a6 0x82c09980f6813b 0xd9404e895a8147 0x216c4a7409d80d2))) (q (q (w 0x27400a8951019f 0x48c26f8828813b 0x5c448a816d043e 0xd9408380a30632) (w 0x1cc4738ec70aee 0x2744ba898312c6 0x254442d800100d2 0x253a034c01512b2)) (q (w 0x254442d80690dfe 0xcaa034c959002a 0x1ce59e80090446 0x76403381f5031d) (w 0x77402a823080cf 0x3044aa825f02aa 0x1aec22180350c3a 0x13d421581ed06aa))))) (q (q (q (q (w 0x21ac0a882931216 0x22bc4ce84530622 0x22d442c85930e4a 0x22dc3d988b11562) (w 0xd637786751cca 0x15659e806700e5 0x255439d839500f5 0x2004312853f0d1e)) (q (w 0x242c01a81ed00a2 0x379446181d900aa 0x22bc45a899d10b2 0x1bbc2c9893f1cca) (w 0x25644a986750e4a 0xd6034800f0002 0x255402ac70d0185 0x1cd410880678eee))) (q (q (w 0xd2039c3a507ea 0xd61b5895706ce 0x544a8859312a5 0x27605588dc80f7) (w 0xd4034895900e6 0xd446e407380f6 0x1cc1b289590156 0x36a4299403592ae)) (q (w 0x179c5c786cf0ba6 0x146c37d82290ede 0x146c3b7805d0aea 0x25640008035127e) (w 0x1bec025405d86ce 0x44ac805d11ba 0x16401a404b806a 0x11446a40358096)))) (q (q (q (w 0x54c4a740459212 0xd4034804b92a6 0x256404e800f801e 0x7743bb8d9080bb) (w 0x19c4ac40738df2 0x1a402e83f50e6a 0x13c404f878680cf 0x35c11d890b02ce)) (q (w 0x87c2048da31422 0x27e4431885900d6 0x228c453841f1186 0x153c144803b1486) (w 0x192c312894f11ba 0xd4377800100ce 0x25444a9806900ba 0x1741b28015001e))) (q (q (w 0x1dbc065400192ae 0x256443f8000801f 0x24fc4ac806d0003 0x2201dc367006b) (w 0x34bc46e405d9122 0x40d8803b00cf 0x272034c94f12b2 0x1a401d895906ca)) (q (w 0x1563b5805480d3 0x2372036c65d11b5 0x127c2e3403b8076 0x1a43c7885a80f7) (w 0x254c01a801512a2 0x2564119803a802b 0xdbc000c0150002 0xd60b28966802b)))))))) (q (q (q (q (q (q (q (w 0xee30d803f0c39 0x1c3c0a383371e55 0xd601a895e807f 0x6649f801912a5) (w 0x3bf2034c2a912a1 0x237204fc5a31b16 0x216c14b4015802a 0x2ae2ae84588147)) (q (w 0x50418c83450011 0x30600a80f7026e 0x3ae441e8e07023d 0x1c3c0a182911a4e) (w 0x5ba060c22f0182 0x30e00a816b01a6 0x32e4ad8369095d 0x227441682ff0e79))) (q (q (w 0xbcc09a80c281a7 0x15ec00040c3802a 0x184133835881bb 0x57c05b8a9281c7) (w 0x7ec077835912aa 0x67c4858b670a86 0x88408180610186 0x21640cc845311ea)) (q (w 0x222c44a899d135a 0x58438983d7111a 0x6bc4ab81db0e4a 0x400a85930dd2) (w 0x220c18588c280c3 0x85447a8223073e 0x5409d81030fca 0x7240468086816f)))) (q (q (q (w 0x154c2a187c1133a 0x2b3415088b7115e 0x38c1eb8b97158e 0x354461817303e2) (w 0x1ac0af84c5066e 0x6bc4ab81db0632 0x41c03086270dd2 0x2d1447a82210186)) (q (w 0x42c980b71216 0x824549406b802a 0x88403581670a6a 0x242c5a288f5020e) (w 0x184311827d016e 0x1ba40d7895703b6 0x254c2c98001002a 0x256c00a80dd0522))) (q (q (w 0x1864a8800100ae 0x12dc035c0c701a5 0x1ba44a081cd022e 0x42e087250e6a) (w 0x18400083690b26 0x254c1b48784810f 0x1840008711010e 0x21e03080010196)) (q (w 0x1aa046c061129d 0x23425b800d0a9e 0x1c9400086e90b26 0x254c066808c801b) (w 0x2a006c001001a 0x216c01a8593035e 0x1ba404383f5001a 0x364a8800100c2))))) (q (q (q (q (w 0x5201ac2ad0851 0x18606e800d0182 0xd2012c02512a5 0x5400080250a26) (w 0x182012c0dd001a 0x5400680250a2e 0x2d2000c00106da 0x450b870f0286)) (q (w 0x43af86a2801b 0x34493895a802b 0x428f8300804b 0x960128959006b) (w 0xc1c19481010011 0x186000832f0646 0x182035c02511b9 0x15c4a8806b06ee))) (q (q (w 0x1c17e406192b6 0x161a046c02b010f 0x2d6000861504a6 0xc1c18782230cbd) (w 0x2224386832f0b6e 0x256205bc00103ba 0x30605b806180c2 0x1444385832f0119)) (q (w 0xdc449f408d8002 0x1ae060806b0187 0x4ac19d84770f45 0x1ac063c0010f36) (w 0x256c060808d004a 0x152c092402580c2 0xccc4654061897a 0x236000846680d7)))) (q (q (q (w 0x1e52035c00100d5 0x2372060c6510aba 0x32e00088891036 0x24fa069c14d0011) (w 0xdcc46e80010052 0xabc31040cb8196 0x18e111822700c6 0xd4401f832901a5)) (q (w 0xcbc47c88f3014a 0xf7c26e40d38002 0x1c9456380610236 0x8aa030c99d0182) (w 0xcec4778621039e 0x411185b71112 0xcbc1948009127e 0xddc444806b06ea))) (q (q (w 0x256400085070196 0x42ba809a80d7 0x254404382f68137 0xca438684cf006e) (w 0xde000806b065e 0x235a05bc0b700d5 0x8c47a81f90aaa 0x9404e8957127e)) (q (w 0x21a060c00100d6 0x4197870d0a22 0x1ac01a88dc810f 0x302065c0b706e2) (w 0x1ac01a803700da 0x14448740358196 0x25b46bf81f90aaa 0x8c32e824d01a6)))))) (q (q (q (q (q (w 0x21c38680251286 0x1ac05b832f0652 0x9600080350196 0x304065803900d5) (w 0x1644a980250196 0xa44a14025816e 0xd0201ac00111c2 0x40da855505de)) (q (w 0x2674582833e806f 0xe600086ed13da 0xdfa028c6a10a69 0x1afa035c0010772) (w 0xe9c30b83db0f42 0x2b3471680db015a 0x164c048874300be 0x12dc10286ed0e4a))) (q (q (w 0x216c4a8405f8002 0x21e00083ca80db 0xd32056c0010691 0x41b040b78002) (w 0x32e00084a08183 0xefa069c0010695 0x41a340d58002 0x376000811281b7)) (q (w 0x402071c00101f1 0x408a40ef8002 0x3e6000824281ef 0x28da07dc00106f1) (w 0x426941018002 0x41e00084ea8207 0xcba088c0010a0d 0x419841138002)))) (q (q (q (w 0x45e0008250822b 0xf3a08dc0010f35 0x42a3411f8002 0x4b60008a20824b) (w 0x157a099c0010aad 0x422741358002 0x4ee0008564826f 0x15a20a0c0010acd)) (q (w 0x42c441558002 0x586000847682bf 0x16320b2c00111dd 0x42dd41678002) (w 0x5ae00085c282d3 0x17320b8c0010b91 0x42ea41738002 0x5fe00085e082fb))) (q (q (w 0x17b20c2c0010bc9 0x4305418f8002 0x4ae000812a8323 0x18620ccc0010c29) (w 0x4259419b8002 0x69600087a0833f 0x199a0d3c0010cb1 0x422641ab8002)) (q (w 0x6e60008684836f 0x1a720ddc0010d2d 0x435141c18002 0x72600086b88387) (w 0x1c020e8c0010df9 0x438341d38002 0x766000870883ab 0x1c9a0f5c0010e2d))))) (q (q (q (q (w 0x439841f18002 0x196000806483e7 0x1d820fac0010999 0x40ba41f78002) (w 0x7f6000878882eb 0x1f4a0ffc0010f3d 0x43e842018002 0x8260008602840f)) (q (w 0x1f7a106c0010871 0x430942138002 0x866000860c842b 0x10ba10fc0010675) (w 0x417c42218002 0x8a60008424844b 0x562116c0010cbd 0x421641598002))) (q (q (w 0x8ce00087f4845f 0x1fe211ac0010995 0x440b42398002 0x436000810c847b) (w 0x16a2120c0011035 0x404942438002 0x14e00080528127 0x2fa127c0010611)) (q (w 0x404540bf8002 0x48600081208117 0x3f2011c0010045 0x435340fd8002) (w 0x29600080a484a3 0x412129c0010c65 0x450b41058002 0x2be00080ae84af)))) (q (q (q (w 0x1f8212ec00105dd 0x446642658002 0x9a600088c084cf 0x2342136c0010591) (w 0x444442718002 0xa600080288503 0x1e8a126c0010499 0x40f742838002)) (q (w 0x4e000801283df 0x71a0cac0010329 0x416141c78002 0xa2600082e2850b) (w 0x16da145c0010e65 0x4183428f8002 0xa4e00085868523 0x42212cc00104b1))) (q (q (w 0x419041098002 0xa5e000831c852b 0xc8a13ac00104e9 0x418b42998002) (w 0xae000802a8537 0xe12150c00105b1 0x413742a38002 0x6000833884df)) (q (w 0x1c944ce8cb30071 0x97406940398dda 0x14940ff8312854f 0x7fe0ee8281004a) (w 0x8be46e822f12b1 0x1fca00cc01912b5 0x16842a484b902f2 0x944a741798e56))))))) (q (q (q (q (q (q (w 0x3641d786788553 0x1c944068b8708a2 0x19d444589ad0dce 0xaae0f0806281b3) (w 0x944b188df04a2 0x946148828f0502 0x9ec18781e111cd 0x94442d89510e1e)) (q (w 0x44c4ad817103f6 0xc3a13dc28f0502 0x5c436682ad83f6 0x258c4b381e10f62) (w 0xa3c1408113004a 0x7841568170855f 0xa040898981130a 0x1ac466642ad851e))) (q (q (w 0x242c66083dd0d4a 0xa7c1c381370296 0x25e4481801d0b62 0x7ec0b881551306) (w 0xab404481dd061e 0x44c012870f06ea 0xabc13d828f0502 0x2213dc2af00da)) (q (w 0xa0408881eb0516 0xab614c88dd0517 0x35c066809112a5 0xa2a157c9510522) (w 0xa0447489810556 0x30ac0fb42ab851e 0xaac0ee80630516 0xab44a884b7055e)))) (q (q (q (w 0x35c147828104a2 0x94613d80130522 0x2434155c14b01a1 0x257c00e81b5094a) (w 0x1c3c1ba89650112 0x14c0ce861f004a 0xa4414081e100c6 0xac639a83f5051e)) (q (w 0xf5c6998123026d 0x6d42c98acd0d66 0xdd44b2805512be 0x14c0ce82b112ba) (w 0x944b181e100c6 0x4c14782910502 0x942029c25104f6 0x86c155419d86ea))) (q (q (w 0xfd42528775122e 0x78418781fb0e6a 0x1c3c089828f0502 0x214c421849512ee) (w 0x25dc480854f02ee 0x94414880d7072a 0x67413d80530dda 0x78418781fb02aa)) (q (w 0xa3c38781130502 0x7c028827482ef 0x4dc0a38119005a 0x59c00e829f070e) (w 0xc3c0fd815502ee 0xa04089802503c2 0x9440a88291051e 0x1cc4c0401d8e1e))))) (q (q (q (q (w 0x9ec39a83f5003a 0x1dc467401d833a 0x245c0f283dd108e 0xe1c1ae814b12e2) (w 0x2ac134829f06f6 0x1ef44fc84d5083e 0x123423c88a3115e 0x35c1ca8a9d0072)) (q (w 0x156c37680130522 0xc3c0fd81551202 0x1c3c089828103c2 0x740448981051e) (w 0x760ce805304f6 0xb64b7809112ed 0xe6009829101ae 0x7401c815103fd))) (q (q (w 0xe61288053033a 0x44c0e080fd0011 0x30ac2d540518522 0x12dc0f0806300a2) (w 0xa04012896f1302 0x9ec14880d7051e 0x14c0ce801d0072 0x12dc61588fe80e7)) (q (w 0x154031896d04ca 0x7401c807303ba 0xa3c140827b00a6 0x89a00ec29101ae) (w 0xe60ed816503f6 0x944b1894103c2 0x14e00e828f0502 0xa3c387829b127d)))) (q (q (q (w 0x24203bc01d00e7 0x250c4a288db164e 0x18c14580510072 0x35c147828103c2) (w 0x1dc029801d0522 0xe43c240ab92ae 0xa0401281e100aa 0x2ac03b801d051e)) (q (w 0xa6c38689808073 0xe44b68949019a 0x7402980770156 0x5c43bb401d851e) (w 0x7740b3830f03f6 0xa6414587548073 0x25c400f835280a7 0x1560fd817d06b6))) (q (q (w 0x44c029898502e2 0x1c3c148828f0502 0xd741ee8cb680a7 0x2ae1ba895880ef) (w 0x1adc41f40fd855a 0x4664f6899d1712 0xa04089803901f9 0xfd400e8687051e)) (q (w 0x127446f40398e1e 0x22414c828b004a 0xf5c03b40fd8072 0x22744d6880d00ef) (w 0x156c3878113153a 0x1bb415683751202 0xe404480fd00a6 0xa3c1ca829900a2)))))) (q (q (q (q (q (w 0xaa40368039803a 0xe400982ae80a7 0x35c01680898552 0xaa401c80130522) (w 0x88c1a7828c805b 0xa040f5828b007a 0x4c00e828f072a 0xf601c808912de)) (q (w 0x55413283f10519 0x1e42d589170382 0xa040898025098e 0x7414783950522) (w 0xb402982a90026 0xf4474803912de 0x4740fb402d8112 0xe414880d712a2))) (q (q (w 0x18c14580530552 0xb40ee8281051e 0x254426388f4807b 0x7740318051007a) (w 0xa0401c82a9005a 0x44c02a402d851e 0xb403940398e1e 0x940cc84ae807b)) (q (w 0x14e01e802d0502 0x7ec11580c904cd 0x944a08165039e 0xb4148828f0502) (w 0x35c041803480ab 0x256c016801d0522 0xd602a803d00a6 0x1ce419815312ed)))) (q (q (q (w 0x256c00e803512a2 0x7602a803d00a6 0x25bc47480b11201 0x1e141b1802904ba) (w 0xa3c1ca8025003a 0x7602a803d005a 0x14446d80b111e5 0xa6c03189430516)) (q (w 0x15400e870d03ba 0xa3c1ca802d007a 0xb61b9801d8502 0x4440bf89710449) (w 0x1a9201ac70f0226 0x3c6448b859b0e7e 0x35c2a88133022e 0x89448083d702e2))) (q (q (w 0x2a4c0f980010512 0x1c3c009811103d6 0xfcc1fa89770552 0x16400e802d130a) (w 0x3c44c7403d803a 0x227402c89ad12ee 0x24041d4855b153a 0x8945d183d7020a)) (q (w 0x7ac5498001052a 0xfd400e81130222 0xf415486ed0e1e 0xb400e83f3005a) (w 0x9242428094805b 0x10c11b84450892 0x8cc0c48b930a0a 0xa2411e80090eb2))))) (q (q (q (q (w 0x2a4c0f985190002 0x239c01a81eb1cf2 0x1c3c08981111af2 0x129201ec01d000e) (w 0xaa471188e30a9e 0x1ddc0e14051805a 0x256c02888e700a7 0xb41fa81bd007a)) (q (w 0xf41f7826c80a3 0x3c6201ec1370e1e 0x9446a88070372 0x154711805280ab) (w 0x8cc0be8245007a 0x14403e8137044a 0x1c3c1fa801d0222 0xf600e8371005a))) (q (q (w 0xf4028c0590039 0xfd41108034807b 0x154438d8c5e80a7 0xaa4009859b00a6) (w 0xf741fa803501ae 0x92440980b280a7 0x1240218237092a 0x1d640708b930a0a)) (q (w 0xa2411e80090466 0x2a4c0f985190002 0x14c47181eb1cf2 0x1c38781130222) (w 0x29741fa803505f6 0xb400e803d0d0e 0x70c46e4049837a 0xf434383f50eee)))) (q (q (q (w 0x7201ec049005a 0x242a01ec03d06e2 0x14640b78e3703ae 0x5f412280550086) (w 0x1c3c03e81370466 0xb400e83f5006a 0x16400e8371007a 0xe54069402d803a)) (q (w 0xb44a8403581ae 0x7403788e8805b 0x153c01a8ac0807b 0x44c08885930122) (w 0x240201ac85b0e4a 0x35c08280439856 0x10e3d280428093 0xd642d86ed0069))) (q (q (w 0xaa401a89350039 0x237a016c013005a 0xb401289410052 0x1940ad80fe80a7) (w 0x18bc2cd81bf020a 0x252c4848945044a 0x44401481eb1526 0x2374029802d003a)) (q (w 0x1564a8870f00a2 0x18e4a5862f0399 0x94277803d0052 0xf6029802d003a) (w 0xe540b8867b1299 0x6e406b813311e6 0x18bc068813b022e 0x94c0a5894b02fa))))))))) (q (q (q (q (q (q (q (q (w 0xf44a8870f00aa 0xb400e811100a6 0x25041c58964807b 0x14e016801d004a) (w 0x29a02ac3770039 0xe5408d89850b62 0x5344b881730382 0x87c38781ed0196)) (q (w 0x252c4b7891712ee 0x44c012811100aa 0x144029803d005a 0x1b4411897680a3) (w 0x9402a8965122e 0x16402884ef007a 0x94c4ae4051803a 0x14e01680251282))) (q (q (w 0x25ba02ac0550079 0x6f4016894b030a 0x18a032c05500a2 0x13bc016801d004a) (w 0x974075406f80ca 0x7e41018901119e 0xe444bb803503c6 0x87c0328051007a)) (q (w 0x9402a896500de 0x260402c8072806b 0x13bc036801d006a 0x9402a8965007a) (w 0xb449f403580ca 0xf432e8956807b 0x38b44ad4051806a 0x19d405a859b03d2)))) (q (q (q (w 0x254402288e311a6 0x1441378029005a 0xd401e821f0356 0x2d44ad40558552) (w 0x3322032c03d12a2 0x1be39a81ed0b62 0xa4c0b0839512a6 0x1bb401a803d004a)) (q (w 0x2be40f68e2c80e7 0x9bc03989690cea 0xd401e821f0356 0x14403282a900aa) (w 0x14600e80591216 0x27e430e86bb09ad 0x1cf444e88a314f2 0xe5447c80d70ab6))) (q (q (w 0x18b433a86ed0e4a 0x25b40b081c102fe 0x1f740298d7f00da 0x93432e801d00a2) (w 0xf410f835b04be 0x14608980350e1a 0x2454008806f12e9 0x9741ca865d005a)) (q (w 0x87c0d582e70336 0x1bb4088870d049a 0xa4063895b0552 0x144277803d006a) (w 0x7a446b4011804a 0x11447188d301ea 0xb9c0cd825d005a 0x1c34126821f0356))))) (q (q (q (q (w 0x31c4ad80110222 0x13bc01e80350052 0x7f2016c02500a2 0x4401680b102a6) (w 0xe54063895b0552 0x13bc01482e70336 0x93410f81ab00a2 0xf408880350e1a)) (q (w 0x4ba008c01d00b2 0x944b189750132 0x13bc06381230cba 0x5fc06b802900a2) (w 0x93400881450012 0xf410f81ab0e1a 0x4ba016c0350226 0x944a788e301ea))) (q (q (w 0x14427780c70246 0x240bf80d70052 0x1c341268011028a 0x44c01e821f0356) (w 0x16445994045806a 0x704091895f11ee 0x93400881450012 0x44c10f81ab0e1a)) (q (w 0xa4063895b005a 0x94277803d006a 0x23ea012c051008a 0x11401280b1076a) (w 0xa4063895b005a 0xe540e0805109de 0x240bf80d702c2 0x1c341268011028a)))) (q (q (q (w 0x44c01e821f0356 0x1dbc12d4025806a 0xb5c0528011004a 0x44c386835b048a) (w 0xf410f81ab003a 0x6dc0044011806a 0x1d5200ec107042a 0x6dc1234025801a)) (q (w 0xd60848008805b 0x2da012c025129d 0x41c07b803d83de 0x240778224808b) (w 0x14614c804512e2 0x41c00688e906e2 0x44c387802512ca 0x88c0b8801c804b))) (q (q (w 0xa5c78c835903f6 0x944a840538226 0x41c0898050804b 0x3443880518e1e) (w 0x944a0894b1286 0x454016806a801b 0x55401a40258022 0xa240828093035a)) (q (w 0x1c3c3aa81430002 0x71c14f402d8532 0x38c0dd80db071a 0x2f8a01ac1090012) (w 0xe540b8895b0b62 0x4144827d006a 0x133c14c802d0eaa 0x341b980110e1e)))))) (q (q (q (q (q (w 0x8040a08008801b 0x24fc0068952805b 0x1c3c0898076801b 0x2544006895880ab) (w 0x6cc0e3822a801b 0x1ae0f780da80cb 0x1c3c14c829b0039 0xa446f801d8226)) (q (w 0x2407b806a80db 0x1be00e800c80d7 0x6dc795802d16ed 0x1c3c14c812b052e) (w 0x1ce08d80290226 0x340c8806f12ce 0x7bc01f800880df 0x2a01fc299038e))) (q (q (w 0xfc01b888719ea 0xde00889610532 0x7401b82531219 0xde006806d00de) (w 0x1b608380dd054d 0x257a035c21500d5 0xde0068037003a 0x34037c0291381)) (q (w 0x48c0fa4037806e 0x1f540df407781ae 0xfc46a819912b6 0x20e008802904a6) (w 0xa6401f826501b5 0x31f448c408984ba 0x267442c88871226 0x256008888d112a)))) (q (q (q (w 0x1a1c04a889b0e25 0x133c04485b10016 0x20e00880830dce 0x133c041810300e5) (w 0x20e006803704a6 0x23ec00586310ff9 0x66406d897904ca 0x1c3c14c829b007e)) (q (w 0x1b9c006808312e6 0x340378011006e 0x30346da400d92a2 0x155437584210caa) (w 0x360068958806f 0x57c0fa81ef1751 0x1c2c080829904ca 0x34a041c00d00df))) (q (q (w 0xf5c1ca81ab04ca 0x1c940808d871582 0x3c6409b40898226 0x5840e38d7f012b) (w 0x20c4a84099826a 0xe1c25d8e0c814b 0xcf436f81370466 0x244c25a814b0132)) (q (w 0x14242528c2b0b16 0x258447e80e50226 0x16c438585eb0202 0x26600883e30e4a) (w 0xf8c053c50911e9 0x2a420040b18022 0x4dc641838f07ae 0x3a42468479006e))))) (q (q (q (q (w 0x14b406f88f50296 0x165c27c80131216 0x264058859b0b1e 0xf8c39285b111ba) (w 0x1c744ad850f0022 0x4043858b2f0172 0x29400681b10d0e 0xd7c111822c806f)) (q (w 0xde01b89508153 0x262059c06f12a1 0x256c1f188dd0042 0x70c49f80110b62) (w 0x1ddc4a880b31892 0x864a9800d006e 0x255201bc05112a1 0x3c6413540998022))) (q (q (w 0xa5c0008289006a 0x254438588dd0532 0x252059c00d0042 0x4c448582970296) (w 0x61c06f86f10cea 0x1344ab8151129e 0x2cc4a880990e16 0x2940068021006e)) (q (w 0xde00e802192a6 0x444aa81a912b5 0x2ec04180370b62 0xde4a9800d0042) (w 0x40401b8d8900e5 0x864a88021001a 0x1c2c089802b05f9 0x14440cf802b8a22)))) (q (q (q (w 0x91a01bc011001a 0x50c0fa404d9726 0x3b441224073820a 0x26b411983d7131e) (w 0x22740a180010512 0x153c039852d0e7a 0x146400a895b0e4a 0x253c1b886f111ba)) (q (w 0x40449f895512ae 0xdc006870b0042 0x40403940158022 0x201c12240378e16) (w 0x1f411981f502fa 0x1f601488dc80e7 0x254c00680bb0029 0xb2c3cb805a802b))) (q (q (w 0x21dc6658279047e 0x130c0d087cf10be 0xf5c4cc825f0c9a 0xcc0d5823b0466) (w 0x50401680ad12e2 0x227c378895b023e 0x44c003802b11be 0xbec2f486290cea)) (q (w 0x40401b88db11ca 0x4400a8021001a 0x202016c0210186 0x8400a80338d0e) (w 0x115a01bc011001a 0xe64130899702f2 0x684457847304e6 0x353c23488991372))))))) (q (q (q (q (q (q (w 0xbec316859b07ba 0x1cc2a886f10bd2 0x4c003802b11be 0xdc46d88e511a6) (w 0x54016870b0202 0x30c008800d0042 0x92c590402d8042 0x166c716897f006f)) (q (w 0xac489896103da 0x1a1c3858253000e 0x34010802d00fa 0x16e00880150cea) (w 0xde008870b006d 0x259c486859b0325 0x21a463b8cc080e7 0xf5c12f8b950342))) (q (q (w 0x25c4138823b0466 0x19d408081610266 0x2164439407d84a6 0x2f0c43789031232) (w 0x16c40ac825f172a 0x1f41ca825d01aa 0x94c003802b00e6 0x1c2c316867500b6)) (q (w 0x54343802d006e 0xca003c00d0042 0x5401083bb0022 0x246a015c00d000e) (w 0x9c411d83d70ed2 0x31cc1ca81610266 0x256c375864b16fa 0x19d40158945006e)))) (q (q (q (w 0x54343800712e6 0x44010800d0202 0x216c034400792a2 0xb6a006c95b09de) (w 0xa8454980531392 0x23a44b2812d03e6 0x1c4ad885b001a 0x207c03d85ca802b)) (q (w 0x21642298edf043a 0xf6433e899d031a 0x2fcc0c0888d112a 0x164c31385e90e26) (w 0x24fc04c86e30e4a 0xf5c00b8cba8043 0x41c2c981fb06b2 0x4412b80930542))) (q (q (w 0xd640e4827e802f 0xa7c0d381750712 0x9640b58a93002e 0x44c08382570542) (w 0x195c0d28818802f 0x34cc05e88530cfe 0x3cc7168e27159a 0x259425b854f0122)) (q (w 0x1c942c985e9002e 0x4c4be86eb11d2 0x5401080111296 0xfc41ac4015800e) (w 0x88c6b8401783f6 0x216c49086628043 0x88c0b8806a8057 0xac4ac402d83f6))))) (q (q (q (q (w 0x24fa015c007002a 0x116a019c01506ea 0x13943678ceb0a66 0x1d0c29f852909ce) (w 0x69c06981e7072a 0x13bc083804501ba 0xde0088113000e 0xdc4b2854f00bd)) (q (w 0x1bac10285091202 0xcc4be89811296 0xac39a87250eea 0x1c2c9801502a2) (w 0xa8414240158022 0x255c17a895a8057 0x6c40334033802a 0x8343248e3a806f))) (q (q (w 0xfc4020893b0116 0x26241ad823107ae 0xe543a181f503f6 0x1140d380d303ce) (w 0x26437580dd02a2 0x1c3408980110b26 0x10610281b10202 0x10404c86eb014d)) (q (w 0x24fc01b87250b26 0xcc00a8957000e 0x4c04480b0806f 0x153c1f187250b26) (w 0x10604e8011129e 0x153c04880771a65 0x90a029c593096e 0x6c402081510a4a)))) (q (q (q (w 0xdc4ab800709de 0x355a00ac0150066 0x5a40b684b50246 0x1c44ad403389ca) (w 0x213c4b24037800e 0x1c00a885b006e 0x8a40ae89a680b7 0x139410c86cf0126)) (q (w 0xbc013853f041a 0x91c3a180050006 0x4c120816b0316 0x4b428489010226) (w 0xdcc4be88e90dd6 0x133c39280070b26 0x24a2001c011020e 0x7546fd864905c2))) (q (q (w 0xe5412388ab005e 0x964120816b034e 0x267411a853f0226 0x22341eb82d111e6) (w 0x95c5f981210302 0x252446d86350c8a 0x164c00189471296 0x1cd43ba8007002a)) (q (w 0x314008810700b6 0x82c3944003802a 0x1a9428489171202 0x23a425b854f0092) (w 0x164c277837312ca 0x441f18725000e 0x16c001806306e2 0xe00a800709de)))))) (q (q (q (q (q (w 0x34c1238745015d 0x44c080815f02d6 0xca002c011040e 0x5ec1428b31021a) (w 0x67c08980130482 0x2374008851f04ae 0xdc400180070b26 0x14a00ac93f002a)) (q (w 0x33c4a7870d0026 0x540018101000e 0x23a2001c0030a1e 0x7144c040158146) (w 0xf5c0938254804f 0x78c29f8415122e 0x347c05f824f05e2 0x256c08d80570ece))) (q (q (w 0xc0148015004e 0xebc3404027800e 0x2b344ee828706fa 0x15542768d611346) (w 0x1bac392859303f2 0xce36e8cba805f 0x126014800b11d1 0x37403681ef0065)) (q (w 0xce0088107011a 0x82029c00b0005 0x2b3448b800907ae 0x7e42aa8127008a) (w 0x25f4480802f0226 0x14a40cf803300a6 0xa42c984ef0092 0x4401380070006)))) (q (q (q (w 0xce001804906ee 0x49c1be83af00e9 0xbc3a189dd159a 0x8c48081f90aaa) (w 0x124019897d0dd6 0xfd42c980270e4a 0x9e00880070006 0x24043d281f9021d)) (q (w 0xc542f98024805f 0x83c3be81db19aa 0x245c1f5802f04ba 0x2c4c0896502ae) (w 0x1c2c980270092 0x59a005c0030052 0x2a012c24b0ec6 0x25fa001c0030176))) (q (q (w 0x2e008897d03be 0x98c4588ab10959 0x6ba013c1a1178e 0x216c01b8965110a) (w 0x4400180070b26 0x25f437181ae805f 0x24fa019c0110b26 0x3c842298a2d0272)) (q (w 0x21641688c730346 0x2fcc0c0899d135a 0x223444588950f72 0x1c942c980e70c62) (w 0xcc4ac864b0dd6 0xbe0178003000e 0x1c4446e89cb0055 0x214472402b899e))))) (q (q (q (q (w 0x95c00240338022 0x4d40a4804c8093 0x301c12f839506be 0x8b414183d70342) (w 0x44c386800501ee 0x13bc02488db0026 0x1a1c01580330b26 0x1c444ad89cb0022)) (q (w 0xb340e54005899e 0x1f3445b80270f82 0x1de40d08bc71216 0x21441eb8f190246) (w 0xa5c0c1835b06be 0x23d4089870d005a 0x164c04c86250412 0x144ad8209164e))) (q (q (w 0x30c0038003005e 0xbc0018007000a 0x1c444e58206800b 0xe6c0b14013899e) (w 0x844312804716a6 0x268c0cb864b0b26 0x1bac325893f040a 0x4c39285930132)) (q (w 0x1c00287350eee 0x1601780030d0e 0x14009c0cf000d 0x81c3e38040804f) (w 0x14017800709de 0x1a1c01387350eee 0x1fc462840058006 0x49c276803101f6)))) (q (q (q (w 0x7e4016832b122e 0x15c104806b1202 0x54005895b0236 0xc003859309de) (w 0x2e002802907ea 0x63c016829702b1 0x444ad811b0ec6 0x1400186870016)) (q (w 0xdc012895a8017 0x1400186870016 0x8c47a400b8022 0x264375864b1a06) (w 0xa446e87250b26 0x1400180070016 0x398a009c0130017 0x3d463e889d135a))) (q (q (w 0x1cd401483f50546 0x2c009804b0022 0x254c0038003000a 0x41c05481f48007) (w 0x9dc48940058226 0x6c40b340078a7e 0x5bc41e829c8017 0x145c10b813d03a6)) (q (w 0x51c0f88e8e8027 0xa5c0db80090992 0x40c089870f0532 0x9ac01a40158022) (w 0xa6438780010512 0x16446e80018052 0xdd404b40258006 0x25a012c02512b2)))))))) (q (q (q (q (q (w 0xc02c80130eaa 0x964a8802512b2 0x94005c76b0015 0x2012c00300b2) (w 0x944ab40018026 0x32c0f78d7e8027 0x8413281d101b6 0x35fc15a803c804b)) (q (w 0x9940aa801703f6 0x960898021004a 0x36c6bf807f04c9 0x71c04380c103b2) (w 0x24a012c0251e32 0x147465d805d027e 0x11408388dd04ae 0x2ac00880590226))) (q (q (w 0x42c00940278006 0x9c001822f0006 0x3b401289168053 0x259442d84b70086) (w 0x9c014815106ea 0x44c00180590026 0x25c00180590016 0xc02c800b12b2)) (q (w 0x446e400b92ae 0x64a8800300b2 0x2c40a83ff1a19 0x7bc01c80b68027) (w 0x540b8817d12e2 0x256c02c81130e1e 0x25441ba81250006 0x4c4be40158002)))) (q (q (q (w 0x96008837500aa 0x1382013c3fd0575 0x4645c08869115e 0x258447e83a901ca) (w 0x2052014c0110016 0xae00583ff07ee 0xac00580270025 0x14403780290027)) (q (w 0x1c2c28a871d0c46 0x1641fa80250202 0x4c4b540258006 0x440008015004a) (w 0x1dfc3e280f88003 0x2c33a8e86802b 0x24fc1098958804b 0x52013c0030002))) (q (q (w 0x170400c40158036 0x25c200cc0010006 0x5641198065003e 0x449f401b8e1e) (w 0x23f406c8712803f 0x2c151891312c2 0x52014c0110dc6 0xf046d188270142)) (q (w 0xa944cb88771166 0x21ec4348a7910da 0x1c9433a8a09004a 0xa4005864b0dc6) (w 0x36c132801b04be 0xa6401f829b1136 0x7c3878253003a 0xc02c80010d0e))))) (q (q (q (q (w 0x9c008800b0032 0x36006800192a2 0x240b28145002d 0x244c1f5802100d6) (w 0x266c4d6809f00c2 0x652004c88d1116 0x1474094818b000e 0x40668961020e)) (q (w 0xc02c800d0dc6 0x4c00881130eaa 0x243894007801a 0x251c44d802311fa) (w 0x33400586870b82 0x1c00686e30002 0xc02c8113008a 0x27f409940078022))) (q (q (w 0x265c4ce8c73072a 0x192c3188713111a 0x1b8c0058107000e 0x28401d4007801a) (w 0x16433a85e90afe 0x26746398a79132e 0x224c43e8827111a 0x26b44b0864b0e4a)) (q (w 0x3437187131116 0x2c34380071142 0x440008003019a 0xe5418685f8800f) (w 0x1c74069823b0c46 0x1b3c36e8239083e 0x15d406e809b09ca 0xc28d81070016)))) (q (q (q (w 0x23dc03c88ec8013 0x2562006c0010016 0x13c0014013800e 0x343200ac0130002) (w 0x5439a800b0a5a 0x6ac1eb80990012 0x140cf8a93029e 0x13bc001851b008a)) (q (w 0x4c38681130002 0xa004c011002a 0x244a003c007045e 0x4005896100f2) (w 0x4d200bc011002a 0x22bc1ca899713fa 0xd6c1eb880d1a1a 0x18941fc8b9504be))) (w 0x4c38681130cea 0x6600a800b0c96 0x241f18007002e 0x4c011002a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,86),(1,224),(2,135254225633320),(3,24),(4,10603733032),(5,112),(6,7822131141764270227481),(7,1121520015226675240),(8,229),(9,248),(10,124),(11,116558836563993),(12,7785455681),(34,117109934825512),(44,1843241),(60,4612194973019741085721),(71,136904298897472),(137,179),(207,125358822826131),(333,135252883775528),(497,125358553669749),(607,37783433354946641343520793),(1726,87421309042820),(1763,9445746381771073093791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696085 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x24009808f0005 0x2c03c894e8037 0x1c00d80150002 0x3c25f800c803b) (w 0xc4868909096e 0x2439280130002 0x6c00380170c96 0x600e80150016)) (q (w 0x114002819f1af9 0x1c3408980030a36 0x1600880010026 0x541f1801912a9) (w 0x371a002c011000a 0xc3b7829b07d6 0x24fc00080130e1a 0x18059000a))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h51 h63 h64 h91 h100 h115
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3614,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z794,(R Z1630 u64 64),Z2583⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,Z1021,(R u37 Z1974 37),Z2842⟩,⟨⟨Z495,Z3958,Z495,Z495⟩,Z1213,Z2205,(R u121 Z2978 121)⟩,⟨⟨Z645,Z4162,Z645,Z645⟩,(R u21 Z1455 21),Z2374,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,Z1729,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R Z352 u69 69),Z3875,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1076,Z2045,Z2900⟩,⟨⟨Z511,Z4023,Z511,Z511⟩,Z1230,Z2268,(R Z3104 u92 92)⟩,⟨Z678,Z1511,(R u63 Z2398 63),Z3410⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,(R (R (R Z1815 u97 97) u100 100) u115 115),Z2691⟩,⟨⟨(R u1 Z414 1),Z3903,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1128,(R u121 Z2093 121),(R u121 Z2930 121)⟩,⟨⟨Z547,Z4068,Z547,Z547⟩,Z1305,Z2330,(R Z3184 u64 64)⟩,⟨Z730,Z1538,Z2435,Z3467⟩⟩,⟨⟨⟨Z173,Z3776,Z173,Z173⟩,(R u51 Z943 51),(R u101 Z1934 101),Z2792⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u85 Z1168 85),Z2156,Z2946⟩,⟨⟨Z604,Z4116,Z604,Z604⟩,(R (R u91 Z1392 91) u92 92),Z2353,Z3302⟩,⟨Z775,(R u63 Z1573 63),Z2484,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3620,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z798,Z1641,Z2590⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,Z1031,(R u101 Z1988 101),Z2862⟩,⟨⟨Z499,Z3966,Z499,Z499⟩,Z1217,Z2220,(R u121 Z2982 121)⟩,⟨Z651,(R u85 Z1481 85),Z2380,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1755,(R u51 Z2651 51)⟩,⟨⟨Z369,Z3879,Z369,Z369⟩,(R u21 Z1081 21),Z2057,Z2908⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,(R u57 Z1245 57),(R Z2274 u100 100),(R u57 Z3112 57)⟩,⟨Z698,Z1516,Z2409,Z3425⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R u101 Z1895 101),Z2753⟩,⟨⟨(R u65 Z434 65),Z3909,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨(R u91 Z555 91),Z4075,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1336 u92 92),Z2336,Z3205⟩,⟨Z748,Z1542,(R Z2457 u44 44),Z3501⟩⟩,⟨⟨⟨Z181,Z3786,Z181,Z181⟩,(R u91 Z970 91),(R u101 Z1938 101),Z2796⟩,⟨⟨Z474,Z3937,Z474,Z474⟩,Z1180,Z2167,(R u57 Z2950 57)⟩,⟨⟨Z613,Z4124,Z613,Z613⟩,(R u28 Z1407 28),Z2359,Z3306⟩,⟨Z781,(R u91 Z1584 91),(R u57 (R u51 Z2490 51) 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,Z807,Z1652,(R u51 Z2600 51)⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,(R Z1039 u92 92),(R u101 Z1999 101),Z2875⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,Z1221,Z2252,Z3052⟩,⟨Z660,(R u85 Z1490 85),Z2387,Z3337⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,Z823,(R (R Z1761 u97 97) u100 100),Z2658⟩,⟨⟨Z401,Z3883,Z401,Z401⟩,(R u85 Z1105 85),(R Z2062 u100 100),(R u57 Z2915 57)⟩,⟨⟨(R Z536 u27 27),Z4039,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u121 Z1268 121),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨Z718,Z1521,Z2417,Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R u37 Z1907 37),Z2767⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1144 21),Z2135,(R u121 Z2938 121)⟩,⟨⟨Z565,(R (R Z4104 u36 36) u100 100),Z565,Z565⟩,(R Z1340 u92 92),Z2342,Z3209⟩,⟨Z753,Z1546,(R (R Z2461 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3797,(R Z192 u100 100),(R Z192 u100 100)⟩,Z990,Z1958,(R Z2804 u117 117)⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,Z1193,Z2185,(R u57 Z2954 57)⟩,⟨⟨(R Z617 u92 92),Z4131,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u28 Z1411 28),Z2366,Z3310⟩,⟨Z786,(R u91 Z1596 91),Z2553,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1656,(R u51 Z2613 51)⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,(R u85 Z1060 85),Z2025,(R Z2884 u64 64)⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,Z1225,Z2259,(R Z3100 u92 92)⟩,⟨(R Z669 u69 69),Z1503,Z2391,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,Z829,(R (R Z1787 u33 33) u36 36),(R Z2673 u36 36)⟩,⟨⟨Z405,Z3895,Z405,Z405⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z543,Z4046,Z543,Z543⟩,Z1288,(R u101 Z2313 101),(R Z3179 u64 64)⟩,⟨Z722,Z1532,(R Z2431 u127 127),Z3447⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,(R Z932 u81 81),(R u37 Z1912 37),(R Z2776 u53 53)⟩,⟨⟨Z462,Z3923,Z462,Z462⟩,(R u85 Z1157 85),(R Z2141 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z595,(R (R Z4111 u36 36) u100 100),Z595,Z595⟩,(R (R u91 Z1388 91) u92 92),Z2347,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z761,(R u63 Z1557 63),Z2473,Z3521⟩⟩,⟨⟨⟨Z284,Z3827,Z284,Z284⟩,Z1012,(R u37 Z1969 37),(R u63 Z2814 63)⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,Z1199,(R (R Z2195 u44 44) u59 59),(R u121 Z2974 121)⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,(R u28 (R Z1416 u27 27) 28),Z2370,(R Z3315 u127 127)⟩,⟨Z790,Z1608,Z2567,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,Z1635,Z2586⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R u101 Z1985 101),(R (R (R Z2853 u115 115) u117 117) u127 127)⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1214,Z2217,(R u121 Z2979 121)⟩,⟨⟨Z647,Z4163,Z647,Z647⟩,(R u21 Z1458 21),Z2375,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,Z1732,Z2647⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,(R u21 Z1077 21),Z2046,Z2901⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,Z1231,(R Z2270 u100 100),Z3105⟩,⟨Z683,Z1512,(R u63 Z2399 63),Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z904 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R u1 Z417 1),(R (R Z3906 u36 36) u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨(R u91 Z548 91),Z4069,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1313,Z2332,Z3188⟩,⟨Z736,Z1539,Z2437,Z3471⟩⟩,⟨⟨⟨Z175,Z3778,Z175,Z175⟩,(R (R Z957 u17 17) u27 27),(R u101 Z1935 101),Z2793⟩,⟨⟨Z471,Z3931,Z471,Z471⟩,(R u85 Z1169 85),Z2164,(R u57 Z2947 57)⟩,⟨⟨Z606,Z4120,Z606,Z606⟩,(R u91 Z1393 91),Z2354,Z3303⟩,⟨Z777,(R Z1574 u27 27),Z2485,Z3560⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,Z804,Z1642,Z2591⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,(R Z1036 u92 92),(R u101 Z1995 101),Z2865⟩,⟨⟨Z500,(R (R Z3969 u36 36) u100 100),Z500,Z500⟩,Z1218,Z2221,(R u121 Z3028 121)⟩,⟨Z654,(R u85 Z1482 85),Z2382,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1758,(R u51 Z2652 51)⟩,⟨⟨Z374,Z3880,Z374,Z374⟩,(R u21 Z1085 21),(R Z2058 u100 100),Z2909⟩,⟨⟨Z525,Z4032,Z525,Z525⟩,(R u57 Z1254 57),(R Z2275 u100 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z700,Z1518,Z2412,Z3428⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2764⟩,⟨⟨(R u65 Z437 65),Z3910,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨(R u91 Z557 91),Z4076,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1337 u92 92),Z2339,Z3206⟩,⟨Z749,Z1543,(R (R Z2458 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,(R u91 Z979 91),(R u101 Z1939 101),Z2797⟩,⟨⟨Z475,Z3938,Z475,Z475⟩,Z1182,Z2168,(R u57 Z2951 57)⟩,⟨⟨(R Z614 u92 92),Z4125,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u28 Z1408 28),Z2361,Z3307⟩,⟨Z783,(R u91 Z1585 91),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,Z808,(R Z1653 u92 92),(R u51 Z2601 51)⟩,⟨⟨Z332,Z3862,Z332,Z332⟩,(R Z1040 u92 92),Z2009,Z2878⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,Z1222,Z2253,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨(R Z665 u69 69),Z1496,(R u63 Z2388 63),Z3339⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,Z824,Z1765,Z2660⟩,⟨⟨Z402,Z3884,Z402,Z402⟩,(R u85 Z1106 85),(R Z2063 u100 100),(R u57 Z2917 57)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,(R u121 Z1271 121),Z2299,(R (R Z3155 u117 117) u127 127)⟩,⟨Z719,Z1527,Z2421,Z3439⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,Z929,(R u37 Z1908 37),Z2768⟩,⟨⟨(R u65 Z447 65),Z3918,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1145 21),(R Z2138 u44 44),(R u121 Z2939 121)⟩,⟨⟨Z566,(R (R Z4105 u36 36) u100 100),Z566,Z566⟩,(R u91 Z1384 91),Z2343,Z3210⟩,⟨Z755,Z1550,Z2465,Z3515⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3816,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u28 Z991 28),(R u37 Z1959 37),Z2806⟩,⟨⟨Z479,Z3946,Z479,Z479⟩,Z1194,(R (R Z2191 u44 44) u59 59),(R u57 Z2955 57)⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,(R u28 Z1412 28),Z2367,(R Z3311 u127 127)⟩,⟨Z787,(R Z1603 u127 127),Z2562,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,Z812,(R Z1657 u92 92),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,(R u85 Z1062 85),Z2031,(R Z2885 u64 64)⟩,⟨⟨Z508,Z4017,Z508,Z508⟩,Z1226,Z2261,(R Z3101 u92 92)⟩,⟨(R Z670 u69 69),Z1504,(R u63 Z2392 63),Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,Z883,Z1809,Z2684⟩,⟨⟨Z406,Z3896,Z406,Z406⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u91 Z544 91),Z4047,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1294,(R u101 Z2317 101),(R Z3180 u64 64)⟩,⟨Z723,Z1533,(R Z2432 u127 127),Z3449⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z933 u81 81),(R u37 Z1913 37),(R Z2778 u53 53)⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,(R u85 Z1158 85),Z2142,(R u121 Z2943 121)⟩,⟨⟨Z596,(R (R Z4112 u36 36) u100 100),Z596,Z596⟩,(R (R u91 Z1389 91) u92 92),Z2348,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z771,(R u63 Z1562 63),Z2478,Z3524⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,Z1016,(R u37 Z1970 37),(R u63 Z2815 63)⟩,⟨⟨Z489,Z3952,Z489,Z489⟩,Z1200,(R Z2196 u59 59),(R u121 Z2975 121)⟩,⟨⟨Z630,Z4144,Z630,Z630⟩,Z1447,Z2371,Z3317⟩,⟨Z791,Z1609,Z2571,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1636,Z2588⟩,⟨⟨(R Z297 u69 69),Z3837,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1025,(R u101 Z1986 101),(R (R (R Z2858 u115 115) u117 117) u127 127)⟩,⟨⟨Z497,Z3963,Z497,Z497⟩,Z1215,Z2218,(R u121 Z2980 121)⟩,⟨⟨Z648,Z4165,Z648,Z648⟩,Z1470,Z2377,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,Z817,(R (R Z1734 u33 33) u36 36),(R u51 Z2648 51)⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,(R u21 Z1078 21),Z2051,Z2906⟩,⟨⟨Z516,Z4025,Z516,Z516⟩,Z1235,(R Z2271 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z693,Z1513,(R u63 Z2401 63),Z3420⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,Z920,(R u101 Z1889 101),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u1 Z420 1),Z3907,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨(R u91 Z550 91),Z4070,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1331,Z2333,Z3200⟩,⟨Z741,Z1540,Z2439,Z3488⟩⟩,⟨⟨⟨Z178,Z3780,Z178,Z178⟩,(R u91 Z967 91),(R u101 Z1936 101),Z2794⟩,⟨⟨Z472,Z3932,Z472,Z472⟩,(R u85 Z1170 85),Z2165,(R u57 Z2948 57)⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,(R u28 Z1405 28),Z2356,Z3304⟩,⟨Z779,(R u91 Z1580 91),Z2486,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,Z805,Z1646,Z2592⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,(R Z1037 u92 92),(R u101 Z1996 101),Z2869⟩,⟨⟨Z501,Z3970,Z501,Z501⟩,Z1219,Z2222,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z656,(R u85 Z1487 85),Z2383,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,(R (R Z1759 u97 97) u100 100),(R u51 Z2654 51)⟩,⟨⟨Z376,Z3881,Z376,Z376⟩,(R u85 Z1103 85),(R Z2059 u100 100),Z2910⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,(R (R Z1256 u17 17) u27 27),Z2276,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z702,Z1519,Z2413,Z3430⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,Z1905,Z2765⟩,⟨⟨(R u65 Z440 65),Z3914,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1141 21),(R Z2112 u97 97),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z558 91),Z4077,(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1338 u92 92),Z2340,Z3207⟩,⟨Z751,Z1544,(R Z2459 u64 64),Z3506⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3789,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z985 u81 81) u115 115),(R u101 Z1940 101),(R Z2802 u117 117)⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,Z1187,Z2169,(R u57 Z2952 57)⟩,⟨⟨(R Z615 u92 92),Z4129,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 Z1409 28),Z2362,Z3308⟩,⟨Z784,Z1587,Z2541,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,Z809,(R Z1654 u92 92),(R u51 Z2604 51)⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,(R Z1041 u92 92),Z2011,(R Z2880 u64 64)⟩,⟨⟨Z505,Z3977,Z505,Z505⟩,Z1223,Z2255,Z3095⟩,⟨(R Z666 u69 69),Z1500,Z2389,Z3341⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R u1 Z99 1),(R u1 Z99 1)⟩,Z825,(R u51 Z1782 51),Z2662⟩,⟨⟨Z403,Z3885,Z403,Z403⟩,(R u85 Z1107 85),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z541 91),Z4041,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),Z3158⟩,⟨Z720,Z1529,Z2426,Z3445⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,(R Z930 u81 81),(R u37 Z1910 37),Z2770⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,Z1154,(R Z2139 u44 44),(R u121 Z2940 121)⟩,⟨⟨(R Z587 u44 44),(R (R Z4106 u36 36) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1385 91),Z2345,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z757,Z1551,Z2467,Z3517⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R u28 Z994 28),(R u37 Z1960 37),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z480,(R (R Z3949 u36 36) u100 100),Z480,Z480⟩,Z1196,(R (R Z2193 u44 44) u59 59),(R u57 Z2956 57)⟩,⟨⟨Z619,Z4137,Z619,Z619⟩,(R u28 Z1413 28),Z2368,(R Z3313 u127 127)⟩,⟨Z788,Z1606,Z2563,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,Z813,(R Z1658 u92 92),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R Z348 u69 69),Z3873,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1066 85),(R Z2033 u36 36),Z2888⟩,⟨⟨Z509,Z4019,Z509,Z509⟩,Z1227,Z2262,(R Z3102 u92 92)⟩,⟨Z671,Z1507,(R u63 Z2394 63),Z3390⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,Z898,(R (R (R Z1812 u97 97) u100 100) u115 115),Z2686⟩,⟨⟨(R u1 Z408 1),Z3897,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,Z1296,Z2325,(R Z3181 u64 64)⟩,⟨Z724,Z1536,(R Z2433 u127 127),Z3458⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z934 u81 81),(R u101 Z1932 101),Z2790⟩,⟨⟨Z465,(R (R Z3928 u36 36) u100 100),Z465,Z465⟩,(R u85 Z1166 85),(R Z2143 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z598,Z4114,Z598,Z598⟩,(R (R u91 Z1390 91) u92 92),Z2349,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z772,(R u63 Z1563 63),Z2482,Z3525⟩⟩,⟨⟨⟨Z288,Z3829,Z288,Z288⟩,Z1018,(R u37 Z1971 37),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,Z1201,Z2200,(R u121 Z2976 121)⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),Z2372,Z3318⟩,⟨Z792,(R u28 Z1611 28),Z2579,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1640,Z2589⟩,⟨⟨(R Z298 u69 69),Z3840,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1027,(R u101 Z1987 101),Z2859⟩,⟨⟨Z498,Z3964,Z498,Z498⟩,Z1216,Z2219,(R u121 Z2981 121)⟩,⟨Z650,(R u85 Z1475 85),Z2379,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,(R (R Z1735 u33 33) u36 36),(R u51 Z2649 51)⟩,⟨⟨Z363,Z3878,Z363,Z363⟩,(R u21 Z1080 21),Z2052,Z2907⟩,⟨⟨Z519,Z4026,Z519,Z519⟩,(R u57 Z1242 57),(R Z2273 u100 100),(R u57 Z3111 57)⟩,⟨Z697,Z1515,(R u63 Z2402 63),Z3424⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,Z922,(R u101 Z1891 101),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z429,Z3908,Z429,Z429⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z554 91),Z4071,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1335 u92 92),Z2335,Z3204⟩,⟨Z747,Z1541,(R (R Z2456 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨Z179,Z3784,Z179,Z179⟩,Z968,(R u101 Z1937 101),Z2795⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R u85 Z1171 85),Z2166,(R u57 Z2949 57)⟩,⟨⟨(R Z612 u92 92),Z4122,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1406 28),Z2358,Z3305⟩,⟨Z780,Z1582,Z2487,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,Z806,Z1648,Z2593⟩,⟨⟨(R Z323 u5 5),Z3860,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1038,(R u101 Z1998 101),Z2871⟩,⟨⟨Z502,Z3971,Z502,Z502⟩,Z1220,Z2250,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z657,(R u85 Z1488 85),(R u63 Z2385 63),Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,(R (R Z1760 u97 97) u100 100),(R u51 Z2656 51)⟩,⟨⟨Z400,Z3882,Z400,Z400⟩,(R u85 Z1104 85),(R Z2060 u100 100),Z2911⟩,⟨⟨(R Z533 u27 27),(R (R Z4038 u36 36) u100 100),(R Z533 u27 27),(R Z533 u27 27)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨Z710,Z1520,Z2415,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R u37 Z1906 37),Z2766⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1142 21),Z2117,(R u121 Z2937 121)⟩,⟨⟨Z560,(R (R Z4103 u36 36) u100 100),Z560,Z560⟩,Z1339,Z2341,Z3208⟩,⟨Z752,Z1545,(R (R Z2460 u44 44) u64 64),Z3508⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3791,(R Z190 u100 100),(R Z190 u100 100)⟩,Z989,(R u101 Z1941 101),(R Z2803 u117 117)⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,Z1191,Z2170,(R u57 Z2953 57)⟩,⟨⟨(R Z616 u92 92),Z4130,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u28 Z1410 28),Z2365,Z3309⟩,⟨Z785,(R u91 Z1591 91),Z2547,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,(R Z1655 u92 92),(R u51 Z2606 51)⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2019,(R Z2881 u64 64)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,Z1224,Z2256,Z3099⟩,⟨(R Z668 u69 69),Z1501,(R u63 Z2390 63),Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,Z827,(R u51 Z1785 51),Z2665⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z542,Z4042,Z542,Z542⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2311 101),Z3166⟩,⟨Z721,Z1530,(R Z2429 u127 127),Z3446⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,(R Z931 u81 81),(R u37 Z1911 37),Z2771⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u85 Z1156 85),(R Z2140 u44 44),(R u121 Z2941 121)⟩,⟨⟨Z592,(R (R Z4110 u36 36) u100 100),Z592,Z592⟩,(R u91 Z1387 91),Z2346,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z760,Z1553,Z2471,Z3519⟩⟩,⟨⟨⟨Z261,Z3826,Z261,Z261⟩,(R u28 Z1007 28),(R u37 Z1961 37),(R u51 Z2812 51)⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,Z1197,(R (R Z2194 u44 44) u59 59),(R u121 Z2973 121)⟩,⟨⟨Z621,Z4138,Z621,Z621⟩,(R u28 Z1414 28),Z2369,(R Z3314 u127 127)⟩,⟨Z789,(R u28 Z1607 28),Z2565,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,Z1712,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R Z349 u69 69),Z3874,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2034 u36 36),Z2897⟩,⟨⟨Z510,(R (R Z4022 u36 36) u100 100),Z510,Z510⟩,Z1228,Z2265,(R Z3103 u92 92)⟩,⟨Z674,Z1510,Z2395,Z3399⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,Z899,(R (R (R Z1814 u97 97) u100 100) u115 115),Z2688⟩,⟨⟨(R u1 Z411 1),Z3901,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u91 Z546 91),(R (R Z4067 u36 36) u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u28 Z1300 28),Z2329,Z3183⟩,⟨Z727,Z1537,(R Z2434 u127 127),Z3460⟩⟩,⟨⟨⟨Z172,Z3775,Z172,Z172⟩,Z936,(R u101 Z1933 101),Z2791⟩,⟨⟨Z466,Z3929,Z466,Z466⟩,(R u85 Z1167 85),Z2154,(R u121 Z2945 121)⟩,⟨⟨Z600,Z4115,Z600,Z600⟩,(R (R u91 Z1391 91) u92 92),Z2351,Z3301⟩,⟨Z773,(R u63 Z1569 63),Z2483,Z3540⟩⟩,⟨⟨⟨Z289,Z3830,Z289,Z289⟩,Z1019,(R u37 Z1972 37),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z492,Z3957,Z492,Z492⟩,Z1202,Z2203,(R u121 Z2977 121)⟩,⟨⟨(R Z644 u5 5),Z4146,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1452 21),Z2373,Z3319⟩,⟨Z793,(R u28 Z1617 28),Z2580,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
