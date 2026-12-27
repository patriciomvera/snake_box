import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2507254 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15772057652) (lf 286725) (lf 286725)) (lf 1098981675319574692) (lf 14967070875) (lf 141304358969569)) (node (node (lf 3422724115) (lf 17046683734) (lf 3422724115) (lf 3422724115)) (lf 69823216607263) (lf 141302345490649) (lf 3547567)) (node (lf 123708011454621) (lf 57729796874309) (lf 62129856897071) (lf 3424633)) (node (lf 1417261) (lf 53331750412305) (lf 8523817079) (lf 14227767326))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 12819341499) (lf 105180088500219139439820828) (lf 3350935)) (node (node (lf 117110136283269) (lf 16643981419) (lf 117110136283269) (lf 117110136283269)) (lf 141300197744817) (lf 134156258132132) (lf 3359055)) (node (lf 10773096719422698307588) (lf 876623) (lf 62129856716849) (lf 3441023)) (node (lf 1433647) (lf 941365585509941392) (lf 8523849851) (lf 1597475))) (node (node (node (lf 110510650499205) (lf 16643981379) (lf 110510650499205) (lf 110510650499205)) (lf 33538661785629) (lf 9298167940976811278492) (lf 3473695)) (node (lf 1286173) (lf 1728707) (lf 130857387475110) (lf 3211615)) (node (lf 11745435815) (lf 7315497029) (lf 1007667) (lf 126453501706256)) (node (lf 62125695688745) (lf 12544308438262509764628) (lf 14020088513050675347516) (lf 917539))) (node (node (node (lf 95118293049477) (lf 14227783764) (lf 95118293049477) (lf 95118293049477)) (lf 139101174472877) (lf 69825364353055) (lf 3375413)) (node (lf 10551960982613844549646) (lf 56630151028807) (lf 1941739) (lf 3211631)) (node (lf 385069) (lf 5302181903) (lf 8389599349) (lf 123155772080156)) (node (lf 106114751733905) (lf 136904298930389) (lf 9445872510601273245884) (lf 126455112319016)))) (node (node (node (node (lf 13020446852) (lf 139650057355316) (lf 13020446852) (lf 13020446852)) (lf 1098981675319459988) (lf 53332555817045) (lf 141304224751809)) (node (node (lf 46731190509573) (lf 15033303136) (lf 46731190509573) (lf 46731190509573)) (lf 17114341567) (lf 141302345441441) (lf 3342661)) (node (lf 123708011454609) (lf 12101532530700077006856) (lf 69826438291503) (lf 3539321)) (node (lf 7315234853) (lf 62128917192777) (lf 8523800663) (lf 876574))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16845856923) (lf 121510733455517) (lf 3547567)) (node (node (lf 1319049) (lf 17046683755) (lf 1319049) (lf 1319049)) (lf 869299194305052832) (lf 134156257886372) (lf 3424597)) (node (lf 11611218085) (lf 1794253) (lf 111225344864161882050265136) (lf 9663922192)) (node (lf 7449600047) (lf 6107603027) (lf 8523833403) (lf 13423108168))) (node (node (node (lf 11342585993) (lf 17046683715) (lf 11342585993) (lf 11342585993)) (lf 95507501207548606221221916) (lf 53332690034719) (lf 3326245)) (node (lf 51131384602653) (lf 46734143692805) (lf 62129454243881) (lf 3440993)) (node (lf 1035923583082487970) (lf 15906513101) (lf 2056437) (lf 138548129792016)) (node (lf 62126769446957) (lf 8117540287063797563540) (lf 14020088509751603462204) (lf 16912449571))) (node (node (node (lf 9961593105864873598982) (lf 15772319828) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 139100905971869) (lf 123160269373646) (lf 3506485)) (node (lf 53328528793629) (lf 56630687948871) (lf 1941613) (lf 3408241)) (node (lf 876603) (lf 14027448519) (lf 8389566517) (lf 10469900316)) (node (lf 1466419) (lf 16711885013) (lf 14093884496544902398014) (lf 136350717116456)))) (node (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 12752142502) (lf 53332555767885) (lf 1157564759124213952)) (node (node (lf 12147990677) (lf 15435915366) (lf 12147990677) (lf 12147990677)) (lf 1144019871287689390) (lf 9445746397715736690848) (lf 3424585)) (node (lf 417827) (lf 119310502125705) (lf 140203773452463) (lf 3391869)) (node (lf 12685025453) (lf 101553901283135817486237712) (lf 141303956283609) (lf 16912449566))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 33539064504349) (lf 123709890928797) (lf 3375377)) (node (node (lf 14563942537) (lf 17046683760) (lf 14563942537) (lf 14563942537)) (lf 1153027620096835744) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 12148121765) (lf 1925327) (lf 1007733) (lf 98965710602256)) (node (lf 11879702671) (lf 14698586323) (lf 17114816731) (lf 1335382))) (node (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (lf 139101174472891) (lf 69825498701903) (lf 3162411)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 66528037642313) (lf 3539297)) (node (lf 89464347790445215167578120) (lf 15906611405) (lf 2056419) (lf 92369446043676)) (node (lf 91880723694654925561987088) (lf 9003002018649834291348) (lf 141304224653501) (lf 98967321215016))) (node (node (node (lf 82209907429036952849072136) (lf 139652204838996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3277117)) (node (lf 53328528777233) (lf 127007486189767) (lf 13429734148749316948012) (lf 3506545)) (node (lf 1532077) (lf 16040714439) (lf 16712114389) (lf 286750)) (node (lf 1532083) (lf 16711885001) (lf 1153061709118554334) (lf 12080144436)))) (node (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 8120705065) (lf 53332555702301) (lf 3187075)) (node (node (lf 14295670933) (lf 138553901154406) (lf 14295670933) (lf 14295670933)) (lf 11806208975238779502624) (lf 1892579) (lf 3195211)) (node (lf 1466531) (lf 936859236700815496) (lf 1076488969238724782) (lf 3506557)) (node (lf 11611185293) (lf 123709085556937) (lf 16712106200) (lf 12080021539))) (node (node (node (lf 40134925950981) (lf 1597547) (lf 40134925950981) (lf 40134925950981)) (lf 35738221977629) (lf 121510330736797) (lf 3440925)) (node (lf 32437673631771) (lf 680003) (lf 131407143297191) (lf 3539287)) (node (lf 1368103) (lf 5436448837) (lf 974931) (lf 109960827043856)) (node (lf 16040452263) (lf 12544308438262509879364) (lf 2072701) (lf 15436374118))) (node (node (node (lf 86321394720901) (lf 13422690376) (lf 86321394720901) (lf 86321394720901)) (lf 106115557138605) (lf 69825364451359) (lf 3326251)) (node (lf 34636831121435) (lf 14295801989) (lf 893035) (lf 3457383)) (node (lf 792726454291169416) (lf 7449747535) (lf 1859763) (lf 13087506460)) (node (lf 106114751783057) (lf 1540295949585891398) (lf 9445872513900345131196) (lf 109962437656616))) (node (node (node (lf 7674638247921714299016) (lf 1925206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 69823350956091) (lf 1585320401457250336) (lf 3408193)) (node (lf 10805813393) (lf 44535120453701) (lf 1135037413930401964) (lf 3506547)) (node (lf 1925295) (lf 1712209) (lf 16980549813) (lf 12885426206)) (node (lf 93091568025196665124454420) (lf 8255168603) (lf 1148555359906676926) (lf 12080300084))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080513076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1098981675319574676) (lf 14698569883) (lf 141304358969537)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 12953575611) (lf 123709890961617) (lf 3178821)) (node (lf 12953329809) (lf 12101532530700077023300) (lf 69826572574799) (lf 3449251)) (node (lf 3288703013) (lf 53331750395977) (lf 8121147495) (lf 704542))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3416479)) (node (node (lf 1319061) (lf 16644923512) (lf 1319061) (lf 1319061)) (lf 106115557105825) (lf 129757540286628) (lf 3211601)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 62129722499121) (lf 3506559)) (node (lf 3288719399) (lf 1008921229322190992) (lf 8389615707) (lf 1335363))) (node (node (node (lf 11342520453) (lf 16644595832) (lf 11342520453) (lf 11342520453)) (lf 68723570810925) (lf 1826911) (lf 3522847)) (node (lf 51129237069845) (lf 1859779) (lf 1071983720075411622) (lf 3318163)) (node (lf 127005338443943) (lf 7315496973) (lf 811091) (lf 15771762704)) (node (lf 62125695688721) (lf 121510599237843) (lf 14020088513050675216444) (lf 1335408))) (node (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 139101174472861) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 1318945) (lf 56630687899719) (lf 1958123) (lf 3285391)) (node (lf 368675) (lf 7449862223) (lf 8121131093) (lf 126454307012636)) (node (lf 864788446912544936) (lf 15101272277) (lf 2089087) (lf 11275165736)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 1564851) (lf 68725987057755) (lf 141304224555201)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 140200686117039) (lf 9445746397716005191888) (lf 3260743)) (node (lf 1335331) (lf 119310502125765) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 4094009357) (lf 53331750363153) (lf 7986798679) (lf 1925150))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (lf 9224227824150620029082) (lf 139103053766813) (lf 3383707)) (node (node (lf 1777825) (lf 17047576702) (lf 1777825) (lf 1777825)) (lf 1153027620231151792) (lf 1892455) (lf 3490133)) (node (lf 99517145063557) (lf 1925325) (lf 13577312605488242360368) (lf 9663963152)) (node (lf 7449468943) (lf 5704933395) (lf 17114833147) (lf 14227767331))) (node (node (node (lf 13490069641) (lf 17047249022) (lf 13490069641) (lf 13490069641)) (lf 95509714830349899919622172) (lf 53332690001999) (lf 3260711)) (node (lf 33537050976269) (lf 11953832472922519257092) (lf 66527500755017) (lf 3473761)) (node (lf 1384489) (lf 14027432077) (lf 2007267) (lf 10469228572)) (node (lf 62126769446953) (lf 9003002018649834406036) (lf 141304224768221) (lf 16912769148))) (node (node (node (lf 13825851535) (lf 14227996756) (lf 13825851535) (lf 13825851535)) (lf 139100905906333) (lf 139652943790286) (lf 3522869)) (node (lf 35736342749201) (lf 56630151012359) (lf 68727060930637) (lf 3441009)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 7852433461) (lf 136349911810076)) (node (lf 11289668610479358230546) (lf 136904298930377) (lf 14093884496544365527102) (lf 138549740404776)))) (node (node (node (node (lf 4630683653) (lf 12885606464) (lf 4630683653) (lf 4630683653)) (lf 4362510377) (lf 68725987057749) (lf 1157564758855778496)) (node (node (lf 14295474325) (lf 15772467302) (lf 14295474325) (lf 14295474325)) (lf 1581121) (lf 9445746396616225063072) (lf 3457353)) (node (lf 811043) (lf 119310502109321) (lf 131407143362735) (lf 3416479)) (node (lf 11879686285) (lf 123709085573321) (lf 140754200461528) (lf 17046683678))) (node (node (node (lf 40133315338247) (lf 15033983072) (lf 40133315338247) (lf 40133315338247)) (lf 68723570860085) (lf 123709890863261) (lf 3522833)) (node (node (lf 118757994430600) (lf 138555109113976) (lf 118757994430600) (lf 118757994430600)) (lf 1597507) (lf 108203214755541699262988326) (lf 3424599)) (node (lf 11611185285) (lf 1794243) (lf 958563) (lf 105562780467216)) (node (lf 16040468655) (lf 119860996235458) (lf 17114816699) (lf 15033172003))) (node (node (node (lf 24740957921293) (lf 126457259802696) (lf 24740957921293) (lf 24740957921293)) (lf 103916399665309) (lf 69825498701855) (lf 3195179)) (node (lf 8117414157133615939732) (lf 13490495621) (lf 66528037642281) (lf 3228003)) (node (lf 97318121824421) (lf 15906480269) (lf 2056403) (lf 98966515908636)) (node (lf 91882494582086001678942224) (lf 12618104422856248672326) (lf 141304224522429) (lf 105564391079976))) (node (node (node (lf 82209907429036952849055752) (lf 15033172054) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9298010295745849426076) (lf 12986944728738600452128) (lf 3326269)) (node (lf 53330676293661) (lf 113263121064130) (lf 13429788191944845393964) (lf 3539313)) (node (lf 1925293) (lf 13893165199) (lf 16712114357) (lf 1335326)) (node (lf 1482805) (lf 1117015867454554312) (lf 1153061709118554302) (lf 13087703092)))) (node (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 171531867521064) (lf 68725987057693) (lf 3227907)) (node (node (lf 99516339626117) (lf 139653412798566) (lf 99516339626117) (lf 99516339626117)) (lf 106115691421873) (lf 15906414757) (lf 3244363)) (node (lf 1859747) (lf 972888033719779464) (lf 1144045712696787118) (lf 3359103)) (node (lf 15906218149) (lf 114912724066449) (lf 17181909208) (lf 12080930868))) (node (node (node (lf 40134926016521) (lf 1925315) (lf 40134926016521) (lf 40134926016521)) (lf 68723839311925) (lf 139103053717661) (lf 3522845)) (node (lf 10404369013426366930962) (lf 811075) (lf 130857387704518) (lf 3391835)) (node (lf 56627600613383) (lf 6241787981) (lf 974899) (lf 116557896908816)) (node (lf 16040583343) (lf 12544200348022960848916) (lf 68727329366077) (lf 1925155))) (node (node (node (lf 95117487743109) (lf 136352864600136) (lf 95117487743109) (lf 95117487743109)) (lf 106115557138589) (lf 69825364418639) (lf 3178801)) (node (lf 34636831121423) (lf 7822338331541218279556) (lf 909419) (lf 3195245)) (node (lf 92919873962120) (lf 5436465167) (lf 1728691) (lf 109961632350236)) (node (lf 106114751766697) (lf 1540295950055694406) (lf 9445872513900345000124) (lf 116559507521576))) (node (node (node (lf 7674638256168252850316) (lf 917590) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738356146207) (lf 1585320401323032608) (lf 3473729)) (node (lf 12953329821) (lf 57729259987013) (lf 1957999) (lf 3252619)) (node (lf 1532067) (lf 53331750412361) (lf 2007253) (lf 548894)) (node (lf 103915996995733) (lf 6107586587) (lf 141304359002361) (lf 123157382692916))))) (node (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 1098977826827436180) (lf 9224371956933029675162) (lf 141304358772929)) (node (node (lf 46731190509587) (lf 15033262176) (lf 46731190509587) (lf 46731190509587)) (lf 140200686117051) (lf 141302345474265) (lf 3227973)) (node (lf 15100813457) (lf 12101532526851584983048) (lf 69826572574767) (lf 3473785)) (node (lf 4094042157) (lf 62127843418185) (lf 8121147479) (lf 15033171998))) (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (lf 12685107355) (lf 123709890978005) (lf 3449251)) (node (node (lf 1220745) (lf 16912449643) (lf 1220745) (lf 1220745)) (lf 141300197728433) (lf 134155586797732) (lf 3375445)) (node (lf 99517413531813) (lf 1695949) (lf 13577312605488510992464) (lf 3539327)) (node (lf 7449485359) (lf 1728595) (lf 8389615675) (lf 1597603))) (node (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (lf 68723570810909) (lf 53332690034775) (lf 3326241)) (node (lf 33537319477269) (lf 1613893) (lf 66528037642343) (lf 3375457)) (node (lf 15503532199) (lf 14027432133) (lf 679987) (lf 9664593936)) (node (lf 62125695672361) (lf 121510330785941) (lf 14020088513050138345532) (lf 16643981347))) (node (node (node (lf 17043571204103) (lf 126458065109076) (lf 17043571204103) (lf 17043571204103)) (lf 103915996946589) (lf 140202833862875) (lf 3424565)) (node (lf 18144022470673) (lf 47833655336967) (lf 1925347) (lf 3342703)) (node (lf 876591) (lf 7449731087) (lf 8121131061) (lf 10469859356)) (node (lf 797232803100295312) (lf 136903762026697) (lf 14093884496544902529118) (lf 15771959336)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 1466535) (lf 53332555816989) (lf 141303956119745)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 17114325179) (lf 8302034753247350751392) (lf 3375433)) (node (lf 303139) (lf 110514274869385) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 7315365933) (lf 62127843385361) (lf 2039929) (lf 917534))) (node (node (node (lf 4764803079) (lf 704579) (lf 4764803079) (lf 4764803079)) (lf 1548349) (lf 123709890928845) (lf 3244301)) (node (node (lf 1777801) (lf 16643981424) (lf 1777801) (lf 1777801)) (lf 1153027620231151776) (lf 61029942616135) (lf 3539285)) (node (lf 12148088997) (lf 1695939) (lf 13577312604388730732592) (lf 10939924496)) (node (lf 11879702695) (lf 6107619411) (lf 16980599003) (lf 14228414548))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 106115557187765) (lf 69825498701911) (lf 3326247)) (node (lf 85837127663781805736280084) (lf 11953868503918561476612) (lf 66527500754985) (lf 3490145)) (node (lf 3288670245) (lf 15906480325) (lf 2007251) (lf 10469269532)) (node (lf 62125695639569) (lf 9002984002601856041108) (lf 141304224768189) (lf 17046683683))) (node (node (node (lf 26940249612297) (lf 136353669906516) (lf 26940249612297) (lf 26940249612297)) (lf 7084401006900703232156) (lf 1843297) (lf 3211577)) (node (lf 53328528793617) (lf 56630687883271) (lf 68727060930605) (lf 3457393)) (node (lf 1433773) (lf 16040730831) (lf 16980582645) (lf 138548935098396)) (node (lf 1482931) (lf 15101272265) (lf 14093884494345342271550) (lf 139649252048936)))) (node (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 8120705077) (lf 53332555767837) (lf 1157563659344150720)) (node (node (lf 12147925125) (lf 15435956326) (lf 12147925125) (lf 12147925125)) (lf 4362592305) (lf 1859683) (lf 3490121)) (node (lf 1351843) (lf 972891882211819716) (lf 140203773255855) (lf 3441021)) (node (lf 15906250925) (lf 114912858284177) (lf 17181909236) (lf 11274616867))) (node (node (node (lf 40134925950983) (lf 15435874371) (lf 40134925950983) (lf 40134925950983)) (lf 68723570860061) (lf 139103322218653) (lf 3293467)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 565315) (lf 108203214782563847118569510) (lf 3473751)) (node (lf 12148056197) (lf 1925339) (lf 958547) (lf 9664225296)) (node (lf 12819226791) (lf 1744981) (lf 16846119099) (lf 15033720928))) (node (node (node (lf 42333143965709) (lf 13422649416) (lf 42333143965709) (lf 42333143965709)) (lf 139100906021045) (lf 69825364451415) (lf 3244331)) (node (lf 8117414157133615939724) (lf 14295867589) (lf 62129453998121) (lf 3359079)) (node (lf 792726454291169416) (lf 1695823) (lf 2056371) (lf 105563585773596)) (node (lf 106114751783081) (lf 1540282755446358086) (lf 139104127525053) (lf 11274838056))) (node (node (node (lf 6493974569610265067656) (lf 15435874390) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1564735) (lf 1585320401457348640) (lf 3350935)) (node (lf 53330676293649) (lf 126457663250626) (lf 16980484301) (lf 3359091)) (node (lf 1433763) (lf 16040845519) (lf 2072821) (lf 11274616862)) (node (lf 33538661834773) (lf 1794139) (lf 1153061709118423230) (lf 109963242962996)))) (node (node (node (node (lf 13221568645) (lf 12885819456) (lf 13221568645) (lf 13221568645)) (lf 4228358203) (lf 68725718556749) (lf 3252619)) (node (node (lf 117108525670533) (lf 917611) (lf 117108525670533) (lf 117108525670533)) (lf 141300197744829) (lf 16443285669) (lf 3293515)) (node (lf 1351717) (lf 972891882211819656) (lf 62129856946257) (lf 3383707)) (node (lf 15906349229) (lf 123709085556881) (lf 140754200461528) (lf 12885426211))) (node (node (node (lf 9731907717) (lf 917571) (lf 9731907717) (lf 9731907717)) (lf 68723839311917) (lf 9298167940976811344076) (lf 3359007)) (node (lf 120409073885339) (lf 1614019) (lf 130857387704486) (lf 3178845)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 1007715) (lf 9664380944)) (node (lf 16040452239) (lf 12544308438262509879316) (lf 68726792364093) (lf 1335403))) (node (node (node (lf 112709673787525) (lf 138551887888456) (lf 112709673787525) (lf 112709673787525)) (lf 139101174472885) (lf 52232641437727) (lf 3211569)) (node (lf 10551960966121102983182) (lf 1630279) (lf 876643) (lf 3309933)) (node (lf 96768366002312) (lf 6375989319) (lf 1126034062429536434) (lf 116558702215196)) (node (lf 97318390276241) (lf 12618104422856248672326) (lf 9445872513899808129212) (lf 11274993704))) (node (node (node (lf 7674638256168252850312) (lf 16643981398) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 69823350956063) (lf 123710025212121) (lf 3506497)) (node (lf 15100813469) (lf 40136939708425) (lf 69826572574823) (lf 3375481)) (node (lf 1925307) (lf 62127843434569) (lf 2007221) (lf 1597470)) (node (lf 103915996881045) (lf 104576584825608357357961242) (lf 141304359002337) (lf 126455917625396))))) (node (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 9002857884217955877012) (lf 1810525) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 12953575599) (lf 141302345474257) (lf 3260741)) (node (lf 15101075617) (lf 12101532530700077023240) (lf 69826438291535) (lf 3506553)) (node (lf 7315267629) (lf 62128917192781) (lf 8523800679) (lf 15435874334))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 16845873339) (lf 139103053766869) (lf 3514795)) (node (node (lf 1777813) (lf 16913358972) (lf 1777813) (lf 1777813)) (lf 141300197630113) (lf 1099008066618687652) (lf 3391829)) (node (lf 95119098552453) (lf 1679555) (lf 13577312605488510992432) (lf 85771570872336)) (node (lf 7449468967) (lf 5839167571) (lf 8523833435) (lf 13422362659))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 68723570745373) (lf 69825498701915) (lf 3227941)) (node (lf 51129505521685) (lf 46734412161093) (lf 62129454243913) (lf 3408225)) (node (lf 15503581351) (lf 14832771277) (lf 111830139851395718072385586) (lf 136349106503696)) (node (lf 35737416605713) (lf 9003002018649834406084) (lf 114852565098911132447113276) (lf 16644333688))) (node (node (node (lf 25840603766799) (lf 14227955796) (lf 25840603766799) (lf 25840603766799)) (lf 139100905971885) (lf 140202833862863) (lf 3473717)) (node (lf 35736342749213) (lf 56629748359175) (lf 2056427) (lf 3375473)) (node (lf 483363) (lf 100949364644900102929432590) (lf 8389566549) (lf 15771861020)) (node (lf 864788446912544912) (lf 14564368585) (lf 14093884496544902529086) (lf 11275206696)))) (node (node (node (node (lf 1409392645) (lf 109964048269376) (lf 1409392645) (lf 1409392645)) (lf 1564839) (lf 68725718605909) (lf 1157564759124410592)) (node (node (lf 10537312389) (lf 139653010145376) (lf 10537312389) (lf 10537312389)) (lf 17114325167) (lf 9445746397716005191840) (lf 3408201)) (node (lf 319523) (lf 119311039013063) (lf 140203773452495) (lf 3375485)) (node (lf 11879686309) (lf 62128917192721) (lf 1693419988264583272) (lf 16643981342))) (node (node (node (lf 4765048839) (lf 1597526) (lf 4765048839) (lf 4765048839)) (lf 35738222026805) (lf 139103322218709) (lf 3326223)) (node (node (lf 14563942549) (lf 16912449648) (lf 14563942549) (lf 14563942549)) (lf 1153027620231053472) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 11342749829) (lf 1794255) (lf 974965) (lf 92368640737296)) (node (lf 12819243183) (lf 5839151123) (lf 16980598971) (lf 704547))) (node (node (node (lf 13490266249) (lf 13422477384) (lf 13490266249) (lf 13490266249)) (lf 106115557187741) (lf 53332690001951) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 14295834821) (lf 57731273269289) (lf 3514795)) (node (lf 2751766537) (lf 13758931085) (lf 2007219) (lf 10940022812)) (node (lf 62126769446929) (lf 9003002017000365523092) (lf 141304224653533) (lf 17046986878))) (node (node (node (lf 82209907429028706310520840) (lf 138552693194836) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 9298023808194401697964) (lf 53332689952801) (lf 3178813)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 62129722466349) (lf 3482023)) (node (lf 1417379) (lf 14027448463) (lf 2040053) (lf 139648446742556)) (node (lf 12550840499) (lf 16711950553) (lf 115457101795695841518534718) (lf 105565196386356)))) (node (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 8120606761) (lf 68725987057741) (lf 3162371)) (node (node (lf 14295408773) (lf 136354877866086) (lf 14295408773) (lf 14295408773)) (lf 4362592289) (lf 13060772241828601151522) (lf 3162443)) (node (lf 1368227) (lf 7969930299079227113608) (lf 1144045712696983726) (lf 3473789)) (node (lf 12684992677) (lf 123709085573265) (lf 140754200461528) (lf 11275624488))) (node (node (node (lf 40133315338245) (lf 15436636262) (lf 40133315338245) (lf 40133315338245)) (lf 35738221977645) (lf 139103053717709) (lf 3326235)) (node (node (lf 17044376608787) (lf 139654889193596) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 127008828350631) (lf 3490135)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 1007735) (lf 13087408144)) (node (lf 11745419407) (lf 51132995510293) (lf 9372081034554964132026) (lf 15435874339))) (node (node (node (lf 9887797121271134789636) (lf 15772221512) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 139100906021021) (lf 52232909938719) (lf 3309867)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 66527500509225) (lf 3424615)) (node (lf 96768366002340) (lf 6376005711) (lf 1859795) (lf 10469531676)) (node (lf 97318524493969) (lf 1540295950055694418) (lf 9445872513900345131228) (lf 13087604776))) (node (node (node (lf 7674566190327676371080) (lf 876630) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3375425)) (node (lf 10625612834976808796176) (lf 1646665) (lf 16980484269) (lf 3391859)) (node (lf 1532079) (lf 16040714383) (lf 16980549845) (lf 12080021534)) (node (lf 4094074901) (lf 6376104027) (lf 1153061708313116862) (lf 116560312827956)))) (node (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (lf 8254890043) (lf 68725718556701) (lf 3326211)) (node (node (lf 117110136348821) (lf 1925232) (lf 117110136348821) (lf 117110136348821)) (lf 106115691323553) (lf 134156258132164) (lf 3342667)) (node (lf 29140078370853) (lf 972891882211803272) (lf 62129856913489) (lf 3408255)) (node (lf 15906218125) (lf 1008921229322191048) (lf 2056315) (lf 12886237248))) (node (node (node (lf 92918464454789) (lf 1597552) (lf 92918464454789) (lf 92918464454789)) (lf 68723839311901) (lf 8265136760400524181660) (lf 3440927)) (node (lf 14631256219) (lf 1630403) (lf 127008761233574) (lf 3342685)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 1007699) (lf 123154966773776)) (node (lf 1450033) (lf 12544308434414017740820) (lf 14020088513050675347548) (lf 1925283))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 106115557073053) (lf 69825364418591) (lf 3277107)) (node (lf 10551960982613844549658) (lf 47834058006599) (lf 1007723) (lf 3342701)) (node (lf 96768365985928) (lf 7449731143) (lf 2007157) (lf 10469687324)) (node (lf 106114751766673) (lf 123709622493385) (lf 9335178535360133824700) (lf 123156577386536))) (node (node (node (lf 7674638256168252833928) (lf 16912449622) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823216705567) (lf 123710025212113) (lf 3522881)) (node (lf 106113677893777) (lf 57729796874311) (lf 62129856897103) (lf 3408249)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 16443416757) (lf 13422362654)) (node (lf 846776247694688404) (lf 14967087323) (lf 141304359002305) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2245cc2e307a5 0x153c10448bb807a 0x26c09581ff83fe 0x22fe2d085e8917b) (w 0xee2460c3a707ad 0x5fa461c5bf0a7e 0x17a2142c2850516 0x124a462c5390a7e)) (q (w 0x14e41ea48c78c0a 0x15242ee43d587b6 0x96c10143db8bc2 0x178638e86ae8bbb) (w 0x232e1ea88c98d1a 0x1b1c466c7130e21 0x12a2468c5bf119f 0x12f2251c4a30a96))) (q (q (w 0x13f42f344a98ab2 0x23562a985f091a7 0x34406b8225017d 0x119c232833691af) (w 0xf442a683c891b3 0x15dc2d585d68793 0x236e1d383bc87a3 0x1c6a46ec0950011)) (q (w 0x17a438788df8e3a 0x16842c4845f0b86 0x1ba646686e891c3 0x2052325c6e30c95) (w 0x2082471c6090c0e 0x2396471888d0c1a 0x239e1f483f11099 0x239c42d83e710d9)))) (q (q (q (w 0xfc41f7885091cf 0x222c1f6885a91d3 0xf9c3fb48e991d2 0x1c7437e48eb8fea) (w 0x17fc2ed48ed8e36 0x2641e548ef8b56 0x181c2b6859c91e3 0x1abc38e86a48b3b)) (q (w 0x180c2fd882091e7 0x22dc304882291eb 0xf8c3ef48f791ea 0x16ac2ed48f98fb6) (w 0x9742bc88ee91f7 0x23fe38e86c491fb 0x240e23c89018e36 0x158c1e988f3077d))) (q (q (w 0x1bd42a34905874e 0x15c42c946f58c56 0x24262fd859a920f 0x176a485c6010b35) (w 0x24362fe85ab04ce 0x243e42883e710c5 0x243c1f683e31099 0x2446262852a921f)) (q (w 0x22cc45a85ff103d 0x1bbc35a491391ee 0x1c4c35349158db2 0x1aba48cc6c7122f) (w 0x246e1e988ff91fe 0x1b3248ec145097d 0x11e433e891f8d9e 0x1c0c35449218532))))) (q (q (q (q (w 0x249629f85e49247 0x2464239492787a6 0x203c1f688149253 0x217c1f6888e9257) (w 0x1dfc1f68784925b 0x24c62d585d8925f 0x2412478c57f11e1 0x1c7433b49058b0a)) (q (w 0x24d62fe88fa9267 0x1d7249bc0fb0e95 0x5fa49cc7530132 0xfc4402493b83b6) (w 0x2643e8493d8fea 0x2643fa493f8fb6 0x1c743734941909a 0x15cc2b688069287))) (q (q (w 0x21b24a3c599128b 0x1fda4a4c56d0aee 0x264438494b8aee 0x15e44a5494d9012) (w 0x200c04c886a9297 0x25463628478929f 0x254e32b86c30d39 0x20124aac16b0646)) (q (w 0x249a4abc5790ada 0x7fa1b0c36106ca 0x14d41e04927824a 0x188432c43bb8776) (w 0x1b1c23d465982d6 0x256e2c488b492b3 0x1fda4aec5af02fd 0x24e649c80910126)))) (q (q (q (w 0x5fa4afc1ed0405 0x1c4c3314961831e 0x1f1c42180088cc7 0x213c1f8887c92c7) (w 0x259e48c847a92cb 0x80a4b4c1450981 0xa340bf496b84d2 0x24ce499871a851b)) (q (w 0x1aaa1e0c9670781 0x17ec2ca496d8d9e 0x1fec08387ee92df 0x218c083881092e3) (w 0x21cc083881292e7 0x3f407d881492eb 0x25e607e878492ef 0x25ee08a811702b5))) (q (q (w 0x1bfa4bec7030e01 0x1c7436a497f922e 0x26062d385e88dab 0x24d24c1c65702d5) (w 0x1c6a4c2c577085e 0x25fc2c7471b9286 0x1dcc3be80089287 0x7b42bc896a8efb)) (q (w 0x212e425800892d7 0x261e07d82630561 0x1c524c4c2f1109d 0x106c2e1498b8e06) (w 0x263e2b88598931b 0x170a4c8c2cf0799 0x172c2ae4993880e 0x265e2b78598932b)))))) (q (q (q (q (q (w 0x21c24ccc08f0011 0x2ca4cdc8110c06 0x15b42cc499d811e 0x268616784a4933f) (w 0x268e2b883e50b31 0x1c844d2c7030d65 0x1a424d4c3d3134f 0x26b636489ab8e06)) (q (w 0x26c623c89af860e 0x5aa4d9c5ab0be1 0x186a4dac27f0502 0xc32a89b78df6) (w 0x26ee162849e9373 0x26f631586af07a9 0xb324ddc4e91375 0xc8c34b86190d06))) (q (q (w 0x12940cd84f8937f 0x66c0af49c1893e 0x15724e1c4f9032a 0x99c0bf49c58b6e) (w 0x26dc34d49c784aa 0x11e24dbc3230006 0x234423849c9923e 0x188c38885c291a3)) (q (w 0x273646785c29397 0xb644e049cf88f6 0x274e37d869a93a3 0xf4a4eac1ed0409) (w 0x27662c489d7889a 0x16fa4edc4e9093d 0x1c4c34749bb9376 0x13d425049dd8d4e)))) (q (q (q (w 0x2786116820293bf 0x278e12b826b02fd 0x17a24f2c12d0941 0x114c23c89e79202) (w 0x188430f49e984fa 0x18860f8855c8c3f 0x1c8c4f5c91f08e1 0x27be2f0870e93db)) (q (w 0x11c42df851d0bc9 0x1894362870f0e42 0xf4c35786b30c56 0x27ce36786b693e3) (w 0x186630c86830595 0x25aa341c3230d2e 0x16842df409b8136 0x105404583bc93eb))) (q (q (w 0x15cc2ca49f78ad6 0x27ee2d085c293f3 0xab24fec8cf08f5 0x15b42ca49ff8506) (w 0x280e48d84749403 0x11d2502c56f0b29 0x15bc2c94a079232 0x189438a85be8b27)) (q (w 0x11d2504c3bd0d52 0x23fc23a4a0b939a 0x283e2d9817e941b 0x1a52508c4ed0b81) (w 0xe3c23c46958d9e 0x248e49187149427 0x13a416285bf0776 0x28562b384a1094a))))) (q (q (q (q (w 0x1aac2e1853f0779 0x19a431286270e2a 0x186c00146258cca 0x159c312461b8c3a) (w 0x18962b7849e8c3b 0x275a313c4e9058a 0xe9c2c483bd11e6 0x1aae11685c28ccb)) (q (w 0x16fa38ac6590dc9 0x7b410049d78682 0x193e314864e942f 0xc1a0a1c14302fd) (w 0x19aa50cc38909aa 0x26e40b546298c52 0x26e609a80088cd7 0xe241814a1b83fe))) (q (q (w 0x195632a816a943b 0xc8a50fc1450fb1 0x9340bf469b8d36 0x994129817e9443) (w 0x288e40d875504a7 0xee4512c53f0b85 0x289e31186a70e22 0x1b2c514c6ef0dd9)) (q (w 0x28b623d852d1457 0x28be45885fb115d 0x1652518c1970405 0x28d62b68a338c12) (w 0xefa349c6ef0d25 0xe3c39c4a3793ba 0x16406b4a398712 0x28f61cf807e9477)))) (q (q (q (w 0x17a251fc4f70941 0x186430b4a418a82 0x105423a46178006 0x290e14485f28c33) (w 0x26ea507c4e7141d 0x1c441e983b90a6e 0x18ac31186af0d4e 0x159c23a86c50d8e)) (q (w 0xee2311c3a70826 0x13a429f8625058a 0x1a9c2b385c90b86 0x7c4115462b8e22) (w 0x113450689d88d4f 0x26ee2d585f28e23 0x21ea506c3a713b1 0xb642524a458712))) (q (q (w 0x26265228988948f 0x11e2522c1530941 0xf3a524c3d511fe 0xb3c18f4a4b85b2) (w 0x293e16783c6949b 0x29463ee844d0fd9 0x89c529c3b30ab9 0x80c52ac19702fe)) (q (w 0x295e0f6814713aa 0x11e452cc0ef0eed 0x2834357871d0d8a 0x1fbc4048389089a) (w 0x1fe430485fb1006 0x163449e87f7100e 0x16641f4859505ba 0xe245244a5b928a))))))) (q (q (q (q (q (q (w 0x296c46e8a5694bb 0xfc41798331065e 0x45c4a2859907d2 0x199252bc4b7057e) (w 0x1db40458a5b882a 0x10f445b80d30ad6 0x16cc114886f10fe 0x8a623685af044e)) (q (w 0x1fac2db821311e9 0xe240748a4894bf 0x1de440e8755089a 0x298647b8813101e) (w 0xe9c07784150e21 0x1f743ba87ed0ea2 0x1c4653082130fb6 0x172c38885cd01a5))) (q (q (w 0x2fc52f86090bf6 0x2ac1d9855d0452 0x23da114c595041a 0x15ac10984150cca) (w 0x21bc43f87eb0eda 0x23dc10987ec8b97 0x1f7410988128b9b 0x296e2b58a5a8e23)) (q (w 0x297e40882130fb5 0x296c3aa82130ea1 0x17ec2e6871114be 0x20c4cc85cb0c12) (w 0x45c2b785950452 0xbcc192832f132e 0x1da114c2bf05ba 0x12dc11445cb807a)))) (q (q (q (w 0x296a114ca57028a 0xfa44c745cd8116 0x296e077879094af 0xbca530c3f1132d) (w 0x295c53082290662 0x10ec1e54229857e 0x29961f8859894c7 0xe9c20a896713ed)) (q (w 0x299e1f8859a92cf 0x15a411d80ef1415 0x29ae30e81f894d3 0x1b8438686db09e1) (w 0xa041ac851d0a16 0x179426c833d031a 0x16fc2e184710bd2 0x1c0c38786c50e42))) (q (q (w 0xf5435786b30e3a 0x114c2d085690b12 0x29b600b80d68db7 0x15a412280e91415) (w 0x142c089871494df 0x7d41ac81a90a8e 0x13640c6851d0466 0x170c23885e5117e)) (q (w 0x1b1439086f90b7e 0x1c7438186cf0e1e 0x199435786b30d6e 0x15a42c483a7141a) (w 0x11340fac4130b42 0x12ac52b87810f06 0x1702332c22905ba 0x142c35bc4ed0486))))) (q (q (q (q (w 0x9fc370865702d6 0x22fc38686c30502 0x1c8434c869d0bca 0x1c7438183230e1e) (w 0x1abc35984170816 0x16842b483d50db6 0x1eac41488670b12 0xb74255845303ea)) (q (w 0xd5452b86650452 0x15bc2cc83f105e6 0x189c18141f5857e 0x1c0c38c86910b7e) (w 0x11c436686c90d9e 0x104c43d898909aa 0x7d4430884f0fba 0x295c2cc83f105e6))) (q (q (w 0x12dc15f82dd028a 0x8a42d0856f0ad2 0x11c20fac66508a6 0x26f4362462791fe) (w 0x19961c484710caf 0x246a36dc9a507a5 0x3bc53484750a6e 0x199445846f9889e)) (q (w 0x220442f8793089e 0x166443883f10826 0xb742b781f514ae 0x15bc31141f58452) (w 0x12c332880e8c47 0x19922c8c5910166 0x29944074665889e 0x26642c886650e2b)))) (q (q (q (w 0x3b407487330eaa 0x1be440e862301c6 0xb7408b83a7089e 0x7d430184b7057e) (w 0x265a2c8c2290826 0x199623d838912ca 0x3bc31587130d8e 0x164443d88130476)) (q (w 0x7d430184b70b1a 0x19922c8c2290826 0x2ca332c4130b1a 0x16344b2884f0096) (w 0x1be607a873d01c6 0xb6c48dc0590b95 0xda41b9856f1382 0x1be417b82f3064a))) (q (q (w 0x3d43af873d1332 0x1b1c33280e301e6 0x204c11d862b0e26 0xafc08b887910f6) (w 0x18ae20983b50b72 0x3440c8822504dd 0x189203dc07b01ae 0xb6c03d805f09f2)) (q (w 0x16e408b89991236 0xbdc1da860303e6 0x3cc071874b00f7 0xda41b9843d0e52) (w 0xbcc1988325065e 0x16e423682bf05ee 0x2ca332c0f5076a 0x26261f886f9809e)))))) (q (q (q (q (q (w 0x16443328a610efd 0x199611484b703ea 0x1dfc3a5838912cd 0x1f9a534c0f90f1a) (w 0x287c03b83890092 0x18e4067821300a2 0x22c4b386a90e06 0x8ec1d3841313ee)) (q (w 0xafc03d877e8c73 0xdcc1b483250662 0x10f453486390e96 0xc94197836906e6) (w 0x11b415f8a6105e6 0x164431583b50b72 0x8a425b81f50c06 0x73c14c407b8cca))) (q (q (w 0x11ec1c787288c73 0x1ca2354c4130d9a 0x17e413a8299039e 0x167c29b8a030886) (w 0x1b3c33e87190b86 0x199403d878d0d52 0x15a425c82dd0476 0x164431583a70826)) (q (w 0x12dc11481f50c06 0x18ae122875480f7 0x180c03d85910ef1 0x51452f407b83ea) (w 0x1ec0fa860314ae 0x7d62b9859880f7 0x188c2c8c44f0eed 0xb7452b87f714b2)))) (q (q (q (w 0x1ec11484b70ff2 0x11342c489f08c47 0x180c40488030b42 0x159c1d386230fde) (w 0xb743fc87f70826 0x1ee52b807b0452 0x80c114c2591441 0x199609a82048c47)) (q (w 0x2752354c1171435 0xafc08b81ed14aa 0x1aa40a38573096e 0xfc41798331065e) (w 0x295c03d88dd03ea 0x1ee50282bf022e 0x7042f2871b0a4d 0xfa448344b78a0a))) (q (q (w 0x12941a684a08d53 0x1b3e1f781f48d9b 0x241e22f827d0bd1 0x236c4f8c9230b85) (w 0x15a4122808b083e 0x6de0db806a9437 0x17ba510c60d0b35 0x294a2f7c4af0a7a)) (q (w 0x139c19a84e51076 0x295609a8a1694a7 0xf6452fc543095d 0xab40ec822894d3) (w 0x15cc2cb4a71855e 0xab427b828494e7 0x29d62d5825d0bb2 0x107c4f8c9f10779))))) (q (q (q (q (w 0x29e62b385a114ef 0xef253dc4fd0bc9 0x1c6c2954a7d883e 0x26d2540c5e514ff) (w 0x14c4a9c32312a6 0x15f450b405380aa 0x26d6381872080ab 0xf862b883e10b2d)) (q (w 0x5c414845718c1a 0x126425f4a8382da 0x2a1e2a78210950b 0x792544c51102fd) (w 0x4d44b14a8b8322 0xac40c781fe951b 0x170c2d088b4951f 0x23cc1de4a918c0a))) (q (q (w 0x229c1144a939182 0x97c0bf4a9584ba 0x17d44044a97849e 0xf6254cc44308be) (w 0xf6254dc58b05c6 0x146a25ac4b5122a 0x14244aa4a9d86e2 0x15bc40245098a0e)) (q (w 0x2a8624c84bc953f 0x1baa551c3eb0b31 0x117c3bc4aa58e06 0x2aa647983d8954f) (w 0xe9c2c582e311b6 0x2cc00d82049557 0xfbc4cb4aad812a 0x2ac63068a04955f)))) (q (q (q (w 0xabc1588287152d 0x2ad629e84ae9567 0x1b5a55bc41f0b85 0x168454049b5936a) (w 0x1b6637786d89503 0x84408b81ad0291 0x2aee022899c9573 0x2af6122841f11c1)) (q (w 0x2dc03280670cd5 0x39406f80e10172 0x2de1f7859280cf 0x2e627d82dd0985) (w 0x1c8438186b307ad 0x2b0604881fe957f 0x14b4348caa50d21 0x2b0e01d838d0612))) (q (q (w 0xac2562c1ad055d 0xa2c142822903be 0x842563c10914e2 0x262c3804ac9828e) (w 0x15842d0858f0b86 0x2b2e2f086fc9317 0xb8c2c78acd87aa 0x23b6476858e959f)) (q (w 0x2b2e2c78acb07ad 0xa0c0bf4ad1874e 0x269e4d388c095a7 0x22fa56ac2890421) (w 0xef256bc58111da 0x15844bfc58f12fe 0x258c1d3858109a6 0x20ac4178759083e)))))))) (q (q (q (q (q (q (q (w 0x2374425883f108e 0x20c04880950132 0x182c30281ed0406 0x16da56cc107055a) (w 0x6b4157855d0c0a 0xb0416183330452 0x41c0fd88dd1076 0x7ee56c824d04ba)) (q (w 0xb0416183331389 0x7b40bc89b9138b 0x241f18aac9373 0x26e4114883b14a6) (w 0x7b4126825d020e 0x283c27185f29373 0x181415781ad0452 0x81412c81071372))) (q (q (w 0x13a425349b983da 0x2b640fd89b895b7 0x13842ec88a683f7 0xac40c7817f09ce) (w 0x7ea4dcca95142e 0x294c31141fb841e 0x7b41088287014e 0x2582311c3e303f6)) (q (w 0x8240f78961835e 0x22104c2b10406 0x182c4dc482f905e 0x2b6614382830b72) (w 0x271256ec94314f9 0xa0c56c80091076 0x41c0f68aad15aa 0x2b462c28ad0938b)))) (q (q (q (w 0x2b4256cc0990799 0x27141084adf8ac6 0x1ba429649c583da 0x15f43114ae18b7e) (w 0x2b4622f8ad08c47 0x2b8e2a585590401 0x2b962a585590409 0x17ca573c1b3055d)) (q (w 0x2ba614282af0366 0x2b82001c61f0005 0x2b14108461f8b42 0x7ec4e24ac5850e) (w 0x2b4443c41fb955e 0x15f40fd49c58f16 0x19920fdcaaf0c46 0x117c3c046238afa))) (q (q (w 0x2b8609a81fe8ccb 0xa32470c27d11c1 0x2374311428d851e 0x7b442188dd8012) (w 0x2bb60dc821095d7 0x2bbe2d5828f0be6 0x13f414c89330bd9 0x14ac34883069267)) (q (w 0x2372348c38d09fa 0x2bac10c81ed101a 0xe9c56e41fb83f6 0x28c410248dd8ac6) (w 0x2a9655287009463 0x7ea46ec58511b9 0x25431141fb955e 0x107c11f88e095bb))))) (q (q (q (q (w 0x19fe340867e91c3 0x842575c27d0531 0x2afc4834af184ea 0x2bce2c485a108be) (w 0x119c02e81b70b95 0x17610885f511b2 0x172e0f68aef138d 0x1b5a57aca0f0be5)) (q (w 0x107c50a46d78e06 0x81404180990f5a 0x15f408d81150232 0x96c3e5874f0b42) (w 0x46456a87cf04ba 0x1e7c08a8055022e 0x181c138405583f6 0x80410285970122))) (q (q (w 0x8643e3857307de 0x4540bd80550526 0x1560fd816f0232 0x25c0fdc42f0795) (w 0x2a6456f87f707c6 0x1ddc10885550ab6 0x6b440184d30012 0x9440bf8287055e)) (q (w 0x25c43f7860b04c2 0x20043f9821908da 0x1dda50ac055042e 0x200a57bc56115a2) (w 0x15410b8af989a6 0x2bf60d98a0e95f7 0x1ddc2218a990bee 0xa24157819115be)))) (q (q (q (w 0x1fbc57d8af71012 0x201c10c846d12e2 0x2a6610b8055142a 0x200c40484d315ed) (w 0x8643f78a990c0a 0x85c02a8a15100e 0xf24203898a9533 0x2404b80b3003a)) (q (w 0xf8c57dc5850fe6 0x156c5624aff8fee 0x22ec00e81e5079a 0x64400480970166) (w 0x2bfc4048289055e 0x1fdc1f1822d0fe6 0x181457d88089177 0x1fdc1f18af91176))) (q (q (w 0x25c43f7814b1532 0x201c116821908da 0x22ee10b8055142a 0x2856130825102fd) (w 0x2a664038af915ed 0x25c43f78ac5142a 0x85c400821908da 0x2be645d854f00aa)) (q (w 0x1fbc57c860b1531 0x2a6602a8219042e 0x240f2839d00b9 0x2b1415788d90322) (w 0x152430282890bea 0x15ec3fb4af98a9e 0x22ec57c88091532 0x11b44b887ef0296)))))) (q (q (q (q (q (w 0x85c40087f30432 0x15410b87f900aa 0x2a662ba85d89177 0x1c0c39085e90b3e) (w 0x163c56b8701100e 0x2b5a380c5850ac6 0x10bc4038ad78ac2 0x25c059801d0792)) (q (w 0x1c043fb800907c6 0x5fc269845f032a 0xa1c40188090eee 0xab413a82890506) (w 0x11b44b887ef0562 0x85c40087f30432 0x2022380c8bb00aa 0x182c403860515ee))) (q (q (w 0x1fbc380880309a6 0x22ee02a82170432 0x2bde2bd8499094d 0x101c3fe861f09d2) (w 0xf241c68acf039a 0xf400e87f50e62 0x117c059801b008a 0x1fcc0048777012e)) (q (w 0xf8c26985610b0a 0x200c40488bb0fee 0x1c043058605100e 0x86423689710fde) (w 0x85c3fc8055042e 0x130c44b470180aa 0xc1c16e82e31177 0xe34357871d0d1a)))) (q (q (q (w 0xc4022885b1182 0x1cc029806695f3 0x7e4174814f023e 0x1904333863307ba) (w 0xfd437786810d6a 0x14a423586ed0de6 0x123c249837906d6 0x13f425384e90baa)) (q (w 0x178c1d3856b112e 0x394045845f0b12 0x207c131876b115a 0x20143c7822d0426) (w 0x228442087c500aa 0x8c01284bd1166 0x207c00581070166 0x2be402a88050426))) (q (q (w 0x16243c7845f115a 0x474162802880a7 0x1cc0fc830900a2 0x1c7431886610d1a) (w 0x230401d838d0d5e 0x2be402988e9014e 0x764456874701ca 0x156410681bf0366)) (q (w 0x22c15781e90a9e 0x28543b58287158a 0x228c23688b304c6 0x24109881f020e) (w 0x154402856b1086 0x1c043c7845f0b12 0x22c53e4053845a 0x5dc13940e58ad6))))) (q (q (q (q (w 0x23cc072411f82da 0x2be20a7c3a71182 0x2b1405987470ab2 0x26640d981ad03b2) (w 0x244518ab3152e 0x1e3c22f85891086 0xf7450d876a87bb 0x16844028107115a)) (q (w 0x13f416e88ba87bb 0xe3401d85e5060e 0x2b1445687470ab2 0x1c840d981ad03b2) (w 0x1c0c5598a970d1a 0x1abc359876b0e3a 0xf7447488c1029e 0x228c23680530b42))) (q (q (w 0x2014109881f020e 0x1e3c22f858900aa 0x132444b40538e02 0x8340d988ad097a) (w 0xa1c56282af0ab2 0x1dac0a788b287bb 0x14c1ee8a97142a 0x84c40f81071146)) (q (w 0x117c2c48055100a 0xef2029c7010f1e 0x19c31e871d0d4a 0x101c21a876b0116) (w 0x1f1442088a107b6 0x22fa033c3a70ad6 0x1d1c03388b3157e 0x5fc0c081df032a)))) (q (q (q (w 0xab413a8283050e 0x162422f80530562 0x84c40f81071146 0x2c3c78055100a) (w 0xe9c38088430012 0x28540d989ba80a7 0x6cc2aa85f280cf 0xa24157814f958a)) (q (w 0x17d41ce88d887bb 0x283c0f281f100ba 0xabc0c883dd02fe 0x14c45a8289055a) (w 0x207c08388a30296 0x2402a88050426 0x254a029c7011086 0x107420784ed0a06))) (q (q (w 0x2a442e088bf0bca 0x1c74381870f0e42 0x210445086af0d66 0x22cc2d088ad0f8a) (w 0xf5c30288b50c16 0x117c2c483a70ad6 0x1763c78605116a 0x101c38e86a511b5)) (q (w 0x5c46080d70d5e 0x210c4cc80090166 0x22fc06d8072802f 0x7341c6803b00de) (w 0x1c0c3a386310e42 0x1acc02880590e3a 0x121446080d70d5e 0x1dac4cc801711d2))))))) (q (q (q (q (q (q (w 0x174116824503ee 0x22b445a858908be 0x14c30586051166 0x207c083846d0ad6) (w 0x2402a88050426 0x5e380878f1086 0x225a028c4990975 0x187c27e84e915ee)) (q (w 0x13540e6838d1502 0x15a42c4845f115a 0x14e02a88051166 0xf741568a8b055d) (w 0x22d4302805d8512 0xf24203842f00a6 0xf400e885b0e8e 0x25c059801b008a))) (q (q (w 0x1e3c00b886d07c6 0x41c421814b0012 0x1544028213103e 0xe9c54940178e02) (w 0x36e2b48abc80a7 0xf76390845f0db5 0x2abc380801710f9 0xfd63408642802f)) (q (w 0x1fda294caf30eed 0x2ac43cf461f94ae 0x1e6c10b82130f8e 0x256a00bc055002e) (w 0x168448340558b0a 0xc8c4e986848c63 0x190e27586828c83 0x199e26b84d310b1)))) (q (q (q (w 0x175c357c551094d 0x155427085d88d67 0x97415682030412 0x1b6e22f88be8413) (w 0xbd22dbc4e70b6d 0x138c28c42f5857e 0x145e27185168a33 0xeca179c2bf05e5)) (q (w 0xaf416d43b38582 0x52608b814885b7 0x13e228dc4e30a35 0x45409b44f989c2) (w 0x1bb62b98a16826f 0x2582377c57313a9 0x138c54e46f3822a 0x177604885dc8e03))) (q (q (w 0x13c2279c4d909e5 0x43c09e44f189b2 0x4fe087813e827b 0xb320f5c11103d5) (w 0xad416542cd856a 0xbbe15b82ee8597 0x142a286c4db0a19 0x137424b450b89b6)) (q (w 0x4860868120892f 0x2432091c10d0245 0x1f3c42547038af2 0x212e2ba89de9087) (w 0x268245dc79f1445 0x15d451f48d98af6 0x241e07c891a91e7 0x2b62486c57b148d))))) (q (q (q (q (w 0x162c45c491b8afe 0x254e2c388d29173 0x29f2359c5750d65 0x1624318495b8ace) (w 0x25862c0898a8c63 0x270a36dc5890db5 0x1814563498b89c2 0x26862b18ad09333)) (q (w 0x27421b0c45b06c1 0x106c53749c38af6 0x12d62c584b493a3 0x2a424e9c5671411) (w 0x162c56749d58c1a 0x17be2c385ee93bf 0x19a504c1cd1585 0x161c4994067854a))) (q (q (w 0x27162b189c49267 0x1422321c4d90c85 0x15d453a450989b6 0x1a4626386909447) (w 0x5aa328c65102d5 0x197c0f5416b8ca6 0x194e34b832283d7 0xc8a32fc6990645)) (q (w 0x1a7c19146978d3a 0xd9e35083668647 0x125a1fec6bb07f9 0x1bdc2a344978da6) (w 0x18f638e863c8a8f 0xff21b3c71d06cd 0x1c4c2a343fd8e26 0x18ee340863a8a8f)))) (q (q (q (w 0x1942319c6810c65 0x1c2c32946518e16 0x5ae386816a8ca7 0x191a32fc70d0cbd) (w 0x1bec34246478df6 0x125e37d84968d03 0x1a2a342c6e30d0d 0x1b0c31a46878dc6)) (q (w 0x1a2e36186968c6b 0x1922317c6750c5d 0x19d431b46498cea 0x193633a864c8c6f) (w 0x1912339c6750ce5 0x20ec00446458cea 0xcb619680088ceb 0x22160c2c10011))) (q (q (w 0x1e8400442bd857a 0x1a6641c80088d2f 0x22159c2b30011 0xb0c00442bf857e) (w 0xc9e19380088587 0x22199c3330011 0x209c004469d8fae 0x1a8641580088d3f)) (q (w 0x2235dc80d0011 0x20fc00446c3908e 0x1b8e41b80088da7 0x2237bc8330011) (w 0x1cdc00446fb8fe6 0x263ac80088e17 0xcda386c7a5066d 0x1efc3864007800e)))))) (q (q (q (q (q (w 0x19d63df8674866f 0x1a6234bc10b0d2d 0x1e8c15946998f7a 0xb0e08d82c28567) (w 0x125a386c57314a9 0x1e5c34e44978226 0x1a7e3d4869e8d3b 0x1aea350c7ad0d41)) (q (w 0x1f2c36146bb8f3e 0x1b4e3e186d28d87 0x1b8a389c7b1105d 0x1ed437b46e38f72) (w 0x1bee3cd86fa8def 0x22385c72d0e15 0x16241b040098e9e 0x1c7607789e886c3))) (q (q (w 0x2822396c4cb13bd 0xa6c033473789aa 0x190e15a864280cf 0x17223acc5ff1445) (w 0xf34203855715b6 0x258a3d0c57b0792 0x2aaa3d2c8a3000e 0x176a3ebc41f0116)) (q (w 0x6bc0f347f3833a 0x203604b869c83cf 0x209e3fa82e30ff9 0xf541d782e50c35) (w 0x13f43fe482b87ae 0xafc18d48339006 0x81241cc2bd106f 0x20fe0f6883b8256)))) (q (q (q (w 0x161446048478af2 0x8ec11f875293bf 0x163c552852c93d3 0x1ce2504c4d1071a) (w 0x12f2511c859039e 0x64457e4a3f828a 0xabc15685f50bee 0x19c14582ae948f)) (q (w 0x77c5694067942a 0xa2e15882ad03b2 0x76452ac287055d 0xf3a537c28b142a) (w 0x19c1564a75858a 0x29f6011820080cf 0xeae1d583a9136d 0x25724dbc3890611))) (q (q (w 0x25761ed85db032a 0x5fa545c5ab0be9 0xaa2548c1df03b2 0x111c4c04a9384ea) (w 0xdfc1c383229303 0x11262248474953b 0x2a9627d84430be1 0x2af626c84db0a4d)) (q (w 0x1f1c4518a910e8d 0x1a2c36e84f29587 0x2604480847489e7 0xefa223c409088e) (w 0xa243c94ac78106 0x11262048448959f 0x245c46f88c50779 0x2b4623a86c70d8a))))) (q (q (q (q (w 0x1e92569c1b302fd 0x24c42ed8351084e 0x1c35d4ad98b56 0x2be602c807e95ef) (w 0x140c2d4841112a9 0x26042f685e908e2 0x164020807e95f7 0x2bf62ff8a8a8083)) (q (w 0x17a257fc38708f5 0x2fc06a4b0184fe 0x19be337824881ab 0x183a10fc21f0ca2) (w 0x2c0e15882a90512 0x87a582c2890bf1 0x87e2e485bf09be 0x170a583c4df0b7d))) (q (q (w 0x8d611a8b098b4a 0x2c2e15c82b50771 0x45c27181b9138d 0x2c1e26c8b06961b) (w 0x257a0c2c1850b91 0x285a587c57904ba 0x1792588c57904ba 0x2072589c4df09b6)) (q (w 0x2c5645788b10bfe 0xc1a05dc0bb01bd 0x9c15e4b1786f6 0x6160c381849633) (w 0x2a5612e87cb1529 0x2bda58cc1151631 0x1b643824af79036 0xce419e88c29637)))) (q (q (q (w 0x2c7e372850a963b 0x2c8643c80070e25 0x26b623c89ad0611 0x17a42f585870a15) (w 0x26be4d7847a9647 0x1b8413c85a91645 0x17aa13cc65f12aa 0x237c2f5c5ed0a6e)) (q (w 0x2c8e2d785de8bdb 0x1b12592c8df0bd1 0x17ec49845ed8bda 0x2ca620d8474964f) (w 0x2cae27385f11155 0x2cb608c81150401 0x11ca595c4e31655 0x141457d4b2f8d8e))) (q (q (w 0x1d3c12d8b2c95f7 0x14b451584769663 0x2cd648c83bc9667 0x29f41014b3788ea) (w 0x11d448085e494fb 0x2ce62d085e49203 0x84259dcb0b1051 0xc0c4124b3d851e)) (q (w 0x84259fc2b7056a 0x158c0294b418282 0x2d1611d85c09687 0x1dd25a3c38908e1) (w 0x247c3834b49889e 0x2d36048896a9697 0x1f4a5a7c0910405 0xfb45104b519442))))))))) (q (q (q (q (q (q (q (q (w 0x2d4e55d869c9443 0x18043f588e10fd9 0x18042cb4b558c0e 0x15a45aa859a96af) (w 0x2543ee87db0fa2 0x2d4c3a8869d012e 0x16743f587750166 0x11434e4b5587da)) (q (w 0xfb45a88b5516b3 0x25fe1d3897e96a3 0x15e4556caad0d39 0x2d5610a87d103da) (w 0x154425382d30d39 0xac427b818f0bb2 0xa1c1418a1502fe 0x2d543e9860b0aea))) (q (q (w 0x1fa41f687970fca 0x25c3ed4b5b96a2 0x1143ee80b301b6 0x1fb45a987510d3a) (w 0x9d410a87d30512 0x11404a80b281b7 0xa1412c8a8e96bb 0x2d7434e4a8f8c0a)) (q (w 0x1fac06d8b5d8fa2 0x2d443f483ed16b6 0x15e410440db8eea 0xfb45ac80b28413) (w 0x2d6e1f68b5c96b3 0x2ae401284b90635 0x2b54052869d0be6 0x117c20f80528973)))) (q (q (q (w 0x1a7404b87dd0fb6 0x1fb42c085610106 0x89c11184b91573 0xabc08f819102fe) (w 0x16e43cb87e5055a 0x2ae2111cb530ea2 0x2d4c3a882230c0a 0x2d6c0f982150fa6)) (q (w 0x1dd45a887e907da 0x1f82111cb5901b6 0x1fb2113c4c51542 0x1f6c11389a11376) (w 0x1f9c34e80970fba 0xabc50a81ad0366 0x2d543e9860b055a 0x36c5ac82230fd6))) (q (q (w 0xfb43cb87e50eea 0x2a8a06dcb510fd2 0x188c34e42238ade 0x1f440f680a3044f) (w 0x88c25cc7e9042a 0x36e06d81070fa6 0x1a72111c3b30ab9 0x167255cc1ed15ba)) (q (w 0x10bc1e4459d87de 0x11ac19483a096a3 0x2d56249848f06d6 0x1dd422f8053080e) (w 0x1f4404587dd0fda 0xa1c0ca81e496b3 0x98c21a82ad07b6 0x41c3058a6f130e))))) (q (q (q (q (w 0x19a5adc7e50f2e 0x15945ac40678512 0x1fb42c087510fa2 0x2d525acc59d0fd2) (w 0x2d565ac87db085e 0x1fb43f384d11341 0x1f743f2879700ce 0x1dd40338b5511f2)) (q (w 0x41c3058a6f16b6 0x16743f482150fa6 0x1e5c3f28ab90fa2 0x2d5606d87d908da) (w 0x1f725acc7230bd5 0x159c5ab87ed11c2 0x2d543f583ef0ade 0x1f4c07e87510eea))) (q (q (w 0x7b411348e1820e 0x1f4c47084b896af 0x24fc5ab48e1820e 0x1f4c5adc2150fa2) (w 0x1fa25aec8e1020e 0x23843ed8b5d07c2 0x12244cb84b891c3 0x122608387d311c2)) (q (w 0x1f42113c091044d 0x238610a84b99572 0x1fa2556c1ed1559 0x2ca470c8e1155e) (w 0x11b43ed88f9101a 0x2ac43e94b5d8912 0x16cc5694b5f91c2 0xabc2fa85f70322)))) (q (q (q (w 0x1fb43028289055a 0x1e5c3f287751342 0x1fa43ee8adf0886 0x1f4c2448b5d16be) (w 0x2ac43f44ad391c2 0x1f9c56984d116bb 0x23843e980db0fb2 0x2d7e14482ae95a7)) (q (w 0x2d72348c2e30d21 0x23843e987751342 0x13a425149a18fba 0x2d8626887e696bb) (w 0x26845b1cab10fd2 0x23843e980db0fb2 0x36c5b187d89343 0x19aa5b1c8e10fa6))) (q (q (w 0x13b4042808905ca 0x237420f8235060e 0x6843a8838d1412 0x2664114825b0e5e) (w 0x1f8c3ea87950fca 0x1a5437f88cd0f2e 0x159c2c2858f0e0e 0x1d440a78a968113)) (q (w 0xa6c04487d101ca 0x6fc1d387970fca 0x1bfc48b860516be 0x2262b385850b1e) (w 0x181404482890559 0x242a044c7e70fb2 0x2243f4414f87de 0x2d543f580db029e)))))) (q (q (q (q (q (w 0x1f4c56980310912 0x26843f68b6311c2 0x63c25340898fba 0x17c424c82850a92) (w 0x13ec27487e10bee 0x14ac29682c505c6 0x12441bc8309060e 0x6fc30287970fca)) (q (w 0xb1440683c88cd7 0xc41bc847f0612 0x10b4003869c88ff 0x1194233847f118e) (w 0x28a401887e50cd6 0x163c38387050d2a 0x2d7c3f387dd0b0a 0x36c3ec860516c6))) (q (q (w 0x2b4c47087d30912 0x11b404488f90fb6 0x10b65aa87eb0ac2 0x1f6c3e8857f1559) (w 0x90c32a447f91f2 0x20ac140827f12c2 0xf2422f86db080e 0x1a74005801d0eea)) (q (w 0x1f8c3ea8795014a 0x163c37e88df0bc2 0x2432335c5610b02 0x126434e88c78036) (w 0x11fc33584cb0fc2 0x1fac06d87d90fba 0x1f6c569848916aa 0x1fb4236808911f2)))) (q (q (q (w 0x1f6c2b887e9085a 0x22647087d30112 0xf3206dc6030b2d 0x17841eb83a50af6) (w 0x3b420384730d8a 0x1cbc1e4844f0716 0x743ba85850fb2 0x1a743ee8045007a)) (q (w 0x203405980890fbe 0x11fe4cb87e8885b 0xb8c1ea442d885a 0x11da2b8c5e10913) (w 0x2d243ee466b919e 0x224470c7df101b 0x242e29f83d691f3 0x11d44ccc8ff07ad))) (q (q (w 0x28261718a029343 0x1f72556c38b1491 0x16143ee4ad3889e 0x17841eb4b558b1e) (w 0x163c5a5847896bf 0xb441c587d896c7 0x101c36283c908f2 0x1a741eb89a10bc2)) (q (w 0x40c39780e30146 0x1f742278585074a 0x16844e84b658eea 0x28c1e64b6788a6) (w 0x13443ec4b69859e 0x1b244be8b5516d2 0x15ec2b280e308f2 0x1cbc56987e7071e))))) (q (q (q (q (w 0x1f4c5b287750206 0x10b452b87e9042a 0x2742216c0890fbe 0x1d443ba80e50a7e) (w 0x14fc5054b5581f6 0x245c2b580e5048a 0x2d9620984750d8e 0xf4c1dc82fb0b1d)) (q (w 0x1f643ee83a70b0a 0x2d545b2875116a6 0x1b2448b85e112fa 0x15ac23a86c70d8a) (w 0x1f7c4068b558826 0x203621687db0112 0x1fb2033c5ff00cd 0x110c3ba845315fa))) (q (q (w 0x2dae2ff89ba96d3 0x245c4fb83a70fb9 0x3ec3a886190d8e 0x163a5b6c7df16d2) (w 0x25f43ec8b6f89a2 0x11e43a886c916a6 0x16142b5838f12ce 0x2da45b687dd0fce)) (q (w 0x2243ef880d0fd6 0x2d8a406c42d0fb6 0x2d0a4b3c4d10712 0x2cc3a88083082a) (w 0x259c3ec804b16a6 0x1f742c28b690fce 0x2d245aa4b538206 0x1cbc3ee8b530fd6)))) (q (q (q (w 0x15ac04487df101a 0x2ca406c42d0fb6 0x1d44397808f007a 0x1a743ba80e901da) (w 0x1f7c4068b5381c6 0x180c2cd480d8112 0x2d8e2c489a096ab 0x2b4c3ee8b6d874e)) (q (w 0x2db2569cb530eea 0x2db63f687dd14a2 0x2d543f6841315a5 0x15b4304859695a7) (w 0x1fa456987eb16e3 0x1f6c04487df101a 0x7dc568480d885a 0x1684209856b1416))) (q (q (w 0x9d421687db16a6 0x2243ef877508a6 0x2b4e40682890fda 0x1d44045841515a1) (w 0x2dce2b580e301f6 0x1d44030808f01ad 0x2d4c5b68407082a 0x1fac50a8b730d3a)) (q (w 0x1fb43ba845315a6 0xa1c141828902fe 0x1e5c3f2880d04ea 0x10b43ed80890fbe) (w 0x203601e869c885b 0x10b43e9821508fd 0x97c5748a96885b 0x13fc17084ae88ff))))))) (q (q (q (q (q (q (w 0x2b4e27e85ea85c3 0x12e2574c27d08a6 0x28ac23d442d885a 0x3a43ba44b98a56) (w 0x2db620389a096a7 0x15fc5b9c09912bd 0x2dde29f89a096eb 0xb7425d4b799416)) (q (w 0x2df61a984f896f7 0x188a5bfcae50949 0x27f42e44b8183da 0x2d5e0538b5693fb) (w 0xc640ec837300d5 0xb141bc807700fe 0x1cbc1dc847100b2 0x3b448b86c50ea2))) (q (q (w 0x1dd435885e10116 0x1141eb8b431342 0x1f6c1d385630d3a 0x1fa43ee858507ce) (w 0x27da5a1c7d107e2 0x11d43a886c7122e 0x23845a180e301f6 0x1f6c3ee83a70fbe)) (q (w 0x277a470c7d107ce 0x1a725a1c6c50bc2 0x2e0e07d80a71476 0x2d0c23c80ed0ee9) (w 0x2e0c3f3872f071e 0xab42ff8a5104c6 0x2d0e13180fb0fba 0xd7c28285a912a9)))) (q (q (q (w 0x237c1e985eb0bd2 0x2b1c06b435f8bc2 0x23cc24f8199058a 0x13143f084f70932) (w 0xd7c35286fd0b1e 0x158c3f187d50f2a 0x15d40c08585074e 0x5fc3f68a510fce)) (q (w 0x9d414382830512 0x1d4407d82631686 0x104420a84090fd6 0x1f4c47084070826) (w 0x1f7455c87d1042a 0xf9c1f887db0fd2 0x2243ef87970fca 0x2bec2f54199885a))) (q (q (w 0x1bf438388df123e 0x23862c085630b1e 0x159439780ed12cd 0x257c06b87d100be) (w 0x23843ed85770126 0x1f543ca84d10b02 0x98c07d83890fc6 0xa0c0bf818104ea)) (q (w 0x114c3cb82870fca 0x2b1e14487ed0eea 0x18242b6895d1565 0x1f941438ac70fd2) (w 0x2b1e13180fb0f2e 0x64c0f280590d39 0x98c15480a701ae 0xec41e74afb81f6))))) (q (q (q (q (w 0x34c01083f3017e 0x5dc053869d01ae 0x98c156860915f6 0x15dc1f94afb81f6) (w 0x2b1c156860915f6 0x98c07d87d90fbe 0xab430483f2958f 0x2b1c21d826301f6)) (q (w 0xe2426888e095f7 0x16242d485e891c3 0x86c33687dd02d6 0x237c2f5850511c2) (w 0x114c0c084710d8a 0xa243ba817f0fda 0x2bec13a82870506 0x2b1c203843b0fb6))) (q (q (w 0x1f8c3ea87950fca 0xe24149842d0f2e 0x2243ef81990fb2 0x2c3c05789b88437) (w 0x1fa43e889570c12 0x1f543ca88e113ee 0x5fc0c085b90fc6 0x1e5c14387e50506)) (q (w 0x237c46286c7122e 0xe2407484790d8a 0x1fb413a877508a6 0x14c42f4466d8512) (w 0x1fa426885810b1e 0x25f433687db07d2 0x11e436286c911be 0x1dd43f6845301d2)))) (q (q (q (w 0x19b61c482750512 0x2c3a470c5311649 0x259a49fc7d1127e 0x15945b4858516a6) (w 0xfa43f487dd127e 0xfca49fc66d076a 0x1f7c3ec893f0b1a 0x2b1e0538b0e9373)) (q (w 0x11c42218a8b14a1 0x1f444fb89170d8e 0x18243ee83a7158e 0x1f6c20a89b90fd2) (w 0x86c3a8866d127e 0x6643ec8389085a 0x1f4210dc0890fbe 0x2d2c238466d96ae))) (q (q (w 0x24fe2c2844f0b1e 0x1f7c1c487dd0eea 0x86c3f585610112 0x6643ec87e909a2) (w 0xb7c415869a9373 0x1e5434e83d50016 0x2d242c287e30faa 0x16142c786fd0bc2)) (q (w 0x26e420584170fba 0x1fac2b080890fbe 0x1f643f484d10436 0x27d43f649b98332) (w 0x165424f860309d2 0xb143f0856f0932 0x23342f083b91172 0x11c436386c5122e)))))) (q (q (q (q (q (w 0x2d241d385670826 0x26e41f487dd0fb6 0x1f7c1c4821b0fd6 0x6643ec842d0112) (w 0x26e625482108437 0x1cb210dc21b0fcd 0x17844604ac78ac2 0x177c24d83ce95f7)) (q (w 0x2c9610185550ab6 0x7b42bc8a7d0d39 0x2d0e3f482150fa2 0x2d4e10d87d31402) (w 0x2d0e10d8b430fa5 0x1dd42f080ef12a1 0x1ec25e4b5787ae 0x27cc5ac407b8976))) (q (q (w 0x25425acc8b909fa 0x22e45ac85e1052e 0xe245ab4b698712 0x29443f383a70b12) (w 0x17ec3ee87db0fda 0x1f7c5a98b4307d2 0x6643ec842d0112 0x11e2528c21b0fa6)) (q (w 0x1f825a1c0ef089e 0x1b142f088b90932 0x1f4c3ba844f1686 0x6643ec83890436) (w 0x28325a9c0890fbe 0x6e425f87ed05ba 0x22e43f0807b0a22 0x271c36285e11692)))) (q (q (q (w 0x27dc07987d108f6 0x2e0e3cb87e5082a 0x86c3e9858916ad 0x1f7c0cc87d90712) (w 0x162c5ab4b858112 0x17ec2f985110fc2 0x2e143f685ab051a 0x1d444f1826b1692)) (q (w 0x29443cb87e51706 0x1f4c21683b507e6 0x6643ec83890436 0x245c5a980890fbe) (w 0x1b1c5a1877494a3 0x6643ec838914a2 0x2243ef821b0fa6 0x2d6c3f44a518fce))) (q (q (w 0x29445a9c7db07d2 0x294610d87d3085a 0x10b452883a716a5 0x29463ee821b0fa6) (w 0x10b43f482150cd9 0x12ca336c21b0fa6 0x170c238853d0602 0x233451386d90d8a)) (q (w 0x22e435886b50bc2 0x162c20983a70ace 0x3bc3ba4b5385c6 0x1dd45a48a028eeb) (w 0xe9c3f0858b05c6 0x1f741f487db0826 0x29443f5866d085a 0x6643ec821b0fa6))))) (q (q (q (q (w 0x18920ccc0890fbe 0xb142748b498932 0x159c4668a270b92 0x2d6e2c488be96af) (w 0x2d5c363877508e9 0x23e455c87d10476 0xfa43ed84130332 0x1f4c52887eb0cda)) (q (w 0x2243ef842d0436 0x86e0dd8aec8333 0xf22216c58b1181 0x14fc5af466d859e) (w 0x162423c871d0d8a 0x1f6e4f384748eeb 0xd9a47cc49900f5 0x178428182df06c2))) (q (q (w 0x2454257436191be 0x29ea48ac3d506cf 0x1c6c29249e78b0e 0x29462c480528e37) (w 0x17dc2fa821b141d 0xf7c5274a7b851a 0x178436a8a6887bf 0x29a60d985f6949f)) (q (w 0x123624683790a55 0xf62346c68d060d 0x4245374ab98bc2 0x11141d689a08213) (w 0x12642ae4a6f8816 0xf1c01283ca95db 0x2e0e021899c96af 0x2c2e20985671615)))) (q (q (q (w 0x11d25c2c4fb11f1 0x2e1e226841501e6 0x26825c4c0ed1425 0x23c25c5c44f01d2) (w 0xb441e448f187c6 0xbc425d4b8d813a 0x4b40ff42f18a1e 0x18e03188d6971f)) (q (w 0x4da5c8c1530979 0x105459d419b8336 0x3ec41887571727 0x17625cac829020e) (w 0x13dc2ba85ab04c2 0x2e662bb81fa972f 0x11d25cdc2d916a1 0x15cc1014b9d81de))) (q (q (w 0x2e8627d84ae973f 0x16525d1c0170fa9 0xadc50e4ba58c02 0xb3c24f4ba7856a) (w 0x2eae48288289753 0x298a4c8c57b1321 0x123a531c5770126 0x2eaa5d6c60b020e)) (q (w 0x19b25d5c0830132 0x6d4157466d8132 0x67c27c41b582ae 0x2ebe24c84a4833f) (w 0x101623285b10809 0x2ec61b5836d0bed 0xd241e385530bad 0x28421a2c577068a)))))))) (q (q (q (q (q (q (q (w 0xe34295423d847a 0x63c4794a11839e 0x131c4648b3e9767 0xae441283891172) (w 0x2ed602182b2967f 0xee2336c3e70cd9 0x20a24a1c4131286 0x155c24f4b939726)) (q (w 0x12940cd849e976f 0x1dea0cdc54d0aae 0x2eac102454d889e 0x153410c87d5025a) (w 0x8543f881ed0afa 0x2eae41682b5056e 0xf2424f83510881 0x2642ab83b1161e))) (q (q (w 0x15f40f685dd1236 0xf4c35889171726 0x15f42ee854d0eae 0x20b415c82b703da) (w 0x2aa44fb4b939062 0x20b42c282b9056e 0x15362a6882c9553 0x2114159826314d9)) (q (w 0x2cc1dc8b0b080e 0x1d5c07d89050106 0x2e4c3f882b51552 0x15341e986b1122e) (w 0xadc2c28bab1016 0x29b615c882d1062 0xf341598557118d 0x29b4414857b014a)))) (q (q (q (w 0xe2c18f8824918f 0x40c39a847906f2 0x25c159473581c6 0x20a446387350166) (w 0xf4c2f086c514da 0x20c45d5880b0a9a 0x20b42c282b9056e 0x20d4262883c8a9b)) (q (w 0x1cd6097815b028a 0x1bf42c780170112 0xadc1ec82b30bc2 0x153441685850572) (w 0x2245da8ba28113 0x5140ad40898a9a 0x20d4463c12f0a9b 0x29b626b84cb0faa))) (q (q (w 0x246c1e485d5176d 0x1fc40f680990406 0x158c2b288451052 0x226044855f0ac2) (w 0x22604489971081 0x1bf22eac5630b1d 0x2ae62c78aa99572 0x1fc45c0c0971701)) (q (w 0x2e4e2b185651052 0x1fc410b87350fa9 0x1054422875712d6 0x20c44148b3b1616) (w 0x29b441283ed07ce 0x1ac448b80ad014e 0xadc41682b907b2 0x1bf42c782b31726))))) (q (q (q (q (w 0x20b415c83d90bc2 0x1cd61598b93056e 0x1d5e24c812f0949 0x2cfc26a88350faa) (w 0x2094227883d174e 0x15bc1f783f11062 0x1ad434987351082 0x22415c82b707b2)) (q (w 0x29b63bd82b3105a 0xe2452480ef1015 0x165441e844f0c06 0xfbc1f88831104a) (w 0x162442088490ade 0x20b43bd8a6d0b0a 0x20f2044c089056e 0x4e4259477b898e))) (q (q (w 0x2cee301870094db 0xf1a58dcb1b0b1d 0xf4259fc42f0aee 0x8125c9c42f0bfa) (w 0xaf25d1c0990afe 0xb6415e4bab85a6 0x2ede04487a3176b 0x2e8a5dcc5e107a5)) (q (w 0x2c3a5ddc1ed025a 0x2e9c41e4bbd8132 0x2c2c4b78844977f 0x20f45d3868f122e) (w 0xadc4ec88490ade 0x20945db88290572 0x212655788308d1f 0x2efc424468f8d1e)))) (q (q (q (w 0x209434786b50d26 0x1f52347ca61105a 0x9c41e84d50a9a 0x1dec41a82bd003a) (w 0x1a3c4cb83f1104a 0x202a347c0890f46 0x2cc3bdc917172a 0xf6439a86b10432)) (q (w 0x15343ea882d0b0a 0xacc00e8025004e 0x158c04482b9056e 0x2edc414868f1082) (w 0x1ac410c877a8567 0x7401280b307b2 0xadc15e8735105a 0x158c04482b90f46))) (q (q (w 0x2edc414868f1082 0x1dee2be82048e6b 0x160c39a483d83da 0x175239ac68f1082) (w 0x4e425986d50dfa 0x9c412815b0996 0xaec15b801d05a6 0x160c5db88290112)) (q (w 0x1cd43ea868f1082 0x1e8c15e82b3106a 0x4b441e40898112 0x1756023815a8567) (w 0x1a3e43480070d41 0x80239ac1b30a35 0x24ea100c12d03de 0xfc44cf47a383aa)))))) (q (q (q (q (q (w 0x27dc0748a068fab 0x9c09b4825882a 0x21261348754906b 0x240249dc4991239) (w 0x281e20989018b42 0x2c8a170c4c705c1 0xa585c17f13c6 0x289a591c087011a)) (q (w 0x134444a4b958826 0xa344dd4ba78996 0x674110817e976f 0x8225dfc5db0bae) (w 0x9144c64bc18c12 0x90c2e1498d8b42 0x13c1f380b29787 0xe2c0768478978b))) (q (q (w 0x49c0ee8158978f 0xddc28c403f807e 0x15545624159837a 0x18141568a9708fe) (w 0xd0c02b4ac58512 0x106c11f8a0a80af 0x7b456e86968687 0x2f2e1438b409793)) (q (w 0x12ca5e6c2c50945 0x44c087858b05c6 0x15fc050883a979f 0x20ee04a88468143) (w 0x66095801902b5 0x1dc2423c1471541 0x24941eb4aa1889e 0x2c6e58d8bce97a3)))) (q (q (q (w 0x7ec5e7c55b0409 0x4c447941fb825a 0x2f561a682da97a7 0x4442b383a70a8d) (w 0x2e143db4bd78226 0x17925ecc5e513ce 0x236a5edc5a1089a 0xe2c23d48db8826)) (q (w 0x15f4126820097bb 0x7e4122874c849b 0x43408880830126 0x2f7e5e487990ad2) (w 0x12f45f0c37105e5 0x24ec0a2849917c7 0x3b42278aac97cb 0x1a5c48387710e56))) (q (q (w 0xb74179837306d2 0x24ec3db472b85ee 0x2c6e2658b1a955b 0xf3a5f3c4fb0a49) (w 0x11345ec4be98af6 0x2f2410a879897b3 0x10c097815e97d7 0x2df40144bed8d2e)) (q (w 0x76c16c812f0946 0x2f7c34b804317da 0x2f243cc82170f2a 0x1f145f5879d0b72) (w 0x2df633187ab14ae 0x270424f8349063d 0x15ec1678499009e 0x13143d387b707ce))))) (q (q (q (q (w 0x163c3e087bb09a2 0x15a42dc82170f2a 0x1bfc3d58bc90f32 0x295c3e24b7d96fa) (w 0x2f625bec7ab16fa 0x28125ecc71f0b42 0x2f643e68bdf8c06 0x8425eccab10f66)) (q (w 0x16cc3d14beb83e2 0x1ecc30282af0bea 0x23043b88443089e 0x2df43dd810b0d62) (w 0x1e7414482170f2a 0x2fb65e48799042a 0xb1434b812f0945 0xee40fb85c909d2))) (q (q (w 0x2b143d98413077a 0x245c46680e50e9a 0x15a43dd810b17da 0x8543ce8b7d074e) (w 0x2f243cc82170f2a 0x230422f877097db 0x1f342d085470d62 0x15a4089811117da)) (q (w 0x2f243cc8b7d074e 0x1d342278b6497db 0x41c07d87b30ee2 0x1e745f68bef81c6) (w 0x2df45e48799042a 0x2f245f7879897db 0x22c20f8a6a97df 0x15a40868111048a)))) (q (q (q (w 0xab2535cbc90f32 0x1f34144860308fe 0x2f5c3a6859f0b42 0x1f045ec8bef14d6) (w 0x1f145be87bb0216 0x84c3ca447f97da 0x2f6616e893a97af 0x2a845a94bef8f6e)) (q (w 0x1e54395893b0f6e 0x29ac3d9874d0426 0x1e6411d810f07de 0x2df423f879d1792) (w 0x2fb43e28a610f4e 0x2fb43e2856f0b32 0x11fe4ff87a2821f 0x1eec085898701f6))) (q (q (w 0x11fe23f82b093ff 0x1d3420a87b3020e 0x8b40fb89ff077a 0x1e642b587bb0216) (w 0x8543ce4a6b9792 0x2f243cc810716a7 0xef4045874c96fb 0x1e642b58407086a)) (q (w 0x8b40fc4bed9792 0x1c242ba86290bb6 0x43408884d10b1e 0x2fc65e487990ad6) (w 0xfb424784431181 0x1f045be8bf10f4e 0x22c08787c90b3e 0x2d4a5becbc90f32))))))) (q (q (q (q (q (w 0x17845be8b538c16 0x15ac08981110dea 0xe9c5f68bc90f32 0x27fa089c10f0f92) (w 0x8543ca879d04c6 0x27fe5e48799042e 0x27fa37cc3ed0df1 0x1f24089874d16a6)) (q (w 0x44e5e48799021e 0x15ac58d872b1559 0x277a395cbc90f32 0x2a863d987c51542) (w 0x2a82556c41115fd 0x44e3e281130bc2 0x92c16586850ce1 0x1ecc3e089f709a2))) (q (q (w 0x7e419f8a6b0c16 0x408883bd077e 0x1f240b38163021a 0x85c3ca879d0ad6) (w 0x1a5a000cbc90f32 0x13c2a68163825e 0x1cac26287a70f6e 0x27fc30587b30f82)) (q (w 0x1e54000808b0e9a 0x163c10a82170f3a 0x15ac1d3810f0f92 0x198437e8bc90f32) (w 0x1862000c7c50226 0x41c3d98771089e 0x27fc3a6847f01c6 0x85c3ca87bb0216)))) (q (q (q (w 0x2fba085cbc90f32 0x1f343e08a0d098a 0x44e30585ff0f66 0x1d34116808b03f1) (w 0x1e5408989ff0216 0x163c10a82170f3a 0x18a42f086c70dfe 0x435686a5122e)) (q (w 0x1f2408681110f8a 0x2f243cc856b021e 0x43c3e48a010003 0x43622688c08217) (w 0x17843628b430ee1 0x29943d38389021a 0x1ecc3ce87cd0f82 0x42c30386090bf6))) (q (q (w 0x43c3e480010ada 0x42e2a983ce8003 0x15dc086c3e90b31 0x43c3e480010f56) (w 0x4461b58492821f 0xbd2089c33b0845 0x59e18d831f06d2 0xf9c027824b859e)) (q (w 0x12ac58d87a70847 0x1e542b280010f56 0x1e6408787c5042e 0x58c46c447f9792) (w 0x12f41b882f30932 0x58e49d8499028a 0x1eac0b1847f0f6d 0x1f1410b87950002))))) (q (q (q (q (w 0x65e48799021e 0x15641ea80b917a1 0x165205cc44d0422 0x16143e2810f8c06) (w 0x15bc00085890f9a 0x58e00085850f8a 0x42c2856f0f89 0xbcc09785d488ff)) (q (w 0x143c0a2893b0d2e 0x1ecc2c587b711f2 0x16143e2847f174a 0x2f5c00085890f9a) (w 0x58c3ce8bc90f32 0x10c05940018f5e 0x11fe01382da82c7 0x67a15dc2bb092d))) (q (q (w 0x15b4593419f86a6 0x125e2ff8b9686a7 0xd121efc57b07bd 0x15f41004345868e) (w 0x154e2b4898c8403 0x289a2eac57715b1 0x136427946718ace 0x1a162c2897e89e7)) (q (w 0x4220dac1d50369 0x162c52741098c16 0x1cae07d8ac48d2f 0x2c723a6c56b0fad) (w 0x116c1b047718ace 0x1e562c48bd086c3 0x2e23bac44d0ee9 0x8640cc40b98b0a)))) (q (q (q (w 0x1e762c48bda8f33 0x1dc2342c5630d09 0x11345ac4771883a 0xd861be83608f4f) (w 0xc8a3d5c44d16d1 0x185a3d7c4090822 0x17f44d946178002 0x1ede21a87548f67)) (q (w 0x256a3ddc0950d75 0x15042a285c31246 0x162c44b47c18ace 0xb8c25747c58b0a) (w 0xc0c1d28a748f93 0x1a5437e85e107a6 0x16ac2ae47cd8e0e 0x25fe17283d88faf))) (q (q (w 0x26362c78b4b08f5 0x118e32f86c108c5 0x245c20e89d70771 0x41c05946c1919a) (w 0xe2c4c649ff87c6 0x4ac572890c944f 0x11041e74a4f8132 0x29ae1938333057a)) (w 0x220253ac0e912cd 0x550c453089e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,15089733908562725355524),(3,1053962173398220933),(4,10470064156),(11,1843241),(12,815244452427899013),(31,779215655408902277),(32,62871559003799854209179781),(40,15973802182),(41,35667591746645609616678932),(42,139654620700759),(43,9887945740058838016004),(46,9445881489758417584272),(49,66498963782546637051822213),(51,9408979016953409847456),(61,1121527164602957921),(68,67),(77,139100368904325),(80,959366238378991749),(91,17181909217),(92,7748727289404285895216090713956439),(93,47525620721578902731620967879989755922),(106,66498963705999737239085196),(109,1148554810553467073),(114,12544348966810663952413),(132,9335106467317849276561),(133,9261364524271848161428),(134,16712106197),(135,140204444647617),(136,77379554494593114159308960),(137,105181121517887267174752284),(143,1135011022027219100),(144,1315075283132653572),(145,1315079681447600132),(155,810742502202318980),(158,1324083581899038726),(159,1324114368627269638),(161,70730683680981960566825122),(164,126455515512999),(167,17114800353),(172,16040902799),(177,972870438983204997),(179,1035946675041501320),(181,14499618255385133416482),(194,14020088509750529368109),(204,1376296),(205,950367285595668612),(207,16913375373),(218,9445602256685983105184),(219,13825794191),(243,864796143695265936),(245,1801471740275482642),(250,16711876789),(253,626471412655406639277560635540),(255,103366241058964),(256,103366643851433),(260,77380587377131808972079252),(269,16040476847),(271,517249969260287540654578205189242106429468),(273,9224471039423299616946),(275,815249400364507176),(276,8633945525140149616802),(282,14020088509750529450013),(286,114852565098911132782436397),(293,1035946675846848648),(294,106115422920873),(297,8633927506343123763357),(316,34894767841059528424976400193305442996530736103458),(322,9408893426020367302818),(325,77379886400860856299815057),(326,1148546560659128482),(345,12148088980),(349,26643054691),(350,13221773444),(351,13355991172),(352,14161297540),(353,1859716),(357,1459208065542299652),(358,1459212463857246212),(365,954875284611965060),(368,108203214796074095909396553),(375,12027736546106405347334),(376,1148544913740783817),(377,13826064583),(378,15436726471),(401,15053020595190753755202),(403,13758644356),(406,13892862084),(409,14698168452),(411,119860593524899),(417,309521886338924840860489351197),(418,9445872495206566863053),(425,1148557009912430780),(431,309054892208587513470924364779689657658346083675635746),(432,15237582624165011775561),(435,103669742959008987713650758),(469,2150145892881844370974053398265860),(473,14631469267),(477,1531274456545656852),(480,287231408959917638049996210196),(484,990910679573102740),(488,9445881522748330311893),(490,188022797295686),(493,1153060608667254972),(494,115759333232568055993253919),(495,1013430876733325513),(496,140754200305877),(506,3547423),(510,126035018123768025208995866),(514,9408852908469007302810),(529,126458133029033),(534,1540287703718486101),(547,38387748641265069089865760),(548,12986944727088862855199),(561,2555846082366163931527589801771038),(575,954875284611965093),(580,1540287703718486089),(582,61149051897978828111922237476950573104),(587,140204712665261),(593,15839297700),(596,130857387319462),(602,33249297426088229769625638),(603,2576168112700828905866535981408297),(604,279807698175895011507852148768),(632,1639371844329504812),(633,37480722203628425615786028),(636,138554371571884),(644,2576140873485644109582156943425570),(645,13503521126143398363182),(646,13503584176538181550126),(651,139654017630382),(652,131407076245678),(653,139654017433774),(660,54406347918650822768468020),(675,126035018231867610875183154),(678,127004935749768),(681,14020097521897922011165),(696,1860043277261791305),(712,810701265616691252),(713,17181909208),(718,16980582625),(731,1144052860663316666),(741,77380661434353220322762914),(742,38386973832974677473402909),(746,633902378470284644474674446456),(750,1098984424098644125),(752,3383639),(757,1720444884026638398),(758,1589840494832894014),(759,7748766872050519959116362566647870),(779,22972247214609227875139588),(780,12986944728738130296861),(781,14647012050793696116740),(782,11400650838089163833364),(783,136901277941812),(784,1126034062429536443),(785,99517748904069),(786,136905037201604),(787,1544788004811014224),(788,3547445),(789,7084252354570109820981),(791,3350799),(792,14093884498192089227295),(793,3547409),(794,3318043),(795,3350811),(796,96718234826099057001496593),(797,3547421),(798,3383583),(800,11990861078954968186946),(801,309519165997544756919897989124),(802,3350817),(803,3252517),(804,3350821),(805,3285287),(806,3350823),(807,3547433),(808,14352044302795457003554),(809,14352044320389790793794),(810,14610298719827390726178),(811,194070111248454),(812,15089914065743839068194),(815,14499618272979467206722),(817,3416373),(818,954832946366963796),(819,109959283810345),(821,14056855885013754445856),(822,120960574890165),(823,117268165960611931365933084),(824,15385147558010427047996),(825,3350845),(826,1925252),(831,3547457),(832,3252549),(833,262470492037476336092465086468),(834,4464580490782332067860),(835,3285319),(837,14942340130748496445506),(838,15200585535083281694728),(839,981901280825409620),(840,314470925933311835585707646984),(841,3481929),(842,3514697),(843,15237506058024617959494),(844,1081451),(845,14610298737421724516418),(846,11275370536),(847,13422854216),(848,14228160596),(851,1126004373065261210),(852,17181909205),(853,14020376745076497219676),(855,1130537662727880868),(857,9445872506202152796324),(859,114852565098911132782338093),(861,12885983296),(864,126035128930346450769559629),(865,16912515196),(870,134155586871460),(871,16711950517),(873,1081456),(874,3383655),(875,3449191),(876,3481959),(877,14093884498192089202719),(881,15436120166),(884,3121521),(886,136901815607460),(887,136901345706132),(889,1053947328648847525),(890,124826092412252981700476978),(891,15033466976),(892,1013420428419661972),(893,12080676916),(896,139654017376430),(897,9408979012007419617453),(901,9664757776),(902,136901815607429),(904,105564391260213),(905,1081430),(906,1121530460519333952),(909,14130714927699797540944),(910,38387896309796549140422687),(917,9408893443612687483037),(918,4464634540025644245065),(922,139654017433777),(923,4169450589554852831249),(934,37782732284096247601995805),(939,1099005315826131077),(940,77078356106882334745444512),(952,14021056788617746849869),(954,38386973832971928358617119),(957,99517749035156),(958,1081374),(970,14094852773213029253207),(972,11275280449),(974,14093884498193632993367),(976,7707850503867137802206320746463292),(977,8633945523490613698722),(978,1117012568181407864),(979,314470925933356879280844906558),(981,314470925933356879280844906561),(983,123314344747336099095494722),(985,1148557009174143198),(987,9335065932722111774748),(989,105565264191552),(992,37782326446705681365180436),(994,136354877857879),(996,886400735498763035597200875593),(998,4204022622071227701916506236163410933364367430),(1002,16980582601),(1003,9408979022453182972082),(1005,314473646569853338256736239648),(1017,77380587633871627382128813),(1030,92368708640808),(1042,29319919496391666742583325),(1043,8486403092793753395252),(1045,8052963399303364416785811996164100),(1047,10872717398),(1049,1035926878865449012),(1050,887308094182588581),(1051,7969898771130640040068),(1052,972888031303368836),(1053,139100369002629),(1054,12148048020),(1055,1098977826223325317),(1057,17046732926),(1059,15973802159),(1060,9334917296341484306460),(1061,139103389196452),(1116,12618036868861838114889),(1117,7084401004151520624668),(1118,846776247090651269),(1119,14093884498194169839678),(1120,1540295950055694421),(1121,940937193163764747767149928516),(1122,1720444882952806462),(1123,127004935520389),(1124,2810185),(1125,180875971715142),(1126,3416445),(1127,3121505),(1128,309521886338974382107604516944),(1129,115457101795695841719935038),(1130,1153061708313116883),(1131,8117549265122437005452),(1132,124259109773476),(1133,102763306875732796166021140),(1134,37783396443445195127889940),(1135,3383679),(1136,15237582626915804233790),(1137,1157564209166024768),(1138,1157562001754161216),(1139,119305065365576),(1140,119305065463880),(1141,977380080823631924),(1142,1724945185656176744),(1143,9408979022452780179644),(1144,1013430876733325493),(1145,139103388934308),(1146,1157565308677881920),(1147,1157562001888608320),(1148,136905171460193),(1149,9445881522748867182780),(1150,1148557007965921461),(1151,2892119),(1152,314474553264276597673174990880),(1153,1724931989905735712),(1154,36573474423088291454156820),(1155,936835043887792261),(1156,140204713124056),(1157,1540298700445433943),(1158,124259109470341),(1159,119303454752840),(1160,111225640025578959729721392),(1161,1157494381789249600),(1162,292187098568775839154082340934),(1163,3416405),(1164,2892117),(1165,972894631594852533),(1166,127008761233577),(1167,3514721),(1168,240188780329896536974230421536),(1169,3121493),(1170,14093884494345342271571),(1171,846776247359185044),(1172,12581116359116990316576),(1173,977386678698704960),(1174,1144033610820223048),(1175,119303454654494),(1176,9445881522748867313852),(1177,2576145825245948775514051426254880),(1178,9408979022453115945148),(1179,106113676853276),(1180,81919253839900),(1181,15503769769),(1182,977380083239551028),(1183,299616552193190517850470219807),(1184,900801844728102964),(1185,2535600817613557656704286534025284),(1186,136905640345652),(1187,136903694188596),(1188,139104663568468),(1189,139104663273524),(1190,1143996227424780340),(1191,81921133150260),(1192,1855536379099480096),(1193,14093884496544566927422),(1194,2150158270771006118241827568320546),(1195,139104663568436),(1196,1873550777474744352),(1197,12544348966810663755796),(1198,5192923329947815094563755007525026),(1199,134153036538004),(1200,4686036011203080978492),(1201,16644079736),(1202,119305065381960),(1203,299617157098894243277373513760),(1204,130857387475113),(1205,139100368904340),(1206,3514709),(1207,140204713124084),(1208,810736450055700532),(1209,954851638131720256),(1210,88517129191488),(1211,88521222914112),(1212,88521222914078),(1213,11342733448),(1214,3449209),(1215,12618104419007622356999),(1216,14093884494344469831742),(1217,14905446625006743552034),(1218,1148557008301629628),(1219,1153060605781213341),(1220,1121506819476553876),(1221,1135037411916849288),(1222,299617157098853710880593018912),(1223,16711876821),(1224,972894631594893460),(1225,14020520860264573075516),(1226,77682819061743790233108658),(1227,2040024),(1228,1589835545956769874),(1229,9482747966750613733440),(1230,972865490979455109),(1231,16980582616),(1232,35666890770370808653692960),(1233,16711852233),(1234,3449175),(1235,1724943534777884757),(1236,14130737436900431904838),(1237,3449161),(1238,257520848090832965900827885576),(1239,257520848017045989606123896840),(1240,257520848090832965900962103304),(1241,1153061709319880926),(1242,3137895),(1243,99136086640987943144554504),(1244,130857387409574),(1245,1153061709319880894),(1246,227055460081734),(1247,262470492258846274375257702404),(1248,9298258020116721139908),(1249,9298212979721528508549),(1250,1058415739541454933),(1251,9335106447525834768546),(1252,1932097572764778528),(1253,15385147574505182036028),(1254,13023964333070359429180),(1255,309521886338924839761984585760),(1256,37783433305411991298629661),(1257,37783433354950489835978772),(1258,7707952018577025806112528507043900),(1259,114852565098911131373248581),(1260,12618144956902162448454),(1261,134155586797677),(1262,2793801),(1263,1540297599323136085),(1264,1098977826827305021),(1265,9335106447525364908189),(1266,1099008066618564777),(1267,14093884496544566927454),(1268,810733703222796349),(1269,1932097572764876880),(1270,1724931989905834064),(1271,3121495),(1272,309521886338902317915691253780),(1273,3514711),(1274,14020097521899197530204),(1275,12544222866021097578525),(1276,17181909173),(1277,14020097521899197399100),(1278,309520072655047512638869700640),(1279,1013427027099943048),(1280,17181942009),(1281,292183169190877664491053039648),(1282,2097401),(1283,314474553264276597673174933536),(1284,2393579378198909426282019731087392),(1285,309521886338924840862301519904),(1286,12618144956902162473030),(1287,1148555905367113890),(1288,111225344864159680946511889),(1289,12987016787982039646225),(1290,9335106449725394895010),(1291,134153036538020),(1292,99136086609449551411879944),(1293,4612235505416387600413),(1294,99136086640987943144570948),(1295,1040441476293132328),(1296,136904298799297),(1297,900799095143669809),(1298,14020088509750529646652),(1299,2454463750953809599533817541165073),(1300,3481969),(1301,3023201),(1302,279807093712985204193264795680),(1303,1157562001888608368),(1304,1098977826827509908),(1305,139104933019841),(1306,16980582593),(1307,12138480064792407605268),(1308,900799097895395409),(1309,66497856775238581375606917),(1310,4543769844176756042334519537270920),(1311,130857387704489),(1312,14093884494344268267571),(1313,1153061709118554305),(1314,9003074081739014217895),(1315,77380661294719091952861344),(1316,3579091736498750930976),(1317,9003002017000365129861),(1318,972894631460675720),(1319,117110136447109),(1320,38387674840778525259767828),(1321,134156190908594),(1322,1153027619291521184),(1323,2040021),(1324,810701263603138593),(1325,1134975282328379425),(1326,34155733495849772466618400),(1327,108203214782563847118676038),(1328,2040009),(1329,1139529467276443805),(1330,16712106185),(1331,17181909193),(1332,9445881505702812721327),(1333,5111771402567097369648484809080964),(1334,108205022599511867673821254),(1335,4612217496515839189024),(1336,633896029395861152452834492561),(1337,140754200232117),(1338,2454463750954141640928243824713757),(1339,309521886338870791067555569684),(1340,38388006841633956014825492),(1341,77380661348778229594685602),(1342,1098981675319574661),(1343,14130714927699528908848),(1344,2576175540341064627155384631164976),(1345,139650863194285),(1346,15503769766),(1347,16443228326),(1348,77077839598069161934553250),(1349,1153061709319749822),(1350,136351589900408),(1351,5172593872878760172897590335242388),(1352,8633945523490613641361),(1353,869298093987987519),(1354,869298644079460476),(1355,8633945525139679756445),(1356,1153060609606910140),(1357,1540287703248683081),(1358,123314603042287727034376258),(1359,134702254981172),(1360,139644487065631),(1361,136905574064329),(1362,1153061709117513823),(1363,864760953819553856),(1364,1697921936543858758),(1365,35062649212482430412857364),(1366,12987016787981436035104),(1367,2040033),(1368,16711950529),(1369,77379886400854259230048413),(1370,108203399286036679835312198),(1371,114852565098911130903347229),(1372,36574359997418665207808070),(1373,972888031169323141),(1374,1657386792460812336),(1375,1724943534777884754),(1376,103366241058973),(1377,9150454357554480742416),(1379,4612231010613457510473),(1380,127006345150639),(1381,36574359997418665677611090),(1382,207264250781766),(1383,106115690905630),(1384,2576153251072795879983591515750420),(1385,14093884491596093440062),(1386,140200686010534),(1387,4686036011203080994878),(1389,1099002567047020653),(1390,12148162693),(1391,544992735825420373),(1392,103366240927877),(1393,124807187701924),(1394,124806717800596),(1395,9445809432165856174240),(1396,115457101755155197662339103),(1397,96718751334932020552007711),(1398,1126034062765080754),(1399,1153061709319389359),(1400,11946737727),(1401,4686035992509906690079),(1402,77380661366775035649687714),(1403,981897982156210240),(1404,62870636594536924620849285),(1405,1860051523598999637),(1406,1148557008100139198),(1408,115457101795695840444506143),(1409,76171477229694629965070496),(1410,1148555359906676929),(1411,1711436585663029340),(1412,14020088509750529458235),(1413,5132053815798301307210009802981533),(1414,1139542110049312935),(1415,139101174407316),(1416,139101174407332),(1417,1720444884563615838),(1418,1157494381789184064),(1419,99135754568059523376398344),(1420,1613989),(1423,15053047628335000698926),(1424,119860593524822),(1425,123615801299355078483943430),(1426,626471412470925673997687627924),(1428,12987070831177568092189),(1429,140753260757118),(1430,134153036538019),(1431,15348127970173423058976),(1432,1098984424098521116),(1433,2292179711696774801765023678332960),(1434,13023923784178958221332),(1435,287231409033736142291944603668),(1436,14093884498194169970782),(1437,9482747981598920548526),(1438,140199679352998),(1439,9335065929974743187652),(1440,104465551450281),(1441,12986944724889504325663),(1442,114852565098911132446892085),(1443,12987016787982040137801),(1444,136905037242564),(1446,16980025501),(1447,1098981675319574685),(1448,9335065929974743072916),(1450,140204444418241),(1451,9003002018649834406021),(1453,14093884498192559169598),(1454,13154680941),(1455,1860051523598999634),(1456,756671264898752552),(1457,38386973864503724296781856),(1458,37782510954692559136620573),(1459,4686035998005518393373),(1461,1148557009173881022),(1462,66797505402210504097284128),(1463,13872496543863466238025),(1464,139104932790465),(1465,134154714316981),(1466,14295728309),(1467,37178822821652089652568096),(1468,2535593389368158013301776670228512),(1469,130857387704391),(1471,1098986073365971092),(1472,14295670917),(1473,972870438983278725),(1474,136904700715105),(1475,106390158035979087915786269),(1476,12987016787982039638033),(1477,35666890761360860283920413),(1478,8117540287063193264261),(1479,103366241099924),(1480,8781690634856362746021),(1481,1148557009039925461),(1482,126035128903314407644758076),(1484,9335065929974743187604),(1485,9335065929974742679685),(1486,12986944728738600329247),(1487,1121499673456427156),(1488,108207678930658481849253958),(1489,117110136520868),(1490,140204444647649),(1491,126451958227017),(1492,1099008066618826953),(1493,13490495650),(1494,9335065933273747882177),(1495,134155922342052),(1496,1153061706366836926),(1497,139103388967085),(1498,14295802018),(1499,77380661434355422365843618),(1500,15237542081323005001798),(1501,14295670953),(1502,139102516682933),(1503,5192923331761572821935160869372066),(1504,76473745438468247414636692),(1505,114852565098911131373051949),(1506,959377232891216020),(1507,12986944728737324982289),(1509,106114818891945),(1510,15839035461),(1511,1098994319703179412),(1513,139103388999853),(1514,1067469673342738564),(1516,15503532103),(1518,12986944727637813362705),(1519,17114800321),(1520,16040657095),(1521,1040455772159926438),(1522,15503786153),(1523,13577880060690827116624),(1524,990909030104334484),(1525,12752216230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507254,get4 s2507254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a843c1844d0f25 0x4642ad8a6a9543 0x2642bf812d040a 0x2e3c12d825d149e) (w 0x106c43f4a4f8132 0x3c43a54a6b8ebe 0x3b43934ac58e52 0x2a22562cac501d2)) (q (w 0x2a4439c4a8989c6 0x2b661c4838f10ae 0x2bfe1c7838b10b1 0x2c6e3a180070e15) (w 0x2302088c111091d 0x104c58ec47111fe 0xeec16483aa964f 0x42de84eb077a))) (q (q (w 0x68c0d3852a8757 0x69e0a28ad48347 0x1494295818709e5 0x240e48189e68777) (w 0x104c5a5ca5710c1 0x29fe53f85ea96a7 0x2d662d384550bc9 0x25525b4c45f0f29)) (q (w 0x2df6000845508b6 0x2e5e2a58557079d 0x2f2623c833b08e9 0xa284c0010a11) (w 0x430d40038002 0x260e00089828c37 0x195232cc0010cb1 0x432846558002)))) (q (q (q (w 0x5ae000816a8ca3 0x87a415c0011055 0x413c421f8002 0x2556000895484f3) (w 0x2c8a1afc00106bd 0xffc23440018002 0x14ee29d8a409647 0x21ea520c3e910f9)) (q (w 0x71c1c8850b1172 0x197c4aa86a30dc2 0x11e45e4852106b2 0x71e0d2808909b6) (w 0x140c32c87af08ed 0x69426d81c90a42 0x197e5ab82bc8723 0x152c2b6807b1131))) (q (q (w 0x71c14c46a38b32 0x198c2f0891f0cf2 0x231407786610cd2 0x17a42d489810bd6) (w 0x1d020e3c27d08a6 0x73c57481450092 0x382330c2130332 0xd9423c86d107ea)) (q (w 0x114c2f5850b0702 0x239c45c886086cb 0x142e3d78ad08703 0x21aa1c0c3e90701) (w 0x142c1c08663931e 0x14245e486c50bc2 0x19840e983650a0e 0x2314077815f02ae))))) (q (q (q (q (w 0x22410a85311302 0x19640df82130332 0x6940b586e10cba 0x17a42d485eb09b6) (w 0x4740c1827d08a6 0x14c429d81c703f2 0x5ae13e84530bd2 0x1a8c47383891241)) (q (w 0xfa443541839266 0x13ec0c181d38cc6 0x114c10a88bf0bd6 0x60e0b5827d01de) (w 0x216443d82f91419 0x178449083bf07e2 0xa6433c89170cee 0xe064cf88ae86cb))) (q (q (w 0x14c44628365132d 0x1a0416543658bd2 0xefc1c4869b002a 0xd9428189211792) (w 0x26042f584db118a 0x245c2f485310112 0xa6433e891f0cf2 0x71c0fc816b0306)) (q (w 0x17a4298853b01de 0x258a00ac27d08a6 0x5ae0df815f0086 0x21f20c1c08f12c5) (w 0x1784229836587ae 0x540b582990cee 0x6640e381f9023a 0x231407782150426)))) (q (q (q (w 0x114c2f485310a76 0x30c06f401584fa 0x44c04380ba8187 0x194c31b86bd0186) (w 0x11e45e483590646 0x18f426d80c388ea 0x37e33e891f0cee 0x23144d2821506c9)) (q (w 0x30a089c27d08a6 0x224089863f0d92 0x22fc2f584db01de 0x114c2f485a91302) (w 0x662061c01504fa 0x18dc05d41138426 0x2ba4351416b8646 0x114c45f85eb09f6))) (q (q (w 0xb744b441c784fa 0xd9645c89d9112a 0x11e45e4835902d5 0x1ae42f083f50d8a) (w 0x5ae043808b09b6 0xfc442c836510f5 0x13ec46283658702 0x16a4044816b117e)) (q (w 0x3bc2f589810bd2 0x2ea0b5c27d08a6 0x1b444c183f50c6a 0x21c0b583910392) (w 0x260426d80ef0116 0x69404485e90b52 0x2ee229827d0bd6 0x5ae2c68a4110c1)))))) (q (q (q (q (q (w 0x1b142f081c707ae 0x2314077852108f2 0x74c229827d0bd6 0x44c06f82990176) (w 0x22fc2f580ef0112 0x114c2f485a91302 0x56061801504fa 0x162405dcb4b10f9)) (q (w 0x79a061c0150b02 0x5741b48373120e 0xfc4056882f05e6 0x1664541875f0526) (w 0x12a42a5811b0422 0xa4c0a2807b0982 0x17ac27d85e310ea 0x231441285870b12))) (q (q (w 0x9f422980150186 0x126451f40c38226 0x30c44b811301bf 0x114c13e85eb09f6) (w 0x5600a85810b0e 0xd9443583a710f5 0x30c1c4869e8187 0x178c5308a570a2e)) (q (w 0x6fc0ae8141028a 0x1c844d2815f025e 0x114c391891f08f2 0x19fc14c81bf0226) (w 0x3bc13e80150e4a 0x288c1c487448187 0x2984061804915fe 0x114c391891f08f2)))) (q (q (q (w 0x1c9433f82990226 0x30e077827d002a 0x104c2e0852310d5 0x11e406185690b42) (w 0x1c8c48f829908ea 0x295c229871f119a 0x9f400a87250cfe 0x2c2c3b540c381de)) (q (w 0x4a424e849b1166 0xc644738413082a 0xbdc20388a3063a 0xf5443e41a5809e) (w 0x25ec0a081a505ba 0x696027815f02ba 0x69442d83891159 0x114c23a847906f2))) (q (q (w 0x1c8c48f8721134a 0x30c0898299037e 0x54392867f042a 0x29fa00ac0ef04fa) (w 0xe2429540c38712 0x11142048b36834b 0x7265c18962838f 0x74e44380070ded)) (q (w 0xc0a18cc0030645 0x2ca218ec37b05be 0xe24341436581e6 0x15642a78ada86e7) (w 0x57400d81568703 0x50e08b81428037 0xf4548805b00e9 0x127609984a28723))))) (q (q (q (q (w 0x5de0b6817704d9 0x141e22584450d35 0x2e72285c28d0bf1 0xf9c1e445178826) (w 0x148e16880970a43 0x221a2a5c4e311f1 0x265c2a5863587de 0x18de0a284c28a97)) (q (w 0x2a6231ec2170fc9 0x128231fc4e109ce 0x1384195849f08fe 0x18fc453447f89ca) (w 0x18f631e88a28ca7 0x1f9232ec4d1113d 0x228c271821701be 0xf6c453454b8a96))) (q (q (w 0x198627084070826 0x1394270857b1751 0x22ac5508b5a8cc7 0x1bf446f82750512) (w 0x19a62b285850b1e 0x138427385770bb1 0x19f632e88568cf3 0xc2c25146818cc6)) (q (w 0x138c25e84bb02a6 0x28fa0a9c4e509c2 0x74a185c4e509c6 0x2e42351c8790cd2) (w 0x215a35ec4e509c6 0x29f433a46e18cc6 0x152c400829b0afa 0x24446e87668e4b)))) (q (q (q (w 0x7b4392482f8106 0x2b822a5c54b1002 0x15e42ec4725812a 0x21a2499c4e109ce) (w 0x2caa417c099105e 0x25a619a833108d2 0xa6c392c7250ce9 0x164c10b88a29303)) (q (w 0x2cc011815a8b27 0x83c2c987e50086 0x19d44c088010542 0x15b42ec4593853e) (w 0x267e22f8ad6931f 0x21e41d387a712d1 0xfbc434885703a6 0xcc419583e907e2))) (q (q (w 0x229a4d2c275066a 0xcac33c83e30d46 0x194a33cc3350662 0xcac19881d30cd2) (w 0x117c3c54653866a 0x163c37e85e107a6 0x215c17182891156 0x160c1d3865307da)) (q (w 0x2c8433c88690aca 0xa8419a83310656 0x20042a588930536 0x227a329c5931302) (w 0x152c44982a1134a 0x131444f45938b26 0x164c45186530cd3 0x234a2a5c54b1126))))))) (q (q (q (q (q (q (w 0x139c4c745938b42 0x85c400465389c2 0x200412e85d88cf3 0x139c2b08565114e) (w 0x114c3c546a389c2 0x6fc56c8a8111a7 0x229c264817d0f7e 0x22ac27e85870c12)) (q (w 0x245c1dc49818c06 0x1c7c2b38413074e 0x198c3ce82c510d2 0x13f44c088790c4a) (w 0x182430188a71156 0x20024c0c4e509c2 0x260445182170e4a 0xcac152801703a6))) (q (q (w 0x227c3f283350662 0x168446985e48e4b 0x22aa469c58309fa 0x139c46989818be6) (w 0x163c37e88df09c6 0x228c43485630b06 0x98c21f85d6931f 0x263c453863f0aea)) (q (w 0xcd419584e708da 0x5c443498f89c2 0x152c264898f134b 0x263e39287e5113e) (w 0x288e27184e70be5 0x1f9431f825d0cf1 0x1bf446f88d28cf3 0x28fe00b87e491a7)))) (q (q (q (w 0x28fc0e988d30b1d 0x288c4558679114e 0x160c4c7857b0d46 0xcd4198832b1146) (w 0x1f9444f84c90a96 0x198c56c46798e4a 0x6fc43c844d1502 0xab23dfc17d0f7e)) (q (w 0x1c7c07188cd0d56 0x1684226879d140e 0x21a42b388790826 0x1efe2a587bf0d57) (w 0x1efa469c4ed12a9 0x161c39287e50992 0x1f944d2889f09fa 0xe244f586f08f7f))) (q (q (w 0x10fc22686e1034a 0xcd4198832b03a6 0x13f42648017080e 0x15bc27384e10bae) (w 0x229c31f82631642 0xcc419581bf0f7e 0x1c9444f87e5066a 0x139c39289810cf2)) (q (w 0x84231fc54b09c6 0x182432946798292 0x1b8604b89fe8ca7 0x11a42fc4725808a) (w 0x288c30284e709c6 0x1efe2a583350662 0x2ca351c55f0d45 0x10c4348981812e))))) (q (q (q (q (w 0x21a24c7c675138a 0x221c21789eb938a 0x1c145148911071e 0x1a8c2ba85d70b1e) (w 0x2c6c27084e7037e 0xcac19a833103c2 0x19a445384fd0b0e 0x1efc455863f113e)) (q (w 0x21a45de880093ff 0x25f42c785630aca 0x74c1c789110dd6 0x6fc33489ff0c16) (w 0xcd419881e11636 0x22ac27e85870656 0x229c31f889f0f7e 0xcac558843e93ff))) (q (q (w 0x139c27085d7066a 0x15b4304865304c6 0x1aa445389ff1146 0x229c4ff88a30c12) (w 0x27fe17183028ca7 0x138431282c510f2 0x14ac37589ab09ca 0x1bae27e84c7071a)) (q (w 0xfac1f286ab03a5 0xcac2cd86eb10ae 0x13f42c383350662 0x21e45b4878a87d7) (w 0x163c37e85e111be 0x228c2b084fd0b0e 0xfac451866907d6 0x2c6c44f87bf1156)))) (q (q (q (w 0xcac19a833103c2 0x194c0df854b0c7e 0x2a042268b2087d7 0x152e30681d3071e) (w 0x2004434860d149d 0x15842b485671146 0xcc42a58b1a8d57 0x13f42c3832b066a)) (q (w 0x9433a454b913e 0x1be41f6831f0dd7 0xde41c68857009e 0x163c3828a291222) (w 0x2c6c2a588a30c1e 0x161c19583350662 0x22ac44f85b909fa 0x1bac4c4454b8d56))) (q (q (w 0x131c45188570c4a 0x13840df854b098a 0x18fc44f81e109ca 0xfac15386530f7e) (w 0x152e01282da87d7 0x1896558807b03a5 0x18fe27086bd0945 0xa9c151866103a5)) (q (w 0xee404180b3020e 0x54c31f82c5077e 0x198c4348563009e 0xfac44986251146) (w 0xcac198833509ca 0x2dd4434415389c6 0x1a8c2b18801054a 0x1532151c58f0aca)))))) (q (q (q (q (q (w 0x294a153c04f0d7a 0x85c400857d03da 0x215c33182a70fca 0xfac44982a30cba) (w 0x189445142a38b0a 0xcc419584e30546 0xfac44984e5066a 0xcc419a8b208547)) (q (w 0x24ca151c2a30656 0xa9e4538179152a 0x194e2508835093d 0x21a40a983a710f1) (w 0x1a0442b87e502a7 0x1bfc48b865d09a6 0x224c31288a30546 0xcc419a84e507d6))) (q (q (w 0x54a32ec4e30656 0xa8c37f89170cc6 0xe345bd830282a7 0x18fc162815310ae) (w 0xfac44984e509c6 0x2c6c15187070d2a 0xcac19a833103c2 0x18f20a9c89f0cba)) (q (w 0xcc419a84e50c4a 0x224c0a984e30656 0xb64014415387d6 0x7b456e86748547) (w 0x6620a9c1531002 0x168455b43eb802e 0x177a312c22d152a 0xa9c3058579087e)))) (q (q (q (w 0xcd419584e7114e 0x15fc43442a789c2 0x139c1d283a70aba 0x113c3c5432b89ca) (w 0x18fe3cc88a28c7b 0x5e40a9817303c5 0x139427089e48cbb 0x1976185865c8cc3)) (q (w 0x18da331c2151001 0x206a31bc4e509c6 0x1a8e0a98681842a 0x1a8c400857d0cc1) (w 0x1a8e41d86748cc3 0x1e2a355c56d12dd 0xb8c31e8a0301de 0x215c209858b074e))) (q (q (w 0x295c1f8886910f2 0x53c443865d1126 0x1aac45381531036 0x228c4cb86611146) (w 0x1eac44f463d8cc2 0x21a443c8857074e 0x19744498a5707e2 0x198445181531036)) (q (w 0x228c31a863d1156 0xa4410846358cc2 0x5f40bc85990a9e 0x1984451863d0c6a) (w 0xcc4234463582a6 0x18d40f14331866a 0x78e0a9817902e6 0xcd62d1840f0b7d))))) (q (q (q (q (w 0x78c27284e11489 0x139632c86e489c3 0xfb443c82e310ad 0x206c33087988c6b) (w 0x14044aa415382a6 0x198620984748c7b 0x13840a9856f1145 0x19740f181790292)) (q (w 0x5e62d085c082a7 0x1f220f1ca6508fd 0x240c362853d0daa 0x161c1c484c708f2) (w 0x78a23fc44d09fa 0x1d9a0f1c56f14ae 0x113423844e18836 0x279a35ec3890cbb))) (q (q (w 0x14b2372c5871352 0x1b5c3e446eb870a 0x279c37287210a86 0x1b5e17184fd0b0e) (w 0x290a390ca2b0349 0x2b1a3d5c4e309ce 0x13844b047bf889a 0x78c451822d04b6)) (q (w 0x434183be89c3 0x240e1858892906b 0x279a499c5050ca9 0x18143d549e58b42) (w 0x280e31b88928f57 0x2c12503c0830565 0x1b02271c4e309ce 0x20bc45144e7874e)))) (q (q (q (w 0x741e4482f83c6 0x19d405088689447 0x7b40f188a3138a 0x280a4e2c3eb0143) (w 0x27aa31ac2dd0c6a 0x263c0f188a307c6 0x85440d810707d6 0x78c45189c51002)) (q (w 0x3f4138498f910e 0x10c09580b303fe 0x21a42b18ab8938b 0x228c2c283e30c6a) (w 0xcae0f6832b03c6 0x19d441d80951389 0x5f40b983eb0656 0x22ac44387ab110e))) (q (q (w 0x1a044004173931e 0x1eac0f188a302e6 0x21e44c788ab110e 0x78c33488a282e7) (w 0x26943f2890302e6 0x2ef42ee82a682e7 0x7b42dc857904ba 0x2b5c2708a9282fb)) (q (w 0x5cc0f188a302a6 0x279c29e84b0854f 0x1864434432b89fa 0x1d9c29180e90c33) (w 0xabc30782630ba6 0x5cc23681530552 0x284c3a145d383c6 0x18d60b980e30206)))))))) (q (q (q (q (q (q (q (w 0x1e2c31a85d30ce9 0x224c569889e8ba7 0x23144ec82dd0c6e 0x1d9c48f86188c6b) (w 0x38c07d87070afe 0x1384153858f12be 0x5f44538561105e 0x11340f188a30b0a)) (q (w 0x2843cc417d82e6 0x78c451817d1036 0x1f2442b40a19156 0x279c27e85d30a7a) (w 0x1b5410a881b089a 0x1c1c48f86fd11be 0x22ac2c285650b1e 0x1f94185889302e6))) (q (q (w 0x228c0508801042e 0x18d20bec89f03c6 0x178446f817d04ea 0x85c2c787e50dfa) (w 0x161405088010aca 0x22ac22681e31146 0x78c31f40a182e6 0x1a8c30a417d9036)) (q (w 0x2842f1896903c6 0x198c0be817308da 0x5f60f188a31036 0x11b40be833109c5) (w 0xb6a050c0a102e6 0x28443c4173803a 0x284269889e8143 0x19f20bec1e31146)))) (q (q (q (w 0x5f43f242a7809e 0x57c097867482fb 0x5f4153817d02a6 0x28605081e31146) (w 0x54e1b183570a55 0x5f63b884eb0a59 0x137c0b481eb0de9 0x974424416989ba)) (q (w 0x7ae27e83ba83c7 0x17e2153c5251139 0x61410f430b97ce 0x14b210fc52d0382) (w 0xb7c18c4331839e 0x182c15842c98592 0x2d343aa435784ba 0x2d343b743639042))) (q (q (w 0x137c26e86f48777 0x138e082872889c3 0x2c021abc10706ad 0x85c3fd45d38b52) (w 0xd8e1b187ee8c33 0x16a62d4821d0bd1 0x26ec5db82890f3d 0x1e7c14646358142)) (q (w 0x195231bc0a10512 0x1a6a0e0c1c50382 0x23ea31fc41d081e 0x1edc40a46638aea) (w 0x9dc13d86548cd3 0x1fec47e888c8ceb 0x23f41dd467d911e 0x22dc58788088777))))) (q (q (q (q (w 0x221421a87648d03 0xb1c17282c88d47 0x21c1d383d90593 0x14b23b3c4570e87) (w 0x1dc654e83230682 0x223a3c5c28915f9 0x45c10847ab8c16 0xa2439587b78232)) (q (w 0x22dc410888d0eda 0x17f440a47e58142 0x1eac41148018bfe 0x2b3c57e47ab9002) (w 0xa242fa48018ef2 0xd761ae83d89037 0xd617280350609 0xd8c1dd88011011))) (q (q (w 0x113c22684150f22 0x1e6410b8adf0886 0x5c37b8363880e 0x85c3fd8add0d0a) (w 0xd8c34243bb802e 0xeec0f687fa86c7 0xd8e1b18217002e 0x201c0f686230d85)) (q (w 0x1fbc2d5881a8777 0x2c3c40a48019012 0x5c3cc888d0ff6 0x20be1b18083042e) (w 0x2002424cb0f0ef1 0x212440487ef0bfe 0x113c22687910f32 0x110c1b18083105e)))) (q (q (q (w 0x8221b1c21715be 0x1f3c4478823020e 0x2a3c15648018f56 0x4da417c0a1020e) (w 0x167c2f8413789ee 0x200640088089093 0x5fa142c0a10509 0x2844e1417f8142)) (q (w 0x21a605089e290af 0x2702129c0a104a5 0x28411448798142 0x221e0508a968453) (w 0x2aca3acc0a10eb1 0x28437948938142 0xa36050828c8de7 0x271a44fc0a11429))) (q (q (w 0x2842e548a38142 0x229e0508a708b97 0xa2a003c0a1000d 0x2844ae428b8142) (w 0x240e0508a909157 0x19a4aec0a1151d 0x28453d40678142 0x426050810892d3)) (q (w 0x2efa395c0a10e55 0x2845db498f8142 0x1e8e05087a2934b 0x142a4e0c0a11615) (w 0x2841c8450b8142 0x28605081428723 0xd8a0a1c0f108f5 0x22924e1c14b0b72)))))) (q (q (q (q (q (w 0x113c3c649c5960e 0x1724062821f138f 0x85c19c834108f6 0x1bfc46683b715be) (w 0x1c145148707123e 0x278e2c285630b1e 0x6140c5806900dd 0x48a034c24902c2)) (q (w 0x614278406f8312 0x68c2784123839a 0x48c0a8813f02c2 0x3dc03485c900de) (w 0xbe417e85a508f6 0x21404083d90dea 0x113c10b83a70006 0x178438486330c9e))) (q (q (w 0x28a4383891f0dfa 0x18bc00986830e0a 0x1914339864d0c92 0x1b7428382bb0646) (w 0x23344e289e30d16 0x16141b1858f0dfe 0x11142b189c3076e 0x52c0448adf0896)) (q (w 0x27144f1868312fe 0x1bfc37e88cd0bc2 0xedc00983630b1e 0x2242c28563074e) (w 0x2b7c222844b1386 0x158c4a140038296 0xe9c001836300d3 0x1bda001c14b0b0a)))) (q (q (q (w 0x1fec037c1ed15ba 0x8a40ff4085802e 0x21610b80848247 0x6cc11440038006) (w 0x1814083882f055e 0x7a42be89e0827f 0x137c3ff84e10b8e 0x1bfc46686fd09b2)) (q (w 0x58654d868282a3 0xd0423d80c50b91 0x112c04481610672 0x4c2098adf088a) (w 0x1bfc46683a700d2 0x1c1c48f86fd0bc2 0x3162c285630b1e 0x586009808902c1))) (q (q (w 0xce41a0821f0f19 0x178451480c502c2 0x1bf43828151119a 0x104c034858f0dfe) (w 0x16142b183a706c6 0x113c0018083042e 0x52c56f84450896 0x41c3b04003810a)) (q (w 0x4fc2fb406981f6 0x2a6c495408592ba 0xfac40a40c58166 0x52c56f8779089e) (w 0x5462098684827f 0x7b446e85dd0ec1 0x4fc10b87fb0afa 0x52c1f5800302a2))))) (q (q (q (q (w 0x4fe0df82a88007 0xd8a0a8c0070df5 0x52c3cc814b0006 0x626328866e8007) (w 0x94c0c5c21b0a15 0x8140ff854904ca 0x223c3b081ed0122 0x20520d1c7b50ff6)) (q (w 0x29c247421f8cfa 0x25a408a82050146 0x7b42bc85fd0e06 0x48e09581228493) (w 0x1e8a15dc6051111 0xbe640d82af0b66 0xa1217ec11715a9 0xd8e15782b104b2))) (q (q (w 0x76c11482850559 0xbe21b1c36303aa 0xf6217cc7c30512 0x2ab41b944e185ba) (w 0x1c1c48f82b5131a 0x17221b9c5630b1e 0x15f411682050702 0x2dfa1c0cb8f025a)) (q (w 0xb141c045c78afa 0x1bfc48b88cd0772 0x76c142462f8b1e 0xc1a324c2ad0562) (w 0x416480f70066 0x5f43b886830c8a 0x21c04580130112 0x5f600181988067)))) (q (q (q (w 0xa142fa89c70575 0x2e3c10282590aaa 0x110c3e1812d0afa 0x46408a877a8c9f) (w 0x1554274830a8cdf 0x2b9410284a7053a 0xd8c096857d171e 0x4c1b980e308de)) (q (w 0x245c51483b9058a 0x11142c786ff0e0a 0x16142b183a70896 0xc2e041866f0886) (w 0x21630281070109 0xe9c185862f1119 0x19bc04285850ac6 0x20c32784430106))) (q (q (w 0x271c15d82f8810b 0x200c045876901f6 0x22c03442bb8886 0x21415d42f992e2) (w 0x2b3c15442bb82fa 0x23343c88033037e 0x1c1451487070d2a 0xee4009837301c6)) (q (w 0xe9c2c786ff122e 0x3da185c5850ac6 0xc8c4aa86450386 0x17240c285a50682) (w 0x233404480330b86 0x1c1451487070d2a 0x245c1dc801306e6 0x158c1d3858f0dfe))))))) (q (q (q (q (q (q (w 0x8b43c8808b0b0a 0xdcc23787770616 0x1bfc48b83b90026 0x113c22584450b1e) (w 0x2142c28563074e 0x206a009c2bb02fa 0x8b446685c30b3e 0x18142c786490dfe)) (q (w 0x158c403879b0ff6 0x1e12019c4430b0a 0x118a07bc6490c0a 0x17241fc834106ba) (w 0x23342f083b90b86 0x163c37f86fd122e 0x3dc11680890b0a 0x3de3c883a70ac6))) (q (q (w 0x1d0c32181f70b91 0x245c46685e10772 0xe9c2c786ff0dfa 0x117404685850ac6) (w 0x22407b87e508ae 0x4c17c80330116 0x4e0be80850576 0x4c019c11905f9)) (q (w 0x1e4a042caa10027 0x217c1c088090ece 0x21444781070df2 0x23342f083b9058a) (w 0x163c37f86fd122e 0xe9c0418013116e 0x5f404485850ac6 0x113c3bc40138d0a)))) (q (q (q (w 0x203c3b38778810b 0x178440a880b0df2 0x22c3aa89770dfa 0xee416283810fde) (w 0x1bfc46683a7122e 0x208404185850b1e 0x2142b180030fa6 0x1e2a009c6850026)) (q (w 0x1e8a07bc0130886 0x1e8c157418584a2 0x98412882bb850a 0x41c17cc5ff0c92) (w 0xab414187a285fb 0x1e8c52a430b8562 0xd8e1858251113e 0x1eac4478373820e))) (q (q (w 0x1fb43e783819542 0x3de009800301ee 0x172c4af43f9810a 0x118e041879f0af2) (w 0x198c13586370be9 0x1fbc04587550cd2 0x1a142d5844308c6 0xfe400987ab1046)) (q (w 0x164014401381ee 0xfe610a877681ef 0x8ec2e44463889e 0x171e09685c688df) (w 0x20c317c2b302f9 0x113c1fc86458d0a 0x85440443f98026 0x19a600386c28c9f))))) (q (q (q (q (w 0x5841ec8bd90ff9 0x27a20b0c585074e 0x1fd42e486f901fa 0x115c0b082c70682) (w 0x19143fd877708ba 0x17841d389170772 0x163c37f88cd0dfa 0x1a1404185850ac6)) (q (w 0x8540be801307f2 0x1d9c42e417d8026 0x1db407e86f90f22 0xef41dc80830116) (w 0x1bfc37e89170bc2 0x2234322858f100e 0xfe40be87eb108a 0xc2c28563074e))) (q (q (w 0x46408a820482fb 0x62e2d5818a87f3 0x12fa339c9790e95 0x124059467d8ab2) (w 0x198e43486628dbb 0x4c32282151005 0x149c19c84f28deb 0x41439881cf0a56)) (q (w 0xee43828a290112 0x1bd42c786ff122e 0x11742b183a70b0a 0x13ec2dc877708ae) (w 0x2a2c14681810f66 0x4c23187fb0bfa 0x19143cd844302fa 0x1fd4163816082fb)))) (q (q (q (w 0x117422b817d0df2 0xc3e887fb0eee 0x1a14041864508c6 0x245c1dc86fd0bc2) (w 0x1614009858f0dfe 0x4c10a8563074e 0x4e00986450c9e 0x285a0b0c18b1145)) (q (w 0x2d343c8417d825a 0x113c20984150e96 0x4b45d743398026 0x4ac37b44578afa) (w 0x285c133816088bb 0x68c20f888d0af2 0xc3ef87b508ba 0x7b419c80130886))) (q (q (w 0xc113875082c3 0xa345a041a383da 0x1e7c0f682651176 0xa341298926844f) (w 0xb8c3714265851e 0xf6412988bd0d3e 0x9941088141028a 0x1784337809103da)) (q (w 0x3f437c858f0dfa 0x16142b183a70122 0xacc04a800884cf 0x4c20f81a304ce) (w 0x25436141a382c2 0x5840d182490776 0x58600984070886 0x1924127825f0575)))))) (q (q (q (q (q (w 0x198a12fc6050347 0x5842c842678bfa 0xb7449d88268577 0x1be43e883d90673) (w 0x3f400183a70fa2 0x1d4c2c786fd0bc2 0x16142b187fb083e 0xeee0b080130576)) (q (w 0xeec22ec08f0df5 0x584009841f0ea6 0x17d414782668777 0x263a133c5fd0b56) (w 0x17d4231c28f0aea 0x201c279c5ab0bfa 0x1e6c15d87fb0776 0x4c203844302c2))) (q (q (w 0xaee13b895482c3 0x19f21ddc21512ed 0xbb444181a7028a 0x1a0a293c3d905ba) (w 0xbdc41886f70016 0xfcc5c186f68c8b 0x19163b087df0c8a 0xefa324c08f0ded)) (q (w 0xc8c29380010c8a 0x20c42c683a7076a 0x1bf42f086ff122e 0x58420e83bb0b1e) (w 0x1d8400187df07ee 0x158c0098413083e 0x1bf42f0835d0b0a 0x158c2c283a70b1e)))) (q (q (q (w 0xeee49d888286bb 0xd741fbc2151029 0xd760b080130826 0x19a293c9370ef1) (w 0x1e443bc86458066 0x4c20a82150a4e 0x149e0b0835d089e 0x584221878b07ed)) (q (w 0xd761ae8527111a 0x97e14487b704bd 0x1e5c3a8872b0fa5 0x41c07e875487ef) (w 0x198e49d88168a4f 0xe9c021808f018a 0xf6416e86bb08da 0x16141d386fd0bc2))) (q (q (w 0x16142b1825f0b1e 0x316293800307ee 0xabc08f81db141d 0x1814144830b1036) (w 0x3143a7875504bf 0x110c0b081f30b72 0xd74293800307ee 0x1d543cf8266818b)) (q (w 0x110c06287e50f16 0xd742368013080e 0x13ca062c161042a 0x101c22188210f3e) (w 0x41c00980c5083e 0xfde0b0821506ba 0x13ce3f5878b0fa5 0x97e3e5825f1041))))) (q (q (q (q (w 0x1e2c545879f08c5 0x13cc12f85ab0bfa 0x7cc20384430006 0x107c0b080c106ba) (w 0x8541fb8013018a 0x15f40be40c582c2 0xaca0bec25b02c3 0xc3f688090122)) (q (w 0x314009841f0ede 0x24b45c1884284bf 0xfde49d889a86bb 0x16141ec8a9b05ba) (w 0x163c37e85e1074e 0x16142b1810106ba 0x104c44780030fda 0x314009841f0ede))) (q (q (w 0x4c10a88228027 0x208a009c0c504be 0x210a12fc7cf0702 0x1fb400988b71076) (w 0x97c32780c50006 0x4c45b80030fda 0x11a2009cadf018a 0x31654589bb06ea)) (q (w 0x3e423c838f0e65 0x1c004425f81c6 0xe0615987fa86bb 0x1e1a1fec5a307f9) (w 0x76c15744639276 0x5fa234c6050512 0xb8c1fb44f38506 0x247437143f785ba)))) (q (q (q (w 0x19be0a282108c9f 0xcaa33ec5590421 0x8ac0bf46838272 0x9343d1815e8deb) (w 0x117c3bb4703825a 0x13ca3a7c0130e87 0xb0c32744f3850e 0x1d9e021869e8c9f)) (q (w 0x1df23bdc53d12a5 0x4c22f862f012a 0x37c419462f95be 0x1c0406f47b389f6) (w 0x18bc3a747e59276 0xb74231462f95be 0xe9c3a7c3d91536 0x163c37e85e108be))) (q (q (w 0x202e2c285630026 0x1dfc4978abb0ef9 0x107c339874b1016 0x20be009845f089a) (w 0x163c37e85e10e9d 0x2eb410a87789177 0x20bc3c8880b125e 0x1134221862f080e)) (q (w 0x22ea405c01308be 0x19cc37c877f0b0a 0x202c34280830116 0x11343178563074e) (w 0x11343c2801308be 0xab2009c01308be 0x21a406b462f913e 0xc00981988ce7))))))))) (q (q (q (q (q (q (q (q (w 0x23430d863e8027 0x18fe1df83b9010e 0x19ba009c01315bd 0x1f242f3889104ea) (w 0x163c37e86d511be 0x137426d84df0b0a 0x4fe09f8abc8cdf 0x13642e0822d02c1)) (q (w 0x2242405c7ff09be 0xb74176882f9276 0x117c3c448bb87b2 0x163c37e88df0bca) (w 0x136c26f85850ac6 0x12c444848dd8026 0x137426d8139028a 0x16143e4882e924f))) (q (q (w 0x4c3f184dd09b6 0x12c4177482f8006 0xbbe3258687027a 0x101c124880b1149) (w 0xbbc0b480810d0a 0x113c16e8885105e 0x178436a878907b2 0x1bfc37e88cd0a8e)) (q (w 0x16142b183a70b1e 0x136c0b2832109be 0x22a400187e309ba 0x110c00987ff11ba) (w 0x1bf42f088ba8103 0x158c1d3858f0102 0x4c00187e30b0a 0x9d409f408195be)))) (q (q (q (w 0x40445485e7113a 0x104c40c888515aa 0x16fc3b2822d0476 0x137c26c80e50b82) (w 0x19bc42a413f89b6 0x3f413386f91152 0x1d943de88850d46 0x5a6227878882cb)) (q (w 0x2294041808b02ca 0x1f8c36a8927027e 0x137c2a381e90006 0x237c3828a2909ba) (w 0x1bfc48b88cd0dfa 0x158c2c280810b1e 0x5962218013074e 0xe9c2f084e1105d))) (q (q (w 0x158c2c786fd0daa 0x17f424542498b0a 0x149422f83791152 0x13641f6889d0f12) (w 0x5a4442844309b6 0x22940b28685080e 0x1f8c36a8927027e 0x137c2a381e90006)) (q (w 0x237c3828a2909ba 0x1bfc48b88cd0dfa 0x158c2c280810b1e 0x4c1248855074e) (w 0x10d4133400395be 0x224c0ea88868027 0x4fe07d80818616 0x5963c786cf0eed))))) (q (q (q (q (w 0x4543cd86ef0f8d 0x5960b2878482d3 0x12fa124c19102ad 0x1c0425e426797c6) (w 0xc86159877685df 0x117c226800302c9 0x12c6303859482cb 0x258a26ec807128a)) (q (w 0x8440a08253117a 0x9960f688b504ca 0x3f41f78b830df5 0xc0a7880489bf) (w 0x20140a7880889c3 0x223a2a3c0030566 0x504108828f1542 0x9942b9820304a6))) (q (q (w 0xc54f426583da 0x179e0cf80288b83 0x28ac295464b8946 0x1a162c887fa8cdf) (w 0xc0b4854704ca 0x5540c8828c84cb 0x138434246878422 0x5960b28a071012)) (q (w 0x1e3c41d8af31165 0x2e1c3c244e192c6 0x2bcc19046858e96 0x201426e8083074e) (w 0x14a2190c003140e 0xe245a146a3874e 0x1b1453287f50eee 0x25142c488c10bc2)))) (q (q (q (w 0xc843fd86a31006 0xc503880502ca 0x151e04185468643 0x1b142f0833907a9) (w 0x25bc40345178a2e 0x145e53287770a2e 0xc40288090b82 0xc8450385470ff6)) (q (w 0x96c3bc416582ca 0xc860f685730406 0x9d44f987230bd1 0x5042d082111182) (w 0x25ac12d82531042 0x151e0f682030b12 0x1fc1b781b70035 0x1cc40f0805900ea))) (q (q (w 0x1ddc2f086c5178e 0x3ec37d88c10086 0x26243fa84df0ff6 0x6de3a1858901f6) (w 0x17a6080860d0101 0x6260d4818d0311 0x2ce42e185bf043a 0x1b3e2d08413117e)) (q (w 0x6de3f78083036d 0xfbc08381630df5 0x1e2607487768ecb 0x1fec20a880b9342) (w 0x6dc3a987430eca 0x162450388050fde 0x48a0dbc083074e 0x207c56a89630282)))))) (q (q (q (q (q (w 0x48e0f68083116a 0x30412d82271045 0x96e5e58228844f 0x1bbc101812b0d76) (w 0x20c0f681230ae6 0x2024301813e8247 0x162c40548198fde 0x1652405c1a70ffa)) (q (w 0x10542c8880b0a9e 0x20643a987650ff6 0x201440487ef0c06 0x5a40b281b70246) (w 0x48e00183a70106 0xe9c5c384151669 0x168411f8a7682cb 0x8fe04a8962836f))) (q (q (w 0x210a3b2c0030566 0xa3c361877d15e6 0x94c09581410422 0x2d345a781690dde) (w 0xe9c2b981ed0122 0x19a2129c7650006 0x5940db81d30c0e 0xccc193832d0b2e)) (q (w 0xe9c04a80a70012 0x1d9409182b30ae6 0xa443db428f84a6 0xa4c147817502f6) (w 0x1a1c421428f8bc6 0x7f40f68095014a 0x210c092828c814b 0x844052870d0dda)))) (q (q (q (w 0x2aac34f40a583da 0x1b8c3618a65083e 0x228c04a81fd8012 0x2940a281410ae6) (w 0x94c14781230566 0x1f5c0fe42918eca 0x1c3442182c30582 0x7b405281450522)) (q (w 0x94c14782b30ae6 0x2422052c1230eca 0x1f3c5968271014e 0xacc052816f02f6) (w 0x94c3b285730526 0x5f440f40a5851e 0x117c2a3417d8006 0x5a41018321044e))) (q (q (w 0x5f4048857303da 0x22d20bec0a50006 0x170c0a085a115aa 0x1f1c0f6822d0452) (w 0x7fc095896283fb 0x256c4b6871903fa 0x8fc58788b3083e 0xe9c001881f0ed6)) (q (w 0x7f63dd82b28257 0x28c411484f31681 0x89e2b981ed173e 0x7d2129c1ed04b5) (w 0x4ac0fe8227014e 0xa74053859683eb 0x1e7c1fc87b7165a 0x5f4095857303ea))))) (q (q (q (q (w 0x1dd2052c123014a 0x1fec095c0ef0712 0x200c53284df0fea 0x65c124417d8eee) (w 0x5f4404828d032f 0x1e6c0018805041e 0x1e9a0bec0a50b82 0x1ddc3fd87fd04fa)) (q (w 0x299426f87f504ce 0x20141d381f59006 0x8442ac8003014a 0x7f60be80a50b82) (w 0x5044348529100d 0x2943cd83a703fa 0x65c4b7826e83fb 0xc402821103e2))) (q (q (w 0x104c0a787fa832f 0x1ff4403858b00a6 0x65c0a0814510d2 0x5f40fe82651012) (w 0x20143cd81230b82 0x11741498003014a 0x14a44a2417d814a 0x1ecc2f54197874e)) (q (w 0x117c46089f30e46 0x29413a87770b12 0x8442ac81f483fb 0x20141d3819703fa) (w 0x23ea0cbc003014a 0x1fec20988070bf6 0x162c0298407029e 0x2e9428b87fa829f)))) (q (q (q (w 0x65c13288090b82 0x65e00180a5100a 0x27cc36c87230655 0x1fec226842d0d6a) (w 0x201c2ca86071006 0x20142c586a3128a 0x15bc0a741f58006 0x1ff40fa82651012)) (q (w 0x48c0cb8139028a 0x5f400180a5100a 0x5f60538598829f 0x53e052845d029d) (w 0x1fea0cbc3dd0c61 0xe9c0b281b709ba 0x1b1c2c88364836f 0x1fec403895b122e))) (q (q (w 0x17042ca8ba50bf6 0x53c3a981b71012 0x2944028123074e 0x1c64367414f8006) (w 0xef4352896d11be 0x182409f41b78826 0x1d0c3fd81b7100e 0x30440c85e90b12)) (q (w 0x6de3f7879b074e 0x11340fac41500a5 0x15bc2ca860d0ff6 0x1fbc00188050b12) (w 0x89e5ef880883fb 0x1fbc0db875303fa 0x48c0528805029e 0x138440f40a58006))))))) (q (q (q (q (q (q (w 0x258a091c12d1622 0x660a082b30032 0x5040918b3d1169 0x1f1c45981611146) (w 0x5f4159412383da 0xc2b381230abe 0x20ec1614123874e 0x5844fc85d10942)) (q (w 0x64451414f825a 0x2e143fe401982c2 0x23ca0dbc9e70bca 0x269c0db41fd8252) (w 0x17ec3fd8809089a 0x201c40185950c0e 0x14c42b38123100a 0xc052855f0a5e))) (q (q (w 0x48e07a8bdc814b 0x92622780ef1341 0x96e1b082df0d19 0xd5a132c4fd1569) (w 0x2b02137c24d0f46 0x23cc0bf427184d2 0x6b4451820115c6 0x13c0d6c15b02be)) (q (w 0x38c4d04201825a 0x3fc154428f8166 0xc8648c86bc8523 0x220c44a84150d79) (w 0x6b21abc89b0ec6 0x2f520d6c12d12f6 0xd9625284a1004a 0x7fc0f7812502fd)))) (q (q (q (w 0xba452441258406 0x226a0f7c44b06fe 0x2a8a101c8170c06 0x13ac46943dd8ae6) (w 0x1d4c13187ee88bb 0x206080808089bb 0x40623284670f49 0x11b447480fd0391)) (q (w 0x25b438c846e89bf 0x13862b580e5083e 0x162422d82e91229 0xe9c579878e88b7) (w 0x14a61628b5c8a2f 0x145e00185171165 0x147431f802b0969 0xedc181830506fa))) (q (q (w 0x8ec2b58b450b86 0x1ac4466891705c6 0xe9c54d86b50d26 0x1840c880d68057) (w 0x13ec09c850b02aa 0x167c29e87c90966 0x140415d452f85c6 0x73c508829909fe)) (q (w 0xa402c874701d6 0x103c1df82bb858a 0x139c35b85c30056 0x72424284810a5e) (w 0x3943b580fd011e 0x245c46686d91452 0x1ae435886b50cfe 0x258c54d8043025e))))) (q (q (q (q (w 0x1f1c420856b074e 0x1e3c45680a50476 0x120600188970f8a 0x1204242c043118d) (w 0x1206001885b12c6 0x6fc32386750531 0x474008815f0242 0x19fc31d81f9019e)) (q (w 0x1ab43e0861d09da 0x39420f84e101ce 0x13c26f876b0116 0xe9c3c7848105ee) (w 0x29411d856b0296 0xbca008c003115a 0xb4c25140cf8a1e 0x4445a4121825e))) (q (q (w 0x4600188b30a2e 0x4bc16985e70241 0xefc4918b448533 0x129425082c509d2) (w 0x2abc00844818ad6 0xb4c2a681668023 0x137e0278963025e 0xa4c30a44e190b6)) (q (w 0x14dc50544e78022 0x151e12480ef0a5f 0x11344fd89ef1181 0x151e22785468abf) (w 0x26222cbc44f1739 0x6ac4aa45c181f2 0x3842f583590bcf 0x8bc20884090eea)))) (q (q (q (w 0x9f41fa8723046e 0x27cc00a824901de 0xe9c46087910d72 0x1d222f4c44d108a) (w 0xe241c7885d0b82 0x178404786c508f2 0x3bc41288c10eda 0xe9c3c886c3089e)) (q (w 0xc7446488c08b83 0x430d87af0a0e 0xc762088087011a 0x14f424a802b0901) (w 0x1ad409c86d90966 0x4bc1718a9b02b6 0x23a45f286f71106 0xc1d38a65015a))) (q (q (w 0x20c42b78599014a 0x120600884e71112 0x1bda24ac52908dd 0x5f413383110532) (w 0x220c1dd8499028a 0x166400884810b16 0x2e520bec4e70ade 0x1ac409788cd092a)) (q (w 0x29943bf874f0efa 0x8ec20985470ade 0x1e1a14cc3a70ad6 0xeee2b78a6517ca) (w 0xe9c2a382990b16 0x5f4209823b0ad6 0x28ba0bec0a509ce 0x22642c585e90b82)))))) (q (q (q (q (q (w 0x142214cca6117ca 0x292240cbc9046e 0x5f4008888d0532 0x13ec06f401189ce) (w 0x1c8c4f38b39112e 0x1e3c22f88c113e6 0x22b402a88b50b42 0xc445881f0c0a)) (q (w 0x149c5c1875482fb 0x2304358891701ca 0x1de4411845f0b12 0x18341f786010d76) (w 0x5144dc4299874e 0x2ce4441827509f6 0x27cc39189e70db6 0x16242d0845f1182))) (q (q (w 0x1e14301888f1112 0x214214cc299102a 0xa640be449594c2 0x6a0bec011014a) (w 0xa6615288870282 0xc0be88e51165 0x178c307417d8022 0x78402044e788da)) (q (w 0xde41c4874710b6 0x2c9c3b580e301da 0x1e3c2278b8b1342 0x22cc20983a712c6) (w 0x207c0be8003115a 0x722283c0030022 0x6c4b1452781f6 0x69c0f887a3028a)))) (q (q (q (w 0x139c45a85070f8a 0xc008881f0f8e 0x262440744e782fa 0x2c9c04180e30712) (w 0x104c1d380531342 0x2074410856b010a 0xe2431388b8810b 0x5f404280a48a0f)) (q (w 0x2be2042c01109ce 0x1da43a2852983c2 0x38c07683790086 0x2c9c3c686d30116) (w 0x15ac1d380531342 0x294458844d0826 0x10c29445c18c06 0x1d6c34f87390a53))) (q (q (w 0xde41c4838f1312 0x2c9c041808b01c6 0xe9c55080531342 0x274a2f4c4130ad6) (w 0xe9c2d0879d0a3a 0x17a42e046018826 0x139c0428603014a 0x180423845c182fa)) (q (w 0x1a9448b88df0d8e 0x17a620983a7077a 0x2f1c2038a3b0e91 0xfc414c885d0d7a) (w 0x1b0c3c88b83011e 0x3ec22688af0f96 0x245c36289f70eda 0xe9c46086b10bc2))))) (q (q (q (q (w 0x11342738085014a 0xc00885c11226 0x14f41b3408582fa 0x5f636b82e31172) (w 0x17a214cc4fd089a 0x121435d4367889a 0x1e8c1508bea890b 0xa8400d88428543)) (q (w 0x121430187cf028a 0x2142c4858b0406 0xaea008c01109ce 0x233451483bf047a) (w 0x1074207867f122e 0x2aac35c86b10d6a 0x15ac1d3802b1536 0x286c3b5823b1082))) (q (q (w 0x18446b402b8006 0xa34232847d010b 0x1f2211ec5f30be2 0x14f411e87c509f6) (w 0x2e0c36c802b0b3e 0x1dac35a80fd011e 0x153444b874d1536 0x2941d388ad025e)) (q (w 0x258c021878f0f8e 0x23a4270402b8006 0x222c45980110056 0x207c0018517116a) (w 0x151c3c7402b8006 0x29411d856b074e 0xac00188b30826 0x1daa015c003103e)))) (q (q (q (w 0xe2c494423d827e 0x40c3b5874713ee 0x14a150c0e301f6 0x119c28c42bb8116) (w 0x206c2f981a7834e 0x11a41398a0f03e2 0x22c53c88b50512 0xc2c3b5811f045a)) (q (w 0x22cc3e381f30102 0xa6c50785f48103 0x41c040429b83b6 0xef448c84708103) (w 0xe9c040888a88fb 0x113c412823c8103 0x2043e383a70f1e 0xac0018011014a))) (q (q (w 0xa6c0f881a68057 0x2812040ca0f0be6 0x572008c02b0022 0xae0a2891d0622) (w 0x68a0d3c11d03f1 0xba418c41a381f6 0x1c0448e423d85da 0x20c51b89b68537)) (q (w 0x1c8c56988968623 0x10c09789f30a9a 0x117c13e89631182 0x22d440f88ad0f1e) (w 0xc2fe860b00aa 0x178c149861289c3 0x139c293881e89cf 0x11343c788250ed6)))))))) (q (q (q (q (q (q (w 0x13841f9888b074e 0x24ea28bc3b50006 0x149e44b80df019e 0x2d0c36285e11172) (w 0x22b41c4878f089e 0x222c28b88b51226 0x216c2dc83a709c2 0x138600880a50006)) (q (w 0x17ac1ad81ab04f1 0x27cc1fa872301c2 0x924460833b0d72 0x111c22683a70eea) (w 0x9e62c4827d01de 0x137a19dc38f0a55 0x1a0c44b435b87da 0x258c097854d02b6))) (q (q (w 0x27cc36c8723115a 0x162402788c10d6a 0xc1ad888b089a 0x75c02c867289bf) (w 0xe3c3a380f90082 0x17843628b4306f2 0xe9c12488c1080e 0x106047844f0f8e)) (q (w 0x8440f88a890951 0x15340938517851a 0x1dac02087c5028a 0x258c3c7844f104a) (w 0x151e02787c7074e 0xc45a8011014a 0x17a627a87a48b83 0x17f444585c11159)))) (q (q (q (w 0x16e426f8913116a 0x137e27080030022 0x138617189a915a5 0x244c305844d1115) (w 0x9e22e0c5b9103e 0xc0a13cc015046e 0xb618e8309005a 0x24c218ec1f70029)) (q (w 0x82c10784f70d0e 0x117c45a8a8b051a 0x258c3c78043025e 0x137c22185750f8e) (w 0x17ba105c0030022 0x17a22f7c27d09fa 0x4c2eb846708ca 0x22b42f788b50b56))) (q (q (w 0x1dac474843505c6 0x1f1c041808b0166 0x153444b888b0aea 0x9f456940138006) (w 0xa340808a8a886b 0x13d427b8435116a 0x101c16286b3115a 0x1f1c1d38053077e)) (q (w 0x27cc39186b1122e 0x3f43b544359182 0x1c8c21a808b0026 0x230435a89f30db2) (w 0x4bc2a687c5112e 0x15ac4b1878f0086 0x29410580031116 0x22aa009c01109be))))) (q (q (q (q (w 0x10d64c3826303aa 0x222c0098373103d 0xc26f87c70022 0x2a740d086588027) (w 0x22b427b871d02fe 0x176c1ed859f0b5e 0x6862ba87c71082 0x8b411b822f16da)) (q (w 0x3bc00a827d088e 0x2941d385890f1e 0x82c00984df0022 0x6cc00d43738006) (w 0x21a44d2814112c6 0x312135c7c704d6 0x176c27b842b051a 0x16ac2ba826b1262))) (q (q (w 0x20943b5426b8f8e 0xdcc45a878f04d6 0x137c00880a5074e 0x82c009846d0006) (w 0x11cc1c788ac8417 0x1d1c48b844f0d8e 0x40c4fb84150f1e 0x4fc1b1876b01c6)) (q (w 0x207c135c7c7074e 0x4405280130416 0x22d2009c4df0006 0x110c22f820b8f16) (w 0xf6e22f878486e7 0x4430385fb111e 0x2f94441442b8026 0x214413e84e108e7)))) (q (q (q (w 0x16241d38a650f0a 0x16e4472856d111e 0x4430385fb1112 0x2a82215c42b0026) (w 0x44009842b0bf6 0x138607a8a1289bf 0x16be3bf82990775 0x1e342b683a714ca)) (q (w 0x4c008842b0b12 0x29421581f7002a 0x1af41db802c8bd3 0x97c4c4880f0712) (w 0x1b142f4881d0eaa 0x230435a85e10d26 0x10ac00880130c12 0x20c2c4808909be))) (q (q (w 0x1e32016c0a50116 0x294215808904f2 0x16241d385ae84bf 0x17ac1bf85e684f3) (w 0x1dd42e9823701c2 0x1624077801504fa 0x15b4532827881c3 0x44009825f01c2)) (q (w 0x14c20484110112 0x1c8c35c83f50856 0x162426f88c113e6 0xb601680a50ad6) (w 0x203c14c8be5102d 0xe9c016881d14ca 0x4400986090ada 0x1382016c5890856)))))) (q (q (q (q (w 0x3861c781cf0cde 0x1e4c07783f71491 0x299442f838909be 0x16e447b8a2f0ada) (w 0x442fd802d0856 0x1c0447c40118026 0x97e2ce8882805b 0x9e60088a050025)) (q (w 0x5f62c484fd02f9 0x22aa008c0111409 0x16245af437f835e 0xfde07689a0876f) (w 0xc861d383210779 0x2862215c4970509 0xdd454544df8076 0x200a270c5ab0be6))) (q (q (w 0x16243fe87fb0532 0xbcc0dc8a848b5f 0x105419045e78a36 0x1cca190c56b0116) (w 0xdb43628907178e 0x23042f385e106ee 0x1de447c880f0d76 0x205c19087550b12)) (q (w 0x238c226880f02fa 0x1f541d3881d11ee 0x18242dc88f50fde 0x2b7435d45e79402) (w 0x179c30485e983da 0x1edc31745e79402 0x17c62c587c88bdf 0x1f4c26a87d5101d)))) (q (q (w 0x2f92300c81d0bce 0x15b4300861394ca 0x205c26387148c03 0x179c2b6881d0c02) (w 0x2bc429d45e7946a 0x174457141e983d2 0x166418984a50946 0xc4e4fc812d035a)) (q (w 0x23bc1a883ff0f49 0x1384288889f1262 0x125c1428a8b16d6 0x35a29dc5750f8e) (w 0x129424f801f0b9e 0xba3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,66527433515093),(3,119860593524869),(4,10470064156),(8,9187239715325478625365),(9,9150346227178059522133),(10,4685909879624235917343),(11,1843241),(12,9335169493521766039672),(13,96768366002309),(21,8523413694880100516009),(22,9372067512758616572001),(25,17114341539),(26,99135754523020228232028167),(31,779215655408902277),(32,189339731610129418828828130628821054731293487043977247),(40,15973802182),(41,35667591746645609616678932),(42,139654620700759),(43,9887945740058838016004),(46,9445881489758417584272),(49,66498963782546637051822213),(51,1148557006153728160),(52,106113677393948),(55,15033868384),(61,1121527164602957921),(64,2854842510814631476327911852110778126868750498),(66,66498963638431448975966341),(68,67),(77,139100368904325),(80,1040433780048076967),(82,6235476935654773530676),(91,17181909217),(92,7748727289404285895216090713956439),(93,8053768276),(97,2576145827361938038853907807453232),(98,9445881522747524989118),(103,1148549312122781895),(106,66498963705999737239085196),(109,1148554810553467073),(111,15973802153),(112,34156213156237184156049425),(114,12544348966810663952413),(123,59243416400319521383055493),(128,9408956494009484279928),(132,1139534413736198289),(133,9261364524271848161428),(134,16712106197),(135,140204444647617),(136,9445746396616225054880),(137,11274821685),(143,1135011022027219100),(144,129755862343813),(145,12986944727637813633041),(146,73751411787511295856885908),(149,38387564173822132165812255),(155,9335119953376042066052),(158,1324083581899038726),(159,1153027618821652637),(161,12986944727638283100177),(164,126455515512999),(167,1139547611298439337),(168,981897982156111924),(169,13577312602189103489072),(172,16040902799),(176,12617949353),(177,972870438983204997),(178,314471832406315624271284772884),(179,1035946675041501320),(180,89620130758708),(181,136903760986196),(185,954875284611965065),(187,864795044384989340),(188,14020097521899197530172),(190,314470925970277392874654548041),(191,102266259734690),(193,136349979156600),(194,9334921799940844101794),(196,2251617368972795316747496375877660),(197,77078356052830892477218978),(203,314474553264173006633797427231),(204,1376296),(205,950367285595668612),(207,16913375373),(208,1569464773578492203313637242183239568100347978421767602207),(209,9445881489758484709533),(210,111225344864159682557190192),(211,93093376058321316285399060),(214,139100369002632),(218,9445602256685983105184),(219,63475687564417844236139054304015925300),(224,14610330271413866733609),(227,287231408923033159851550441492),(228,9150557930998920880248),(233,1008926177124515936),(241,1139514621720789020),(243,864796143695265936),(244,1720466325644230707),(245,500916748117353100495127143215725992837186),(247,4169428084752130891808),(250,292188911699210305621345935380),(253,626471412655406639277560635540),(254,139103388934313),(255,103366241058964),(256,1139521218791415970),(257,9482747976646218530880),(260,77380587377131808972079252),(261,9335169516063364726904),(269,16040476847),(271,67707963033333395198836788),(273,9224471039423299616946),(275,1121502422167961652),(276,869298644079460514),(282,14020088509750529450013),(286,2150190460839210870385628521054212),(287,136351589769336),(292,35666890761360860284198943),(293,1035946675846848648),(294,106115422920873),(297,869298644079419554),(301,314470925970205327583498280968),(303,1139547610358268000),(306,886403456061535570322036416582),(307,127008761249958),(309,42540427928823628197424088992457596981),(311,9335065917328211648674),(312,139100368961693),(316,761166618121920597),(322,1148524020670759074),(325,9445602263832338890897),(326,140200551743650),(327,4381366945748221019533610888912978),(328,7121298999746992775313),(332,2576158207669025284390876651077705),(333,9372022476764154806441),(336,337592178876734347968368372357641924059189),(337,7859051647112414560389),(339,13577299093590050144336),(345,12148088980),(349,292188911588520833979834081309),(350,13221773444),(351,13355991172),(352,14161297540),(353,1859716),(356,2150158273491421285300415744196626),(357,1459208065542299652),(358,1459212463857246212),(365,954875284611965060),(368,108203214796074095909396553),(375,9371986445216544833702),(376,1148544913740783817),(377,13826064583),(378,15436726471),(380,9408978994411810865312),(382,9408979012005607579810),(389,9445602263832808669344),(392,24759224460813966255459708217470779400),(393,9335174031758157324457),(396,262470492037476332790507159556),(398,4685909879623765975061),(400,314470925711950913299940810781),(401,15053020595190753755202),(403,13758644356),(405,7748766872050815147554488925798438),(406,13892862084),(408,111225344855152482161532945),(409,14698168452),(410,14020088509751603454037),(411,119860593524899),(412,7379508370331318935604),(413,111225344864159682556985361),(417,309521886338924840860489351197),(418,9445872495206566863053),(425,1148557009912430780),(427,7140037123546844434212903434494025),(429,1117016416136274040),(430,981897982155915292),(431,37726427271556092952993696872520710163372324667436),(432,15237582624165011775561),(433,9445872482559229968544),(434,9003029038047702581397),(435,314474553190503132176749076500),(441,76473708544946560393994271),(447,633901773675207330947912835234),(448,1008899235196436532),(456,477901076598071986981486837893),(469,31058303747766390983575673440235903327308032933894),(473,14631469267),(475,1860056471401324626),(477,136900539891742),(480,287231408959917638049996210196),(484,990910679573102740),(488,9445881522748330311893),(490,188022797295686),(493,1008876141962584151),(494,136904298799285),(495,1013430876733325513),(496,140754200305877),(501,1843368),(506,3547423),(507,292183169190877664491052720145),(508,134152566628500),(510,126035128804232467466305562),(514,9408852908469007302810),(529,126458133029033),(533,1148557006153965730),(534,1540287703718486101),(538,633901773675207332046149271709),(547,38387748641265069089865760),(548,12986944727088862855199),(555,127006747828393),(557,38387453524891685071020111),(558,2535581007852476998544656895000622),(561,108862993383454),(564,9408852893622512984224),(567,114852565071885135562416181),(569,1008916279036002400),(574,287231409033736142291944996884),(575,38387564200849228427763744),(576,32154452269702457586019453892334388747957619302432),(578,127006479294528),(580,1540287703718486089),(582,61149051897978828111922237476950573104),(586,136904230830152),(587,140204712665261),(590,129755526832261),(593,15839297700),(596,130857387319462),(600,139104933019873),(602,33249297426088229769625638),(603,2576168112700828905866535981408297),(604,279807698175895011507852148768),(622,9334903780586948034588),(623,99136086609449551411879953),(624,1153061709319626942),(625,123705862897680),(626,1652879341253935148),(627,1157561458709487681),(632,1639371844329504812),(633,106115691282594),(636,138554371571884),(643,279805582297442758076450619465),(644,314470321470415540720478142508),(645,9408965508355497230498),(646,13503584176538181550126),(651,1148544910116569250),(652,131407076245678),(653,139654017433774),(656,990909029500354708),(657,120960574890117),(659,9408956480261964365926),(660,62871263824369477464760453),(663,309520979644560129890420490272),(669,77380661434360919722827896),(675,2843689419778123492393560283086648755461038133),(677,954875284611965077),(678,127004935749768),(681,14020097521897922011165),(687,2576175540341175249066434193170492),(696,1860043277261791305),(712,810701265616691252),(713,115457101809206640602046526),(715,12986944727638753157151),(718,16980582625),(724,14093884494344268259387),(727,4665508860383831871946253197189172),(731,1144052860663316666),(736,77682819079699906169593920),(739,107764287611028),(741,9445881522745175875746),(742,38386973832974677473402909),(744,42706581418403197001696302760782364805),(745,14093884494344268242975),(746,633902378470284644474674446456),(750,1098984424098644125),(752,3383639),(755,1139547600761561152),(756,12886384704),(757,1720444884026638398),(758,1589840494832894014),(759,9445872482560639352992),(760,108202919607636519910301769),(777,136905574113449),(779,22972247214609227875139588),(780,1008905280698449961),(781,1787965337157812228),(782,11400650838089163833364),(783,136901277941812),(784,1126034062429536443),(785,99517748904069),(786,7707793551371222399728139849343005),(788,3547445),(789,7084252354570109820981),(793,3547409),(794,9445881522748464136256),(795,140200551743552),(796,96718234826099057001496593),(797,3547421),(798,18777597050402363529304283675741339692),(800,11990861078954968186946),(801,309519165997544756919897989124),(802,140204712665248),(804,123155839623264),(805,9298041808846465335429),(806,3350823),(807,108862993629286),(808,1751958533056086060),(809,9003074081739215569064),(810,1783483730447679532),(811,194070111248454),(812,1842030525603495980),(814,12987079838376689066064),(815,73752592536779443454648482),(816,12987070831177568526368),(817,891818290677858368),(818,954832946366963796),(819,109959283810345),(821,14056855885013754445856),(822,120960574890165),(823,13023910283276955811888),(824,15385147558010427047996),(828,1035932379846656168),(830,15235268774),(831,3547457),(832,9371815265544851914804),(834,871577493258762288747283750942),(837,14942340130748496445506),(839,981901280825409620),(840,314470925933311835585707646984),(841,3481929),(842,3514697),(843,15237506058024617959494),(844,1081451),(845,14610298737421724516418),(846,11275370536),(847,13422854216),(848,14228160596),(851,1126004373065261210),(852,17181909205),(853,17114833145),(855,1130537662727880868),(859,114852565098911132782338093),(861,12885983296),(862,106390158108042179981795401),(864,126035128930346450769559629),(865,16912515196),(870,134155586871460),(873,1081456),(874,3383655),(875,314473646385417427664969064521),(876,3481959),(878,972870438983205009),(880,1013427027099844741),(881,15436120166),(882,314473646385412919117069566022),(884,3121521),(885,111225344855152481960271920),(889,105015844151461),(890,619027450555899340452879679642),(891,15033466976),(892,1013420428419661972),(893,12080676916),(896,139654017376430),(897,869294245227544712),(901,9664757776),(902,136901815607429),(904,105564391260213),(905,1081430),(909,14130714927699797540944),(912,106691873040604823152042032),(914,1013427027637182597),(917,1148541612990939293),(918,4464634540025644245065),(922,139654017433777),(923,4169450589554852831249),(939,1099005315826131077),(940,9408978994412616171680),(947,109962505297992),(952,555401969594952438438998576675246869856304),(954,38386973832971928358617119),(957,14093884491596093481022),(958,1081374),(964,810701262730567709),(965,140204712902849),(970,14094852773213029253207),(972,11275280449),(974,14093884498193632993367),(976,7707850503867137802206320746463292),(977,869296994543542434),(978,1117012568181407864),(979,314470925933356879280844906558),(981,1157564200911634496),(983,123314344747336099095494722),(987,1556643),(991,38388007003775089955758153),(994,136354877857879),(998,4204022622071227701916506236163410933364367430),(1002,16980582601),(1003,9408979022453182972082),(1005,314473646569853338256736239648),(1010,139653480300713),(1017,77380587633871627382128813),(1024,76776124264632270153318452),(1030,92368708640808),(1037,1153061709118423233),(1042,29319919496391666742583325),(1043,8486403092793753395252),(1045,983027758704023976658424315908),(1049,1035926878865449012),(1050,306081193073570516176098842312084008909543208933965828),(1051,7969898771130640040068),(1052,972888031303368836),(1053,139100369002629),(1054,12148048020),(1055,1098977826223325317),(1057,17046732926),(1059,15973802159),(1060,1153061708313116795),(1061,139103389196452),(1067,1135031365207163013),(1076,1139514621251829917),(1084,1135041261684228292),(1091,869298643609600157),(1097,9445602257235269124253),(1103,1139516821281816738),(1105,1139514621721690274),(1107,77378373754332164943773841),(1109,633901773675207329297907171490),(1116,12618036868861838114889),(1120,1540295950055694421),(1121,940937193163764747767149928516),(1122,1720444882952806462),(1125,180875971715142),(1126,3416445),(1127,3121505),(1128,309521886338974382107604516944),(1130,1153061708313116883),(1131,8117549265122437005452),(1132,124259109773476),(1133,102763306875732796166021140),(1135,3383679),(1136,15237582626915804233790),(1138,1157562001754161216),(1139,119305065365576),(1140,119305065463880),(1141,977380080823631924),(1142,1724945185656176744),(1143,9408979022452780179644),(1144,1013430876733325493),(1146,1157565308677881920),(1148,136905171460193),(1150,1148557007965921461),(1151,2892119),(1152,314474553264276597673174990880),(1153,869296994543485073),(1154,36573474423088291454156820),(1156,140204713124056),(1157,1540298700445433943),(1158,124259109470341),(1159,119303454752840),(1160,111225640025578959729721392),(1161,1157494381789249600),(1163,3416405),(1165,972894631594852533),(1166,127008761233577),(1167,3514721),(1168,240188780329896536974230421536),(1170,14093884494345342271571),(1176,9445881522748867313852),(1177,119688342123810798424244268),(1178,9408979022453115945148),(1180,81919253839900),(1181,15503769769),(1182,977380083239551028),(1183,299616552193190517850470219807),(1184,900801844728102964),(1186,136905640345652),(1187,136903694188596),(1188,139104663568468),(1189,139104663273524),(1190,1143996227424780340),(1191,81921133150260),(1192,1855536379099480096),(1193,14093884496544566927422),(1194,262470492037476332793191841836),(1195,139104663568436),(1196,1873550777474744352),(1199,134153036538004),(1200,4686036011203080978492),(1201,16644079736),(1202,119305065381960),(1203,299617157098894243277373513760),(1206,3514709),(1208,810736450055700532),(1209,954851638131720256),(1210,88517129191488),(1211,88521222914112),(1213,11342733448),(1214,3449209),(1216,972894628238917765),(1217,1819512527466643500),(1218,1148557008301629628),(1219,1153060605781213341),(1221,1135037411916849288),(1223,633901773896676362166604251298),(1224,972894631594893460),(1225,14020520860264573075516),(1226,77682819061743790233108658),(1227,2040024),(1228,1589835545956769874),(1229,9482747966750613733440),(1230,972865490979455109),(1231,38388007003775639040278559),(1232,35666890770370808653692960),(1233,16711852233),(1237,3449161),(1238,257520848090832965900827885576),(1239,257520848017045989606123896840),(1240,257520848090832965900962103304),(1241,1153061709319880926),(1242,3137895),(1245,1153061709319880894),(1246,227055460081734),(1247,262470492258846274375257702404),(1248,626471413061253001856599474333),(1252,1932097572764778528),(1253,15385147574505182036028),(1254,13023964333070359429180),(1255,309521886338924839761984585760),(1256,37783433305411991298629661),(1258,7707952018577025806112528507043900),(1259,114852565098911131373248581),(1260,12618144956902162448454),(1261,134155586797677),(1262,2793801),(1263,1540297599323136085),(1266,14093884498193834369118),(1267,14093884496544566927454),(1268,810733703222796349),(1270,1724931989905834064),(1272,309521886338902317915691253780),(1273,3514711),(1274,14020097521899197530204),(1275,12544222866021097578525),(1276,17181909173),(1278,309520072655047512638869700640),(1279,99135754595085519656919108),(1282,2097401),(1283,12148088853),(1284,2393579378198909426282019731087392),(1285,309521886338924840862301519904),(1286,12618144956902162473030),(1287,1148555905367113890),(1288,111225344864159680946511889),(1289,12987016787982039646225),(1293,4612235505416387600413),(1294,99136086640987943144570948),(1295,1040441476293132328),(1296,136904298799297),(1297,8117540287059636330629),(1298,14020088509750529646652),(1299,2454463750953809599533817541165073),(1300,3481969),(1302,279807093712985204193264795680),(1303,1157562001888608368),(1305,139104933019841),(1308,900799097895395409),(1309,66497856775238581375606917),(1310,4543769844176756042334519537270920),(1315,77380661294719091952861344),(1316,3579091736498750930976),(1317,9003002017000365129861),(1318,972894631460675720),(1319,1008923427472842921),(1320,38387674840778525259767828),(1323,2040021),(1324,810701263603138593),(1325,1134975282328379425),(1326,34155733495849772466618400),(1327,108203214782563847118676038),(1328,2040009),(1329,1139529467276443805),(1330,16712106185),(1331,17181909193),(1332,9445881505702812721327),(1333,1134992874514653270),(1334,108205022599511867673821254),(1335,4612217496515839189024),(1337,140754200232117),(1338,2454463750954141640928243824713757),(1340,38388006841633956014825492),(1344,2576175540341064627155384631164976),(1345,139650863194285),(1346,15503769766),(1347,16443228326),(1349,1153061709319749822),(1350,136351589900408),(1357,1540287703248683081),(1358,123314603042287727034376258),(1360,17046446175),(1362,1153061709117513823),(1363,864760953819553856),(1364,1697921936543858758),(1367,2040033),(1368,16711950529),(1373,972888031169323141),(1375,1724943534777884754),(1377,9150454357554480742416),(1378,85771571437601),(1380,127006345150639),(1381,36574359997418665677611090),(1382,207264250781766),(1384,2576153251072795879983591515750420),(1385,14093884491596093440062),(1386,140200686010534),(1387,4686036011203080994878),(1390,12148162693),(1395,9445809432165856174240),(1396,115457101755155197662339103),(1397,96718751334932020552007711),(1398,1126034062765080754),(1399,1153061709319389359),(1402,77380661366775035649687714),(1403,981897982156210240),(1405,1860051523598999637),(1407,109957673000977),(1409,76171477229694629965070496),(1412,14020088509750529458235),(1414,1139542110049312935),(1415,139101174407316),(1417,1720444884563615838),(1418,1157494381789184064),(1419,99135754568059523376398344),(1420,1613989),(1422,35666890770370808653717584),(1423,15053047628335000698926),(1424,119860593524822),(1425,123160269398222),(1426,626471412470925673997687627924),(1430,134153036538019),(1431,15348127970173423058976),(1432,1098984424098521116),(1433,2292179711696774801765023678332960),(1435,287231409033736142291944603668),(1436,14093884498194169970782),(1437,9482747981598920548526),(1439,9335065929974743187652),(1441,12986944724889504325663),(1442,114852565098911132446892085),(1443,12987016787982040137801),(1444,136905037242564),(1446,16980025501),(1448,9335065929974743072916),(1449,1121465033202311254),(1450,140204444418241),(1451,9003002018649834406021),(1452,14093884494345342246999),(1453,14093884498192559169598),(1456,756671264898752552),(1457,38386973864503724296781856),(1458,37782510954692559136620573),(1459,4686035998005518393373),(1461,1148557009173881022),(1463,13872496543863466238025),(1464,139104932790465),(1465,134154714316981),(1467,37178822821652089652568096),(1468,2535593389368158013301776670228512),(1470,2576128491667288936085707345477676),(1472,14295670917),(1473,972870438983278725),(1474,136904700715105),(1475,106390158035979087915786269),(1476,12987016787982039638033),(1477,35666890761360860283920413),(1478,8117540287063193264261),(1479,103366241099924),(1481,1148557009039925461),(1482,126035128903314407644758076),(1483,1022438075987951764),(1484,9335065929974743187604),(1485,9335065929974742679685),(1488,108207678930658481849253958),(1489,117110136520868),(1490,140204444647649),(1491,126451958227017),(1493,13490495650),(1494,9335065933273747882177),(1495,134155922342052),(1496,1153061706366836926),(1497,139103388967085),(1498,14295802018),(1500,15237542081323005001798),(1501,14295670953),(1502,139102516682933),(1504,76473745438468247414636692),(1505,114852565098911131373051949),(1506,959377232891216020),(1507,12986944728737324982289),(1508,1585320401457225760),(1509,106114818891945),(1510,15839035461),(1511,1098994319703179412),(1513,139103388999853),(1519,17114800321),(1520,16040657095),(1522,15503786153),(1524,990909030104334484),(1525,12752216230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c3b5808b03e9 0x3ec20a876a8c03 0x2ecc27942a18542 0x3ec4c382ad0c2b) (w 0x1f1c3c788250ed6 0x12641d3856b0c02 0x14ec45a844d00aa 0x189e2f38003112e)) (q (w 0x24607d80910411 0x8260f68add12c5 0x179c313862f900a 0x266423846278006) (w 0xab40d788ab080e 0xe243b58263130e 0xe9c15088ad0642 0x113402a85750f8e))) (q (q (w 0xac20d7c53b116a 0x211a30ac2ad0c2a 0x98444f84f315ce 0x222a30ac4990c2a) (w 0x4c3f48627002e 0x1d1a313c5e70006 0x20943c746319712 0x222a31fc0fb0ed6)) (q (w 0x18062b5860b0c02 0x15d4169808f0ba1 0x20943b585d192c6 0x18fc300878f0932) (w 0x222c2e08897074e 0x189c48985890c16 0xc2f3885b0b72 0x2d345c5876a8c03)))) (q (q (q (w 0x1624305888b0f1e 0x1742323c003074e 0x191c20a876b01f6 0x1804402825d0932) (w 0x16e4489889710b6 0x179c313860b1116 0x266435e46018006 0x1e3a323c589074e)) (q (w 0xc42334c5e70006 0x129c06b803b058a 0x13dc0c781931586 0xc462ba826302e2) (w 0x13a43a381d91381 0x28a4362852d178e 0xe243e386b50bc2 0xc4433483d7037e))) (q (q (w 0x1dac2c480130fd2 0x225c24c85750642 0xe9c1508647080e 0x182c44586010ad6) (w 0x16e448985c1115a 0xc462f380030c4e 0x2f1c3a3805f01a9 0xd7c2ef86c50b5a)) (q (w 0xa0c0c084f70f1e 0xc44154827509e6 0x191c20384110812 0xc843b582630aea) (w 0x1f1c04483a70542 0x162444588ad0b82 0x18042dc80031226 0x3562f386270c16))))) (q (q (q (q (w 0x10543b58a8d04e1 0x35440280030c8e 0x1704456888b0c02 0xc313860b1226) (w 0x129206ac5e70b72 0x185209bc49f026e 0x225c3e383a70c7e 0xaea0c0c44d0bce)) (q (w 0x9c622685890ad6 0x9c209bc575026d 0x98c2e84271882a 0x18fc24c82710ed6) (w 0x225c1d3844d0302 0x222a0c0c5e710b6 0x41c1b182bb87d6 0x1f1c0c0888b0c16))) (q (q (w 0xe3c59741818bce 0x222a188c44f122e 0x14ec45a4409820e 0x16e40c0853b9226) (w 0x1fa20c0c5e7112e 0x41c45684d506c6 0x179c3e381af1116 0x1fa40e4876a835f)) (q (w 0xfcc31f84d50642 0x182c2e088ad1116 0x179c1d383b5035e 0x16e40c0853b05ee) (w 0x6062f3889701aa 0x6be16981350949 0x216c44b849912c6 0x179c0c0880512ae)))) (q (q (q (w 0x2e3c09683648393 0xbdc26a87e90932 0x201412e81c9115a 0xed444b818112ae) (w 0xaaa0c0c0d50bce 0x7263f284f303aa 0x1f62190c2170331 0x134c3b4453b8cce)) (q (w 0xc840c045d18ea2 0x1e8c14f8bea8c03 0x25ec185814502ba 0xa7c0278766853f) (w 0x189e083830a853f 0x57214fc29f0c01 0x19a64bd86478f46 0x2144339c1070c29))) (q (q (w 0x13c3d4875b04e2 0x94413180a10cd2 0xa7e300829f04c2 0x41c3b188251105) (w 0x1e1c22f8363027e 0xe9c14f87b90642 0x134c458429f8302 0x134c3e146018fda)) (q (w 0xaf409b46758f2e 0x2a2c27083ff000e 0x24c41a886750856 0x15d424c860111de) (w 0x227c2888b6a8d07 0x180433a86878856 0x113c41246758d06 0x209409f876e8d07)))))) (q (q (q (q (q (w 0x1a361d387931542 0x23bc54583ff0189 0x1a34351c5750856 0xbf4444468d88da) (w 0x189c44742fd9162 0xbe408386a28c4f 0x189e34686270d47 0x1a363d4804f12f5)) (q (w 0x217c356c5110979 0x2840ae804f0932 0x984128889f0f46 0x7cc33a868d0c4e) (w 0x1ace26988948c4f 0x41c3c386831105 0x1f840d182f90ec6 0x189c44d87b90d66))) (q (q (w 0x60406a83a7053e 0x200c26987d0853f 0x2cdc0418b0e8c4f 0x11341d3861501c6) (w 0x1a0e26981988c2b 0x17442b184150c29 0x19cc44445d18122 0x189c59685d10d06)) (q (w 0xa7c0c080d50aea 0x174412e86268ba3 0x174614f818101aa 0x72624c81fd0391) (w 0x2840ab46158bc6 0x93409681fd0f46 0x1a3430a41578932 0x13c334424d8ba2)))) (q (q (q (w 0x94412e80a10fea 0xa7c2e8824d04c2 0x1acc10087e0849b 0x9343dc88530ffa) (w 0x93614f818101aa 0x2a2c27081071645 0x180421588fd0eb2 0x174633a8579165a)) (q (w 0x1742300c6b30fc1 0x1746300867504ba 0x18560ab86a31011 0x19ce42982010ff9) (w 0x1fd433ac04f02b9 0x94412e87a30142 0x1a34339861504c2 0x35414f824d0ba2))) (q (q (w 0x1f0c0e4424d8302 0x1a8c45841c98bc6 0x1f9c5d381c90f86 0x1b4a0e4c4d709a2) (w 0x2843e187a30036 0x7245d3825104c2 0x93426b84d10fce 0x1b4a00dc18101aa)) (q (w 0x15d424c853b035e 0xc84313819909a6 0x7260c080d50c02 0x24ea126c2d30ead) (w 0x15d4126829f857e 0x3ec5c1869e8ba3 0xfcc42882710eb6 0x182c2f383b50ba2))))) (q (q (q (q (w 0x9c42e887f484e3 0x15d4126884284e3 0x9c62ff827110be 0x9c230ac0a10cd1) (w 0x724346801b02ae 0xe3c076895084e3 0x277c3c387410bc2 0x1b8c097815f03c2)) (q (w 0x220c44d804f089a 0x7241388853112a 0x6c2ff860b0302 0x3ec5c186d28393) (w 0xbfc363847084e3 0x27dc2e68415122e 0x1da2339c44d074e 0x55c401867304e2))) (q (q (w 0x2c543f387c31112 0x135c2688ba707e6 0x6c30581c905ee 0x16e41da80d50302) (w 0x17443f1401b8bce 0x22443de889d09a6 0x21542f388a10006 0x13c30a40d58036)) (q (w 0x354268889c82af 0x179c00d88a10006 0x6fc19d87468037 0xedc158828b0dce) (w 0x13f43e383a70c7e 0x15445d584a681ab 0x13cc37984f70bb2 0x60615682b10506)))) (q (q (q (w 0x15d406a888b020e 0xdcc456885b0f8e 0x6cc28c40d58f1e 0xa2415584e116d6) (w 0x35625580d5116a 0x29a20d9c23f161d 0xaac21f81e507fe 0x20120e4c1070206)) (q (w 0x35606a81b38366 0x102211fc4c91159 0x804402836304d6 0x6c06a823f0fd2) (w 0x3562f3885b0f8e 0x29441dc80010ee1 0xaa422d8407037e 0x4ec13a853d01ae))) (q (q (w 0x2d642f2808f00b2 0x1c8c4b1832b15a6 0x230435a89f30db2 0x4c3f484fd0b16) (w 0x1b9c31f856b1142 0xedc35289f70ed6 0x1e3c5c48747074e 0x2241d383b70d8a)) (q (w 0x4ee456860b1116 0x9ae36a88df0655 0x18c209dc13b0365 0x9d4154878f03c2) (w 0x27cc362872315a6 0xe9c445863f0bc2 0x1fa4100880507ae 0x1704456813b0992))))))) (q (q (q (q (q (q (w 0x216c06a860b1226 0x179c2dc83a70f8e 0x222206ac01b0b16 0x4fc0838769104a) (w 0x80422f880306c6 0x4ee1d388590f1a 0xd4421f83ff1035 0x15d4236893111de)) (q (w 0x22c417e85ab0346 0xed43f3868d0276 0x1ebc03288348277 0x11d45e480dd06aa) (w 0xfd448b86c50892 0x1ac42f080ed000e 0x1d1405a80bd0d72 0x1643d180d313be))) (q (q (w 0xa40af85cf09ea 0xb4c0978121011e 0x1da407d86d30016 0x1134401878d104a) (w 0x1f0c444804f0402 0x2c5444e88590fce 0x1334262813b0c16 0xe9c06a80030ac6)) (q (w 0x19600d80890b72 0x1e3c22f88250575 0x2d64508013074e 0x110c08381f51115) (w 0x2d445a878b00ce 0x22c3e3801b0b16 0x20142b582630ed6 0x2d62f3806504ba)))) (q (q (q (w 0x34e02781410cd1 0x6c05a823f0fd2 0x1f1c44f885b04a2 0x1f9a05ac5e700ca) (w 0x94444f885901a6 0x356346879681a7 0x1314266806501a6 0x19600d80b50006)) (q (w 0x41c445844d0541 0x1e9c15d40b5874e 0x2d41568275115a 0xa8205ac14b074e) (w 0x41c445878f089e 0x10ac15640d3874e 0x34c3e380b5116a 0x37626388ac816b))) (q (q (w 0x2d409dc7e90026 0x179c45080650036 0x22b414c82ba816b 0x133c0a5858b074e) (w 0x10ac1a881c88347 0x24c44778759092e 0xed40a581a3116a 0x292048c7c70122)) (q (w 0x201404887e901ba 0x19400d80b512ae 0xaea048c5e71142 0x2d60a582e30b9a) (w 0x1f1c05a80671169 0x1dac09d880501a6 0x6c048826304ba 0x2462f388a100ca))))) (q (q (q (q (w 0x22b444584c70531 0xe9c048860b1226 0x6c2c585e70b72 0x132c001409180ca) (w 0x6e00d80650122 0x842032c2ef097d 0x1c34f409189e6 0x34e28982f2816b)) (q (w 0x1aea06ec4d31039 0x20742628817049a 0x207c00180dd0fa6 0x6c2ba880f0bce) (w 0x4ee268881c81bb 0x2860bf80a10d59 0x207c001813b01b9 0x258a00dc5e70036))) (q (q (w 0x84c3f440dd808a 0x14644dd413b900a 0x6ce55d88428347 0x16620e4c1130035) (w 0x7d62b681c9127a 0x68a100c4f706a5 0x88413641a389c2 0x8fe35588088443)) (q (w 0x8fa128c3eb0ff5 0xa5c4e4423f8392 0xe240d280c30de2 0x11b422685af170a) (w 0x200c0e584d5074e 0x1f4411f82510036 0x211a0e4c1f50392 0x2f411541f58a22)))) (q (q (q (w 0x5fc14687a503e2 0x21a42ef84f709ea 0x15d42d587c703ea 0x94627f863c847f) (w 0x6a138c08f1475 0x2fa09dc1c90276 0x100c1d940bf8802 0x7c4310822b052f)) (q (w 0xa860f68adc8457 0x27d215dc5811671 0x15f40d742fd8ac2 0xcae2b48bc2835f) (w 0x2dba15ac2b50c2d 0x161c2c9433b8ac2 0xdce2c283d286a7 0x2d121fac5690d6d))) (q (q (w 0x15a423744018ad2 0x10262298b888807 0x1dd2092cb2d0249 0x159c5ca443f81de) (w 0x11be2b386c088b7 0xb221c8c0050721 0x5b40c542c9856e 0x117626c845c8317)) (q (w 0x9aa11ec2b70479 0x136c128426b8b0e 0x125e2c28aca84a3 0x1b5a0e3c3ad038d) (w 0x162c14c4551898e 0x5f6263817c8533 0xeaa12dc37d04b5 0x16241af437d8b76)))))) (q (q (q (q (q (w 0x15e421d8b2486bf 0x27e134809f03fe 0xe420ffc60707c1 0x5d40c542698206) (w 0xdf626c837c8317 0x26e04d86ab1085 0xe463558a6110bd 0xe2427d872108f5)) (q (w 0x72c07988f9082a 0x28bc3b7888f09aa 0x16e44fc86ab0c0e 0x1aac3f6409b8136) (w 0x72400d83910136 0x5a605381688137 0x5a42e582010519 0x17ec4848aef0cf2))) (q (q (w 0x210a0b4c1ed03e6 0x7240b482018542 0xe9c59b409b8136 0x2c34386832c82d3) (w 0x1c0428d8a85022e 0x7b42f188f90436 0xedc3628b868757 0x11345308b4d0eb6)) (q (w 0x16621f0c01b074e 0x15b41f0859391d2 0x28221f0c09b0392 0x225422680f3082a) (w 0x16241d388890ed2 0xe1401c83188b5f 0xfac1d5806e8073 0x6c5a685ae8633)))) (q (q (q (w 0x1b1447081648757 0x97c5a683570ec6 0x178c2c483a702fa 0xf6a0b2c3ab0036) (w 0x9f43c34357889a 0xeac1ab817d02ca 0x6c1d383eb0632 0x26e0e4809b07c2)) (q (w 0x2d0c28f8abf0bd5 0x2cdc208835f0d8a 0x3bc13e8237038e 0x216413c877f002a) (w 0x16241d387d510aa 0x6c226856b0112 0x59449e894682cb 0x26c2b685b90b26))) (q (q (w 0x15b418941658722 0x71c41d869e838f 0x226a0b2c09b02ca 0x22c413c84c717ca) (w 0x1aac0e3c2f71152 0x1e32189c09b02ca 0x1b141df83011686 0x22e435885e1122e)) (q (w 0x15ac2268be5112a 0xbdc1d388031112 0x2bec35243198036 0x1b145a183ba86af) (w 0xefc17d8a0d0bc2 0xe9c226838906ae 0x15ac26385890036 0x131c5f287fd04be))))) (q (q (q (q (w 0x15b425882f70632 0x2f9414c889084bf 0x9e42ce889d110a 0xc4c17b83a704be) (w 0x53a0b2c09b02ca 0x26c0b2814f8ada 0x101c27381a08137 0x2b44116822f046e)) (q (w 0x222c0778015088e 0x117c02a856b1142 0x6c3c788b504fa 0x1f920b2c09b100a) (w 0x68606f893b01a6 0xd6c42d817d112e 0x22d422f8165115a 0x26c3c7813b074e))) (q (q (w 0x8be2a3801a82cb 0x225c06f850f047d 0x101c117885b098e 0x22b44128b370ed6) (w 0xe9c445844f01de 0x4c3c788050ad6 0x26c450801b0276 0x131c293423782ca)) (q (w 0x8fe456835b10b6 0x4ec0098165046e 0x26820b2c09b1142 0x2d343b5841501e6) (w 0x212c0b94237874e 0x12640968457035a 0xc0c01c830482e7 0x1394286403989aa)))) (q (q (q (w 0x59404d820884bf 0x131c0b988968137 0x15d40c0416585ee 0x6060f481a682e7) (w 0x2d0c3ad83890ed1 0x17843628b870d0a 0x2a84100858907ae 0x1bc00d8b4d074e)) (q (w 0x8da037ca610392 0x15409d801b089a 0x1be037888b116a 0x17ec09d85790b29) (w 0x7d40bf406f80de 0x69e14684990456 0x1be09d806f0411 0x1ba09dc5fb13f1))) (q (q (w 0x71c42f406f87d6 0x1f540378a050bf6 0x214418e877e838f 0x71c04d87d50036) (w 0x7a61dd806e8393 0x1bc0f4831d08e5 0x71c04d87d50036 0x174c24085ea83d3)) (q (w 0x9f407780150892 0x27cc36287230f1a 0x222422689d90bc2 0xe9c0f482e3098e) (w 0x71c2c4801b0112 0x1c6c58941e98392 0x221444e844d0712 0x162413c84d909b6)))))))) (q (q (q (q (q (q (q (w 0x71c03781c903d2 0x131c5f287fc838f 0x2943fa81c99006 0x1bc3ea81c70ffe) (w 0x2eac2e341c78b3a 0x1bc0a781c683d3 0x1bc117888a829f 0x53c402814f115a)) (q (w 0x258c020878e838f 0x1dac45681c700aa 0x6c04d88050116 0x53c42d888b00de) (w 0x26c04181e88083 0x53c42d806f0f8e 0x228c09240418082 0x22d418e878e824b))) (q (q (w 0x95c0d341c79116 0x1dac0e385ab0142 0x26c1da88050116 0x7f42ba801b0f8e) (w 0x22b426388970932 0x228403780130082 0x1044568165029e 0x22840378013076a)) (q (w 0x8fc0d04041829e 0x216c45684c7112e 0x22c3b580fd0df2 0x1bc45080130082) (w 0x53c402809b0106 0x53c3e3806f0032 0x131426687e68033 0x199c5b0853a8083)))) (q (q (q (w 0x643cc801a80df 0x53e25683d28137 0x282092c5790249 0xa34108855903e2) (w 0x6ec3f240a1828a 0x1fd439a867482cb 0x200c3cd84d10142 0x13143fe41a7842a)) (q (w 0xdc40d341c79006 0x24ec06f814503fa 0x64001801b0932 0x8540e341a78136) (w 0x6400d8003034e 0xb6c186893a8037 0x115c42581ad003a 0x6c09683b50932))) (q (q (w 0x13c42c41a78136 0x1314027885283d3 0x6c04d81ad03d2 0x69c00c8003174e) (w 0x216426288528033 0x26e51988108037 0x13820d3c66f08f1 0x1a1c47741ad8512)) (q (w 0x243401183c883d3 0x1fcc1e8402385b2 0x35a0fec5770b56 0x2362100c059013a) (w 0xdfc15842098932 0x10dc3d2422b855a 0x13ec3ca422f884e 0x1b1426085e111be))))) (q (q (q (q (w 0x1134524847905ba 0x8fe1cc831e846f 0x243212bc2151021 0x12f213cc499025e) (w 0x51408d81750536 0xa6e093854c8533 0x260a0b2c16501bd 0x130a118c2310482)) (q (w 0xb7427d82750cfa 0xf5c1ea8795118a 0xdca120c5e111be 0x37c16e84fb124a) (w 0xaf2158c5891276 0xb5616c82d5066e 0x9b2069c0d3097d 0xeb41eb4225844a))) (q (q (w 0x13bc49942fb88aa 0x7041c2852d0a56 0x2a9c41141c18d36 0x1bda182c443175a) (w 0x2a0c0f3430d812e 0x9c108810502aa 0x10c5a8855b0166 0x8544b1809716ae)) (q (w 0xf8c21785770526 0xd8a013c3eb028a 0x28c35d860b0532 0x59410841e7812e) (w 0x9c0f38b990ab6 0x9e1f183eb028a 0xc840f3c2790ded 0x2e6a013c0271116)))) (q (q (q (w 0x1fec1f186fb012e 0x182c1154027804e 0xb0415e8b3e8533 0xc660038313866e) (w 0x9a18ec659163d 0x1fda013c577021a 0x64013886d042a 0x643d68362821b)) (q (w 0x43440883210c16 0x9c3fb886d10c6 0x8544b9410d8032 0x9c3fb886d021a) (w 0x9c431859d0032 0xec41e3410d8032 0x8421abc577084e 0x10dc0e9435b8ab6))) (q (q (w 0xc8410f435f884e 0x223c0d685b906be 0x2bc1e7421f902a 0x2be1d8857706ae) (w 0x57c18680b10795 0xec417c80af0936 0x13d444f81d303aa 0x15dc1af83d111de)) (q (w 0x87c40a888f0f6a 0x223c0d688148163 0x2eb4232831883a7 0x2e4c27a842f07c6) (w 0x23c45318224843f 0x10bc49a83b1080a 0x442112c3e30aee 0x882186c3e3020e)))))) (q (q (q (q (q (w 0xdb45d888d511e2 0xf8c088848b01fa 0x2e9c00d411188ce 0x886217830c8037) (w 0x1e941d8865f06ad 0x41c1868493068a 0x1f1c217857707c6 0xcde19b82c08633)) (q (w 0x1fba1afc79b1769 0x14542fb43738bd2 0xa16130889f050a 0xade15b82b907a5) (w 0x137215cc63709c1 0xd7c05741e383c6 0xcc0d6806702a2 0x19e1e884f504ba))) (q (q (w 0x2be3cf85cb0fdd 0x2534340406780ce 0xc84033835f9046 0x542033c0190b72) (w 0xa1612e879b050a 0xa140a883750c69 0xd7c057826104ba 0x19c21384370642)) (q (w 0x312033c0190b72 0x176c21380330856 0x2be03385770b56 0x13dc05782b915ed) (w 0x176c213893109ea 0x19e03385770b56 0x642dc832106bd 0x148c3be406780ce)))) (q (q (q (w 0x40c15740af8efe 0x51c05c40c583b2 0x69c2f088df1066 0x284c1c781cd0d8a) (w 0x13cc44f80c50e62 0xc84401879b0c4e 0x9741308199089a 0x227c06287308173)) (q (w 0x78c3cd84f301e2 0x98412e80b90642 0x14fc1db40b980ce 0xc841b940c593ce) (w 0xa161d283d684c3 0x5f62a8853f02f9 0x200a05cc0b904c1 0x14d44cc4261977a))) (q (q (w 0xe2415cc96708f2 0x276a1b9c44d0b0a 0x28a4419852d0932 0xe3c0e686cb034e) (w 0x5cc08187311426 0x1e6c1b987f5059e 0x984269844d0aee 0x19c1908199177a)) (q (w 0x10ec56240678172 0x38c2bb822b0516 0x8ae596879a82e7 0x19c190857702e6) (w 0x2dcc3f740678172 0x15dc05c80670642 0x2ef440a40678f32 0x1f7c19082190ff6))))) (q (q (q (q (w 0xa141e5406780ce 0x129a05cc09307ce 0xb3c29041738aae 0xdce1d28a4a850b) (w 0x1bea1bacbbd0ff9 0x11d4203837f8a46 0xd7c2ff87788723 0x642dc844d089e)) (q (w 0xeac2c282b88757 0xe2423680670f32 0x1cc215cc3211006 0x1bec3bb805901da) (w 0x1d4c49c843b01ae 0xae4071878903c6 0xae600c83210f32 0xdd427d82dd00a1))) (q (q (w 0x14d44f385e507a6 0x237c4be858f0a62 0x161436286c90bc2 0x1bec022898080a3) (w 0x23ac028839101c6 0x17fc1af82b90fea 0x642dc87ef1006 0x19c19087990756)) (q (w 0x2ef42f4405188da 0x2072028c79900a2 0x66402884d304c2 0x17aa028c3210f32) (w 0x25c36940678502 0x2f1404b86ba84c3 0x2e43a542b9901e 0xaf41e440b98efe)))) (q (q (q (w 0x1f0c17c88b086bf 0x2c5421d843485f3 0x16e43e18769103a 0x2eec3f743758aee) (w 0x22542b886fc8723 0x1d8a1bac3750562 0x19143b7817d0562 0x1ee427943ab8eaa)) (q (w 0x1d040f0805f0552 0x17e07180ed1276 0xb3c1f3804f063d 0x2e62bb80b8876f) (w 0x11c43ad8379076d 0xd721ddc4070876 0xedc1cd8357072a 0x1d6c39382cf07ce))) (q (q (w 0x1a7c1b983d686bb 0xdcc04b869e86e7 0xdce1bc83b70aee 0x11c41bc83b70efd) (w 0x2be07480af080e 0x35c39c80590d3d 0xd740498263050a 0x2bc1dd80b901da)) (q (w 0x552057c0e30572 0x5f43c381450302 0x1ca43c9804903c2 0x27e04f87768173) (w 0xbe415885711129 0x247c5e387450206 0x1bf438385e111be 0x161440185650b1e))))))) (q (q (q (q (q (q (w 0x1b1419c8bb88303 0xe2429a856508f2 0x1614527818112ce 0x60617b805108da) (w 0x20744b385650721 0x60602885850302 0xac6401894f0565 0xf4c5dd82150671)) (q (w 0x14d423c86c50bc2 0x85415889670712 0x161400c81810573 0x1e320c0c2f700a2) (w 0xce217cc58512ce 0xf4c16e8663149e 0x11e436285e11172 0x14d42b282b10712))) (q (q (w 0x11b42c2801905f2 0xae40c082f700a2 0xbdc02885850032 0x10ec10086fa8303) (w 0x78c5c787530e62 0x38c07480ed1272 0xae600c877703c7 0x237c2f080e906e9)) (q (w 0x78c2b2858f0dfa 0x64028818101de 0x17c06b42f98b0a 0xb74171866304c6) (w 0xeac21d80930f9a 0x178446f82f90712 0x78c2b2858f0dfa 0x15dc00c80ef01d2)))) (q (q (q (w 0x60407180510b0a 0x31c32280b880bf 0x237c07180f10192 0x118a05cc38908e2) (w 0x24c3e682dd05c6 0x11c420380b90756 0x247c3bc878d0712 0x1c1c31485e111be)) (q (w 0x15942c787090dfa 0x38c02885850aee 0xae205cc05f0302 0x60402880b91776) (w 0x85404f874a8173 0x60402f80b901e6 0x1fd4527880e80bf 0xc6c16e8a48813f))) (q (q (w 0x13c1db82cf06f2 0x11b404f80b987ce 0xdca063c05f00a2 0x247c23c8475080e) (w 0x163c37e87070bc2 0x1442c280c70aca 0x250415940c780be 0x31c10a80b90fea)) (q (w 0x2e602f80510032 0x24c00480e90ef9 0x260718bc5012e 0x2ba063c0ef0efd) (w 0x1bf438385e1123e 0x31c04f85650b1e 0x161402f80b90012 0xa9a004c05108da))))) (q (q (q (q (w 0x49202fc4d909b6 0x27e3bb87730132 0xc1c181800d0599 0x2e63c58778815f) (w 0x1ddc04f81ed0315 0x110c02880b9042a 0x245508009089e 0x27e46f80c48013)) (q (w 0xb3c41b40b98dfa 0x31613c83e7009e 0x6a063c209022a 0x132c40741258846) (w 0x132c3fa4181902e 0x494028418b8ffa 0xa0c5f540098012 0x31c17941e38cd2))) (q (q (w 0x2406f893b06e2 0x18643ef400980a2 0x2440a8bbd0012 0xe9459f40518f32) (w 0x110c18188b9058a 0xf8c249848f06f2 0x31e171842f020e 0x13d4088822515ed)) (q (w 0x15dc5c9893503fa 0x4241d042a7885e 0xc341f18493068a 0x4263dc842f020e) (w 0x1420cdc0970335 0x74c05842b387d6 0x87a058c0090f56 0x87e15381d38442)))) (q (q (q (w 0x1f3c14c8185055d 0x10bc10f8823020e 0x243d585770162 0x2054215888e8163) (w 0x126c2eb41858f6a 0x227c2d68357036a 0xc345d6829908d6 0x208c3e783e3020e)) (q (w 0x2c40c2842f043e 0x2c600485770f56 0x44411282d516a1 0x15dc49a85fd07c6) (w 0x6165c984f7085e 0x44411280970625 0x24d42fe83e3030a 0x13dc27a842f0aee))) (q (q (w 0x85405841119726 0x13f434b40b18566 0x21441718889030b 0x108c2c786fd0012) (w 0x2c42b282b30b0a 0x31e30580c6836b 0x31c40e8305013d 0x17841f1842f0bc6)) (q (w 0x1dfc22f809e818f 0x1c1c34a80c710b2 0x108c2c2858f0dfa 0x2e42c7409f8566) (w 0x159404f40b98b0a 0x1a5a04fc1b50162 0x27a058c4fd05c6 0x1dec2f8409f842a)))))) (q (q (q (q (q (w 0x1fec04c8380818f 0x241598125013e 0x87c4a68800836b 0x87e00480190f56) (w 0x1f0c401826f1039 0x8964da85f08443 0x1fd43d4826f101d 0x9bc182817c84df)) (q (w 0x27c10f85e30442 0x6d41f1842f024a 0x202210fc2b30846 0xf8c2bb894d03f6) (w 0x4b45e788f083f7 0x1232110c7f51282 0x1b9c50884e3052a 0x117c22184fd0162))) (q (q (w 0x237c06340b182fa 0x254a063c4fd0daa 0x163c2988533044a 0x13f405880c70dfa) (w 0x4440fd82210562 0xf8c211821f0526 0x27c2c285770032 0xacc0da842f024a)) (q (w 0x182c2118108813f 0x2444182b3102e 0x2e8a058c215013e 0x1ff409688f10ab6) (w 0x220c21782b30162 0x1a9a04fc009013e 0x13c41c40b18506 0x240f380508213)))) (q (q (q (w 0x4440134051813e 0x74a088c09f0012 0x2401381110bfe 0x2e62004c051013e) (w 0x2641fc82790582 0xacc004857707c6 0x196a004c09f00a2 0x24e405940278ca2)) (q (w 0x22741c4805e80a3 0xf240cd83c680bf 0x27e26a81a48133 0x4463fb80190ff1) (w 0x49600480190d41 0x1ec40cdc36307d5 0x21b20dac1070c16 0x642ce860b0632))) (q (q (w 0x1eb40cd41d3836a 0x6d400c81d30012 0x22020cdc60b020e 0x643d641b58b02) (w 0x6434741d38f62 0x14c42e441e79642 0x131c4ff41fb8b8a 0x1cc402587f4843f)) (q (w 0x88600188128097 0x5f2112c2a10d41 0x8e400a426f889a 0xa56053899684f3) (w 0x284056829b0d41 0xa664cb88710f5a 0x1fdc2ca81131335 0xa662b78299044a))))) (q (q (q (q (w 0x213214dc88701ad 0x8ec43787d50256 0xa6411287f7002a 0x26a095c78110c2) (w 0x51c0f2409b8ada 0x13cc2a682370552 0x1cec030801f01da 0x7e3d6827101ae)) (q (w 0xf5c41583ad0d35 0x1b1427585e106c2 0x16842c486bd11a2 0x34c25442378712) (w 0x221c0a382110ab2 0x8dc203801f053a 0x2b45b383890eba 0x165447383f10156))) (q (q (w 0x1eb443388290b32 0x1e0443082950b1a 0x2c14c85e31542 0x21bc2b488110d42) (w 0x8943fb812b0136 0x2abc431401f8ade 0x5200fc01f0137 0x7c43540158476)) (q (w 0x34e07c873a803f 0x170c095c5a308b9 0x4aa11bc41b046a 0x266c502412b8b4a) (w 0x21ac00f886504de 0x2984426429590c2 0x2ac44314295852a 0x55214ac811052a)))) (q (q (q (w 0x239c55d4299824e 0x1d74069829d909a 0x10fc13c847f071e 0x14fc20040d381de) (w 0x23342f0845d07ae 0x1b1c362827b04ee 0x73c1c784791242 0x3bc537823b089e)) (q (w 0x106c5bb89d084f7 0x9ec39d80f90eba 0x20a4055890910de 0x297213dc0ef089e) (w 0x1d7420b829d047a 0x14fc1d789d11416 0x15a4227800b10ce 0xa7211ec58b14de))) (q (q (w 0x1b143ae8b430712 0xf5c12485e10836 0x113c2c5823b047a 0xb8c52e423d81de) (w 0x21bc48488e7053b 0x34c438827b047a 0x113c2c5858d03de 0x219411287f701de)) (q (w 0x1e04430886b003e 0x7e04d82950d42 0x178434b8aa507a9 0x56c021829e8137) (w 0x2443140d3828a 0x3140b341ef8032 0x12fa062c04f059e 0x442112c1170236))))))))) (q (q (q (q (q (q (q (q (w 0xa3a11ec7f90012 0x9ee1d28407078a 0x2a120e9c1ff03a5 0xb60ba8117005a) (w 0x145308a5705b5 0x45425284a1069a 0x7fe3e3811b0ade 0x99a147ca610f51)) (q (w 0x1ee4133c11b022e 0x8545d1879a854f 0xc35081150232 0xc10486a08563) (w 0x82608a80050f62 0x1435d868d0f31 0xa9e15382b385ee 0xacc34f84cb0561))) (q (q (w 0x1435d81ff054e 0x23620ffc0050e26 0x352153c11b022a 0x35600184cb099a) (w 0x1b4a158cab103fd 0x1415887b504de 0xcc3e7828f0f62 0xa9c350428f83fe)) (q (w 0xa3c4b187b101aa 0x117c3be42b1800a 0x1594158869f0e5a 0x1f3c3d8828f12c6) (w 0xa3e0ff80050066 0x2e8c3d680d50e25 0x143cd8119022a 0x15e411540d5851e)))) (q (q (q (w 0x29e212ec79b04ba 0x2e943e787b1074e 0x1f2c5d187ad1662 0x45408c82050106) (w 0x1f1c2b9822b045a 0xa3c3cd825d01aa 0x4541b242b183fe 0x2e8c17b85730236)) (q (w 0x3543e38573040a 0x454147879b0232 0x237c3ce8712840b 0x1f3c27e86250e1e) (w 0x1ea41f880db0f86 0x8ac15887b5040a 0x159c3e385731662 0x1eb412e87cb01aa))) (q (q (w 0x464147879b1746 0x7fc0ba8115000a 0x81647682ba81ab 0x8ae08d81150d99) (w 0x13e2147c29303fd 0x1c4a115c4a10456 0x134456b87cb024a 0x18dc3e7845304ea)) (q (w 0xa3c3db877d02de 0xb43dc42b1800a 0xac43e387b102fa 0x18dc3e7877d08a6) (w 0xa3c002816f0f6e 0x4540b7822a805b 0x9c0e841158236 0xb1c27588c2804f))))) (q (q (q (q (w 0x12f459d859a8457 0x7fc06a87b9097e 0xa3e0ba811b022e 0x55c34e84d30411) (w 0x5bc0ff80d50f72 0x258c01687a902f6 0x7cc12e4157800a 0x55c1f8828e82df)) (q (w 0xf22016c02d0f52 0x74c3da41578862 0xb62b78115005a 0x13143dc82ef0449) (w 0x258c0ba811b022e 0x1df208ac005005a 0x4641088275133e 0x1f3c09287cb022e))) (q (q (w 0xb44b18115000a 0x1c4c0ff8033000a 0x103c2e14005800a 0x7b42bc87d6805b) (w 0x45620e822a8067 0x12fc25d81b90a35 0x46e2be88788233 0x1e940bac56f10f1)) (q (w 0xf940f3817483a7 0xb0c2dc817483ff 0x82600282bd064e 0xb0c10481370d85) (w 0x140a581f3057a 0x4dc10b8962826f 0xc6c02683a2826f 0x42405a4209862a)))) (q (q (q (w 0xc9c19681370d3a 0x21e2084c0050666 0x4241f28963024a 0x2c8415e82c30af6) (w 0xc9c1968333016a 0x13143274109800a 0xb0c0ba89630026 0x1a7415f82bd0d32)) (q (w 0x79c59086a1026e 0xcb419383330212 0xf741044109800a 0xccc05a82bf057a) (w 0x1bec0028327065a 0xaf416181ff0212 0xc9c1968333016a 0x46c37d4137800a))) (q (q (w 0x49416182bd0212 0xccc09b89631642 0x46e0028327065a 0x1a8416082bd1235) (w 0xf9c05a41378006 0x14193832d0666 0x1a8408486fb026e 0xc9c1968b210006)) (q (w 0xb0c0e980050666 0xc9c1968333057a 0xf1a09bc5b9000a 0x265453941d387ca) (w 0x1e941f281d303da 0x4dc361812503ce 0x2c8416082bd0586 0xc9c1968333016a)))))) (q (q (q (q (q (w 0x2d608486fb000a 0x15fc4b180030d41 0xcb459080b50ae6 0x1bec0028333064e) (w 0xcc08c40b58212 0x13243d286e302ea 0x46c34e80b509a6 0xccc16181090df6)) (q (w 0xc9c19682bf057a 0x5d2019c0050582 0x2c8400c82bd0586 0x141998327065a) (w 0x2d452b86a0816b 0xe242228470816b 0xb0c2bd88788213 0x134400186a1057a))) (q (q (w 0xc9c1968b21024a 0x2d44b180050666 0xf8c0ab40b58066 0x642b388b28237) (w 0x4de26a88ac824b 0xe9c1dc89dd043d 0x5d604b83cc82af 0x27c20e9c0950e25)) (q (w 0x18740fc85410a8a 0x105c23d41e78ace 0xdbc03a41f98706 0x221a0ffc0ff00fe) (w 0xd1c1d1420983b2 0x8ae227829c844b 0x976225837b1491 0x10e421481ff000d)))) (q (q (q (w 0x91c27681fa83ff 0x158420d8a26848f 0x15bc5d7428f81e2 0x5d616881748563) (w 0x46a159c2d901ed 0xe644c5411b8126 0x4861698121063e 0xae6192832f0881)) (q (w 0xffc1b5834702a1 0xe741cb81508587 0xca42198062859b 0x6f60de806a80c7) (w 0x4464038a570221 0xee216ac7250df5 0x114c3bb42ef8a72 0xbe64028ab10ff6))) (q (q (w 0x6da182c26f0ff1 0x245c46f82c505de 0x13a436386c51692 0x104c2b388d108e2) (w 0xbbe1c481110b42 0x6de36288df036d 0xbbc30f430d8b42 0x200c17c83050ffa)) (q (w 0x89c4028ab10ff6 0x6dc23b4227900a 0x1d4c398841b071e 0x168407180fb0206) (w 0xc3408841b78222 0x11dc076877685df 0x159c52842f9871e 0x25c0194305889a))))) (q (q (q (q (w 0x2cc04183050fee 0x6dc17782f90096 0x200c3fc844d0b12 0xce08887f507e2) (w 0x106c3fb89390509 0x1fd401984070826 0x1fd451087fb0222 0x5a2019c805044e)) (q (w 0x299a0b4c4130ace 0xcc40487f50c06 0x11c2019c805044e 0x159c20981b7939a) (w 0xa161c48524844f 0x71626a81c50a59 0x82644982090515 0x1fea145c5371395))) (q (q (w 0xddc0de42ef802e 0x1fd42688802837b 0x1fe400187f685f3 0x1fe2186c3e3060b) (w 0x24ec31343138b0a 0xe8a187c30f038e 0x514050829f007e 0xfe1a3879b0c4e)) (q (w 0x13c37d82d302cd 0xfc3fe84cd0fa2 0xfe1a3839f061e 0x20243fc844d1639) (w 0x1fec2038379007e 0xd1c21e832f0626 0x20e201fc7f7047a 0x189c027829f8242)))) (q (q (q (w 0x8f401f84830f36 0xe4c17c403f85f2 0xfc1a3842502a2 0x5441b680de85f3) (w 0x1fd426b87d1068e 0xcbc1cf418b8316 0x62e17c83470316 0xb3c2bd849910f1)) (q (w 0xfc0c5823d068e 0x1f4447580c485f3 0x1e6c17c87fd099a 0x62c17b803f076a) (w 0x62e49f8776807f 0xfaa17cc0030ff1 0xc12187c36d01be 0xfc1a38151084a))) (q (q (w 0xde40c54305861e 0xfc18287fb080e 0x1fe411e88070ac2 0x1584203818a860b) (w 0x2ec40a8418b900e 0x62c3fd8487084a 0x8f41a383790512 0xfc3fc80030fee)) (q (w 0xdb4424430f8fde 0x10944f481510b86 0xb0c20384870862 0x1fe400187f7068e) (w 0xfc2c786ff119a 0x160c11e88070ac2 0xb0e18783050ffa 0xde4161818b0ff5))))))) (q (q (q (q (q (q (w 0x62e01f87f9047a 0x13ac29581c316f9 0x20cc11a873113ce 0x10943a982cd1006) (w 0x63432e87fb0862 0x237c48f8a2905fa 0x1bf43838705119a 0x16844b0858f0dfe)) (q (w 0xc3fb818b1012 0xc143fe85830ff2 0x8f44038561007e 0x101c1bc87ff0fe2) (w 0x121c05b87fa807f 0x62e01f88050ff6 0x11b41978a570879 0x4442dc83470316))) (q (q (w 0xe7a0e1c03f100a 0x62c236834714c2 0xfe0e1803f100a 0xa2c363418b87be) (w 0xa2e02282c08387 0xb0e228837b08e1 0x237c2df81890575 0x1bfc37e821d119a)) (q (w 0x16842c78ad712c2 0xfc24741898b02 0x25c511421d8922 0x876302821c859b) (w 0x29d2182c2190fdd 0x5e2187c58108a6 0x6ec4d941798ac2 0x6ee2d585f5131e)))) (q (q (q (w 0x18e07e808f00c5 0xb6e010834f05b5 0xc4e2fc85550421 0xe61d683af0071) (w 0xd0a0dac0550369 0x674103431581e6 0x6762be81310942 0x4d40d783650c45)) (q (w 0xcb408c43198afa 0x126418c831f857e 0x143e1432783da 0x1b0a193c327000b) (w 0xcce24c81ed0632 0x81c27c825502fd 0x12841b282d7033a 0xafc09a81af094a))) (q (q (w 0x12f425d8847022e 0x45e2be81ed0932 0xa3414b88a30de9 0xc9c3eb85ab0a22) (w 0x15f40f6849917a6 0x2c642504207822e 0xecc19484f910f2 0x7b424c8a0f0aba)) (q (w 0xaf2103c2070afa 0x4c40ce84a5004a 0x962be81ed0932 0x941038499063d) (w 0x960f684990632 0x12fc15f81af05e5 0x126401281470a26 0x99a012c005022e))))) (q (q (q (q (w 0x243415e4117854e 0x2d43694131894a 0x15f40988135033b 0x9601281170932) (w 0x45e2db832f0a35 0xaa2098c2211021 0xa345f541358512 0x1fa409b885a835f)) (q (w 0xc34402406f80de 0x81e17c8804826f 0x6443e42218fee 0x103c1fe425590da) (w 0x15ec57642678752 0x6ee2fe81ba851b 0x167c29e8ba10bf1 0x2d6c0d48b38852f))) (q (q (w 0x4962b18124857f 0x18020dac58d0369 0x17fc0d640418082 0x5be0b78bc085f3) (w 0x9c2134c17104d1 0x2abc09b427181f2 0xc362b38334826f 0xc72159c09d0565)) (q (w 0x131c063431989b6 0x97616f825c818f 0x26215bc2b71055 0xf9c06240998af6) (w 0x4860238120818b 0x702120c5890481 0x6c403541c189aa 0x226203bc07f00ee)))) (q (q (q (w 0x6720d8c85d0996 0x2f9400d431d8542 0xfb414f431f87d6 0xfac002831f009e) (w 0x22ba14fc0030032 0x1c0a18fc7eb09a6 0x131444c4327809e 0xce62818b38866b)) (q (w 0x67219ac335115d 0x2f4058424d849a 0x2ce2058c5b5110e 0x132c3b140bd829e) (w 0x13443c6414f8eb6 0x943fa43438efe 0x135c01287d0868b 0xa7c4094345868a))) (q (q (w 0xc621a3c81f1022 0x14240d4851d06b2 0x6a656b82bb08e2 0xaee00c800910c9) (w 0x46218cc1050db9 0xca41d9411985e6 0xe245a18790869b 0x21721a7caaf111a)) (q (w 0xac179435794c2 0x166448e87a306e2 0x153c2ac81f10952 0xa7c459402b828a) (w 0xa843614359955e 0xd764598215100e 0x3a44038a07166d 0x1db43c88415104a)))))) (q (q (q (q (q (w 0x201a1b1c7cb027e 0x133444c83330642 0xd7441083630fd6 0xc09283a7076a) (w 0x223445988b7089a 0xcce1ac860f06b2 0xcd21aec0a702cd 0xd8e09487cb01a6)) (q (w 0x1f2c1b180a10669 0xc7c19988b30006 0x22ba18fc8b30006 0xc7c3f5835709aa) (w 0x105418889f68667 0x40c3b687910e92 0x22341d380e301f6 0x281418f431186b2))) (q (q (w 0x28f219ac31f11ea 0x235c152832f0652 0x217435e840701ae 0x16410480b307e2) (w 0x10240478749007a 0x178441286c50eda 0x1f2c36188c10f22 0x11342c4831f074e)) (q (w 0xd6444688af116e 0x10545c58790854b 0x25140f685dd0eda 0x162418f83a70222) (w 0xd5e1ac888d116e 0xcd41ab83110549 0x1e42152c821115e 0xc461ac888d089e)))) (q (q (q (w 0xc7c2f086c5069d 0xe9c54d82a5115e 0x13ec52d81a6866b 0x1fac0e5833311f2) (w 0xd644468389054a 0x2264188831f115e 0x25145324311866a 0x84c188885d063e)) (q (w 0x42152c7eb054a 0x46152831f114a 0x21742638be51131 0xc7c5308011054a) (w 0x11344de4011915e 0x5140f142a585c6 0x13cc3d1829883c7 0x24c05942838506))) (q (q (w 0x11d407481888533 0xafe22682be8313 0x163a188c0ed08f5 0xcce3fe81c70b06) (w 0x13ac19ac2510be1 0x7ec29e85a3069f 0x25c410e43578b86 0x2c5a10ec7fb0fde)) (q (w 0x114c3ed435985be 0x10f21b1c27d01de 0x141a1b2c325065e 0x165a1b5c7fd0b22) (w 0x12e21b9c44f0cae 0x1fbc47c84fb14b2 0x1fdc209858d0066 0xe24088899707d2))))) (q (q (q (q (w 0x1fd455787fb1006 0x200c0e584d506d6 0x1fd42c680330fde 0x2abc3fd81110826) (w 0x1fe41f487f7074e 0x7240524033932e 0x1fe43fb80330fa2 0x1fd44cb87ff07d2)) (q (w 0xdec16f89b08067 0xc8c278830c814b 0xfc401941118dbe 0x189c1108033932e) (w 0x72601988050296 0x247c1e784070311 0x163c24b8707074a 0x158422685810ffe))) (q (q (w 0xb643138033100a 0x8f440387f90af6 0x1ddc04b8033100a 0xbbc0a582930df6) (w 0x201418281c91012 0x4bc37d41898066 0x1f440e4c79b01a6 0x4a406941898312)) (q (w 0x283c31040a18142 0xd4443c40d382fe 0xf9c1678099093e 0x8f431382210af6) (w 0x12640e48033100a 0xd401c83d88133 0xc941aa8879058a 0x1ffc25d82dd05e6)))) (q (q (q (w 0x15ec24c87d10fe2 0x17840e483450442 0xcec38386950dfa 0x161411e88071006) (w 0xcc40287f90fea 0x4dc3fd40358132 0xd4429280230712 0xb642bd849f09d2)) (q (w 0x13ec24c83b102a2 0x200c19d87051452 0x1fd42c2823d100e 0x20141a282210ff2) (w 0x143c37d80330392 0x8e04c8189006a 0x129c3fd84e90509 0x34c1e68133026e))) (q (q (w 0x1bec04b82d90046 0x200c19d87051452 0x15ec01a84fb0a22 0x2643fa83450442) (w 0x8f42c288070932 0xcc402879b0ff2 0x922011c1c90312 0x441d387fb0826)) (q (w 0x160c3fc823d053e 0xcc40280230ffa 0x62c1db40358eee 0x1cb44c887f48073) (w 0x1bec3bb809708be 0x1fe401187fd07c6 0x1fdc11e88070ac2 0x2660198805006a)))))))) (q (q (q (q (q (q (w 0x1ddc5c6840706c5 0x1bec3a987f511d6 0x1fec22683150e5a 0x201c2b085a10132) (w 0x1ff42c187f9047a 0x1fdc01988050046 0xb741b94099806a 0x114203803f062e)) (q (w 0x1fd447582d10a46 0x1bec3bb844f0e5a 0x15843fc80230ffa 0xd43fb823d100e) (w 0x4a63fd8033100a 0x4de4a5842f0375 0x1e620a8c039104d 0xd43fb81290072))) (q (q (w 0x1bea01cc033100a 0xf8c3cc8319012e 0x264a0c4c033100a 0x4ac08d83c713d2) (w 0x54c28082c50af6 0x73c50883030a5a 0x28a401c87f5071a 0x1c1c38288cd0d2a)) (q (w 0x200c0e383330dfe 0xf8c2b087fd0fe2 0x20143cc87f902a2 0x110c09b88070066) (w 0x8c3cd80991012 0x1fdc09481890e62 0x2b341994039806a 0x201c2b0879902a2)))) (q (q (q (w 0x4a401c87f9047a 0x1fdc01988050046 0x2aa41994039806a 0x1fe41d287fd0b06) (w 0xe411e88070ac2 0x26601988050046 0x148c168803f062d 0xb74413828b0df6)) (q (w 0x1fe4011879b0132 0xd43fb83e30072 0xcf42df40358252 0x14201cc41708e2) (w 0x3b407488eb0096 0xfe227847501c6 0x1fdc1bf872d0fe9 0x8c3fe84070826))) (q (q (w 0x201411e88070ac2 0xe24401404b8066 0xfc0e3800280a3 0x8c025847100a2) (w 0xfe2278033100a 0xfc364897d0665 0x8c11e88070ac2 0x1ddc3fc8033100a)) (q (w 0x12e32c8110807f 0x47c0c8851915e9 0x87415682af08ce 0x1e6c14486050e56) (w 0x1fbc3fd819b0046 0x14601f803512e2 0x1bf402881851011 0xf8c3fc88270b1e))))) (q (q (q (q (w 0x201c2b087fd0b06 0x1fbc01f87fb0336 0x8c0e38803006a 0x71c1108033100a) (w 0x14601988050046 0x81a02ec20900b9 0xcc4028023038e 0xd416a87ee8047)) (q (w 0x1fdc028803f0ff6 0x13b40e240238046 0x14ac0c380268067 0xa8438940278a4a) (w 0xfe1148022806b 0x21ba028c33f13ad 0x3c02b4099882a 0x592007c18d0196))) (q (q (w 0x15e0a282110142 0x8a050c5850b1d 0x9944f34111804a 0x27dc29f89ce8237) (w 0x1b1c48b8567048a 0x2162094c41308f6 0x44437412b94c2 0x104c1de413790fe)) (q (w 0xe9c2268b6282a3 0x6443541538826 0x9ec4c841658012 0x21ac4a7866d07ce) (w 0x22542c1844f0006 0x2a401180250082 0x22b40028327006a 0x222442c812b0046)))) (q (q (q (w 0x4ac19088ac8083 0x5a418f40a98082 0x22c43d8165089e 0x1da40718889115a) (w 0x14062416981f6 0x104054816910d6 0x21aa020c8590256 0x1da413080e916ca)) (q (w 0x2a60228abb0166 0x1d141bc85290641 0x1da436280ed08e2 0x104c5c585e11342) (w 0xf9c43583a71182 0x1614457819d0152 0x22b443d8165089e 0x10444488590256))) (q (q (w 0x2a618e80228083 0x672020c78d0082 0x21ec14f886b0e4a 0x4ac45688590082) (w 0x16142c188748083 0x220414f8870818b 0x21d414f886482cb 0x16141d38b8a82d3)) (q (w 0x6a406c8266830b 0x2b5c2d484750072 0x1bf446f85a108a6 0xbf40c68707123e) (w 0x158c2c786ff119a 0x58206cc4130b02 0xa044aa418784a6 0x106c3ae418984fe)))))) (q (q (q (q (q (w 0xaec43a418b8826 0x6460f78872831b 0x8a0d4c6030a35 0x194a0ddc0250226) (w 0x6f403d41c589f2 0xdb41cf41bd8932 0x71c0de8078838f 0x1e6236849900f6)) (q (w 0x6ee2b7824d0375 0x8c0dd8be50225 0x1e439941bb804a 0xb5c27481950e6e) (w 0x1284162801d0042 0x15bc40e81330562 0x12143e98a61101e 0x34a00ec4990d76))) (q (q (w 0x7d400e81c5069a 0x281424280190c22 0x12642b78a57003e 0x204c002846d004a) (w 0x215c196401d8376 0x1424c81a9064a 0x2a1203cca050c12 0x1e40a3851305e6)) (q (w 0xac02b40799346 0x45c111402b800a 0xc9419781c502e2 0x180c012821b0352) (w 0x126403d802b00f2 0x15e2b78a050c12 0x15bc43c83250231 0x83425f40798932)))) (q (q (q (w 0xb5c0e2816d0e02 0x126403d80250ade 0xac50286030c12 0x145308079057a) (w 0x15c50286090c06 0x10f414d401d803a 0xc9419785130a96 0x1424c811905b6)) (q (w 0x2814301860d0c12 0xbcc1b280d68057 0x211c25d88870c92 0x286c3b080690056) (w 0x7c03c887305b6 0x163447482f714ae 0x1401280230932 0x223c2d08609132e))) (q (q (w 0x281447286030c1a 0x84c40a402b8526 0x9401183ef0fbe 0x7600e89970056) (w 0x72012c01910e5 0x71a00ec56f0c26 0x12dc4aa402b8696 0x1e61438ac880af)) (q (w 0x2d202ec60300b9 0xd9a03dc0b3007a 0x159c46d40b58ace 0x6da08bc0190022) (w 0x218a08cc40b0b46 0x28e423b4025804a 0xcda099c0e30206 0x644094007800e))))) (q (q (w 0x2bfc3a241719022 0xb7c46583588353 0x17b423a41b78896 0x6f60e78aea8377) (w 0x161c2f088df0179 0xe9c20983b8817b 0x59e1688166838b 0x12720e3c43b1719)) (q (w 0x27b44f24195832a 0x2be27580ae8393 0x42a0e7c38b0621 0x3644b0410b8a92) (w 0x152435740d98826 0x1441c2830883df 0x81e12c802280a3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,66527433515093),(2,163),(3,119860929085644),(4,139102516093015),(7,1207024627612819469),(8,138546787311701),(9,9150346227178059522133),(10,4686035998006323879967),(11,1843241),(12,16979255381),(13,126457259958377),(14,2040039),(15,16711843924),(17,1474612),(18,139103255036000),(19,500914421684389411279827512961182669799440),(21,1076483470271250573),(22,114852565098911131306205244),(25,111225787599515054718165033),(26,1482838),(28,940940819941250617650820399181),(31,869298643609600052),(32,12952928328),(37,517249969179152948364710814578203429290028),(40,63144982739655388049826794014629240840),(41,35667591746645609616678932),(42,139654620700759),(43,778599036777980492004645857114345326908008315409553260585),(46,77078208348268415176409245),(47,1657383493724545097),(49,123708816728197),(50,1144041314113142950),(51,14093884489946221633567),(52,106113677393948),(55,136352864993385),(59,7674773364157073948808),(60,127006546477231),(61,972865490375549041),(64,2854842510814631476327911852110778126868750498),(66,66498963638431448975966341),(68,67),(72,869292596161462434),(76,9298113844446847803421),(77,1022615853111144878014089322566),(79,111225344864155832655675433),(80,1693419988130267223),(82,257520848090864494397089906696),(84,52),(87,54504919637412299927881258994663759942),(88,8080543201828881580189),(90,38388006967742993730805780),(91,17181909217),(92,314473344264683521396938883159),(93,8053768276),(94,1022576860456655824562393112658),(95,14966800539),(97,2576145827361938038853907807453232),(98,15436030071),(99,124826276857168573095288894),(103,1148549312122781895),(105,77078024029469556333707426),(106,1335399),(108,314474553374930040517063884831),(109,1148554810553467073),(110,136352931848312),(111,15973802153),(112,34156213156237184156049425),(114,12544348966810663952413),(123,59243416400319521383055493),(128,9408956494009484279928),(132,106389641527147773230243913),(133,1130524467044843668),(134,9372085527155850346583),(135,140204444647617),(136,1892404),(137,11274821685),(138,940937193163764750515459170377),(139,1531277205459083284),(140,37783211944483109334548540),(141,7748766872050815147554488925798470),(143,1135011022027219100),(144,9298172441826518442117),(145,12986944727637813633041),(146,136347294294101),(148,37782510914157413711216669),(149,16711024712),(152,954868682239836224),(153,871570241069056799108529635420),(154,1148524020469465248),(155,16913170556),(157,140204713124021),(158,1324083581899038726),(159,1153027618821652637),(161,12986944727638283100177),(164,126455515512999),(167,8486403079601895841820),(168,102763306875732796031778836),(169,4686035998007800537120),(171,2353039319605706712966174352154692),(172,16040902799),(176,12617949353),(177,972870438983204997),(178,1144038014638342265),(179,8486475168537384124549),(180,1035951623581409382),(181,136903760986196),(183,9335174003719268466836),(184,139102449565760),(185,1099008065612054692),(186,9002984002601856082053),(187,864795044384989340),(188,14020097521899533074492),(190,4685981958111276752969),(191,102266259734690),(192,8486403099393105141824),(193,136349979156600),(194,36573585126071832366276637),(195,106115020169378),(196,2576128490155799620174094440693791),(197,954848891298914397),(198,139103656943718),(200,139103254290528),(202,107764019208325),(203,314474553264173006633797427231),(204,1376296),(205,16980385985),(206,132),(207,16913375373),(208,139653480513705),(209,9445881522747927412910),(210,111225344864159682557190192),(211,279807698175895012607363776544),(212,900799097828286545),(214,1153061709319626945),(215,1148520720860758178),(216,9298194951023394496617),(217,9371918877475621544062),(218,17046642807),(219,3837359664329499680776),(221,38387453493361539474243616),(222,792320012706673068033370742801),(224,539068416266718458408634578121970246172713),(225,13023964331421091987516),(226,102763306875732796166021188),(227,9335025395928023670917),(228,314474553079777631738687881296),(231,12986944727637813354513),(233,12147925078),(241,127006546403464),(243,37782326446705681499455508),(244,77078356151939224357576866),(245,500916748117353100495127143215725992837186),(247,138004548583588),(250,17114652847),(252,12987070831176427577376),(253,1711436585126035516),(254,9445881522747256512685),(255,4482939943200919493154118489407621),(256,66498779238544706290983045),(257,9482747976646218530880),(258,314474553374993101358885568606),(259,106115557072948),(260,9445602249538553487505),(261,9335169516063364726904),(271,99136086636478846428848196),(274,1008927826593300624),(275,37783433305411993446514748),(277,34155954870289455863037983),(279,9335169515514951745656),(280,14905446626656480772125),(282,14020088509750529450013),(283,517249969260299925194123394567616422330397),(287,8302007723402242588808),(288,15238051027666000920663),(291,14020088508101261893661),(292,35666890761360860284198943),(293,1035946675846848648),(296,279808000370424893023302664236),(297,869298644079419554),(298,139104865648760),(299,954868682239672373),(301,38387564205347329960124424),(302,436896997912944672),(303,311994441502579288907440308268),(308,869289845570257029),(309,124826276857169123925016614),(311,4685981958111478079561),(312,990895282651799685),(316,4685909879623765975069),(321,58337718213841622091759749),(325,116011966939273),(326,1126026914731540658),(327,309521584181288440345229762577),(328,7121298999746992775313),(330,136903425425472),(331,7261734054629726861080875672330310),(332,972894628239089800),(334,34155954870293305093595168),(335,123703179010133),(336,1482885),(337,7859051647112414560389),(338,15237582618668124790857),(339,14295834787),(345,7859051652060552429701),(346,2804229396311381688324),(347,119998505701174801838186500),(348,1135030266232430748),(351,115457101809206639528173615),(352,14161297540),(353,12987079838376689000521),(356,262470492369558262365773406226),(357,1459208065542299652),(358,990910679572619397),(368,108203214796074095909396553),(376,1148544913740783817),(377,13826064583),(378,15436726471),(380,140204712779969),(381,1540300899468664919),(389,9445602263832808669344),(391,314473344264683517546634403869),(393,1148548761762906278),(405,14020088513049064284205),(408,111225344855152482161532945),(410,3991987215448883082576913226881419789734461484),(412,115457101809206640601972815),(413,13872514559911377379401),(417,109959283810334),(419,1117016416874659904),(423,32702493085679603648086193128502408789881203933228),(425,14093884498193834369086),(427,284382461052190235422374056398614524187300198628147244),(429,14161526950),(430,1035938428368363656),(431,8117540287060575944836),(432,15237582624165011775561),(434,1135030266232471759),(446,462804790492092631454458246583918480490502),(480,287231408959917638049996210196),(493,1008876141962584151),(501,1843368),(506,14020088513050473570349),(507,292183169190877664491052720145),(512,14020088513050138124341),(513,14020088505352482988085),(516,12987079847173117173777),(533,1148557006153965730),(534,1540287703718486101),(557,15385147560759206117436),(558,309519165997544756919495245870),(564,9408852893622512984224),(567,15385147574503101579341),(569,1008916279036002400),(574,287231409033736142291944996884),(580,1540287703718486089),(586,136904230830152),(590,129755526832261),(593,15839297700),(596,130857387319462),(602,33249297426088229769625638),(604,279807698175895011507852148768),(623,99136086609449551411879953),(633,106115691282594),(636,138554371571884),(643,279805582297442758076450619465),(645,9408965508355497230498),(651,1148544910116569250),(657,120960574890117),(663,309520979644560129890420490272),(678,127004935749768),(681,14020097521897922011165),(687,2576175540341175249066434193170492),(696,1860043277261791305),(724,14093884494344268259387),(745,14093884494344268242975),(746,633902378470284644474674446456),(752,3383639),(759,9445872482560639352992),(781,1787965337157812228),(789,7084252354570109820981),(791,16643981364),(793,3547409),(796,96718234826099057001496593),(797,3547421),(800,11990861078954968186946),(801,309519165997544756919897989124),(802,140204712665248),(803,7121280974902451781768),(805,9298041808846465335429),(806,3350823),(808,1751958533056086060),(810,1783483730447679532),(812,1842030525603495980),(814,12987079838376689066064),(816,12987070831177568526368),(818,954832946366963796),(820,869296994006646920),(821,14056855885013754445856),(824,15385147558010427047996),(831,3547457),(835,9408979015304142626978),(837,14942340130748496445506),(840,314470925933311835585707646984),(841,3481929),(842,3514697),(843,15237506058024617959494),(852,17181909205),(853,17114833145),(861,12885983296),(862,106390158108042179981795401),(874,3383655),(876,3481959),(880,1013427027099844741),(882,314473646385412919117069566022),(884,3121521),(885,111225344855152481960271920),(891,15033466976),(901,9664757776),(904,105564391260213),(905,1081430),(917,1148541612990939293),(918,4464634540025644245065),(922,139654017433777),(965,140204712902849),(970,14094852773213029253207),(976,7707850503867137802206320746463292),(978,1117012568181407864),(991,38388007003775089955758153),(994,136354877857879),(1005,314473646569853338256736239648),(1030,92368708640808),(1042,29319919496391666742583325),(1052,972888031303368836),(1054,12148048020),(1055,1098977826223325317),(1059,15973802159),(1091,869298643609600157),(1097,9445602257235269124253),(1103,1139516821281816738),(1107,77378373754332164943773841),(1116,12618036868861838114889),(1126,3416445),(1127,3121505),(1131,8117549265122437005452),(1135,3383679),(1139,119305065365576),(1151,2892119),(1152,314474553264276597673174990880),(1153,869296994543485073),(1154,36573474423088291454156820),(1157,1540298700445433943),(1158,124259109470341),(1159,119303454752840),(1160,111225640025578959729721392),(1161,1157494381789249600),(1163,3416405),(1167,3514721),(1188,139104663568468),(1194,262470492037476332793191841836),(1196,1873550777474744352),(1199,134153036538004),(1201,16644079736),(1202,119305065381960),(1203,299617157098894243277373513760),(1206,3514709),(1210,88517129191488),(1211,88521222914112),(1216,972894628238917765),(1218,1148557008301629628),(1219,1153060605781213341),(1227,2040024),(1228,1589835545956769874),(1230,972865490979455109),(1232,35666890770370808653692960),(1237,3449161),(1238,257520848090832965900827885576),(1239,257520848017045989606123896840),(1240,257520848090832965900962103304),(1246,227055460081734),(1247,262470492258846274375257702404),(1256,37783433305411991298629661),(1258,7707952018577025806112528507043900),(1260,12618144956902162448454),(1266,14093884498193834369118),(1267,14093884496544566927454),(1273,3514711),(1275,12544222866021097578525),(1278,309520072655047512638869700640),(1287,1148555905367113890),(1288,111225344864159680946511889),(1293,4612235505416387600413),(1294,99136086640987943144570948),(1295,1040441476293132328),(1298,14020088509750529646652),(1300,3481969),(1302,279807093712985204193264795680),(1308,900799097895395409),(1315,77380661294719091952861344),(1318,972894631460675720),(1323,2040021),(1327,108203214782563847118676038),(1328,2040009),(1330,16712106185),(1331,17181909193),(1333,1134992874514653270),(1334,108205022599511867673821254),(1340,38388006841633956014825492),(1344,2576175540341064627155384631164976),(1346,15503769766),(1347,16443228326),(1357,1540287703248683081),(1358,123314603042287727034376258),(1360,17046446175),(1367,2040033),(1368,16711950529),(1373,972888031169323141),(1377,9150454357554480742416),(1378,85771571437601),(1386,140200686010534),(1387,4686036011203080994878),(1396,115457101755155197662339103),(1409,76171477229694629965070496),(1412,14020088509750529458235),(1433,2292179711696774801765023678332960),(1441,12986944724889504325663),(1443,12987016787982040137801),(1449,1121465033202311254),(1450,140204444418241),(1453,14093884498192559169598),(1464,139104932790465),(1468,2535593389368158013301776670228512),(1472,14295670917),(1473,972870438983278725),(1476,12987016787982039638033),(1481,1148557009039925461),(1483,1022438075987951764),(1507,12986944728737324982289),(1509,106114818891945),(1510,15839035461),(1519,17114800321),(1520,16040657095),(1522,15503786153),(1524,990909030104334484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8a04ac0950045 0x7b4011421b8ae6 0x8760f9827283db 0x8a110c1f304d9) (w 0x229c011412d825a 0x47e0f9811e8447 0x8a114c95f0045 0x20f4011416f82de)) (q (w 0x9361508022847b 0x8a0bbc1f302ed 0x584011425384a6 0x4360f9810c82c3) (w 0x8a0f9cb810045 0x20fc011413b8276 0xd601a802284b3 0x8a0e9c1d30045))) (q (q (w 0x8e1f587b1030e 0x21d4427804f03c5 0xfac43d84c509a2 0xfb40908712830f) (w 0x11640c4412187d6 0x27941a9878308c2 0x10c097854d10ea 0x48442781150e26)) (q (w 0xfac416887707ea 0x66c09b81650b42 0x237c37f88cd122e 0x8c0c3858f0dfa) (w 0x21ec4308563036a 0x47c040821c8243 0x11a4144830b055e 0x8c09086050e56)))) (q (q (q (w 0xfac083819b0f62 0x25c0b183ea8047 0xa4c4ba802307c6 0x21f2040c71310e6) (w 0x20643980811562 0x1c208fc5810409 0x67c0b940718c66 0x154a090c029079a)) (q (w 0x420b1c41b0cd6 0x12440640118032 0x24120b2c0b30033 0xe9c23e830105fe) (w 0x5ce00884130006 0x3b43858b830e5d 0x113c07d81651342 0x53c5f2875082cb))) (q (q (w 0x442098184829f 0x16140b2814e830b 0x5cc041818507e6 0x441d3844f0826) (w 0xbdc1da829f024a 0x1f7a0a7c00309ae 0xa7c17b814f08e6 0x53e00184cb09ae)) (q (w 0x225a0b2c1f7044d 0x11c20b9c2f717ca 0x245c36281c50602 0xe9c45c86b10bc2) (w 0x4c0088413024a 0x3a009c1731142 0x1cc30d81190c5a 0x73417282c91666))))) (q (q (q (q (w 0x1d1c01884df01da 0x1dac07d807b0166 0x20940468087038a 0x44431989171356) (w 0x1b4436386c90106 0x141c238847d112e 0xe9c456806f0712 0x104c42088a1024a)) (q (w 0xed423683f30022 0x113c00987e905ee 0x225c0d083ea801f 0x22b445a845f02fa) (w 0x222c3e382f70e56 0x2f941f54013801e 0x178417b88b9112e 0x222c1d380e50d4a))) (q (q (w 0x44009876b001e 0x22d41448a4680df 0x2754037844308be 0x394122896d0e32) (w 0xe9c009876b083e 0x41c3e381250022 0x53c317800f1116 0x7cc389400f90fa)) (q (w 0x76408182a88027 0x2ce040881280df 0x40c23d838b0e79 0x2abc43e412581c6) (w 0x5ce3558880829f 0x21f40c2ca61109d 0x6264cb887c830f 0x1aac17081eb1101)))) (q (q (q (w 0x27dc1fd85390a86 0x245c36a8a29019a 0x1b2c43f82c70c76 0xf0436886c70d8a) (w 0xe24263847b0252 0x15ac00e8875105a 0x22c11c80f3082a 0x3bc4ac40cd90f6)) (q (w 0x3dc162878308b6 0x104c0248713025e 0x3cc047871281e7 0x5ac066875f0476) (w 0xe24409887d0312 0x53c439818710f6 0x237c574817281e7 0x1e0c077847b0d8a))) (q (q (w 0x53c43983891026 0x7443a818710f6 0x3ce079887f10fa 0xcbc194839f00ed) (w 0x3e4047805911ae 0x101c07cc71301ef 0x124066875f01e6 0xbdc409814f10e6)) (q (w 0x21f40c4816b030e 0x1b1c5e686708093 0x8ec4fe812309d2 0x4bc1c580f50ad6) (w 0x2a8407040cd8826 0x131c355888109fa 0x1c4c066887f10f6 0x6240b5801d10ea)))))) (q (q (q (q (q (w 0x12439e881310fa 0x1260a78873030e 0x86c0e982590e25 0x8a2024c87d0092) (w 0x1ec410d825303a6 0x4cc3048a6a819b 0x6fc15482ab01f6 0x9ac36286e7034a)) (q (w 0x43c4408aa109fa 0x53c4398139041e 0x213c024887b098e 0x38643e801d10ea) (w 0xa0c10881f10cd1 0x1ec4389804301c2 0x386024887d14ca 0x10c0f8820d0c8d))) (q (q (w 0x1d7c074816281e7 0x221c4408aa110fe 0x3cc5e5810f113e 0xe2407087130f06) (w 0x1ec4532884f10f6 0x124066814f10e6 0x12643e856f10fa 0x9f40e580c30309)) (q (w 0x1f7426484531026 0x7443a84fd0092 0x3360a7887310fa 0x25941c581cd034d) (w 0x3340818b710e7a 0x114c43d84c909fa 0x21cc43e801d10ea 0x38c02487dd029e)))) (q (q (q (w 0x21f40558b70819b 0x2204388813a8157 0x334055804910fa 0x32c1be40ab90fe) (w 0x233411b82e700e6 0x13fc4d78633122e 0xec36886c70a02 0x259423d84b9145a)) (q (w 0x7341c784c90ace 0x62c43d8b5500e7 0x1aa43af873d10c2 0x20b407d81030c06) (w 0x53c439801d10ea 0x21f407180490fba 0xd402480ab0e22 0x58c1c7887a8197))) (q (q (w 0x3ec081875f0e7a 0x38c02481131026 0x32c55088810156 0x1e0c01a814f10e6) (w 0x32e02481128157 0x21f40a78b5310e5 0xd60658034819b 0x204c05581d302dd)) (q (w 0x8a2065c87d006a 0x38643e81d30436 0x13f42e186e90a55 0x1cc06d88810b42) (w 0x1cf426480f1071e 0xabc111887b037e 0x1aa44308567050e 0x21cc00e8875105a))))) (q (q (q (q (w 0x2ac02487dd029e 0x21fc066887d0436 0x1ec401f822d0196 0x1ce01a881301c2) (w 0x1c3c46f8aa113c9 0x3340a788730b86 0x2204065887f0b42 0x33643e801d10ea)) (q (w 0x3342b3801310c1 0x8b4039860310f6 0x21f4065887f01c2 0x6ea009c0351026) (w 0x2a8444080e909fa 0x21d413a82890f06 0x2b140d34073803a 0x6fc0ec8aa10712))) (q (q (w 0x2dc415785ef12ca 0xd440980ab0c12 0x178c02487dd0992 0x21d427e814f10e6) (w 0x79a065c87d003a 0x2984427809f029a 0x9142a987171452 0x21d427e80cb10fe)) (q (w 0x30402487dd003a 0x2ec20a80730116 0x21cc01a88130026 0x2202009c87d029e) (w 0xd4409801317be 0x722009c87b10fa 0x298442783891542 0x21f400e88750bc6)))) (q (q (q (w 0x53c439841310f6 0x1d7c02e88810176 0x2ac01a88130026 0x1ce43e87b10092) (w 0x259455082750185 0x261c5b882ad037e 0x1cc43f860904c6 0x1ec402e888109fa)) (q (w 0x204c055814f10e6 0x1324009875f006a 0x21d402487dd10f6 0x2932009c87d003a) (w 0xd6153828b07ce 0xc6c1a48369000d 0xf9c167857b093e 0xa9c14583b10aae))) (q (q (w 0x5d40ce4007806a 0x1e2bd83e7000e 0xd62f088df0f29 0x12622684fd1201) (w 0x178436a8a5f07a5 0x17622584ff05d2 0x237c2f0844d0f29 0x27e22985d280e7)) (q (w 0x2ae42d848910f9 0x176a05dc0c7112d 0x3062d581a302ee 0x662061c0df0331) (w 0x168c01640c782c2 0x62c04c876c805b 0x12f406784be8133 0x3361c781428197))))))) (q (q (q (q (q (q (w 0x21f445a817d112d 0x36e2c68012819f 0xcc206fc12d0331 0x57c0cc40e1871a) (w 0x35606a87b881e3 0x1e02079ca390351 0xa07ac863089e 0x2540ce410f898a)) (q (w 0x214401d8690812b 0x66439f81bf14ce 0x4fc10488931112 0x2dc4418761111e) (w 0x2f7c00e80d500d2 0x44e5508506816f 0x168422681650169 0x7405481131136))) (q (q (w 0xe242098bdf074e 0x22e447f865c8247 0x1134104889501e6 0x7406a81231162) (w 0x2dc2098bdf074e 0x82407981c88247 0x4ac429885f089a 0x2f7c00e80d50246)) (q (w 0x1da206ac0b70826 0x1d8c3ad876f04de 0x3ec06a40f3803a 0x299c05b8bdf01e6) (w 0x1da42c58048816f 0x1a43b180990ede 0x16e41da80e301f6 0xe3c03d87268093)))) (q (q (q (w 0x3cc0e4808307e2 0x1da4209844d016a 0x18343b187610ede 0x745ef80b70092) (w 0x1a2416581c480d3 0x1c7c1c38001122e 0x1b944f381c905da 0x104c1d3856b04de)) (q (w 0x2d4046844d0b42 0x214c1f8807a8003 0x741c783890e82 0x2344cc865c811b) (w 0x113405a80830002 0x104c1d380890b12 0x20e1f881b28003 0x80c041811310bd))) (q (q (w 0xe9c05482930002 0x745ef80b70092 0x12a000c41300d2 0xcac16182bf0b52) (w 0x11bc36287230b86 0x1ac42f089f3119a 0x16242d0844d13b2 0x22c444a889d05c6)) (q (w 0x22420980010256 0xe9c054856b003a 0xf6c0be400197be 0x1834444801d1106) (w 0x1834000888f092a 0x29e2000cbdf016e 0x2a404583a7048a 0x2ac444740498002))))) (q (q (q (q (w 0x22c2024cbdf0092 0x2f7c4b687190aa6 0xe9c054800113ee 0x131c1ab404b8092) (w 0x91c11a8a6110be 0x1c642a9889b0096 0x27dc352896d0daa 0x4122841f0092)) (q (w 0x2a42b5801d0112 0x16340098bdf074e 0x1fc1b7806a8003 0x40c0b681df04d2) (w 0x44009403d807a 0x295c00f858d0002 0x12622680128003 0x12e122841b03f5))) (q (q (w 0x225a034c15b0331 0x1e82035c4c709a2 0x5ec058407f85b2 0xb62b3802c8107) (w 0x42046ca1b0021 0x3fc10440998cc2 0x2460f680908163 0x97a05ac56702a1)) (q (w 0x158408f40b789b6 0x3ce02c81fe81ab 0x172052c44b0149 0x3ac0de405d8b16) (w 0x4562b381148227 0x4208fc537052d 0x161c08d412382a6 0x2e626280b88237)))) (q (q (q (w 0x662094c1db0331 0x49c0cc412b83ba 0x4b60ea8198824f 0x662099c1e10331) (w 0x1340cc413b83ae 0x13e0278198809b 0x662021c0430331 0x5140cc413f8282)) (q (w 0x4be09781988283 0x662023c0470331 0x5740cc414382aa 0x5260a58148828b) (w 0x12fa0a5c14b03c9 0x15ec253414d8282 0x54610a8820829f 0x1a20a9c04f0289))) (q (q (w 0x440b4155809e 0x104c201415b803a 0x4bc169864a82bb 0x5861f3816682bf) (w 0x5320b1c14115a9 0x13a4070414d85e6 0x74427586ea82cb 0x194435f865b0842)) (q (w 0x10c37041678cb2 0x2a145f0884682d7 0x5041204147828e 0x91401b816682db) (w 0x5e42df803900a2 0x8542b2845d12aa 0x16841fa84d1042e 0x2840b686fc806f)))))) (q (q (q (q (q (w 0x85c2b284d10073 0x1264032405188be 0x5ac0ce4147828e 0x14450f814682cf) (w 0x1e12028c2170bc6 0x1e0401c8aa102ce 0x1441a187790006 0x178c2b28215042e)) (q (w 0xadc17d80368073 0xa0413f83f50caa 0xd8434a891f1452 0x168456b88cd0bc2) (w 0x1bfc37e87070e0a 0x284001889908be 0x6343c388531122 0x16042b280390036))) (q (q (w 0x2442640378112 0x13f406a817d10ba 0x1bf201cc10f098a 0x1dfc17180a10d2e) (w 0x13f42b2803908be 0x50a01bc037098a 0x8540594039824e 0x2ce10b80a880a3)) (q (w 0x35624c812f1219 0x6720a3c1611071 0x147420041619302 0x12cc25a83030a7a) (w 0x1a43258139058a 0xb8c2c5812f049a 0x1b6434986b1119a 0x6742638a9b0d6a)))) (q (q (q (w 0x220c05680a71112 0x21440008815003a 0x218c1d38011004a 0x96530899707d2) (w 0x440a82130151 0xf6c2b84025804a 0x15842c2858f0dfa 0x944458191111a)) (q (w 0x243c0278146814f 0x12ac3da80a710a2 0x94445800310c6 0x9444580a9042e) (w 0x37e06f823c814f 0x29c0a3c4c51111 0x1a2053c0251116 0x220c0a086f7025e))) (q (q (w 0x10c0ce4069814e 0x442034c06902d7 0x944458069042e 0x37a034c0a71106) (w 0x222c10c8095812a 0x222c40a8215004a 0x16c01e40a7804a 0x4a40218038807b)) (q (w 0x15642ad80d3033a 0xe60b181410a9e 0x58c0a085110951 0x1ed410b80398072) (w 0x1a444780251116 0x110c39640df8152 0xcec444416f8626 0x5bc27d86970dfa))))) (q (q (q (q (w 0xa24003885105c6 0x64444685610b0a 0x37c4418069111e 0x94445800310c6) (w 0x9444581470272 0x222a034c0df1106 0x37c4418025028e 0xc0038862828f)) (q (w 0x944458851028e 0x12cc2a18a9a828f 0xcec37e85e10daa 0x1a40c8888d0b0a) (w 0xb8c012888b0996 0x222406f8883028e 0x5045424025814e 0xfc09f809080d3))) (q (q (w 0x1c0d8403f840e 0x29e0cd88108123 0x1d201fc03f018d 0x24440df807d0056) (w 0x2152015c4fb02b2 0x94439405f80be 0x1f610a809480eb 0x203c40b84cb0261)) (q (w 0x8541a3407d80fa 0x37e17584ae818f 0x267201fc005007d 0x3a423d414781f6) (w 0x1e0c0a3875f082a 0x247c03e816b033a 0x3142b2858f0e0e 0xc427887b0712)))) (q (q (q (w 0x6c00188730036 0x26f2001c58d07e6 0x1bf442682e301ea 0x219443084cb0b1e) (w 0x15940628003109a 0x4b4507809a8007 0x41c14482af0252 0x132c1718605000a)) (q (w 0x8c14f884d0046 0x2134265858f0dfa 0xc0118169053e 0xfc062807d0aca) (w 0x2aec0ce400380fa 0x128c09786ba807f 0x116c0fd82c509d2 0xf5a03ec413119a))) (q (q (w 0x113c04dc3a70d62 0x7dc08b40f58ef2 0x3d448b807d020f 0x5c44098815026e) (w 0x3142c68215068e 0x2d203ec09504ae 0x104c48b88cd144a 0x4b40dc8144812b)) (q (w 0x16ac21581a30be6 0x37a05ac0050bfe 0x190c29e82b509fe 0xb40fd85c309d6) (w 0x37e466841308b6 0x57a07ac1330521 0x3c208bc2d306ba 0x672026c133009a)))))))) (q (q (q (q (q (q (q (w 0x2d602780b5022e 0x4c2001c00300fa 0x854407881d09a2 0x5140c7851680fb) (w 0x140a0804f02aa 0xfda03ec00300fa 0xe208bc44f074e 0x5040654039800a)) (q (w 0x1f400181630ab2 0x11c0948144825b 0x12a4288819d01a6 0x58c543835b0ab2) (w 0x1409682890282 0xa03ec07d0006 0x2e2203ec07d0222 0x126406540d3889e))) (q (q (w 0xe6c03b40cb8282 0x1f6059807c8223 0x2c22059c2891041 0x4bc159412d8466) (w 0x11c09780f0828b 0x3c604b819c808f 0x25520a3c23b0c55 0x556229809f0672)) (q (w 0x566035800710b5 0x57e40a84131041 0x58e457841310d5 0x5be44c841310c9) (w 0x3420b9c0830f49 0x80402c824f017e 0x17e204ec09d01fe 0x2fe27d82c50216)))) (q (q (q (w 0x14449812909e5 0x128c0ca84f881a3 0x140bf4047808e 0x42e0028a0e81ff) (w 0x240a094c0051125 0x141604175800a 0x5e6002850a82ef 0x1a1a0bdc00509e5)) (q (w 0x140f4417d800a 0x616002835e82ff 0x6ba058c0050161 0x144c0a64005800a) (w 0x12640a08065097a 0x102c20b805680cb 0x8ba02bc5a1089a 0x53644b817f035a))) (q (q (w 0x225c23c816d0d89 0xe2445a826f089a 0x5fe42d887d115a 0x17fc3c7822b0299) (w 0x22cc4a4825502fe 0x22b442d887d0022 0x110c024820a829b 0xadc00589628093)) (q (w 0xbec3c785d30382 0x228442088b500aa 0x237c2f0885b115a 0xbe40be85d482ff) (w 0x1b2c514817f0bfe 0xa7423c88970d8a 0x207c12e814d0092 0xe2443e88b304aa))))) (q (q (q (q (w 0x258a024c8ad10b6 0x1d1c131843b04e2 0x1e3c07480ed0ed6 0x22cc12a881f0092) (w 0x1264598255000e 0x106c2a988cf168d 0x21b406a8962829b 0x16841378227112e)) (q (w 0x216c1c4887d089a 0x113c3c740d5915a 0x13fc320417d90fa 0x2be296852b015e) (w 0x3dc049817717d1 0x1dac057806d0e8e 0xc420384170836 0x87c1838471058a))) (q (q (w 0x17843498a290d8a 0xa7417180ab0d6a 0x2284420889702b2 0x216c1c4846d0232) (w 0xed42b4887d115a 0x178448585c28063 0x2d1c36386c5119a 0x22d401c803080db)) (q (w 0x14dc036403181aa 0xc44368413044e 0x207c42d838902fa 0x21f445680490ad2) (w 0x33402687468063 0x2540f386c7023a 0x21b420985690116 0x2c43a3404d800e)))) (q (q (q (w 0x11b402a860f022e 0x2563c7887d10da 0x1dac04a80390169 0x1c4368413009a) (w 0x16e440f88ad0062 0xf9c14c40318092 0x2562978b78809b 0xce1fa86e90065)) (q (w 0x141436288df02a9 0x6fc3a38a810812 0x3ec09480b10f1e 0x464019876b082e) (w 0x11342d0814d00da 0x210445a80550c1e 0x21f42b485b91142 0x216c26a838908da))) (q (q (w 0x70c2384033915a 0x69a036c38900da 0x73407689ad017e 0x258c07b87470076) (w 0x24c26a83890512 0x106c3b5841310da 0x11b4227806d080e 0x21f42b488ad10b6)) (q (w 0x26b2019c0330f1e 0xec07681b7137e 0x258c005809d0e8e 0x135445088410066) (w 0x105c20383890232 0x106c3b5841310da 0x216c3c7844f00da 0xce43e8569115a)))))) (q (q (q (q (q (w 0xcc0ce80ad0599 0x1b4203841310da 0x207c42d878f089e 0x22b401880490ad2) (w 0x1542af403390fa 0x37a04ec413116a 0x1ac435a80870db2 0x1f1421684c900a6)) (q (w 0x104c43e8569112e 0x3fc1cd817280a7 0x126417881f500ee 0x2c02c803d00a6) (w 0x38c076874712c6 0x27441280950ed6 0x1c43683a70826 0x21f422782f70ad2))) (q (q (w 0x1140ce400b8f1e 0x207c45680330016 0x26c2005c0310092 0x15a018c2e3099e) (w 0xd8436240338b7a 0x106420684790d16 0xe2422680c90462 0x183c06882ac807b)) (q (w 0x9bc0328896808b 0x21f445a885b115a 0xf428280728093 0x3ec23c876b0d8a) (w 0x207c450884101c6 0xe2443e844d0016 0xd4362405390b6 0x32401e84790a0a)))) (q (q (q (w 0x52a01ac389089a 0xf3c154855b00f2 0x9c4030802102f6 0x1dac04980d712c6) (w 0x21042038053006a 0x2c116881f1142 0x22b413788970092 0x252412a885b116a)) (q (w 0x8643e80111166 0x1b2c1b08a2902fd 0x113401086bd0d8a 0x22d443e88ad0092) (w 0xcc3ed402190b6 0xec076827504b6 0x3ec3a3878f055a 0x90c307876b0162))) (q (q (w 0x16e42d082450466 0x210445684d50042 0x2c116881f1142 0x113402a846d10b6) (w 0x86024887d116a 0x244c12a82f90ba9 0x2c116881f1166 0xa72019c0210bc6)) (q (w 0x3d444b874701da 0x1e3c22782890072 0x8442d822d103e 0x2c01982450ed6) (w 0x1c201ac87d115a 0x69c36880b70356 0x3b406980a50062 0x21f42f1803b0f1e))))) (q (q (q (q (w 0x22b442d84d50712 0x21b41e1828c8063 0x524138800f00f6 0x7c44b1878f0306) (w 0x1bc0ef85b3000a 0x6fc01887471586 0xd40be8289026a 0x8442d822d115a)) (q (w 0x1dac07d82430466 0x207c0058033048a 0x22cc12a80070043 0x101c04980d68063) (w 0x247c04c847710da 0x3b45ad81930e46 0x1d1c13a817b071e 0x183c58180b1055a))) (q (q (w 0x22b4116846d116a 0x16e43c7817d10fa 0xc4122876b01f6 0x1d1a019c81f0016) (w 0xe407a87c5022e 0x13443684130512 0x21f4010822d009e 0x9143b580fb0f1e)) (q (w 0xcc40f800b0062 0x7d424e814a806b 0x1f144b185bf09d2 0xee416281170a6e) (w 0x34c3638917119a 0xe9c2b488ad0e8e 0x10f201cc41310fa 0x9c402c83650222)))) (q (q (q (w 0x1bc0ba808312c6 0xf9c47380dd0072 0xd41448135007e 0x9143b580fb0066) (w 0x11b43c780310b72 0xbdc005822d103e 0x2d0c3c7400b8042 0xe24226816d0d8a)) (q (w 0x216c43e826f112e 0x22d400588ad0426 0x24c0e381848043 0x1dac43688e70876) (w 0x5413c81231166 0x2c43e878f01de 0x5601082f7116a 0x22b442d80cb00d5))) (q (q (w 0x49c02d82a28043 0x2aa018c019012e 0xce2f0887d089e 0x1b1401980cb112d) (w 0x5445683891686 0x21f4005878f10b6 0x56003800b0426 0x104c2b580ef0129)) (q (w 0x1e3c019c0110476 0x2c0be801510da 0x9f405d400b90fa 0x21f400588b5021a) (w 0x840b28b92802b 0x19dc33d8a29002a 0x59c40f885b115a 0x56005888b0f1e))))))) (q (q (q (q (q (q (w 0x7f411081410009 0x22d42fe89850182 0x5431c811304ea 0x8e44568949085e) (w 0x207c3c7876b01ce 0x2c445886d02ce 0xd60cf814e802b 0x28c16c812f0241)) (q (w 0xf8c0b0857b12c6 0x1d1c00a800b1116 0x21b41f18161020a 0x560b5800b1116) (w 0x3f401cc16b02c1 0x222c43683e3002a 0x3c3c740158016 0x225a007c01510b6))) (q (q (w 0x841238403069e 0x22d436a87190196 0x168c2d286a512da 0x2340728a790a7a) (w 0x22b4420808b083e 0x207c11d885b074e 0x21f400a8011001e 0x33c16e80688077)) (q (w 0x1543c7845f032e 0x21f400883a7116a 0x16c4042810a807b 0x13ec2e185f9080e) (w 0x4fc10784b5023e 0x9dc128403f8272 0x384508863909da 0x1407f404981d6)))) (q (q (q (w 0x1243a3812b0276 0x454016803f0286 0x245c46686d91452 0x1ae435886b50cfe) (w 0x4bc44b82e31536 0x441d388410196 0x4043c7887d10b6 0x258c0218063011e)) (q (w 0x1dac07e803d0042 0x3c40f823b0076 0x216c00a856b0022 0x22b4005888b10fa) (w 0x11a007c007000b 0x258c169812f047e 0xfb4027800f04aa 0x5c005888b000a))) (q (q (w 0x295c002c00b1116 0x3e227877e8017 0x207200aca610009 0x4400f40178002) (w 0x86005800501b6 0x1de2016c001101d 0xe9c283844f0002 0xb414a815b0826)) (q (w 0x8400280750026 0x113c3c340018016 0x5bc429806d003a 0x15a42dc8005003a) (w 0x84000823b0016 0xcd2016c01300ea 0x170c09684ed0a7a 0x1ad446686d902ba))))) (q (q (q (q (w 0xb1c263823b0d62 0x11142b4838902ae 0x2a6c20983a70a0e 0x7e044801f074e) (w 0x213400780330efd 0x40058005003e 0xb400980750042 0x5c0024001802a)) (q (w 0x9243c6400f8002 0x1400e88950b16 0x21ec43583a702c6 0x842dc8889001e) (w 0x1455780010016 0x160c688988003 0x422005c2150001 0x344df400f8816))) (q (q (w 0x66c409400d860e 0x56053886e8027 0x7ea009c01310fd 0xe0c20b83030682) (w 0x762298066802f 0x218a00fc01310e5 0x8c4094015802a 0x8e02880008043)) (q (w 0x1c016c0cb00c9 0xb439a81528067 0x1a40a080c306e2 0xb6019800100fa) (w 0x5a40058167102d 0x40118025005a 0x9607d804c8047 0xce09b821502e1)))) (q (q (q (w 0x1a9401dc1070b85 0x233401d403d8e1e 0x104c0008565122e 0x1d7c187887a8077) (w 0x1de4227872c807f 0x401688170aca 0x28c097807e8087 0xe44bb81470d76)) (q (w 0x2334021807507c6 0x60440780a10dfe 0x2c000802d0aca 0x400481510087) (w 0x5143b14047800e 0x34c4b3874101d2 0x42b28787089e 0xb44298895005a))) (q (q (w 0x15942c78707123e 0x1260ce816b0002 0x150c27d8a6d0625 0x1cb454d86970886) (w 0x1bf436a85e105c6 0x13600085650b1e 0x1d6a028c0f301ed 0x14fc099805113a2)) (q (w 0x113c06983d70e72 0x1784026877f10b2 0x163c383891f0dfa 0xa2400081670aca) (w 0x126024819d02d6 0x12c11680450edd 0x7e4275801701c6 0xe2402e8a1d001a)))))) (q (q (q (q (q (w 0x217c45882e3001e 0x28a402f80491136 0x1c144668695123e 0x163c37f86fd0e0e) (w 0x31404485650b1a 0x1d400483b5005a 0x6c000804702ce 0x132006c02d0002)) (q (w 0x1445b885d0166 0xb4062800d0362 0x11c14980010012 0x10ec07c400d800e) (w 0x340058812801f 0x6e0998050802f 0xb640148b970069 0x1cf40e78407025e))) (q (q (w 0x3c40b387830036 0x247c427816b0e26 0x1594040858f0e0e 0x5c43d84c5018a) (w 0x4016800d10ea 0x110c0bc401b8b72 0xac09782d903de 0x13a40928b470062)) (q (w 0xa3c025841b0e7a 0x1c4c0b3801b0ebe 0x213c1c4888102d6 0x1c1c48f86ff119a) (w 0x2042c787051452 0x21ec26280c50aca 0xb40068875002e 0x110c4b3401b8002)))) (q (q (q (w 0x21fc322878b01c6 0x3142b2884f0036 0x2044408001005a 0x6e006801710f6) (w 0xa617a8225062d 0x40c01482f90571 0x9416885230072 0x1c4c0b5801b07ce)) (q (w 0x34440801702ce 0x2c40b400d805a 0x6e0038042802f 0xb400080371129) (w 0xa605c8040804b 0x42b280250f7e 0x13c1254025889a 0x1d4012802b87ce))) (q (q (w 0x34016801b02ce 0xa94015885c8037 0x59c03a858f0dfa 0x6c0028091008e) (w 0xb406285650012 0x21ea004c00d0002 0x1bf446f8aa113ca 0x159442784cb0b1e)) (q (w 0x342f18001018a 0x204c040802d10ea 0xb401580090016 0x64007803e8037) (w 0x1e0c5508bc70e7a 0x7c2c78707123e 0x213c265800b0026 0x342f180c50aca))))) (q (q (q (q (w 0x2443f802d10ea 0x1e00380010036 0x261d380bd0079 0x21c444d810f1161) (w 0x401680070006 0x4c40af8008801b 0x16842dc85651022 0x854226800108da)) (q (w 0x1c000802d002e 0x31c03a4009801a 0x1c000858d0012 0x2600380010066) (w 0x2194226803b0135 0x401680c50046 0x3e00685a1000e 0x1efc2b2844d0051))) (q (q (w 0x24007800d0002 0x1bf433285708027 0x342b284cb0142 0x4c03a829f001e) (w 0x2e200bc0070002 0x159400b80410cca 0x3c004800d000e 0x40098075053e)) (q (w 0x28415286fc801f 0x113405c80410996 0x3c0028011002a 0x159400680090526) (w 0x16000802d000e 0x220404480d90f05 0x21ea004c00100ea 0x2c0108009098a)))) (q (q (q (w 0x1c43080010006 0x26016800510ea 0xbc09e864d1539 0x9ac00e80270b4e) (w 0x13f45c489e70236 0x1e0c550809f10f6 0x1b5446f891f1452 0x163c37e87070e0a)) (q (w 0x220406280890aca 0xb443a88770006 0x1c002800b003e 0x102001c0010012) (w 0x5c400184cb098a 0x21d400481370016 0xb40008007000a 0x548001042e))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h64 h75 h76 h91 h114 h116 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507254 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1336 u92 92),(R u101 Z2317 101),Z3296⟩,⟨⟨(R u1 Z414 1),(R Z4132 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1573,Z2467,Z3620⟩,⟨Z819,Z1830,Z2813,Z3860⟩,⟨Z1076,Z2020,(R u57 Z3000 57),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1475 85),Z2351,Z3328⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,Z1641,(R (R u114 Z2589 114) u116 116),Z3680⟩,⟨(R Z906 u50 50),(R u37 Z1880 37),Z2869,Z3883⟩,⟨Z1129,(R Z2060 u120 120),(R u57 Z3106 57),Z3990⟩⟩,⟨⟨⟨Z180,Z4097,Z180,Z180⟩,Z1517,Z2379,Z3464⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),(R (R Z2645 u116 116) u123 123),Z3752⟩,⟨(R u91 Z967 91),(R u37 Z1911 37),(R u57 Z2925 57),Z3911⟩,⟨Z1189,(R Z2143 u44 44),(R Z3180 u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z290,(R Z4114 u107 107),Z290,Z290⟩,Z1541,Z2402,Z3563⟩,⟨(R Z749 u11 11),Z1771,(R u101 (R u85 Z2736 85) 101),Z3820⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u57 Z2947 57),Z3952⟩,⟨Z1225,Z2261,Z3210,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4049,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1340 u92 92),Z2330,Z3303⟩,⟨⟨Z477,(R Z4137 u120 120),Z477,Z477⟩,(R u91 Z1586 91),Z2480,Z3641⟩,⟨Z823,(R Z1844 u44 44),Z2824,Z3864⟩,⟨(R u21 Z1083 21),Z2028,(R u57 Z3011 57),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,(R u85 Z1493 85),Z2362,Z3339⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4160,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R Z1653 u92 92),(R (R u114 Z2593 114) u116 116),Z3710⟩,⟨(R u114 Z922 114),(R u101 Z1891 101),Z2882,(R Z3897 u79 79)⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),(R u57 Z3118 57),Z3994⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4101,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1521,Z2386,Z3496⟩,⟨Z687,Z1727,Z2654,Z3760⟩,⟨(R Z985 u67 67),(R u101 Z1934 101),(R u121 Z2931 121),Z3916⟩,⟨Z1197,Z2165,(R Z3184 u64 64),Z4013⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4119,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1545,(R (R Z2430 u79 79) u107 107),Z3569⟩,⟨Z781,Z1782,Z2753,Z3827⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),(R u57 Z2953 57),(R Z3957 u120 120)⟩,⟨Z1235,(R u76 Z2265 76),(R Z3234 u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2340,(R Z3314 u120 120)⟩,⟨⟨(R u76 Z497 76),Z4148,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1603 u79 79),Z2486,Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),Z1853,Z2850,Z3874⟩,⟨(R u85 Z1104 85),Z2034,Z3090,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1506,Z2368,Z3392⟩,⟨⟨(R u76 Z609 76),(R Z4164 u120 120),(R u76 Z609 76),(R u76 Z609 76)⟩,(R Z1658 u92 92),Z2616,Z3718⟩,⟨(R u114 Z927 114),(R u101 Z1896 101),(R u57 Z2915 57),Z3901⟩,⟨(R u85 Z1158 85),(R u121 Z2096 121),(R u121 Z3143 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,Z1530,Z2390,Z3517⟩,⟨Z719,Z1753,Z2664,Z3764⟩,⟨Z1012,(R u101 Z1939 101),(R u121 Z2939 121),Z3943⟩,⟨Z1203,Z2169,Z3199,Z4017⟩⟩,⟨⟨⟨Z378,Z4123,Z378,Z378⟩,Z1550,(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨Z792,Z1797,(R Z2776 u50 50),Z3831⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u121 Z2975 121),(R Z3961 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u76 Z2269 76),(R Z3258 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1412 28),Z2344,Z3318⟩,⟨⟨(R u76 Z501 76),Z4152,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1630 u64 64),(R u121 (R u114 Z2516 114) 121),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1867 u116 116),(R Z2855 u120 120),Z3878⟩,⟨(R u85 Z1108 85),Z2048,(R (R (R Z3102 u92 92) u116 116) u123 123),Z3983⟩⟩,⟨⟨⟨Z157,Z4093,Z157,Z157⟩,Z1512,Z2373,Z3454⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),Z2639,Z3724⟩,⟨Z936,(R u37 Z1906 37),(R u57 Z2921 57),Z3906⟩,⟨(R u85 Z1168 85),(R Z2138 u44 44),Z3158,Z4004⟩⟩,⟨⟨⟨Z284,(R Z4110 u120 120),Z284,Z284⟩,Z1537,Z2398,Z3525⟩,⟨Z727,(R u114 Z1758 114),(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨(R Z1038 u116 116),(R u37 Z1961 37),(R u121 Z2943 121),Z3948⟩,⟨Z1216,(R (R Z2194 u11 11) u44 44),Z3206,Z4022⟩⟩,⟨⟨⟨Z402,(R Z4128 u107 107),Z402,Z402⟩,Z1557,(R (R Z2460 u44 44) u64 64),Z3615⟩,⟨(R u76 Z814 76),Z1819,(R Z2803 u120 120),Z3840⟩,⟨(R u85 Z1068 85),Z2011,(R u121 Z2979 121),(R Z3966 u79 79)⟩,⟨Z1313,(R u37 Z2290 37),(R Z3263 u123 123),(R Z4040 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4046 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1337 u92 92),(R u101 Z2320 101),Z3297⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u91 Z1580 91),Z2472,Z3632⟩,⟨(R u76 Z820 76),(R Z1839 u44 44),Z2814,Z3861⟩,⟨(R u21 Z1077 21),Z2022,(R u57 Z3001 57),(R (R Z3971 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1478 85),Z2354,Z3331⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4157,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1646,(R (R u114 Z2590 114) u116 116),Z3690⟩,⟨(R Z908 u50 50),(R u37 (R Z1888 u5 5) 37),Z2875,Z3885⟩,⟨(R u21 Z1130 21),(R Z2061 u120 120),(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4098,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1518,Z2382,Z3467⟩,⟨Z678,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3756⟩,⟨Z969,(R u37 Z1915 37),(R u57 Z2926 57),Z3913⟩,⟨Z1192,Z2144,(R Z3181 u64 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z291,Z4115,Z291,Z291⟩,Z1542,Z2406,Z3564⟩,⟨Z777,Z1773,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R u21 Z1045 21),(R u37 Z1972 37),(R u57 Z2949 57),Z3954⟩,⟨(R Z1230 u120 120),(R u76 Z2262 76),Z3211,Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u91 (R u75 Z1379 75) 91),Z2332,Z3306⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,Z1588,Z2482,Z3647⟩,⟨Z830,Z1846,Z2829,Z3866⟩,⟨(R u21 Z1084 21),Z2029,(R u57 Z3013 57),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4082,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1496,Z2365,Z3341⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z4161,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,(R Z1654 u92 92),Z2594,Z3713⟩,⟨Z923,(R u101 Z1892 101),(R Z2884 u64 64),Z3898⟩,⟨(R u21 Z1145 21),(R u57 Z2074 57),(R u121 Z3132 121),Z3995⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4102,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1524,Z2387,Z3503⟩,⟨Z688,(R Z1735 u50 50),Z2655,Z3761⟩,⟨Z989,(R u101 Z1935 101),(R u121 Z2932 121),(R Z3940 u79 79)⟩,⟨Z1200,Z2166,Z3187,Z4014⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R Z4120 u120 120),(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1546,(R (R Z2434 u79 79) u107 107),Z3570⟩,⟨Z785,Z1784,Z2767,Z3828⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u57 Z2956 57),Z3958⟩,⟨(R Z1256 u27 27),Z2266,(R Z3235 u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4069 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z1405 28),Z2341,(R Z3315 u120 120)⟩,⟨⟨(R u76 Z498 76),Z4149,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1606,Z2487,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),Z1859,Z2851,Z3875⟩,⟨(R u85 Z1105 85),Z2042,(R (R Z3099 u116 116) u123 123),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z148,Z4086,Z148,Z148⟩,Z1507,Z2370,Z3399⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4165,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,Z1659,Z2618,Z3719⟩,⟨(R u114 Z928 114),(R u101 Z1898 101),(R u57 Z2916 57),Z3903⟩,⟨(R u85 Z1159 85),(R (R Z2112 u73 73) u107 107),(R u121 Z3144 121),Z3999⟩⟩,⟨⟨⟨Z261,Z4107,Z261,Z261⟩,Z1532,Z2392,Z3519⟩,⟨Z720,(R u114 Z1754 114),Z2665,Z3769⟩,⟨Z1016,(R u101 Z1941 101),(R u121 Z2940 121),Z3944⟩,⟨Z1205,(R Z2191 u44 44),Z3200,Z4019⟩⟩,⟨⟨⟨Z379,(R Z4124 u107 107),Z379,Z379⟩,Z1551,(R Z2457 u44 44),Z3604⟩,⟨Z793,(R (R Z1813 u67 67) u107 107),(R Z2778 u50 50),Z3832⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u121 Z2976 121),(R Z3962 u79 79)⟩,⟨Z1288,(R Z2270 u107 107),(R Z3259 u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 (R (R Z1419 u12 12) u27 27) 28),Z2345,Z3321⟩,⟨⟨Z502,Z4153,Z502,Z502⟩,Z1634,(R u114 Z2586 114),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u116 116),(R Z2856 u120 120),Z3880⟩,⟨(R u85 Z1109 85),Z2050,(R (R (R Z3103 u92 92) u116 116) u123 123),Z3984⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,Z1513,Z2374,Z3458⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u116 116) u123 123),Z3735⟩,⟨Z946,(R u37 Z1907 37),(R u57 Z2922 57),Z3907⟩,⟨(R u85 Z1170 85),(R Z2139 u44 44),Z3176,Z4006⟩⟩,⟨⟨⟨Z285,Z4111,Z285,Z285⟩,Z1538,Z2399,Z3545⟩,⟨Z732,Z1760,(R u37 (R u21 Z2716 21) 37),Z3811⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1962 37),(R u121 Z2944 121),Z3949⟩,⟨Z1219,(R (R Z2195 u11 11) u44 44),Z3207,Z4023⟩⟩,⟨⟨⟨Z403,(R (R Z4129 u107 107) u120 120),Z403,Z403⟩,Z1561,(R (R Z2461 u44 44) u64 64),Z3617⟩,⟨(R u76 Z815 76),Z1821,Z2806,Z3854⟩,⟨(R u85 Z1069 85),Z2016,(R u121 (R u114 Z2980 114) 121),(R Z3967 u79 79)⟩,⟨Z1320,(R u37 Z2294 37),Z3291,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1338 u92 92),Z2325,Z3300⟩,⟨⟨Z466,Z4135,Z466,Z466⟩,Z1583,Z2473,Z3635⟩,⟨(R u76 Z821 76),(R Z1842 u44 44),Z2815,Z3862⟩,⟨(R u21 Z1078 21),Z2023,(R u57 Z3002 57),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1481 85),Z2356,Z3333⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4158,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1647,(R (R u114 Z2591 114) u116 116),Z3707⟩,⟨Z920,(R u101 Z1889 101),(R Z2880 u64 64),Z3886⟩,⟨(R u21 Z1133 21),Z2064,(R u57 Z3112 57),Z3992⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4099,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1519,Z2383,Z3475⟩,⟨Z683,Z1712,Z2652,Z3758⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R u57 Z2928 57),(R Z3914 u120 120)⟩,⟨Z1195,Z2150,(R Z3182 u64 64),Z4011⟩⟩,⟨⟨⟨Z305,Z4117,Z305,Z305⟩,Z1543,Z2411,Z3566⟩,⟨Z779,Z1774,(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨(R u21 Z1052 21),(R u37 Z1974 37),(R u57 Z2950 57),Z3955⟩,⟨(R Z1231 u120 120),Z2263,(R Z3232 u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 (R u75 Z1381 75) 91),Z2333,Z3309⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,(R u91 Z1592 91),Z2483,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1848,Z2832,Z3868⟩,⟨(R u21 Z1085 21),Z2030,Z3052,(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4083 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1500,Z2366,Z3375⟩,⟨⟨(R u76 (R u75 Z600 75) 76),(R Z4162 u120 120),(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,(R Z1655 u92 92),Z2600,Z3715⟩,⟨(R u114 Z924 114),(R u101 Z1894 101),(R Z2885 u64 64),Z3899⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R u121 Z3137 121),Z3996⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,Z1527,Z2388,Z3506⟩,⟨Z694,(R Z1737 u50 50),Z2656,Z3762⟩,⟨(R u28 Z1000 28),(R u101 Z1937 101),(R u121 Z2933 121),Z3941⟩,⟨Z1201,Z2167,Z3188,Z4015⟩⟩,⟨⟨⟨Z370,Z4121,Z370,Z370⟩,Z1547,Z2435,Z3582⟩,⟨Z786,Z1785,Z2768,Z3829⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2973 121),Z3959⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u76 Z2267 76),(R Z3236 u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1407 28),Z2342,(R Z3316 u120 120)⟩,⟨⟨(R u76 Z499 76),(R Z4150 u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u28 Z1611 28),Z2488,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u116 116),Z2852,Z3876⟩,⟨(R u85 Z1106 85),Z2044,(R (R (R Z3100 u92 92) u116 116) u123 123),Z3981⟩⟩,⟨⟨⟨Z151,Z4089,Z151,Z151⟩,Z1510,Z2371,Z3447⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3721⟩,⟨(R u114 Z929 114),(R u101 Z1901 101),(R u57 Z2917 57),Z3904⟩,⟨(R u85 Z1166 85),Z2117,(R u121 Z3150 121),Z4000⟩⟩,⟨⟨⟨Z262,Z4108,Z262,Z262⟩,Z1533,Z2394,Z3521⟩,⟨Z721,(R u114 Z1755 114),Z2666,Z3784⟩,⟨(R Z1036 u92 92),Z1958,(R u121 Z2941 121),Z3946⟩,⟨Z1213,(R (R Z2192 u11 11) u44 44),Z3204,Z4020⟩⟩,⟨⟨⟨Z400,(R Z4126 u107 107),Z400,Z400⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨Z797,(R (R Z1817 u67 67) u107 107),(R u114 Z2796 114),Z3833⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u121 (R u114 Z2977 114) 121),(R Z3963 u79 79)⟩,⟨Z1294,Z2276,(R Z3260 u123 123),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4075 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1449 21),Z2346,Z3322⟩,⟨⟨Z503,(R Z4154 u120 120),Z503,Z503⟩,Z1636,(R u114 Z2587 114),Z3668⟩,⟨Z883,(R Z1869 u116 116),Z2862,Z3881⟩,⟨(R u85 Z1111 85),Z2052,(R (R Z3104 u92 92) u116 116),Z3987⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4095 u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1515,Z2376,Z3460⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u116 116) u123 123),Z3742⟩,⟨(R Z957 u27 27),(R u37 Z1908 37),(R u57 Z2923 57),(R Z3908 u107 107)⟩,⟨(R u85 Z1171 85),(R Z2140 u44 44),Z3178,Z4007⟩⟩,⟨⟨⟨Z286,Z4112,Z286,Z286⟩,Z1539,Z2400,Z3546⟩,⟨(R Z746 u11 11),Z1765,(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1969 37),(R (R u121 Z2945 121) u123 123),Z3950⟩,⟨Z1220,(R Z2196 u11 11),Z3208,(R Z4024 u107 107)⟩⟩,⟨⟨⟨Z404,(R Z4130 u107 107),Z404,Z404⟩,Z1563,Z2462,Z3618⟩,⟨(R u76 Z816 76),Z1822,Z2811,Z3858⟩,⟨(R u85 Z1073 85),Z2017,(R u121 (R u114 Z2981 114) 121),(R Z3968 u79 79)⟩,⟨Z1331,Z2299,Z3293,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1339,Z2329,Z3302⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R u91 Z1584 91),Z2475,Z3637⟩,⟨(R u76 Z822 76),(R Z1843 u44 44),Z2823,Z3863⟩,⟨(R u21 Z1080 21),Z2025,(R u57 Z3010 57),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1482 85),Z2361,Z3337⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z4159,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,Z1652,(R u114 Z2592 114),Z3708⟩,⟨Z921,(R u101 Z1890 101),(R Z2881 u64 64),Z3896⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R u57 Z3117 57),Z3993⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,Z1520,Z2385,Z3491⟩,⟨Z684,Z1723,Z2653,Z3759⟩,⟨(R u91 Z980 91),(R u101 Z1933 101),(R u57 Z2929 57),Z3915⟩,⟨Z1196,Z2164,Z3183,Z4012⟩⟩,⟨⟨⟨Z308,Z4118,Z308,Z308⟩,Z1544,Z2416,Z3568⟩,⟨Z780,Z1775,(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨(R u21 Z1053 21),Z1983,(R u57 Z2952 57),Z3956⟩,⟨(R Z1232 u120 120),(R u76 Z2264 76),(R Z3233 u64 64),(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 (R u75 Z1384 75) 91),Z2335,(R Z3311 u120 120)⟩,⟨⟨(R u76 Z496 76),Z4140,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u91 Z1597 91),Z2484,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),Z1849,Z2849,Z3873⟩,⟨(R u85 Z1103 85),Z2031,(R (R Z3073 u44 44) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1501,Z2367,Z3390⟩,⟨⟨(R u76 Z604 76),(R Z4163 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,(R Z1657 u92 92),Z2615,Z3716⟩,⟨(R u114 Z925 114),(R u101 Z1895 101),(R u57 Z2914 57),Z3900⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R u121 Z3138 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4104 u107 107),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1529,Z2389,Z3515⟩,⟨Z697,(R u114 Z1752 114),Z2657,Z3763⟩,⟨(R u28 Z1003 28),(R u101 Z1938 101),(R u121 Z2934 121),Z3942⟩,⟨Z1202,Z2168,Z3198,Z4016⟩⟩,⟨⟨⟨Z376,Z4122,Z376,Z376⟩,Z1548,Z2444,Z3598⟩,⟨Z787,Z1788,Z2769,Z3830⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),(R u121 (R u114 Z2974 114) 121),Z3960⟩,⟨(R u121 Z1268 121),(R u76 Z2268 76),Z3237,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1409 28),Z2343,Z3317⟩,⟨⟨(R u76 Z500 76),Z4151,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u28 Z1612 28),(R Z2511 u50 50),Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),Z1866,(R Z2854 u120 120),Z3877⟩,⟨(R u85 Z1107 85),Z2046,(R (R Z3101 u92 92) u123 123),Z3982⟩⟩,⟨⟨⟨Z154,Z4090,Z154,Z154⟩,Z1511,Z2372,Z3449⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),Z2636,Z3722⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z3905⟩,⟨(R u85 Z1167 85),Z2135,Z3155,Z4003⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4109,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1536,Z2395,Z3524⟩,⟨Z723,(R u114 Z1757 114),Z2667,Z3787⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1960 37),(R u121 Z2942 121),Z3947⟩,⟨Z1214,(R (R Z2193 u11 11) u44 44),Z3205,Z4021⟩⟩,⟨⟨⟨Z401,(R Z4127 u107 107),Z401,Z401⟩,Z1556,(R Z2459 u64 64),Z3614⟩,⟨(R Z798 u12 12),Z1818,(R u114 Z2797 114),Z3835⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z2978 121),(R Z3964 u79 79)⟩,⟨(R u28 Z1300 28),(R u37 Z2278 37),(R Z3262 u123 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1456 21),Z2348,Z3327⟩,⟨⟨Z504,(R Z4155 u120 120),Z504,Z504⟩,Z1640,(R (R u114 Z2588 114) u116 116),Z3670⟩,⟨Z894,(R Z1870 u116 116),Z2865,Z3882⟩,⟨(R u85 Z1112 85),(R Z2058 u120 120),Z3105,Z3988⟩⟩,⟨⟨⟨Z179,(R Z4096 u120 120),Z179,Z179⟩,Z1516,Z2377,Z3463⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u116 116) u123 123),Z3749⟩,⟨(R Z962 u27 27),(R u37 Z1910 37),(R u57 Z2924 57),Z3909⟩,⟨Z1182,(R Z2141 u44 44),(R Z3179 u64 64),Z4008⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1540,Z2401,Z3559⟩,⟨(R Z747 u11 11),Z1770,(R u37 (R u21 Z2720 21) 37),Z3817⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1970 37),Z2946,(R Z3951 u107 107)⟩,⟨Z1222,Z2260,Z3209,Z4025⟩⟩,⟨⟨⟨Z405,(R Z4131 u107 107),Z405,Z405⟩,Z1569,Z2463,Z3619⟩,⟨Z817,Z1824,Z2812,Z3859⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,(R u121 Z2982 121),(R Z3969 u79 79)⟩,⟨(R Z1335 u92 92),(R u101 Z2304 101),Z3294,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
