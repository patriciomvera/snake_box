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
private def s2507254 : Store4 := (node (node (node (node (node (lf 155655) (lf 106115557187765) (lf 123709890961617) (lf 3342667)) (node (lf 14295670933) (lf 117111478853765) (lf 16040714415) (lf 9663963152)) (node (lf 11611218085) (lf 5436465167) (lf 140754200461528) (lf 15435874339)) (node (lf 12819226791) (lf 16711885001) (lf 9482770506747171569856) (lf 16912449603))) (node (node (lf 2617368583) (lf 7084401006900703232156) (lf 1099008066618687652) (lf 3277149)) (node (lf 10404369013426366930962) (lf 126457663250626) (lf 974965) (lf 98966515908636)) (node (lf 89464347790445215167578120) (lf 53331750395977) (lf 17114816699) (lf 116559507521576)) (node (lf 106114751733905) (lf 68725987057693) (lf 3244315) (lf 14227955796))) (node (node (lf 95117487743109) (lf 1581121) (lf 66527500754985) (lf 3244399)) (node (lf 1318945) (lf 7969930299079227113608) (lf 2056419) (lf 11274616862)) (node (lf 1925293) (lf 6107619411) (lf 9445872510601273245884) (lf 126455917625396)) (node (lf 846776247694688404) (lf 139103322218653) (lf 3244331) (lf 139653010145376))) (node (node (lf 7674638256168252850312) (lf 1153027620096835744) (lf 1941709) (lf 3187075)) (node (lf 15100813457) (lf 1053962173398220994) (lf 16712114389) (lf 11275624488)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 17249067257) (lf 138551351017536)) (node (lf 12685107379) (lf 53332690001951) (lf 3375425) (lf 12685107379)))) (node (node (node (lf 13020446852) (lf 139100906021045) (lf 9445746397716005191888) (lf 3375445)) (node (lf 117110136283269) (lf 14295801989) (lf 17248936173) (lf 9664225296)) (node (lf 12148121765) (lf 14027448519) (lf 17181909208) (lf 1925283)) (node (lf 1450033) (lf 16846135515) (lf 3293443) (lf 116561655005256))) (node (node (lf 9731907717) (lf 69823350956091) (lf 108203214782563847118798918) (lf 3440993)) (node (lf 51129237069845) (lf 40136939708425) (lf 974931) (lf 109961632350236)) (node (lf 96768366002340) (lf 114912858284177) (lf 14020088513050675347516) (lf 11275165736)) (node (lf 7084346957107568115856) (lf 105181121517887267174711324) (lf 3359007) (lf 139652204838996))) (node (node (lf 918828892453707908) (lf 106115691421873) (lf 893035) (lf 3482023)) (node (lf 53328528793617) (lf 972891882211803272) (lf 1859763) (lf 1597470)) (node (lf 1532067) (lf 1744981) (lf 14093884496544902398014) (lf 138550545711156)) (node (lf 9002857884217955877012) (lf 139103053652125) (lf 3211569) (lf 138553901154406))) (node (node (lf 1220629) (lf 680003) (lf 15906480301) (lf 3416479)) (node (lf 319523) (lf 7315497029) (lf 16980549813) (lf 12886237248)) (node (lf 11611185293) (lf 1540282755446358086) (lf 17249067201) (lf 14227767363)) (node (lf 9224227824150620029082) (lf 52232641437727) (lf 3547567) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 139101174472885) (lf 13060772241828601151522) (lf 3539285)) (node (lf 1319049) (lf 56630687899719) (lf 17248936113) (lf 9664380944)) (node (lf 10846892702916925472774) (lf 14966972615) (lf 8389615707) (lf 16912769148)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 3449251) (lf 13422649416))) (node (node (lf 110512261111941) (lf 12953575611) (lf 127008828350631) (lf 3228003)) (node (lf 88521223397525) (lf 12101532530700077023240) (lf 1007667) (lf 126454307012636)) (node (lf 96768365985928) (lf 114912724066449) (lf 14020088509751603462204) (lf 139649252048936)) (node (lf 12550840499) (lf 139103053766869) (lf 3326241) (lf 16643981398))) (node (node (lf 9961593105864873598982) (lf 141300197744817) (lf 1941739) (lf 3252619)) (node (lf 53330676293649) (lf 1679555) (lf 8389599349) (lf 15033171998)) (node (lf 3288703013) (lf 12544308438262509879316) (lf 1153061709118554302) (lf 109964048269376)) (node (lf 1564839) (lf 9298167940976811278492) (lf 3424565) (lf 16912449643))) (node (node (lf 46732801187861) (lf 1728707) (lf 69826438291503) (lf 3359103)) (node (lf 1368227) (lf 14832771277) (lf 8523817079) (lf 13422362659)) (node (lf 8707709976289488437388) (lf 123709622493385) (lf 141304224751809) (lf 15033172035)) (node (lf 68723570860061) (lf 123160269373646) (lf 3375433) (lf 68723570860061)))) (node (node (node (lf 13221601413) (lf 103915996946589) (lf 134156258132164) (lf 3473751)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 130857723101360) (lf 10469228572)) (node (lf 15503532199) (lf 16040714383) (lf 17114833147) (lf 105564391079976)) (node (lf 106114751766697) (lf 53332555767885) (lf 3326223) (lf 139651399532616))) (node (node (lf 13490266249) (lf 140200686117039) (lf 127008761233574) (lf 3178861)) (node (lf 8117414157133615939732) (lf 119310502125705) (lf 2056437) (lf 138548935098396)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 9445872513900345131196) (lf 109963242962996)) (node (lf 4094074901) (lf 139103322218709) (lf 3326247) (lf 15033262176))) (node (node (lf 6493974569610265067656) (lf 869299194305052832) (lf 1941613) (lf 3449251)) (node (lf 15100813469) (lf 1794255) (lf 8389566517) (lf 16643981342)) (node (lf 4094009381) (lf 121510330671253) (lf 141304359002361) (lf 126456722931776)) (node (lf 8120606761) (lf 53332690034775) (lf 3195197) (lf 138555109113976))) (node (node (lf 12147990677) (lf 46734143692805) (lf 16040911055) (lf 3506559)) (node (lf 29139809902597) (lf 13758931085) (lf 8523800663) (lf 704547)) (node (lf 7449468943) (lf 16711885013) (lf 17249018081) (lf 1925187)) (node (lf 68723839311901) (lf 1585320401457348640) (lf 3195211) (lf 68723839311901))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115557187741) (lf 141302345474257) (lf 3391821)) (node (lf 99516339626117) (lf 13490495621) (lf 140203773452495) (lf 10939924496)) (node (lf 99517145063557) (lf 6375989319) (lf 17181909236) (lf 15436374118)) (node (lf 11745419407) (lf 1117015867454554312) (lf 3187075) (lf 16913031292))) (node (node (lf 4764852231) (lf 9298023808194401632412) (lf 134156257886372) (lf 3318163)) (node (lf 12483526811) (lf 1646665) (lf 1007733) (lf 105563585773596)) (node (lf 97318121824421) (lf 53331750363153) (lf 9372081034554964132026) (lf 11274993704)) (node (lf 12953460905) (lf 68725718556749) (lf 3277083) (lf 15772319828))) (node (node (lf 95118293082253) (lf 35738356260897) (lf 57731273269289) (lf 3260783)) (node (lf 18144022470673) (lf 936859236700815496) (lf 2056403) (lf 12080021534)) (node (lf 1433763) (lf 5839151123) (lf 2089087) (lf 12080472116)) (node (lf 1098981675319574692) (lf 139103053717709) (lf 3260715) (lf 15435915366))) (node (node (lf 7674638256168252833928) (lf 1597507) (lf 1941677) (lf 3219847)) (node (lf 15101075617) (lf 5436448837) (lf 16712114357) (lf 12080021539)) (node (lf 12685025453) (lf 9003002017000365523092) (lf 141304358969569) (lf 139650862661696)) (node (lf 12685107355) (lf 69825498701855) (lf 3408193) (lf 12685107355)))) (node (node (node (lf 1089541) (lf 139100906021021) (lf 9445746397716005191840) (lf 3391829)) (node (lf 1319061) (lf 7822338331541218279556) (lf 16040960209) (lf 13087408144)) (node (lf 12148056197) (lf 14966989007) (lf 140754200461528) (lf 16643981347)) (node (lf 35737416605713) (lf 14832853147) (lf 3326211) (lf 13422477384))) (node (node (lf 92918464454789) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3490145)) (node (lf 33537319477269) (lf 57729796874311) (lf 974899) (lf 116558702215196)) (node (lf 792726454291169416) (lf 15101206735) (lf 14020088513050675216444) (lf 15771959336)) (node (lf 1466419) (lf 123709890978005) (lf 3440927) (lf 15033172054))) (node (node (lf 17043571204103) (lf 106115691421857) (lf 909419) (lf 3359091)) (node (lf 53330676293663) (lf 876623) (lf 1728691) (lf 13422362654)) (node (lf 1925307) (lf 51132995510293) (lf 14093884496544365527102) (lf 139650057355316)) (node (lf 1098981675319459988) (lf 9298167940976811344076) (lf 3277107) (lf 139653412798566))) (node (node (lf 46731190509587) (lf 811075) (lf 16980484269) (lf 3441021)) (node (lf 417827) (lf 5167947789) (lf 2007253) (lf 1597475)) (node (lf 15906218149) (lf 1540295950055694418) (lf 141304358772929) (lf 14228676692)) (node (lf 1548349) (lf 69825364418591) (lf 3178821) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 106115557073053) (lf 1892579) (lf 3359063)) (node (lf 1777825) (lf 47833655336967) (lf 17248919729) (lf 15771762704)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 8389615675) (lf 17046683683)) (node (lf 11879702697) (lf 1810525) (lf 3514795) (lf 15772221512))) (node (node (lf 11342585993) (lf 140200686117051) (lf 131407143297191) (lf 3359079)) (node (lf 121508719730829) (lf 114912455614661) (lf 811091) (lf 10469859356)) (node (lf 385069) (lf 15101206733) (lf 141304224653533) (lf 105565196386356)) (node (lf 1532083) (lf 121510733455517) (lf 3326245) (lf 16912449622))) (node (node (lf 13825851535) (lf 106115557105825) (lf 1958123) (lf 3375481)) (node (lf 10625612834976808796176) (lf 1794253) (lf 8121131093) (lf 15435874334)) (node (lf 4094042157) (lf 12544308434414017740820) (lf 1153061709118423230) (lf 116561118134336)) (node (lf 12752142502) (lf 9298154428528259072156) (lf 3506485) (lf 16913358972))) (node (node (lf 46732801122309) (lf 1859779) (lf 13503516619794991923246) (lf 3383707)) (node (lf 1466531) (lf 15906513101) (lf 8121147495) (lf 13423108168)) (node (lf 1433647) (lf 136904298930389) (lf 17249050849) (lf 15033983072)) (node (lf 35738221977645) (lf 1843297) (lf 3424585) (lf 35738221977645)))) (node (node (node (lf 11074183301) (lf 139100905971885) (lf 134156258132132) (lf 3490135)) (node (lf 17044376608787) (lf 127007486189767) (lf 1153052362329948336) (lf 10469269532)) (node (lf 15503581351) (lf 1712209) (lf 16980599003) (lf 11274838056)) (node (lf 11879686313) (lf 68725987057749) (lf 3522833) (lf 14227783764))) (node (node (lf 24740957921293) (lf 17114325179) (lf 130857387475110) (lf 3195245)) (node (lf 8117414157133615890572) (lf 119311039013061) (lf 2007267) (lf 139648446742556)) (node (lf 1433773) (lf 8265082710607389065360) (lf 9445872513900345000124) (lf 116560312827956)) (node (lf 93091568025196665124454420) (lf 123709890928797) (lf 3522857) (lf 15772418144))) (node (node (lf 7674566190327676371080) (lf 1153027620231151792) (lf 68726792233005) (lf 3473785)) (node (lf 106113677893777) (lf 1925327) (lf 7852433461) (lf 16912449566)) (node (lf 7315234853) (lf 9003002018649834406084) (lf 17249067261) (lf 12885778496)) (node (lf 8120705065) (lf 69825498701915) (lf 3309885) (lf 139654620758136))) (node (node (lf 14295474325) (lf 11953832472922519257092) (lf 16040911023) (lf 3539327)) (node (lf 10773132750418740527108) (lf 15906611405) (lf 7986798679) (lf 1335382)) (node (lf 11879702695) (lf 136904298930377) (lf 17249018049) (lf 1925315)) (node (lf 68723570810925) (lf 12986944728738600452128) (lf 3244363) (lf 68723570810925))))) (node (node (node (node (lf 1335429) (lf 139101174472891) (lf 123709890896033) (lf 3178833)) (node (lf 117108525670533) (lf 14295867589) (lf 140203773452463) (lf 92368640737296)) (node (lf 12148088997) (lf 7449731143) (lf 140754200461528) (lf 1925155)) (node (lf 16040452263) (lf 6376104027) (lf 3227907) (lf 17046683715))) (node (node (lf 22541129293831) (lf 9298010295745849426076) (lf 1892455) (lf 3375457)) (node (lf 14631256219) (lf 44535120453701) (lf 958547) (lf 10469531676)) (node (lf 92919941079177) (lf 12396576851988690042896) (lf 2072701) (lf 123156577386536)) (node (lf 11879653521) (lf 68725718556701) (lf 3326235) (lf 136353669906516))) (node (node (lf 95118293049477) (lf 4362592289) (lf 66527500509225) (lf 3285391)) (node (lf 53328528793629) (lf 972888033719779464) (lf 2056371) (lf 12885426206)) (node (lf 1532079) (lf 14698586323) (lf 14093884496544902529118) (lf 15772057652)) (node (lf 1098981675319574676) (lf 121510330736797) (lf 3309867) (lf 15772467302))) (node (node (lf 1812111379) (lf 565315) (lf 16980484301) (lf 3375485)) (node (lf 1335331) (lf 6241787981) (lf 2072821) (lf 12080930868)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 141304358969537) (lf 13422362691)) (node (lf 16845873339) (lf 69825364451415) (lf 3506497) (lf 16845873339)))) (node (node (node (lf 4630683653) (lf 106115557138605) (lf 9445746397715736690848) (lf 3424597)) (node (lf 1220745) (lf 1630279) (lf 16040960177) (lf 109960827043856)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 2056315) (lf 16644333688)) (node (lf 35737416572945) (lf 16846151899) (lf 3350935) (lf 123158724870216))) (node (node (lf 11342520453) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 57729796874309) (lf 1007715) (lf 10469687324)) (node (lf 92919873962120) (lf 14027448465) (lf 14020088513050138345532) (lf 136350717116456)) (node (lf 11289668610479358230546) (lf 139103322218715) (lf 3522847) (lf 15435874390))) (node (node (lf 25840603766799) (lf 141300197744829) (lf 876643) (lf 3391859)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 1126034062429536434) (lf 14227767326)) (node (lf 1053944579064430754) (lf 12544308438262509879364) (lf 14093884494345342271550) (lf 12885450816)) (node (lf 1564851) (lf 8265136760400524181660) (lf 3375413) (lf 16643981419))) (node (node (lf 46732801122323) (lf 1614019) (lf 1957999) (lf 3506557)) (node (lf 811043) (lf 100344827939109294114897932) (lf 2007221) (lf 1335363)) (node (lf 12684992653) (lf 1540295949585891398) (lf 17249050873) (lf 704579)) (node (lf 35738222026805) (lf 140202833862875) (lf 3211591) (lf 35738222026805)))) (node (node (node (lf 13221568645) (lf 139101174472877) (lf 15906414757) (lf 3408215)) (node (lf 1777801) (lf 56630687948871) (lf 140753462198480) (lf 136349106503696)) (node (lf 11745435815) (lf 13893165199) (lf 8523833435) (lf 17046986878)) (node (lf 106114751783057) (lf 53332555817045) (lf 3547567) (lf 136352864600136))) (node (node (lf 13490069641) (lf 12953575599) (lf 130857387704518) (lf 3457383)) (node (lf 6936696433977169445004) (lf 110514274869385) (lf 679987) (lf 15771861020)) (node (lf 876591) (lf 15101206729) (lf 139104127525053) (lf 12080144436)) (node (lf 1482805) (lf 139103053766813) (lf 3260711) (lf 17046683734))) (node (node (lf 44533509398543) (lf 141300197728433) (lf 1925347) (lf 3408249)) (node (lf 10805813393) (lf 1925325) (lf 8121131061) (lf 876574)) (node (lf 3288702989) (lf 12544308438262509764628) (lf 1153061708313116862) (lf 12885606464)) (node (lf 4362510377) (lf 9298167940976408625308) (lf 3522869) (lf 17046683755))) (node (node (lf 10182836931262867980292) (lf 1613893) (lf 13503584176538449985582) (lf 3408255)) (node (lf 1859747) (lf 14832738501) (lf 8121147479) (lf 14227767331)) (node (lf 7449485359) (lf 15101272277) (lf 17249050817) (lf 15435874371)) (node (lf 35738221977629) (lf 1585320401457348688) (lf 3490121) (lf 35738221977629)))) (node (node (node (lf 13221666949) (lf 139100905971869) (lf 129757540286628) (lf 3539287)) (node (lf 32437673631771) (lf 113263121064130) (lf 140753461969072) (lf 10940022812)) (node (lf 1035923583082487970) (lf 53331750412361) (lf 16980598971) (lf 13087604776)) (node (lf 106114751766673) (lf 53332555767837) (lf 3227925) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 17114325167) (lf 1071983720075411622) (lf 3309933)) (node (lf 10551960982613844549658) (lf 114912455598217) (lf 2007251) (lf 286750)) (node (lf 1417379) (lf 1728595) (lf 9445872513899808129212) (lf 12080300084)) (node (lf 103915996995733) (lf 139103322218701) (lf 3162411) (lf 136354475212896))) (node (node (lf 7674638247921714299016) (lf 1153027620231151776) (lf 1639370194860736556) (lf 3506553)) (node (lf 123708011454621) (lf 1794243) (lf 16980582645) (lf 17046683678)) (node (lf 4094009357) (lf 8117540287063797563540) (lf 141304359002337) (lf 15772155968)) (node (lf 4228358203) (lf 53332690001999) (lf 3326269) (lf 139654889193596))) (node (node (lf 12147925125) (lf 13758963909) (lf 17114718415) (lf 85771570872336)) (node (lf 99517413531813) (lf 1695823) (lf 2039929) (lf 15033172003)) (node (lf 12819243183) (lf 15101272265) (lf 141303956119745) (lf 16643981379)) (node (lf 68723570810909) (lf 1585320401457250336) (lf 3260747) (lf 68723570810909))))) (node (node (node (node (lf 1597573) (lf 103916399665309) (lf 141302345441441) (lf 3211601)) (node (lf 117110136348821) (lf 117111747289221) (lf 9372022478413690945710) (lf 98965710602256)) (node (lf 11342749829) (lf 7449731087) (lf 16712106200) (lf 1335403)) (node (lf 16040583343) (lf 14967087323) (lf 3252619) (lf 17047249022))) (node (node (lf 40134926016521) (lf 1564735) (lf 61029942616135) (lf 3408225)) (node (lf 1286173) (lf 57729259987013) (lf 1007735) (lf 13087506460)) (node (lf 792726454291169416) (lf 14027448521) (lf 14020088513050675347548) (lf 126455112319016)) (node (lf 12953460881) (lf 68725718491165) (lf 3522845) (lf 138552693194836))) (node (node (lf 112710479093893) (lf 11806208975238779502624) (lf 1621361843598065704) (lf 3342703)) (node (lf 35736342749201) (lf 972891882211819656) (lf 1859795) (lf 548894)) (node (lf 1925295) (lf 119860996235458) (lf 14093884496544902529086) (lf 136351522422836)) (node (lf 1098977826827436180) (lf 139103053717661) (lf 3326251) (lf 136354877866086))) (node (node (lf 3422724115) (lf 581699) (lf 16980484269) (lf 3391869)) (node (lf 303139) (lf 7315529805) (lf 16980549845) (lf 12885426211)) (node (lf 12684992677) (lf 12618104422856248672326) (lf 17249067233) (lf 13423370312)) (node (lf 16845856923) (lf 52232909938719) (lf 3522881) (lf 16845856923)))) (node (node (node (lf 9463472261) (lf 106115557138589) (lf 9445746396616225063072) (lf 3490133)) (node (lf 1777813) (lf 47834058006599) (lf 17248936145) (lf 116557896908816)) (node (lf 1368103) (lf 14027448463) (lf 8523849851) (lf 16912449571)) (node (lf 11215841098488869093392) (lf 14967070875) (lf 3416479) (lf 126457259802696))) (node (node (lf 13490004101) (lf 69823216607263) (lf 108203214782563847118569510) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 12101532530700077023300) (lf 1007699) (lf 123155772080156)) (node (lf 96768366002312) (lf 14027432137) (lf 114852565098911132447113276) (lf 138549740404776)) (node (lf 1482931) (lf 123709890977949) (lf 3244321) (lf 1925206))) (node (node (lf 43432789811215) (lf 106115691323553) (lf 1007723) (lf 3506547)) (node (lf 53330676293661) (lf 1695949) (lf 2007157) (lf 704542)) (node (lf 1417261) (lf 12544200348022960848916) (lf 1153061709118554334) (lf 13087801408)) (node (lf 1466535) (lf 9298167940976811344028) (lf 3391797) (lf 16644923512))) (node (node (lf 29139004465157) (lf 1630403) (lf 69826438291535) (lf 3539325)) (node (lf 1351843) (lf 14027432133) (lf 16443416757) (lf 1597603)) (node (lf 15906349229) (lf 1540295950055694406) (lf 141304224751841) (lf 1597526)) (node (lf 68723570860085) (lf 140202833862863) (lf 3260743) (lf 68723570860085)))) (node (node (node (lf 11074117765) (lf 139101174472861) (lf 16443285669) (lf 3424599)) (node (lf 118757994430600) (lf 56630687883271) (lf 140753462198448) (lf 138548129792016)) (node (lf 127005338443943) (lf 16040845519) (lf 8523833403) (lf 98967321215016)) (node (lf 12953460911) (lf 68725987057755) (lf 3383707) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 17114341567) (lf 130857387704486) (lf 3260777)) (node (lf 8117288054694580748428) (lf 119311039013063) (lf 111830139851395718072385586) (lf 136349911810076)) (node (lf 876603) (lf 14027399313) (lf 9445872513900345131228) (lf 13087703092)) (node (lf 33538661834773) (lf 123709890928845) (lf 3309863) (lf 126458870415456))) (node (node (lf 82209907429028706310520840) (lf 141300197728417) (lf 2056427) (lf 3424633)) (node (lf 12953329821) (lf 1695939) (lf 8389566549) (lf 1925150)) (node (lf 7315267629) (lf 121510599237829) (lf 1148555359906676926) (lf 123158187999296)) (node (lf 8120705077) (lf 1826911) (lf 3178813) (lf 17047576702))) (node (node (lf 10537312389) (lf 46734412161093) (lf 17114718439) (lf 3441023)) (node (lf 1351717) (lf 15906480325) (lf 8523800679) (lf 14228414548)) (node (lf 7449600047) (lf 14564368585) (lf 141304224555201) (lf 15436636262)) (node (lf 68723839311925) (lf 12986944728738600452128) (lf 3162443) (lf 68723839311925)))) (node (node (node (lf 13221798021) (lf 139100905906333) (lf 134155586797732) (lf 3178845)) (node (lf 50029859676187) (lf 126457260597442) (lf 140753327751344) (lf 92369446043676)) (node (lf 1384489) (lf 53331750412305) (lf 17114816731) (lf 109962437656616)) (node (lf 12953460909) (lf 68725987057741) (lf 3293461) (lf 126458065109076))) (node (node (lf 86321394720901) (lf 1144019871287689390) (lf 66527500755017) (lf 3211631)) (node (lf 10551960982613844549646) (lf 972891882211819716) (lf 2007219) (lf 1335326)) (node (lf 1532077) (lf 5839167571) (lf 9335178535360133824700) (lf 123157382692916)) (node (lf 103915996881045) (lf 123709890863261) (lf 3195179) (lf 138553498501216))) (node (node (lf 7674638256168252850316) (lf 1153027620231053472) (lf 2072813) (lf 3539321)) (node (lf 12953329809) (lf 1925339) (lf 2040053) (lf 11274616867)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 141304359002305) (lf 136352327729216)) (node (lf 12819341499) (lf 69825498701911) (lf 3350935) (lf 12819341499))) (node (node (lf 14295408773) (lf 14295834821) (lf 17114718383) (lf 9663922192)) (node (lf 95119098552453) (lf 7449747535) (lf 1693419988264583272) (lf 15033720928)) (node (lf 16040468655) (lf 16711950553) (lf 17248821441) (lf 16644595832)) (node (lf 95507501207548606221221916) (lf 1585320401323032608) (lf 3293515) (lf 95507501207548606221221916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a3efc29106cd 0x72a3f0c29507ba 0x40c0e0c1c1097e 0x143c2a441cb8106) (w 0x1f9619f836a8fc7 0x1f9e29384af0699 0x1fa611982390299 0x1fae25484af0a91)) (q (w 0xda23f6c02f0011 0x14f21b4c36f0952 0x7121b7c5410972 0x19cc309453d841e) (w 0x199a2f8c5f10a83 0x1fc631387ef8cd2 0x108a3f9c3f90a4e 0x10da20ec41d0976))) (q (q (w 0x117c29b44238992 0x1fde273851b0feb 0x292051c0b10145 0x29605b80bb03c6) (w 0x2c625584b506d5 0x78e1b284bd06b9 0xd7627385190a6d 0x221b2c33f06a1)) (q (w 0x19cc33844bd80fa 0x1fee2a486650ff3 0x143c27c83eb0a56 0x16d632285b48ffb) (w 0x1d5a3ffc45f0e91 0x1d82400c5710ade 0x200640087bf0afa 0x200e1bc83810f11)))) (q (q (q (w 0x200c3ca83770f49 0xe041bf878c9007 0x1ef41be8794900b 0xddc39d4805900a) (w 0x19cc32948078e72 0x157c29d48098ce2 0x1374285480b8a32 0x19cc304450b8ade)) (q (w 0x15643b0480d8c26 0x15c43b1480f8aca 0xd72408c80f0fba 0x1d4c3b0876308be) (w 0x204e33185f886bb 0x205639083750e49 0x202a40bc5190a75 0x189240cc21109d2))) (q (q (w 0x2076338881b8ce6 0x207e1b3880d06a5 0x12da410c33f09a6 0x1422325c5970c96) (w 0x158c28448238ab2 0x146410d853a904b 0xddc3ce48278aba 0xdd43c448298f1a)) (q (w 0x1d7a414c82906fa 0x20443ec87db0abe 0x8dc23b85509057 0x19a4305482d8a32) (w 0x1062418c627105f 0x206c309483388be 0xd9a41ac3f71037 0x46421c48379036))))) (q (q (q (q (w 0x18ae316862a9073 0x20ee12383fd0bca 0x1512306c6590c19 0x20c41fb483d895e) (w 0x1d441be8756907f 0x1e641be87c09083 0x1b2c1be86d09087 0x211e28c8538908b)) (q (w 0x1a62410c4f51041 0x204355484981ae 0x6640a6484b8d42 0x1c840408716909b) (w 0x1e240408738909f 0x138c26e874890a3 0x215622f836e90a7 0x215e26e84e70f49))) (q (q (w 0x216627484e70e75 0xb342e286230bfd 0x13743a3485b8272 0x68c12d485d89d2) (w 0x218607e81c090bf 0x117c431c47f092d 0xd3c252835490cb 0x4e42c685c6869f)) (q (w 0x171e27c87da86ab 0x212c03c807b0e75 0x219e0d781c49097 0x5840a6486989de) (w 0x173e33485ce90d7 0x21b6386877f0011 0x21be3c583810f61 0x532438c21d0389)))) (q (q (q (w 0x18b430748738476 0x21de2ac850290eb 0x21e639f80e30e65 0x21ee3ce80e30ea5) (w 0x21f63d580e30ea9 0x21fe06c80d70ead 0x4b2440c0d90da1 0x195a441c0ef01e2)) (q (w 0x20bc32a48858cb2 0x18ce3398632910f 0x125a28ac5150a91 0x171409c488988be) (w 0xe1c17a82e08b8b 0x222e206840f0622 0x97a446c88709fd 0x1fac1b5488f8346))) (q (q (w 0x18942cb86130ce2 0x1e404b467187fa 0x1b24004489181ae 0x5ac24b46c98d7e) (w 0x13a4438416b8262 0xf7c3384871835e 0x224e0d1812e8ce3 0x9823c3c7870011)) (q (w 0x19aa44ac0d7042e 0xe8429548978cb2 0x226e27085069133 0x14aa44ec27f06c1) (w 0xbcc20c489f894e 0x137c28348a185de 0x229603b80089147 0x229e3a985650f51)))))) (q (q (q (q (q (w 0x1fb4454c077012d 0x137428347ed8012 0x22b613f841e9157 0x11cc16688130c7d) (w 0x22be32c86169027 0x17ca458c3670cee 0xac615886290cb2 0x14642a745f387fa)) (q (w 0x170432885849167 0x9d420c48b58006 0x165c3098368916f 0x22de22c88b69173) (w 0x53245dc5230999 0x14aa45ec2090436 0x14aa45fc58f0cce 0x230e1ff88c18fe2))) (q (q (w 0xd9a462c1af038d 0x232627c88c787be 0x71245bc8b70a4d 0x87c0a648cb83d6) (w 0x41420d48cd8416 0x234640e8548919f 0x234e11583e307fa 0x222c5c58d0b15)) (q (w 0x1332041c1c50106 0x1504332458d8366 0x235e316861a91ab 0x17dc2c185eb04f5) (w 0x90c3f1427b859a 0x199433b83f90a56 0x185c2cb85910c4a 0xcfc27c83670c26)))) (q (q (q (w 0x90e1cd84d70a1e 0xd422c1c50f0a4d 0x17ae26d839d00e2 0x14aa46cc4e30a05) (w 0x1fc41ff48db8a1e 0x2376118825c8fe3 0xfe246fc4dd0a05 0x137c28148e1906e)) (q (w 0x239641883f891c7 0xb82280c4df0a01 0x127424b830908d2 0x23041fc48e784de) (w 0x12740b2849491d3 0x23b640d83f891d7 0x17d2477c5210299 0x183433545f58c5a))) (q (q (w 0x9d4293834f0c1b 0x135c20d841f08b2 0x14ac257835091e3 0x16442c9866b0c1e) (w 0xa2c8c5d10ba6 0x16422c2c5870b0a 0x137c20c458789ae 0xd4440688c68b23)) (q (w 0x96a2c9c33f09f2 0x12520c0c18102f6 0xd5432345d18676 0x19ae17485268c1f) (w 0x16ea463c1af0385 0x45c0a645bb8b2a 0x16562ca85d4822f 0x222eac8b50271))))) (q (q (q (q (w 0x23ce0e088b58216 0x1cc22e0c5c10271 0x17ec16648f58232 0x23de100814c8bf7) (w 0x81e10c82070299 0x14aa47cc75d0d46 0x182c333834d095e 0x15b43ee48fb8b1e)) (q (w 0x59c0e248fd8ac2 0x24062b6850291ff 0x106a481c03f0175 0x12c42a4490588d6) (w 0x6bc1038082920f 0x24261ce83f88107 0x90a485c2370aa1 0x6c004424387be))) (q (q (w 0x24360d788c7038a 0x22da477c45711dd 0x199c1b3834d094e 0x165c2c786130c16) (w 0x135c1fc86250c4e 0x20a2c7c33f0736 0x2322041c0f10236 0x15422cbc3df11da)) (q (w 0xcfc464460b8a32 0x23b6144841e916f 0xff2487c1230835 0xd8a488c3691036) (w 0x9fc16449138512 0x245e13f835a922b 0x246639183df0e61 0x133248dc1190e31)))) (q (q (q (w 0x5340f2891d868e 0x23140e2891f82ce 0x1b0a490c1af0236 0x15b43a449238196) (w 0x2482492c8530a06 0xb6c16c8925097a 0x141c1bc8381053a 0x10c413780f110a6)) (q (w 0x249e1ce85929243 0x2e426d86b900e2 0x1e9c3d983cb0fba 0x14740f2852103ce) (w 0x75440741e787e6 0x79c2b6872f0a46 0x73c0498347099a 0x79e009810c839f))) (q (q (w 0x20420e7c1cf0a05 0x136c0ea839d0b26 0x1e9c3d9872f0d72 0x20440ea8730901f) (w 0x1c8c0ea87549023 0x249e26d89269253 0x24ae3a981d50e41 0x249c35181d50d3d)) (q (w 0x156440889291256 0x1a4452880f0ae2 0x3c426f8503039e 0xa7416782d91146) (w 0x16a0e7c26f051a 0x10c40e7480f8052 0x249a0e7c9210232 0xde444d481180e2))))))) (q (q (q (q (q (q (w 0x248606586da914b 0xa72493c3811145 0x229449381cf05b6 0x15b424e41cf84de) (w 0x24ae1c085069253 0x23a2496c3810a11 0x24be26c81f70196 0x1172498c5870375)) (q (w 0x11cc31f86630c76 0xb9c0af822f05fe 0xfd42a485450892 0x189433b85270a56) (w 0x185c33986590cca 0x136427c83690c26 0x2ea173c3e30a1e 0x314474463b801e))) (q (q (w 0x24d626c81fd1267 0x12dc23980ed0c1d 0x7bc0db82ff02ee 0x15143f1844902be) (w 0x193c293852b07ea 0x18b433286250cee 0x185c30d86730cb2 0xcfc45b85930c26)) (q (w 0xe6c28784d909f2 0xc441c0829c836f 0x183e1ef81b68b27 0x109445286cd0d9e) (w 0x11ca309c1cf051a 0x1f8c331822f0c7e 0xb3433b85f90a8a 0x185c1cf83970cb2)))) (q (q (q (w 0x13e4287836905ce 0xf8c0db87690f42 0xb9e19083f4836f 0x73c1468425036d) (w 0xa7417e88a50c26 0x9bc26f85070702 0x24bc2bd8754836f 0x22940db879b0736)) (q (w 0x184c1f181cf0a1e 0x184e45c8624836f 0x24bc1fc84a7106d 0x1d8a30dc3e10196) (w 0xcfc36e861b0af6 0x22943d4839b0f6a 0x6de0e7828d036e 0x6da2c7c4df0b1d))) (q (q (w 0xfc40741b78ac2 0x148411d85568c37 0x193e01c80968c5b 0x7f4351480f8702) (w 0x24be2718506906f 0x163c49bc3e10d85 0xa34452873b1246 0x6dc0e784310e7a)) (q (w 0x73c2bd8732839f 0x83447b41b7836e 0x88a2c7c1c5039f 0x2314486862d02ce) (w 0x10cc13780f10106 0x71a041c56509c6 0x3c4479462d8216 0x6bc48f88c491e7))))) (q (q (q (q (w 0x138c218826f01e2 0xb6c16c88f30236 0x12f44978381053a 0x9bc07888a5036e) (w 0xdfc49741b791c6 0x1d2c0ea88f48863 0x1f042be87630862 0x20a479c8e3036e)) (q (w 0x1cfc25e892f0b26 0x3c408c872503aa 0x1d5c3dd855904de 0x23cc2b181b70aca) (w 0x8ac2a4408391c6 0x1834295459387d6 0x1c41d283650c1b 0x14a479c4d903fa))) (q (q (w 0x15f428448f58306 0x11543bd891c91ef 0x231a486c45705be 0x12cc214491d8216) (w 0xe941b244b386da 0x248e2718504923f 0x974130819d0fd1 0x183630683509273)) (q (w 0x135c287893b874a 0x24fe1d28350927b 0x27e04e809f10b5 0x14124a0c4ed118d) (w 0x15f44a1c4e106e6 0x251e2098438928b 0x1f6a4a4c4bf03a5 0x252e2b5852b0a1e)))) (q (q (q (w 0x1f944a6c80d06a1 0x8443e981ce929f 0x80c109814c92a3 0xfac2a9874a92a7) (w 0xa441b6495587ae 0x5a405d495789f6 0x11bc238885a82d3 0x256626f874688e3)) (q (w 0x141a4adc413086d 0x20341b6437b86f6 0x13ec148836512bb 0x4c0e3495f867e) (w 0x228a4b0c07d012e 0x65c12f496386fe 0x259e2be88e292cb 0x97c130823512a5))) (q (q (w 0x5344a988dc92d3 0x25ae4b4819f032e 0x18d24b6c3a50a55 0x8c40e946358c92) (w 0x65c0cf811d029a 0x3c40bd811c8c93 0x22a24b8c1d312df 0x13404f4973805e)) (q (w 0x7f41d287fc92eb 0x12c02685d492ef 0x2f405f809d0136 0xdfc280404b8186) (w 0x196430b836a8137 0x15e4284409d8cee 0x17560bd825e8a03 0x8c411a819f0299)))))) (q (q (q (q (q (w 0x254a30bc25d04c2 0x74a32cc969032e 0x225c32b49798236 0x143c32bc4ff0a56) (w 0x1504329489789a2 0xa4427f836912f7 0x202640484fe92fb 0x25ee27f897b06d5)) (q (w 0x8c40a6497f867e 0x260e11b81d29303 0x202627888090fc5 0xd424c2c46d0869) (w 0x972443c4ff110e 0x148a4c3c0e30afe 0x5ec12f84cd0ad6 0x9c413982dd039e))) (q (q (w 0x38c0de84bd0ef6 0x6f64c382010422 0x9c413982dd1175 0x1114220878e8a47) (w 0x51c29188b49177 0xdd44b048b5835e 0x73c3bd890d0012 0x80410880e3116a)) (q (w 0x114c2a848b5835e 0x97c0bd81cf11de 0x83407188b50ad6 0x108245ac1af038e) (w 0x6f445a498988b2 0x117c29c41bd930e 0x114429c87d2916b 0x9840b0814d08ae)))) (q (q (q (w 0x6f24c3c951118e 0x24342c741bd83a2 0x6bc0e98235011e 0x21aa2c7c375037a) (w 0x1dbc004486b82fa 0x14942bb89868edf 0x24fa486c2350462 0x1dec2914987911a)) (q (w 0x260c118890d0012 0x148e07181af12c2 0xd82486c4f512fd 0x134c486497f8102) (w 0x6bc29181d29317 0x163e276858e8a47 0x70a486c3eb1219 0x71a4c6c4bb0992))) (q (q (w 0x97a4c7c4bb0992 0x5fc2a8499182fe 0xa4c9c7e904be 0xec04f458b8b16) (w 0xee06180ad015e 0x74a04fc197039d 0x148a056c2350baa 0x12e448541bd837a)) (q (w 0x1b5c48687ae8a47 0x163c27681bc8bab 0x97c11a81ce837b 0x13b4316458f84c2) (w 0x26561f586cc8c5b 0x7024cbc291085d 0x13e42c949998216 0x11fc23b811c9337))))) (q (q (q (q (w 0x7944cec55103a6 0x8ac3fe499f8476 0x21ce11e88729343 0x18b24d1c46d0aa1) (w 0x1dfc25ec009097a 0x6140e949a5835e 0x146411e8551134f 0x6bc3a784bc9353)) (q (w 0x6f60de89a503b6 0x12f6269833f130d 0x12f247fc8ff038d 0x258c0de44bd89ea) (w 0x261e0f284cc837b 0x7e41d284d71341 0x26ae03e862c934b 0x26b61d281f91341))) (q (q (w 0x91c2f3c5e90bcd 0x2742c949af8cf6 0x26c627c850f07d6 0x26ce0d789a91179) (w 0x247a4dac8ef0aa1 0xe94478491f89a2 0x71c03480810dee 0x13b407a80ef01e6)) (q (w 0x83c388869d0a1e 0x3cc4c187150422 0x1ba4077894101e2 0x15bc11148f1837a) (w 0x70c0e3850500f2 0x76c38684e306fe 0x3bc0a488f10482 0x6f60de813d01e6)))) (q (q (q (w 0x2592478c3b906bd 0x854102814d046a 0x21e439985771283 0x7643a281db07e6) (w 0x243436149b7837a 0x9f420c49b989a2 0x10341c383d308c2 0xcd420987ed081e)) (q (w 0x110439c874106fa 0x76c1f98879088a 0xf4e0de81d90e6e 0x65c0a681b3133d) (w 0x5fc47747ed82c6 0xf5c4aa8555133f 0x97c0b1898b0d86 0xf4c4dc874b046e))) (q (q (w 0x76c1f988790e66 0x7640de89b70e92 0x76c399857f0692 0x225a1e9c1d9037a) (w 0x25c00a81e30726 0x13d439b800900fe 0x26ee39d837512ab 0x9fc0b381e70591)) (q (w 0x1d0419a8413115a 0x47c22284410e72 0x1fb63f6825e83cf 0x26ec3a589bd846e) (w 0x1d2a4ddc1eb0e8a 0x79c4dd856b12aa 0x47c1e9873b06ea 0x76c1f988790e66)))))))) (q (q (q (q (q (q (q (w 0x6f44db874903d6 0x8140a641e783b2 0xa344c243d3842a 0x19d41eb83670a8a) (w 0xcd4334840d0c2a 0x1ce43a0866706fa 0xe9422284410a56 0xf4c3a4850f1372)) (q (w 0x1ccc05689530d42 0x1d140ed83f310f2 0x13d40f581bd03b2 0x79c26784bf0976) (w 0x764399857f067e 0x26f2333c1bd03b6 0x13ac39d49558ad6 0x79c4aa874b0cce))) (q (q (w 0xfcc43c8733023e 0x6f40ec874503b6 0x79e0de81d90e7a 0x1cca333c4d11011) (w 0x76c1f988790c2e 0x79c0de81d90e8a 0x7640ed87330afe 0x25043ec41e7837a)) (q (w 0x7543af80e30f9e 0x20260f381bd0e8e 0x255626d8071127d 0x51609d81450449) (w 0xcfc3f2880d12a9 0x38c3e786590d6e 0x1d1c36c83eb09f2 0x1d1c0ea875f1012)))) (q (q (q (w 0xd42404c1e7037a 0x12c2d486730c12 0xe4c1e086b700e2 0x1c2c3be87cd06de) (w 0x1f8a406c33f09b6 0x1a5440687d9013a 0x5340a7819d02ca 0x9741138231046a)) (q (w 0x13e41f5880904c2 0x7543af80e30f9e 0x2c36c81bd0e8e 0xcfc0f3877f0012) (w 0xf4c0bf860a813b 0x2026262855082cb 0x1f6c11b87ed04b9 0x38c3e7811f013a))) (q (q (w 0x6f43a381d50ebe 0x7543af857f03ce 0x2760f381bd0e8e 0x126c118816f0299) (w 0x104c21a47ed84be 0x8940d98649101b 0xc4418b87ed02c6 0x1f3c08f832b081a)) (q (w 0x5143a381d50ebe 0x1d7c3e78617037a 0x15fc0de874703aa 0x6f43a381d50ebe) (w 0xeec1db83ab05c2 0x25c00a81e30772 0x2743d2837500fe 0x38c3bf87cf0012))))) (q (q (q (q (w 0x6f43a381d50ebe 0xcfc4a7409d83ce 0x192626c89768623 0x2760f3809d0f61) (w 0x8ac28789af0b25 0x258c04e41e789f2 0x16b62f485ac813b 0x140a3bfc9b10d85)) (q (w 0x259c37447ed90a6 0x1b940ec81d50e1a 0x171a04ec1bd013a 0x143c2c941bd89ea) (w 0x154c23f88ee8b27 0x27c30b45c78aaa 0x67c130409f8b1e 0xfac3f1458f841a))) (q (q (w 0x121e2298486929f 0xa72150c26f0541 0x9c41a3429d84de 0xa2e136828a868f) (w 0xa7a08ec0f10239 0x3bc086429f84de 0x25de27188c6821b 0x21aa462c4e31189)) (q (w 0x1e429e486b81de 0x1176224845c8a7b 0x44a088c0e90221 0x3ac0d6411381d2) (w 0xa661338298835b 0x11ca23ac44b08e9 0x113420844738896 0x3ee07380fa8823)))) (q (q (q (w 0x1e1a413c4e9104d 0x1ba447c47878e2a 0x22b627588ac91f3 0x186a482c4e51209) (w 0x13ac476461b81aa 0x25fe277897e91db 0x1f823efc4fb0fbd 0x13c42a447e189f6)) (q (w 0x24fe26b893e930b 0x225a2c9c4f90b25 0x13e44a7489789e2 0x5ae0cd816a929f) (w 0x239a445c26d1115 0x134c48648e78282 0x19c627a8670921b 0x252a49ac3a11269))) (q (q (w 0x13ec4be494b8afa 0x59612a816492fb 0x11c22eac4d30ba9 0x162400144718896) (w 0x16262de81388007 0x4e22dec5bf0271 0x172c0d641398b86 0x16fe2fb82cc835b)) (q (w 0xb322e1c5f90599 0x17fc16645cb8bfa 0xb3630082cc8bef 0x1042176c60305d9) (w 0x193425b44118c62 0x16a633985a8896f 0x12da176c66905d9 0x17a42d344b78cd2)))))) (q (q (q (q (q (w 0x166e2f4859a8b4f 0x16fa2c4c6610b11 0x198c2ec45bf8cc2 0x16f633185bc8bb3) (w 0x16722e1c6630b85 0x1944208459d8ca2 0x17a632286428823 0x17ba2fcc6450c6d)) (q (w 0x191409c45ef8c8a 0x172e32285ca8273 0xa2cfc6230b3d 0x188c2fb40038c46) (w 0x16662ef85988bef 0x16922d9c5df0b65 0x177c2dc45a58bbe 0x17762ef85dc8b73))) (q (q (w 0x222d8c5df0b61 0xb5c00445df8ef6 0x9c6138800885af 0x22136c26d0011) (w 0x98c00445fd8dd6 0x9be137800884c7 0x22139c2730011 0xb7400442d185a2)) (q (w 0x17fe38e800885bb 0x22300c7670011 0x1d3c00446038ed6 0x18c63c180088c47) (w 0x2231bc7770011 0x1cdc00446438ee6 0x193634580088c8b 0xb82004c6a70011)))) (q (q (q (w 0x1c17046518dde 0xb863848650800f 0x17f22efc7090bbd 0x1bb413145fd81ca) (w 0x9ce07a827284c7 0x1042328c4e31239 0x1b842ff441181da 0x180637986008bff)) (q (w 0x188a301c6f70c05 0x1c4431846238dd2 0x198637d876e8c63 0x190a31bc7030c6d) (w 0x1b9432246438dfe 0x1936341864c8c8b 0x234a004c69d0011 0x10fc4be46638196))) (q (q (w 0x59612481648cd3 0xe4c26389890a61 0x92627581e306c2 0x21b2339c3351229) (w 0xb22341c7cf000e 0x882345c3350506 0x14dc24f851d0336 0x886272845f06de)) (q (w 0x1a9e1d2807112bd 0x1bae25c84bf1339 0xb1a377c07f0bfd 0xa443a04709866a) (w 0xa4c2c2471d8e72 0x1cde1b583690686 0x9b43a7c26f0589 0x1dae08181c68ecf))))) (q (q (q (q (w 0x1dde2748773835e 0x1a823bdc4f50fc9 0x10223c1c1f703f2 0x21aa469c3ef0656) (w 0x4bc09681d30476 0x21ae08c84770846 0x13c05e8975017d 0x46421b404f817e)) (q (w 0x104c4bac477123b 0x15540b1899e92fb 0x267e12f825d0aa6 0x59411cc23904bd) (w 0x6744c0416587a6 0x2606130825d032a 0x9724d7c23504bd 0xc6c031416582ca))) (q (q (w 0x26e628c8552936f 0x26ee0ce81950299 0x14524dec22704b1 0xf5c2a7451587b6) (w 0x20741fc49bf88da 0xe541ed85151383 0x270e11b86dc87b7 0x20bc3fc87eb06a1)) (q (w 0x27161fc86270c4a 0x14ec17d83b10d05 0x188a4e3c519108e 0xfc03149c9800e) (w 0x27362af89b89397 0x273e33d85ad0179 0x155a2ebc5d703fd 0x113c29349d1846e)))) (q (q (q (w 0x2756289852a93a7 0x9941a641f183e2 0x157c42349d784d2 0xc942df860493b3) (w 0x114c0c288bc8c0b 0x8342e349db81e2 0x27762b4823704b6 0x14c24e9c44913a5)) (q (w 0x83c35c415382a6 0x84443349df8422 0x11dc24e49e189d2 0x13a410888c693c7) (w 0x279e11b825a93cb 0x27a62ad85750ec5 0x27a43b085690fb9 0x27ae05080bc93d3))) (q (q (w 0x9b24f6c3370585 0x55c0a949ef803e 0x27c623b855682a7 0x2546108871112a1) (w 0x27224f7c0ef13dd 0x190423949c98eba 0xd8417a83d093e7 0x27de23e88b293eb)) (q (w 0x211a32dc6350cb5 0x191c23949f988ce 0x27ee22c849e8c8f 0x27f623d811b086d) (w 0x8dc4ee819f0b8d 0x1c33049dd8ad2 0x8d412d49ff8f5e 0x152c27b84729403))))))) (q (q (q (q (q (q (w 0xac41ff4a038a92 0x8a428b8a028563 0x8a62e1885b0c7e 0x152e2a684a70a95) (w 0xf261e483b50d05 0x171a2a6c51d0a7d 0x26d2501c5690fd2 0x15a40cf81970fd2)) (q (w 0x83c0438866940b 0x147429c4a0789de 0x27064e087e29413 0xf8c505c50f11d1) (w 0x283e1d083f8941b 0x28460cf81970299 0x284e07980ef0385 0x284a50ac3230d1d))) (q (q (w 0xd4250bc69d041e 0x286e1fc8a199062 0x20761fc881d0a89 0x72250ec50f0a89) (w 0x275c3b4435986b2 0x288611e81d2943f 0x3e030800f00bd 0x74a511c10f025d)) (q (w 0x134c1884a25822a 0x12a42578656944f 0x195e44284fe8953 0xfe44748629094e) (w 0x10d404184369453 0x1c13740838a86 0x28ae1ad83b70756 0xf3e1ea82d3079d)))) (q (q (q (w 0x19721eac3e10d81 0x1e44384a2d8c56 0x28c62bd8508945f 0x712519c32307f9) (w 0x23dc38c4a3580f2 0x28de4b985fe91ef 0x158c39789ad0e61 0x158c2824a398ade)) (q (w 0x136451c85089477 0x1f439187210e2e 0x28dc34f85ff00fe 0x142c39786c1012e) (w 0xbc2ff4a3986fa 0xd8251cca39147b 0x28e447b4a3f89c2 0xcfc44348f786fa))) (q (q (w 0x25864b085fe910f 0x75c38b81af09d2 0x108414185fe9473 0x11ac0b085390982) (w 0x8c41e9814d04c2 0x1c642bb84e5046a 0xdf4370872b1472 0x1c82520c8f70e5a)) (q (w 0x1c8c04b864900fe 0x28dc34f85ff005e 0x75c38c82370e62 0x1f404b4649844e) (w 0x290e38b85ff005e 0xdf4520872f0c92 0x192636088f70e5a 0x28f61be8a3d012d))))) (q (q (q (q (w 0xb12520c37d1485 0x15444b8801d0866 0x10ce4c1808d0bfe 0x1c841f583a50621) (w 0x1a42ff807f0e46 0x290e39884f109a2 0x5340f281e10866 0x97412f814502c6)) (q (w 0x1a7c29286e10e56 0x15ac52141e5946e 0x1c6451b869f03ca 0xdf452081b503ae) (w 0x192436088f70e5a 0x81450841e5947a 0x1c642bb825d04be 0x19240f2872f1472))) (q (q (w 0x1cb41be86e10e56 0x137c1bd41e591ee 0x10ce31685fe86f7 0x75c38b81af0116) (w 0x1c641bd86498e5a 0x13fa0f2c1e501c6 0x26ac2ff437b887e 0xdfc28548f7835e)) (q (w 0x1fd627287f48a17 0x185a0b2c23702c9 0x38c2bb89419282 0x142c39681d70e32) (w 0x1b8439588f70e2e 0x1cc44d687229473 0xdfc26f84d71476 0x1a7c3608a390e5e)))) (q (q (q (w 0x26b6071871901b2 0x21d427f866d113d 0x10ca44fc82f0caa 0x26b43244a3b835e) (w 0x28ea4d6c0e30e32 0x28f60eb8717109e 0x29064d680e30e32 0x1c8452089430e59)) (q (w 0x228c3244943935a 0x38c38c8943080e 0x10ce03c8432880f 0x75c324c8f70e2d) (w 0x25860d789609287 0x250e4a189630e59 0x1a7a4d6c9670e31 0x17fc03b8723097a))) (q (q (w 0x29060348a390e5e 0x1c5c47986590d3d 0x101c370872b013e 0x143c4a187190afe) (w 0x1cac30b8a390e5e 0x1c642bf84070dc2 0xc2414e46599286 0x11dc5028435093a)) (q (w 0x205439186590e62 0xfcc370872b012e 0x1c9c209857f080e 0x1c644b3872d087e) (w 0x290e0f2871f1286 0x281421b81d104bd 0x2916370872b08ee 0x1c8432cc6590e45)))))) (q (q (q (q (q (w 0x101c52287310dde 0x10fc39384130afe 0x250c38c89670e5a 0x1fa2522c1e50e3e) (w 0x281424b825f08c6 0x29145214a4788ee 0x281623b8a049487 0x8cc12e81e112e1)) (q (w 0x28142bf84071422 0x1cac37089430e32 0x291611b825e8467 0x1c642bf84070466) (w 0x290439642339286 0x25c5218943135a 0x1bbc39049ad880e 0x26b62038097135a))) (q (q (w 0x1cb4391890d0d81 0x1cc44d6837f102a 0x24361f98a430466 0x1cc2412c37f1049) (w 0x258232cc6590466 0x2054390871709de 0x225c0fd85c092c3 0xe4c39b822f045a)) (q (w 0x1b040f183eb129e 0x2342ff800b002a 0x1504394871b0dbe 0x13c427f86530ff2) (w 0x4c476422d89a2 0x1c9c20985ff0b83 0x1c8c4b0822d087e 0x28e439781e50e3e)))) (q (q (q (w 0x2054390890d080e 0x8cc39883f30cb2 0x16540dd41e58e5a 0x1c844a281e4845b) (w 0x7964a187190cb2 0xdac19e84eb06c1 0xe4c1fb86250a82 0x78c1f083230192)) (q (w 0x1b0427a871f0d0a 0x1c8c0178029002a 0x25c0f287250bfe 0x228c39642338dde) (w 0xda2119c233080f 0x1bbe2a086598522 0x1c9440ac3d50e45 0xdaa4a1c1e5121b))) (q (q (w 0x24424a2c3f91036 0x22c1af494f8646 0x1cba4d6c39312c3 0x24d43938731105a) (w 0x13fc25384f309e2 0x13541fc8629110a 0x28e61f08722905b 0xdaa4d6c9ad1059)) (q (w 0x7f45144a418a82 0x14e2521c4d50742 0xc8c38f4a4988d6 0x18940f183fd0502) (w 0xdac4a285410726 0x1a14060808b0bfe 0xf8427a833d01be 0x2762525c6c10e46))))) (q (q (q (q (w 0x11fc1e9825b091a 0x1a40dd49d98c16 0x9fc20e836101ee 0x1164393843f0e3e) (w 0x1fbc2a8853108ee 0x189c258850d0b2a 0xfe44748a430c5e 0x276439783a103fa)) (q (w 0x1b8439586eb1472 0x143c49a49d989aa 0x22c1b04a4387c6 0x67c24b4a4d84fe) (w 0x1514144810d08da 0x117c3fc84190836 0xff439386250826 0x293438f8323087e))) (q (q (w 0x13c406f86850182 0x6d44d686c107c6 0x1cc4521872f07c6 0x1b040608a4b13b2) (w 0x4324d6c0d70d3e 0x14e41448a4f842a 0x104c22f84190836 0x293438f843f0e4e)) (q (w 0x14344b08393105a 0x6d4521872f135a 0x292c4ec873107c6 0x1b0406080d70d3e) (w 0x139c521872e905b 0x292c4ec8731105a 0x30406b869f0d82 0x143c45f8674905b)))) (q (q (q (w 0x25861d081fd0fc6 0x26b618d8467093d 0x1fe42a4850d1491 0x258439783fb0c4a) (w 0xdba4ecc4d509e2 0x26b44ec839308d6 0xf8c4b0872f09ce 0x8dc0a6873109e2)) (q (w 0x92c12782350462 0x1b84395882d044e 0x1c6406b869f0d82 0x229439684d503ae) (w 0x79439282330182 0x15a45218730905b 0x1b0441685750e5e 0x75c38c80d70d3e))) (q (q (w 0x1c9411988a50e5a 0x12bc49a423383ca 0x35c34f86c112aa 0x7f425788e8905b) (w 0x189c41784db12aa 0x13fa4d6c39b07f2 0x13d41b3834d054e 0x28dc38f8723067e)) (q (w 0x221441689ad0d3e 0x1894314882f0a82 0xe6c26d83f90c4e 0x1c840f28725102a) (w 0x157c0b2482d8466 0xf8c4e6873082cb 0x182a4ecc3d70d82 0xcfc3914a378abe))))))))) (q (q (q (q (q (q (q (q (w 0x2424313882f0bd6 0x1c944ec80d70d3e 0x25062ba894093b3 0x1cac416872f13b2) (w 0x8cc39081e50dc2 0x1dc0148096905b 0x314064869f0d0a 0x276606085ff0d82)) (q (w 0x20b60f28725105a 0x2512524c5650a11 0x293619f8a4b89f2 0x27643608a390e46) (w 0x1c8c48c8a4c9473 0xe6c51c49198e62 0x141251cca490e62 0x28e439784dd0ae2))) (q (q (w 0x794392882d0e5a 0x2712416c2330e42 0xe6c26d88e90372 0x8cc39089d90a1e) (w 0x1c9436083e3044e 0x20b411b873103ca 0x1c41ce89c49473 0x136c06080d70d3e)) (q (w 0x11403b80ba9493 0x24641c9839d0d3e 0xf4c52485ff13b2 0x1b041f18a390e5e) (w 0x8c411b814d0e62 0x1cac4168227046a 0x1c840f287250dc2 0xa42ff40458466)))) (q (q (q (w 0x1c640eb84068467 0x264c4a94045808a 0x13b429e44078426 0x1160228648905b) (w 0x19262c787e904b9 0x1c9a48cc0c50d81 0x219a4c9c71f087e 0xe4c4a249d980d2)) (q (w 0x13bc04088669473 0x23a425789449493 0x29460d7862c949b 0x28ea3f8c7f10a61) (w 0xc540294a3b811e 0x16c03182c3032a 0xfd401f82750636 0x189434f8685069a))) (q (q (w 0x150403880c9105e 0x289c4a286c10c2a 0x134c2ff802f06d6 0x13d41bb8721067e) (w 0x1c5c1c0872d0e46 0x189c41785ea80b7 0x30406b83f90d3e 0xcfc392890d00b6)) (q (w 0x1c5c1bb87210e46 0x1a7c06b894080b7 0x16c1cd839d0e5e 0x23dc38b81d70e32) (w 0xddc1c087210e5a 0x79439286e10e56 0x213c4f0405b808a 0x28ec38b490d8e2e))))) (q (q (q (q (w 0x13fc51683f49477 0x1cc2529c4f507c2 0x10642b284590b06 0x1c9c26f84130a06) (w 0x15041a687df04ea 0x189c312882f0fde 0xcfc26b839b07ea 0x8dc375850294ab)) (q (w 0x2582375c57b0dc2 0x97c38b869f044e 0x37c0d3809f12d2 0x135c52a83230d0a) (w 0x13e42bd86e10e56 0x1cba375c6eb0e62 0x1c8440a86eb11be 0x1bae1bc857b0e46))) (q (q (w 0xd5c1448a4f06dd 0x117c20984190836 0x221427f843f0e4e 0x1a1419183fd0c52) (w 0x30406f81b509aa 0x1cac4a084e7121a 0xd24375872d0dc2 0x1cc4523872686af)) (q (w 0x14ac27f850f087e 0x189c31487ef110a 0x25ac34f83a107ea 0x1cac049861703d6) (w 0xd5c39784d10dc2 0x1cc2486c6eb0e5a 0x1c5c34f822712c2 0x27c4b5825f148a)))) (q (q (q (w 0xc8c34280df034e 0xd5c39784d1121a 0x13d41c186e10e56 0x1c7c375872d0e46) (w 0x794392804500b6 0x243627781c486af 0x213e38b884f10d1 0xd24113824d12c2)) (q (w 0x7ac48c88e890d3 0x13441d0886904b2 0x1cbc2b487310a1e 0x1a140d380df0aea) (w 0x272c2ff48698646 0x21a434f8919812a 0xc8c34280df034e 0x21a6375872d0636))) (q (q (w 0xfd420d839302d1 0x18ac275841308c6 0x53421f86790e4e 0x8c412686670fc6) (w 0x1b843958227046a 0x15a439885750e5e 0x1cdc4f9854482d3 0xa3c11785410ff2)) (q (w 0xff448886710c4a 0x108c0e9467189ea 0x1644a9848f0306 0x69c01f82591232) (w 0x1b0433880c90d0a 0x109404a85ff0016 0x1b8438d86df0e56 0x1cc428786eb0e5a)))))) (q (q (q (q (q (w 0x35c2ba872f0ad2 0x60c33487268307 0x134406b807b02d2 0x13d443485750e5e) (w 0x213a0b4c6eb0e5a 0x1fbc29581eb03fa 0x1a7c1d083f50c4e 0x1344287886902d2)) (q (w 0x15d42b4872f0e62 0x1cb439184f506ae 0x1c7c37583830692 0x794392804500b6) (w 0x60e268866882d3 0x794392881502d1 0x118c084841a82d3 0x14fc20a836286af))) (q (q (w 0x19c60e284c50996 0x6de21a81b7086d 0x16c1a485030705 0x13742b6804503ca) (w 0x1140f283490706 0x28f439646eb80b6 0x114375872106f2 0x106a375c1690e32)) (q (w 0x75c51d48158826 0x5a438c80450e5a 0x21a62b08502909f 0xfd425682ad0859) (w 0x23ec31a86250a56 0x185430c85410fde 0xe6c19f84d70fbe 0x1b0248cc29109f6)))) (q (q (q (w 0xf5447046c18196 0x1c9c27d82910d82 0xde4390839b067e 0x1cbc42780450e46) (w 0x1c7c0b487190dd6 0x16e0f2872500b6 0x9d422c84130b21 0x135c3f788fb0a62)) (q (w 0x1c9e27c87e287ab 0xf5431386c107f1 0x250c47b871703ee 0xde4390839b00b6) (w 0x1c64375872f109e 0x794392804502d2 0x16e0c389a6808b 0x29020b4c27f03c5))) (q (q (w 0xff43318625095e 0x20244c143d589f2 0xfe2331c11b090a 0xe4c28686c191a2) (w 0x104c0db46eb8a72 0x213e26f89009013 0x23ba47bc4f90621 0x21cc2aa855300b6)) (q (w 0x245e1b889169287 0x12ce2a086330965 0x22a24b0c54106d9 0x135c4eb49a7805a) (w 0x33c1fc49d78736 0x251251dc3df073a 0x78a51ec3e1018a 0x10d2523c0850502))))) (q (q (q (q (w 0x4140e0429b8536 0x295623b854e949f 0x1fd2023c0470149 0xfbc2aa4a578a32) (w 0xf844704a5988fa 0x29760d1889494b7 0x1a9452fc39d143d 0x1da407180d70ee2)) (q (w 0x146410a853894c3 0x23c2531c46b09ca 0x27d41af48f189ce 0x299606583f893eb) (w 0x21a2533c4e30389 0x27438d486989be 0x29ae2b1850294d3 0x1062536c45f0835))) (q (q (w 0x20843b44a6f84fe 0x2276275889c94e3 0x29ce2bb80e30815 0x29c6034808114e1) (w 0x117c53ac1a3093d 0x5a6040816894ef 0x1a2a504c45f1411 0x139445a4a79805e)) (q (w 0xfb428f8390916b 0xc2c18685548723 0x29f60b0890494f7 0x125a53fc3270939) (w 0x125a540c49f061a 0xb41314a838902 0x2a1e53d849a950b 0xd320b4c37702d1)))) (q (q (q (w 0x1da2446c39b111a 0x131c20c4a5f94be 0x2a2e19a82c89513 0x71a363c3e10d8d) (w 0x76c38d810514e2 0x1cd40d784ed0d8e 0x1db4132826703ae 0x106417d83d094e3)) (q (w 0x131c1a289e103c6 0x6bc29e897f0102 0x18544178a5f09da 0x14f436386a506ce) (w 0x9a413381af09da 0x17aa52fc7710eda 0x13d4134826712ba 0x1b1c3b6495d8eda))) (q (q (w 0x98c10b863a8d8f 0xd344eb83930f02 0x35c4108069012e 0x1cd4132895d0d4a) (w 0xd9c30a882f14be 0x13d4538874d0d8e 0x9a43b6877104ce 0x98c26385c084cb)) (q (w 0x1da4275808d06c2 0xb243b245c184ca 0x1a241fe831b0646 0x98a31dc0c101be) (w 0x170431d809700fe 0x150431282650ed2 0x29c43a686c706ce 0x13d413482670ee2))))))) (q (q (q (q (q (q (w 0x1a2c3b242658eda 0x4b408c8775087e 0x13fc04e81e5020e 0xdb413185410ca6) (w 0x1db427a826904ce 0x2a1453441e584ca 0x4b20f2c26503ca 0x170608382658232)) (q (w 0x111421f871b0eea 0x78c29a8a888c77 0x6bc04081c512fe 0x13543c087690e6a) (w 0x79426784d109a6 0x794451877c83cb 0x1a2626984fe83cb 0x1a2e27f89610ca5))) (q (q (w 0x1da439a807f14a1 0x1d32363c4d309aa 0x21c439a81d71282 0x275c1ce87810d4a) (w 0xddc3b88769143e 0x1bb431d876506fa 0x254049808f0ef2 0x9a41b68615105e)) (q (w 0x98c36382670eda 0xdb42a0865309fe 0x1b1c133876d04d2 0x24043c0463b84c6) (w 0xde43b8876913ae 0x18ec3be84df06fe 0x99c1b68615105e 0x7963b681e504d2)))) (q (q (q (w 0x1df4352c8690f09 0x1db40f284f509f2 0x1b1e272883283cb 0x146422f855b0a6d) (w 0x196c27f473589ca 0xee4273835a8cb7 0x20427781c68ef3 0x2406144826c9067)) (q (w 0x27824aec1e50dda 0x213c3c049618102 0x232435249d793ae 0x1dc2352c26904ce) (w 0x1a963528a1f92c6 0x287c4ae89d70ed1 0x1db43528615105e 0x20bc530874c8d4b))) (q (q (w 0x18540ed809713af 0x1db427a836d0c76 0x7400f82650e36 0x9a41338263002a) (w 0x1a943be84d303ca 0x275a131c95d0ed2 0x25c1b6861503b6 0x18ec3b68015003a)) (q (w 0x9a4376826704da 0x1a943be84d303ca 0x71a134c95d0ed2 0x1db60d7863b89da) (w 0x1a943be84f304d1 0x18cc329868884d3 0x4b421f810f085a 0x54141801f0eca))))) (q (q (q (q (w 0x1da40f2826b04ce 0x1a943be84f312ba 0x98c3ba82690e36 0x7960f286ed04da) (w 0x1db2131c3ef13ed 0xc40964269820a 0x1a9603e86028d13 0x70a376c0770c05)) (q (w 0x213238dc1050362 0x64c24b47758322 0x21361b788cd08f6 0xe742f580c511c9) (w 0x257600f810c91cb 0x20e24ebc21d0d45 0x143c40e49f78826 0x32c33f4a1f8736))) (q (q (w 0x23342a64a5181a2 0x1cc2c5454d829a 0xe6c47d4a5f80da 0x29a6439860a94c3) (w 0x14dc0b781df0299 0x7f444c45378a76 0x7ec29548998a1e 0x2a161bb809694e3)) (q (w 0x3241fe4a898072 0x13140564a8d8646 0x15ac12e8953080e 0x7e447440ad846e) (w 0x26ac2fe44078742 0x8d45124a8f835e 0x2a4e13a841c9523 0x3a427d82910859)))) (q (q (q (w 0xe4c44b4a9581da 0x2040e281eb06c6 0x2243b54a9789de 0x1f43bb408989de) (w 0x40c008812c8ed7 0x1dde1eb836a8023 0x13d42ab83d712f5 0x2a6e19a84989533)) (q (w 0x1af24adc11b12b5 0x20f41b54a9d87c2 0x2a5632d8a94907b 0x182a54fc1091209) (w 0xbdc1454aa188ee 0x143c1ef85449547 0xd961cd8364954b 0x1c6a553c32307fd))) (q (q (w 0x2592554c4ed0402 0x19242c781cf0fd2 0x19261bb889c8b1f 0xa724b2c237111d) (w 0x104c555c4370626 0x253a556c9f70232 0x1af434080c907c2 0xc5418485fd0c36)) (q (w 0xc56151828d053a 0xa7230dc43f1529 0x75c371468188f2 0x11f453f4a95951e) (w 0x2abe083813094ff 0x1b7c0d185fd005a 0x1b9c54786e303b2 0x1bd4452870b152a)))))) (q (q (q (q (q (w 0x2ac62b288e2952b 0x74a041c4770105 0x14843ba4ab38366 0x1bf42b5825f0aa6) (w 0x1f9435e83d707c2 0x2a5438280e50c2a 0x1b9c11b81d90dbe 0x2ad654786e303ae)) (q (w 0x9d42fe81070839 0xd340dc853108b2 0x2b437e839b06a2 0x20bc3f789550d36) (w 0x136438280e5156a 0x75c3738a95067e 0x2a3c37181d90dbe 0x1f941f586bc956b))) (q (q (w 0x1c4c28784b70c2a 0x136407680eb156a 0x2a3c3718a95067e 0x1a6c1f089ac956b) (w 0x38c06b86fd0d7a 0x75c3738ab50182 0x26b654a8a8f0dc6 0x7f403883a51261)) (q (w 0x1b8c26c80e701d6 0x15ec4714931951e 0x2ade4d6870b156b 0x27da55cc1d50dbd) (w 0x2a7448c4abb851a 0x1b7c18a89f70e02 0x24c437e869b03aa 0x1b8c0fb80e906fe)))) (q (q (q (w 0x2a5455b86e7151e 0x26b438589270de2 0x26b438584df0a0e 0xc5646e877481d3) (w 0x1c14072889501ae 0xc5618a826091bb 0x1a6c1ce86fd01c6 0x7ac0dc88dd06a2)) (q (w 0x1b8c26d870501ca 0x15cc3fa4919951e 0xd44038869a9263 0x1b8c26d83930782) (w 0x143449849ad951e 0x3ac32580e90e1e 0x2a3c37184db01da 0x3a4387833f135a))) (q (q (w 0x1b9c10b88dc81db 0x1b8c0ec81d70dbe 0xdf432748dd951e 0x1c2c54e877a8c9f) (w 0x3b607685410dfa 0x3ac0dd85751231 0x1b9c26d870f01ce 0x2a3c37181d90dbe)) (q (w 0x246608385fc8ef7 0x1c434d857511b9 0x1c3c0eb86e70ef6 0x2a3c371833f01d2) (w 0x3b638580ed0b9a 0x1bf435e83e11211 0x1a6c18a80c101c6 0x1b7c38280e511ba))))) (q (q (q (q (w 0x39654786e303b2 0x1a6c0f580710375 0x1b9c2ba88dd01ca 0x20bc2ca862703ae) (w 0x3ac38580ed0c22 0x136c074870f01ce 0x237c072ca8f0dc6 0x3942b680e90e1e)) (q (w 0x141a072c0e90e1e 0x1bd427380e786f2 0x3a6074870f01ca 0x103a075c47f07a5) (w 0xb941d440ed8616 0xb2418482a0862b 0x1a6e13f83a9858a 0x1bc435ec3770072))) (q (q (w 0x39437a84250c36 0x1c2c0ec86df09aa 0x186e54786e301d2 0xa7420989191159) (w 0x104c08c84370626 0x186c38046f193ee 0x1b7c07286f50de2 0x1b8c074870b03b2)) (q (w 0x159428140e5951e 0x13e438984f50e16 0x13d438584df01ca 0x137c38540e981ca) (w 0x1a2230dc0e509ea 0x27dc2fe829d020e 0x1c0440484830232 0x186c53586fd09f6)))) (q (q (q (w 0x13e438984f50e16 0x2a3c3718ab901ca 0x39637c80e90dce 0xa2a074c02d012d) (w 0x9ac20845fd803e 0x10462af8a6284d7 0x1a9230dc55b1541 0xdc433946898102)) (q (w 0x1a962b388d28ce7 0x282236fc4eb122d 0xdf453c46e389ca 0x1bc6276871a8dcf) (w 0x226237ac3b10fed 0x27a41ae46f989b2 0x1bf627389c686bb 0x221a380c4d711f5))) (q (q (w 0x134444f470589ea 0x12a625284a88e17 0x163a387c4f5144d 0x13ec259458f8ad2) (w 0x2b606b80ac8967 0x20f2353c4db0d4d 0x1344514471389f2 0xf561ef83d48e37)) (q (w 0x2a923bdc1db0089 0x134c38247f789f2 0x198e11e86628e0b 0x20261ca83990599) (w 0x1a8a41ec8bb1325 0xbdc1b748878782 0x227e03e86229133 0x22ee27a84fb0f8d)))))))) (q (q (q (q (q (q (q (w 0x1332214c2910851 0xdc420448d38a32 0xa4c1b64371866a 0x13fc51683fe91bb) (w 0xe8c335834c91f7 0x25a335c7ef105e 0x23ea48bc37501c6 0xe8444b49198646)) (q (w 0x40c4c788ec9327 0xf441b1498f8102 0x26b616882dd04da 0x271e1f183e10f69) (w 0x271c36783df0db9 0x3cc26589ac9413 0x2042778105038e 0x293c1078211131e))) (q (q (w 0x33434c498f8102 0x32433e467f8cfe 0x193233fc67f018a 0x102a4d6c693000e) (w 0x206c3f240ed81da 0x289e1cd881b87ea 0x2832514c1191305 0xdfc3cd87ab0736)) (q (w 0x1541fd4a2d86f2 0x16b43158247017e 0x236c337866d0bce 0x1e6a02ac0c70456) (w 0x1541cd83fb914a 0x25c06c87ab138e 0x1b3c3da80c7145a 0x1bec3b7802d00ee)))) (q (q (q (w 0x28b406587aa80ab 0x1a4406a809706fe 0x1b3c03b802d00aa 0x1563da86fb0ede) (w 0x19be25d84c706c5 0x1dbe1fe82e507f1 0xea025c0e50095 0x394238403b81ca)) (q (w 0x162e072858a88e3 0xa2c2c0e50b09 0x3942e2400381ca 0x13e072804e8b8b) (w 0x16221aac0e506a9 0x3942de458981ca 0x4e607281388b7b 0x8a239bc0e50e6d))) (q (q (w 0x39442d422981ca 0x3960728a5e90b7 0x1ec2483c4ab120d 0xde43d849c7909e) (w 0x271c45287d8945b 0x24a649487b2938f 0xa941568a230859 0x1e9434a83530066)) (q (w 0x11cc3ef89c71252 0x181c31f818b064a 0xc6c17f85c310b6 0x112c23683fd0ede) (w 0x6240f284ad0946 0x6dc3e4432582ea 0x12ee28384bb09ba 0x18ac2f18325048d))))) (q (q (q (q (w 0x173c2a0863310ea 0x1fac06585cd0ba6 0x145c28a87e30a96 0xc9611583e30a92) (w 0xff431785ad017d 0x11cc18f83070b9b 0x1e6a2e7c3e30a96 0x27122e9c8030fbe)) (q (w 0xde42e946079012 0x271e2b687a68ba7 0x174c44dc5091136 0x1dbc31285410c0e) (w 0x63c2e7846f08e2 0x14543f187eb0196 0x7540f281d70946 0x16f431f85c906aa))) (q (q (w 0x145c2a5844b02ea 0x54411583e30a92 0x75402283250376 0x1524251890703ae) (w 0x237a0a8c22b07c6 0x226c1bc87a7138e 0x8ac1f187e3031f 0x1ecc15288b688e3)) (q (w 0x213c1a983810f2e 0x20bc2f085411076 0x1fac45182470bc6 0x11c42a484a30fc6) (w 0x8ac1f180cb02a2 0x4c4016886c82a3 0xdac3d844718312 0x17842a083e30b93)))) (q (q (q (w 0x3dc0a88471048e 0x75402283250376 0x241c3f580cb03ae 0x8ac1f185490946) (w 0xc542e5862082a3 0x2a605480bc864b 0x2a418a806d13d5 0xb342df85a50c3e)) (q (w 0xfe41fe876f05fe 0x17842d4844b0153 0x172218ac5e50c56 0xf8c3f588af03ae) (w 0x18a405444718456 0x32c0f284710b56 0x14543f1854b0896 0x8ac1f185490a2e))) (q (q (w 0x75402240a982a2 0xc2db811088e3 0x2f405f80650042 0xb342d289ea8007) (w 0x16142d089ea80cb 0xbfc03245a183ca 0x16b431283fd0ede 0x1c4225861d0a82)) (q (w 0x1614320406580da 0x2324182829308e6 0xbfc40445858fbe 0x16a431283f907fa) (w 0x79422580e50b42 0x1686039806d00e2 0xf8c18382ff0b99 0x9dc1768626860f)))))) (q (q (q (q (q (w 0x55c0aa876f0642 0x169409c85cb1012 0xc6c49441398b46 0x2f42d4862507fa) (w 0x161418381390142 0x624225846d0fd6 0x1cc036807102ea 0xf8c2a581e500ca)) (q (w 0x18140c5885a8273 0x2fa0aac3fd0ede 0xc223842d0046 0x168c2f485f908e6) (w 0x16b431980bd0142 0x32c0aa862f0c4a 0x12ea001c1750896 0x1684437800308de))) (q (q (w 0x1b403884fd095a 0x152428b81e500e6 0x152c23680cb0a2a 0xdac11583e30fc6) (w 0x1943f187eb0272 0x14542a4851703ca 0x8ac1f180cb0a96 0x13f4516879a8007)) (q (w 0x91c001818e8047 0x32c0f281d5062a 0x145c28a87e30a96 0x54411583e30a92) (w 0xfec3d840038152 0x19600184f109f2 0x154039c84f0f65 0x239427c85430d5a)))) (q (q (q (w 0xc25080650fd6 0x1e3a02ac22b07c6 0x1542384065924e 0x286209891c80ab) (w 0x11b402a87c708e2 0x13dc1f1822b0a96 0x49a001c00309e2 0x213c31840558066)) (q (w 0x6242388131020e 0xc33d85e7048e 0x1a5a054c0cb0456 0x213c09cc7970646) (w 0xff449380a90066 0x11c41f186790c56 0x23d2054c0cb0006 0x35409780610632))) (q (q (w 0xc8c34784990066 0x14a4355878908b2 0x136428789350736 0xff418d89270152) (w 0x91c0c4847107f2 0x19d43f786790c56 0x19ec2f388a507c6 0x2a6065822b0006)) (q (w 0x10543ec854d0d6d 0xe6c1ce8101082e 0x1f3c16382c31006 0x54601c82a30726) (w 0x54414683690f61 0x4c40978883022a 0xc6402e41518072 0x117c2a684990092))))) (q (q (q (q (w 0x14a2024c2cf09ca 0x160426c850f13f6 0x126202ec5430fb2 0x41c22f8049090e) (w 0x46408a805d0202 0xcc098812f1106 0x5443ca8a8d0d2a 0xfe41fe83930636)) (q (w 0xf8c1f985430482 0x19dc45786750fde 0x91c0c486790c56 0x75c05487cf08e2) (w 0x8ac001867b0bce 0x269c43640038196 0x1eec00386428093 0x2a62c582cc80bb))) (q (q (w 0x195a0a8c0cf141d 0x127a0aac629094a 0x22620abc33508be 0x3ac51b417585ea) (w 0x132425f898881d7 0x4bc00981288313 0x13c427987ca8027 0x45e0788116831f)) (q (w 0xa44dd804100b1 0xf741ec85fa859f 0xc1e439855685db 0xa2c00a801d012d) (w 0xc561cd8a64802b 0x1fc1fdc37703c5 0xdfc3dd44158502 0x111e08c843c882f)))) (q (q (q (w 0x1caa237c1a30e55 0xcd424a447383b2 0x106a243c45108a6 0x11ca25dc4190bfa) (w 0xb5425d44738346 0x29ba25dc45508a2 0x145e22a845109d6 0x8dc3eb8a090e4d)) (q (w 0x13fc32987f9044e 0x24722abc4d509ea 0x1e4a2c2c45508a6 0x12f435a45a18a2e) (w 0x26622d1c06900f2 0x13a429c45a580fa 0x1e8a29cc45108ae 0x17422d1c0810b46))) (q (q (w 0xb6c16a8453034e 0x110423745a988a2 0x16a41b984ba88df 0x164424a85090576) (w 0x1144229857b09be 0x2742d4437388aa 0x3341ce88fa8b53 0xb5416d805d0d6a)) (q (w 0x22443d184d305be 0x121c28b82bb057a 0x12544ae831b0b52 0x114c0a084190836) (w 0x26b4395845508a2 0xb5416f82db034e 0x1d12243c3730f9e 0x33447d451783b2))))))) (q (q (q (q (q (q (w 0x281c4a886b50742 0x7643a281471492 0x121a2d4c7cf0646 0xdcc3e7846f09e6) (w 0x9fc2d48792890f 0xe6c4ec834e8b53 0x195441785a90f46 0x134413a895d09fe)) (q (w 0x1743e984190836 0x121c2bf857504aa 0x1cac22a84510282 0xb7c16d81a7135a) (w 0x1f3c23784f305aa 0x13b428b425586e6 0x1cac1b987cf04aa 0xdce417834c84ab))) (q (q (w 0x74a237c09d0f75 0x1fc48b4487823a 0x16a603f80968a2f 0x177c2ea802d0f46) (w 0x16de2ea87a28b57 0xda212ac1a304a9 0x6dc02e45bf851a 0x254429c45c992ce)) (q (w 0x106229cc7d3028e 0x1f3a2e5c41b12ba 0x9543e285c908e6 0xb5416d82df08aa) (w 0x26ac2ef425588a6 0x95612a8745035e 0x14fa239c09d0089 0x14e42bb84e9079a)))) (q (q (q (w 0xb7c16a84570fa6 0xce424a43cd88a2 0x6dc29cc7bb0af2 0x14fe22a845108a6) (w 0xcfc26684ef0f45 0x133622a8457067a 0x1f3a2bcc3e10dad 0x1d7429f85c98ef6)) (q (w 0x51c12a81410352 0x115422888ce8a7f 0x14fe2c2853e8b9b 0x111a2e7c1d70e89) (w 0x1d72223c45508a6 0x174e12a85d183ae 0x174c3a284ed0b99 0x174e21f85a08b9b))) (q (q (w 0x21da2f1c76b0bbd 0x32c36b44dd89ba 0xcfc148857911c2 0x1ebc3c9839b09f6) (w 0x1f1445283810f46 0x1d7441287bb0a7e 0x1f3c26e87d304aa 0x17343e788a30b9a)) (q (w 0x90c42787d289bb 0x1e8c3d787930522 0x14fc3e288a50702 0x1f3c2f2c2550eba) (w 0x105c26e87d70b9a 0x74a20bc5cd0f9e 0x51c28384bf047e 0x1f3c26e84170296))))) (q (q (q (q (w 0x121a20bc2550b9a 0x52c28384bf047e 0x150c0a382550a7e 0x114c29c85e5082e) (w 0x50420b81a908a2 0x106a0d4c14704aa 0x6a42e444dd89d6 0x6a620b82550eba)) (q (w 0xb7e16f82db07e1 0x95420b877b0eb9 0x23640ea87448a73 0x1f3c2b082550eba) (w 0x1cac0d487d70a72 0x114448741a9882e 0x1e4a20bc1a908aa 0x14e61be87af0522))) (q (q (w 0x9543ae85cd0ef5 0x95426f87ce84ab 0x6a40a3811d082e 0x143c294411d8a7e) (w 0x6a604081c4828f 0x137c452892b0975 0x105e1d086b484ab 0xf4225dc3df07e9)) (q (w 0x14fe1ad8a3f00f6 0x173622984571215 0x60a2f2c01b0219 0x105c44b418387be) (w 0x9543e781eb041e 0x179e2c48638882f 0x17322f4c5850f89 0x111c3e245cd8ad6)))) (q (q (q (w 0x17e60348268888f 0x115e229845713a1 0x1f3a2fdc33f0cd5 0x1e8a2d1c2550b46) (w 0x1f3c2ea85df0112 0x11cc044c1af04aa 0xa3429c84468bab 0x1f3c1ba85b6888f)) (q (w 0x38c23985ab04aa 0x17543a281d70eba 0x14e63dd82550f9e 0x25c0e080d90445) (w 0x1a2a2d5c02d0206 0xdd422387a309a6 0x133412a87cf09ea 0x1f42d54447835e))) (q (q (w 0x11cc22385df0ed6 0x17343dd814b0282 0x111e29c87d70f76 0x1f3c22385d10e89) (w 0x1f5c3dd85cd04aa 0x1e4a223c7af0a72 0x1144229843f1536 0x1eec12a87cf023a)) (q (w 0x11bc39585e9088e 0x258429e83cc888f 0x6bc29284e90422 0xff40688692879b) (w 0x11be223831b066e 0x47433384171379 0x14e622382550f9e 0x1144229846f0931)))))) (q (q (q (w 0x24243d1446f823a 0x126c2ba87d28b57 0x1f4c2ba84968b6f 0x1ad431585aa8b9b) (w 0x30406b865d09de 0x105c29c84ff10ce 0xf343e984d10b46 0xf7c12a87cf09ea)) (q (w 0x2243bd43cd888e 0x9543e783cd0eba 0x1ec54440898fae 0x60c1cd87930f46) (w 0x7ac11287d3112e 0x50412f82590aea 0x1f5c223811d0296 0x16143e281d70eba))) (q (q (w 0x2243a281d90e56 0x16da0a0c2550f9e 0xff435a831b0df2 0x114c0a080c101ae) (w 0x1d741ef811d08a2 0x18ac32a87ef03ae 0x1d1426a84ff0cba 0x111c3eb84f50112)) (q (w 0x17320a0c2550f9e 0x75c3ae81410aae 0x114422980890e8a 0x111c12a87cf023a) (w 0x113 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4685909879624235917343),(3,1053962173398220933),(4,10470064156),(7,7674638256168252850309),(8,815244452427899013),(9,96768366002309),(10,7969948315127138263200),(17,136903760986196),(29,3166850113202627131669033295454382120826470417),(34,1376296),(35,66498963782546637051822213),(36,9150557930998920880248),(37,47522051017481406482645614444041871364),(39,389300641935232441916208542080817074249745),(42,792726454291169425),(45,16040476847),(46,1008926177124515936),(50,136904633532488),(57,16711123030),(65,140204444541154),(68,139653748162647),(77,17181909217),(78,1843241),(79,9445786914167115235488),(80,15973802153),(81,102265387180181),(82,8117549265122437005452),(84,262470492037476332790507159556),(86,9408893443612687483037),(88,188022797295667),(114,15089819494550180372486),(115,16712106197),(116,972870438983204997),(117,77078356106882335349645474),(118,9445746396616225054880),(125,1315079681447600132),(134,810742502202318980),(136,1324083581899038726),(137,1324114368627269638),(139,8634116660276118233255),(142,1925297),(156,9298059812248247607377),(162,1135011022027219100),(163,14020097521899197530172),(168,12987070831177568362525),(169,14020088509750529368109),(170,1589837196834963539),(171,1153060607928901808),(178,9408979016953409847456),(180,120960574890165),(181,1153052358101770376),(186,1153060606586691772),(192,1153027620096827559),(193,38388007003775089955758153),(196,107764153352301),(199,139653412757623),(212,1098995419684708530),(214,1801471740275482642),(219,1121527164602957921),(222,139654620700759),(224,103366241058964),(229,846776247090651269),(231,8633945525140149616802),(241,990910679573102740),(242,67),(243,314474552120375782775898505247),(248,14020088509750529450013),(259,8633927506343123763357),(272,633901772789709572763544789148),(276,519972560299795235629690440237428496515116),(278,130870499888153826834022420),(281,92368708640808),(284,9445881489758954578080),(289,38388006895679902000398401),(292,7707850503867137802206320746463292),(298,2040043),(305,1153061709319774415),(306,127004935749768),(308,12148088980),(309,26643054691),(310,13221773444),(311,13355991172),(312,14161297540),(313,1859716),(317,262470492037476336092465086468),(325,954875284611965060),(332,12027736546106405347334),(333,1071983720075485385),(334,13826064583),(335,15436677319),(336,15436726471),(344,257520848017045989606123896840),(358,15053020595190753755202),(359,4746561748331088951190638287765637),(360,13758644356),(363,13892862084),(366,14698168452),(367,15772418271),(368,119860593524899),(371,12986944728738600427593),(374,119687567288493311217205314),(387,77078245444454833737531554),(392,35667591746645609616678932),(394,106390084249006641368277023),(402,20605184100368234344513846969725632540),(419,14631469267),(423,1531274456545656852),(426,1842030525603495980),(427,134155586674861),(428,604181540181999570305777287332),(430,8117432152838212583488),(434,102763306875732796166021140),(436,188022797295686),(439,1153060608667254972),(440,9445746397716005167305),(441,15385107025613780828228),(445,13872496543863466156105),(456,9408852908469007302810),(468,1035946675041501320),(484,9335169515514481582200),(487,1135030266232471708),(489,9335106449725394895010),(490,38386973832971928358617119),(493,38387748641265069089865760),(509,990909029500354708),(515,309521886338924840860489351197),(520,140204712665261),(522,120960574890117),(526,15839297700),(529,130857387319462),(532,886400735498763035597200875593),(536,16711950517),(537,815249400364507176),(547,1925216),(555,140203504943297),(558,200118431744044),(567,1585396274940330049),(568,11274821685),(569,1843368),(570,1648386740299874350),(579,1035932379846656168),(596,4612231011163079073852),(601,15237506058024617959494),(603,126035018231867610875183154),(605,12987079838376689066064),(606,37783396443445195127889940),(614,1058445430180470867),(622,129757540425892),(640,16711950552),(645,16980582625),(650,14093884494344469831742),(651,1013427027099844741),(657,1153061708783009985),(667,5192923331761572821935160869372066),(670,1098984424098644125),(671,41875732791398606323322789417916661956),(672,3383639),(677,1720444884026638398),(678,5132053815798301307210009802981533),(700,129199126601815),(705,14020097521899197530204),(706,15772475561),(707,11400650838089163833364),(708,1751958533056086060),(709,1842008532686258180),(710,1126034062429536443),(711,9408893426019696132256),(712,136905037201604),(713,14093884498192089227295),(714,3547445),(715,38386973855493775927328800),(716,3350799),(717,3547409),(718,3252501),(719,3318037),(720,15772328008),(722,12617949317),(723,3547421),(724,972894628238917765),(726,3547423),(728,3350817),(729,3350821),(730,3285287),(732,3350823),(733,3547433),(734,1769972931565568044),(735,188029843783767),(736,127004935520389),(737,14499618272979467206722),(738,1819512527466643500),(739,9445881505702812680354),(740,136355213803585),(741,9003074081739215569064),(743,129204696850497),(745,1058463018541457511),(747,117268165960611931365933084),(748,3219773),(750,3350845),(751,1925252),(753,139103992979625),(754,810742502202318997),(755,1643872141999194156),(757,12544222866021097578525),(759,3285319),(760,2810185),(761,257520848090832965900962103304),(762,3514697),(763,14942340130748496445506),(764,12148088853),(765,126035128930346450903801933),(767,11275370536),(768,13422854216),(769,14228160596),(773,1153061709319880894),(774,309521886338902317915691253780),(775,314474552673922235021151223861),(777,194070111248454),(779,9445786914167584997536),(781,140204712976574),(785,12885983296),(789,3514721),(790,99517748904069),(792,16912515196),(793,3383655),(794,3481959),(795,15436120166),(797,99517749035156),(801,15033466976),(802,12080676916),(803,1837529677708247086),(804,117112082866324),(805,124826092412252981700476978),(806,9664757776),(807,1013420428419661972),(808,136901815607429),(812,1540287703718486089),(813,1616858794599284840),(816,1081430),(817,1153061707843117231),(819,4686036011203080994878),(820,4464634540025644245065),(821,126035128930346450769559629),(823,1022438075987951764),(824,626471412470925673997687627924),(825,123709353959560),(831,85771571437601),(832,131407143305415),(833,1117012568181407864),(836,12147925076),(845,1035946675846848648),(850,1148541614803321039),(851,37782732284096247601995805),(862,126458133029033),(864,314473646569853338256736239648),(867,16980394180),(868,1081374),(879,1013430876733325513),(881,140754468438203),(883,15101141125),(885,2854839791713484819174314355452319999552110624),(886,116558769856596),(887,1860043277261791305),(888,103366643851433),(890,140754468692181),(892,14020097521897922011165),(894,633902378470284644474674446456),(896,15385147558010427047996),(898,4464580490782332067860),(900,1013428676904665224),(901,12581242474750769070140),(903,4464535454786058362900),(905,14094852773213029253207),(909,309521583664748079435978604576),(910,8486403092793753395252),(915,14093884498192559169598),(922,17114833116),(923,983027758704023976658424315908),(935,7969898771130640040068),(947,972888031303368836),(949,139100369002629),(950,12148048020),(953,1098977826223325317),(954,8633945523490613698722),(955,1540353676026765394),(956,9335065929974743187652),(957,11275280449),(959,54406347918650822768468020),(961,810733703222796349),(963,17046732926),(1007,12618036868861838114889),(1008,12618036870511105556559),(1009,14093884498194169839678),(1010,1540295950055694421),(1011,940937193163764747767149928516),(1012,9408893426020367302818),(1013,1720444882952806462),(1014,140754199478324),(1015,3416445),(1016,309520072655047512638869700640),(1017,309521886338974382107604516896),(1018,140754468946140),(1019,14093884498193632993367),(1020,3383679),(1021,14056991008397483294782),(1022,314474553190408551085338230815),(1023,130304208502836),(1024,1157562001754161216),(1025,119305065365576),(1026,119305065463880),(1027,977380080823631924),(1029,9408979022452780179644),(1030,15973802182),(1031,1121506819476553876),(1032,38386973832974677473402909),(1033,274854729019115366590001463342),(1034,134156258173092),(1035,9445881522748867182780),(1036,1148557007965921461),(1037,35666890770370808653717584),(1038,314473646569911886701293961248),(1039,2393611563732978195513216317554708),(1040,36573474423088291454156820),(1041,140204713124056),(1042,17114800353),(1043,9408979012007419617453),(1044,119303454752840),(1045,1157494381789249600),(1046,106115020243101),(1047,3416405),(1048,2892117),(1049,117110136520868),(1050,12654903335411828523040),(1051,7084252354570109820981),(1052,127008761233577),(1054,1035937876733272169),(1055,12581116359116990316576),(1056,977386678698704960),(1057,1144033610820223048),(1058,119303454654494),(1059,9445881522748867313852),(1060,106113676853276),(1061,81919253839900),(1062,5192923327529963504891684208263325),(1063,2072825),(1064,900801844728102964),(1065,136905640345652),(1066,140754468700348),(1067,139104663568468),(1068,139104663273524),(1069,262470492037476332793191841836),(1070,139104663568436),(1071,1153027620231151785),(1072,846776247359185044),(1073,1153061708178522287),(1074,1153061709319372975),(1075,134153036538004),(1076,2089209),(1077,1148546563343458440),(1078,16644079736),(1080,139100368904340),(1081,1148546560659128482),(1082,3514709),(1083,140204713124084),(1084,810736450055700532),(1085,954851638131720256),(1086,88517129191488),(1087,88521222914112),(1088,88521222914078),(1089,11342733448),(1090,3449209),(1091,9335065932722111774748),(1092,140754468847792),(1093,633896030576569881606447734944),(1094,2535600817613557656704286534025284),(1095,1153027620230996128),(1097,106114214838408),(1098,1153060605781213341),(1099,4686036011203080978492),(1102,972894631594893460),(1103,105565264191552),(1104,134155586904269),(1105,2040024),(1106,2040021),(1107,9482747966750613733440),(1108,972865490979455109),(1109,16980582616),(1110,124259109773476),(1112,14130737436900431904838),(1113,1153061709319880926),(1114,140754468946108),(1115,12618144956902162473030),(1116,227055460081734),(1117,136354877857879),(1118,9335106447525834768546),(1119,15385147574505182036028),(1120,13023964333070359429180),(1121,309521886338924839761984585760),(1122,136901345706132),(1123,134153036538020),(1125,1098977826827305021),(1126,9335106447525364908189),(1128,13023973340269748404286),(1129,9408979022453182972082),(1130,3121495),(1131,3514711),(1132,17181909173),(1133,14020097521899197399100),(1134,12618104419007622356999),(1136,292183169190877664491053039648),(1137,2097401),(1138,29319919496391666742583325),(1139,9445804942310728138925),(1140,309521886338924840862301519904),(1141,140753461969069),(1142,124259109470341),(1143,1148555905367113890),(1144,9335065929974743187604),(1145,4612235505416387600413),(1146,13825794191),(1147,38387674840778525259767828),(1148,7084401004151520624668),(1149,299617157098853710880593018912),(1150,141303955308668),(1151,1098977826827509908),(1152,14295802018),(1153,66497856775238581375606917),(1154,139103388934308),(1158,959370086871089300),(1160,3579091736498750930976),(1161,9003002017000365129861),(1162,972894631460675720),(1164,2454463750953809599533817541165073),(1165,1040437078246555688),(1167,102763306898245296610058260),(1168,1134975282328379425),(1169,140754200232117),(1170,136901278269492),(1171,2040009),(1173,16712106185),(1174,17181909193),(1175,16711876789),(1176,139104999973084),(1177,2535603292888472296343974051045405),(1178,37783433305411991298629661),(1179,810701265616691252),(1180,633902377769060657947357741201),(1181,309521886338870791067555569684),(1182,38388006841633956014825492),(1183,12544348966810663755796),(1184,1139539361538523296),(1185,77380661348778229594685602),(1186,35666890770370808653692960),(1187,15503769766),(1188,16443228326),(1189,7707952018577025806112528507043900),(1190,12654988902704767189012),(1191,29319919505393919335858193),(1193,8633945525139679756445),(1194,12544348966810663952413),(1195,1540287703248683081),(1196,134702254981172),(1197,15973802159),(1198,887308094182588581),(1199,35062649212482430412857364),(1200,139102516682933),(1201,2040033),(1202,1153061705292783776),(1203,16711950529),(1204,77379886400854259230048413),(1205,9445786914165840150685),(1206,114852565098911130903347229),(1207,126455716839591),(1208,1035932379846680744),(1209,972888031169323141),(1210,140203236540585),(1211,136901815607460),(1212,127006345150639),(1213,36574359997418665677611090),(1214,17114652841),(1215,972894631594852533),(1216,77379886400860856299815057),(1217,140200686010534),(1218,14093884496545103724606),(1219,9003029036947452944562),(1221,544992735825420373),(1222,124807187701924),(1223,1008923427472842921),(1224,9445809432165856174240),(1225,38388007003775639711350813),(1226,954832946366963796),(1227,886400735498763035596462563366),(1229,14093884496542821785631),(1230,77380661420818231446536354),(1231,77380661294719091952861344),(1232,314474553190408551085539557407),(1233,1153061709118161007),(1234,38388006850642804872568861),(1235,972870438983278725),(1236,1153061709319389359),(1237,12148162693),(1239,1153027619291521184),(1240,4686035992509906690079),(1241,77380661434353220322762914),(1242,77380661366775035649687714),(1243,6493974569610130817105),(1244,1153061709319749822),(1246,869298093987987519),(1247,1153061709117513823),(1248,314474553264218049228617269280),(1249,106115690905630),(1250,2576153251072795879983591515750420),(1252,981897982156210240),(1253,62870636594536924620849285),(1254,1148557008100139198),(1255,14130629332913497563162),(1257,1711436585663029340),(1258,14020088509750529458235),(1259,9334917296341484306460),(1261,1139542110049312935),(1262,1148539963723653282),(1263,869298644079050780),(1264,139101174407316),(1265,1153061707843240112),(1266,139101174407332),(1267,1153061705292939440),(1268,141295700901952),(1270,905332389907144840),(1271,1613989),(1272,1148555359436914878),(1273,1783486482179801134),(1274,5111771402567281864138860839272596),(1275,15503769769),(1276,9445881522748866920621),(1278,15503999151),(1279,119860593524822),(1280,1153027620096835759),(1281,9408893441963420123298),(1282,9408893446911222489250),(1283,117110941851805),(1284,17046446175),(1285,314474553190431072933779046432),(1286,314474553190431071832119705631),(1288,1053948428160475298),(1289,134153036538019),(1290,7822068058931142991945),(1291,1098984424098521116),(1292,13023923784178958221332),(1293,287231409033736142291944603668),(1294,14093884498194169970782),(1295,314474553264276597673174933536),(1296,140199679352998),(1298,104465551450281),(1299,37783285731459403904360528),(1300,1148544911525953705),(1301,40546200512425496146384477260462194850),(1303,16980025501),(1304,16711876801),(1305,12986944728737324990481),(1306,1098981675319574685),(1307,1148557009173881022),(1308,66797505402210504097284128),(1309,106390158035979087915786269),(1310,35666890761360860283920413),(1312,1860051523598999634),(1313,4686035998005518393373),(1314,1153061705292841120),(1315,8117540287063193264261),(1317,38386973864503724296781856),(1318,2535593389368158013301776670228512),(1319,103366241099924),(1320,79171347292193),(1321,299616552193190517850470219807),(1322,1153061709118496990),(1323,140754603188444),(1324,1153061707440578750),(1325,292183169117068167448493293599),(1326,1153060605781155997),(1328,126035128903314407644758076),(1330,12986944728738600329247),(1331,1121499673456427156),(1332,77380661434355422365843618),(1333,140204444647649),(1334,139104597328036),(1336,114852565098911131373051949),(1337,9335065933273747882177),(1338,1153051260939149481),(1339,1153060606787985577),(1341,1153061706366836926),(1342,139103388967085),(1343,1153061706232570032),(1344,140753327743152),(1345,1153051260871901359),(1346,959377232287137928),(1347,77380661366800326631866544),(1348,959377232891216020),(1349,1013428676904648840),(1350,12986944728737324982289),(1352,106114818891945),(1353,15839035461),(1355,4320673239638349344198295624294504),(1356,5172633490888915223061777730953298),(1359,139103388999853),(1361,1067469673342738564),(1363,12986944727637813362705),(1364,106115422920873),(1365,1040455772159926438),(1366,15503786153),(1367,96768365756549),(1368,17114800321),(1369,12752216230),(1370,2040001),(1373,15503532103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507254,get4 s2507254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d740a0c2550b91 0x1f7c23787928297 0x194c32e85410c56 0x13444ba84ff0f8a) (w 0x6bc26685e30fa6 0x9543e784f508aa 0x1d7422380890af2 0x1f3c3ae85cf0296)) (q (w 0xb7c22b414b84aa 0x22422383f30296 0xf7c51340898f5e 0x15d42b487d30fae) (w 0x114c24c84970636 0x13d4223811d08a2 0x12620a5c2550f9e 0xb7e01980390676))) (q (q (w 0x5060a0814b0eb9 0x47409881070bbd 0x114c0a082df0282 0x47422882db05aa) (w 0x4763d7844707e6 0x4743d184450b41 0x50604482550f9e 0x1f140a085850e55)) (q (w 0x1f3c08e87a30ba6 0x192a044c08904aa 0x11342278137035a 0x4de10889d6823b) (w 0x295a0a0c0070c89 0x1cfc3a4874b0aba 0x9e414780a88297 0x1d8451786a2835b)))) (q (q (q (w 0x9e651786ba84ab 0xb56227844d0c95 0xafa16dc4ed10cd 0x1cfa16fc37d066a) (w 0x95439943cd83b2 0x105e23b880c84ab 0x22411b86e910e5 0x11462728816888f)) (q (w 0x1d22229c8870ead 0x9e222ac74b0e6a 0xf0435942799032 0xa4c0d644578f72) (w 0x1b419f836d04ee 0x15d43ab406d87ce 0x8dc4e641ad8ae6 0x11be2bb87c08527))) (q (q (w 0x133607980f103a5 0x1efc35c8237015a 0x14e604487dd0ec2 0x155e2af855d0ead) (w 0x11be2ab846f0ec5 0x155e36289c31399 0x104c2bcc477086d 0x168611b85528b0b)) (q (w 0x1d2a181c30306d9 0x1b6c12a82790aae 0xf5c1f083df073a 0xe4c3bd81d91316) (w 0x1c1404e864304ab 0x2740ec873f1356 0x95612a870484f3 0x27413c81af0e7d))))) (q (q (q (q (w 0x18c212ac25503b2 0x9e63a481af0c5a 0xeb41de82630281 0x1cfc3a5855d0296) (w 0x14642d041418112 0x10620a5c74b0e66 0x27843ab45578982 0x2743bd87bf0e7e)) (q (w 0x168e12a806903b2 0x52a2d5c9e10d89 0x16ac3a587330abe 0xf841ef86db0ef6) (w 0xf5c12a80690b46 0x4320a5c1d91316 0x14342a7425588d6 0x16ae20984188b47))) (q (q (w 0x16de3a087ff09ca 0x5322e4c0890fd1 0x224445414d8112 0x173e04488cc8b9b) (w 0x73a103c089040d 0x2244a941cf8112 0x174e04489688ba3 0x21ca04fc089013d)) (q (w 0x22430b45d58112 0xf4e04483d28bbf 0x26ca2f1c0891179 0x22443545e98112) (w 0x1e04480068bfb 0x24e2302c0891301 0x22450146078112 0x187e0448a108c2f)))) (q (q (q (w 0x163a310c0891455 0x224502458f8112 0x190604489408c73 0x25aa0b2c08902c9) (w 0x2244a146578112 0x2b604480ac8cef 0x29a229bc0890a6d 0x2243ba468b8112)) (q (w 0x1ad6044884c8d27 0xc1a2a6c0890a99 0x22416743078112 0x45e0448116859f) (w 0x52a044c08901d5 0x1f42075c11f0a4a 0x111c4f846d793a6 0x3bc2c7472b8eb2))) (q (q (w 0x15a412e47458382 0x53c504872b1386 0xa642f685d903fe 0xf741f083d706da) (w 0x15a2ecc1eb07be 0x56401281210042 0x16bc0ff80d302a6 0x1d42cf859d0bb6)) (q (w 0x30405585d90002 0xffc298850d0a26 0x9dc17482eb0bf6 0xf840ec833f05c6) (w 0x16ec006834b1316 0x19543f7865f0b36 0x197431586530a82 0x627a84d309fe)))))) (q (q (q (q (q (w 0x54c0ae805100ad 0x3ea010c1ff0266 0x54c22e402582b6 0x44c099845c80a3) (w 0x14c401280510242 0x144c1ff80d30042 0xdb432582a50552 0xcfc2c5806b00ce)) (q (w 0x166c2dd83e103b2 0x18ac32985410cbe 0x1664006827b0cba 0x16c42ee85b90b66) (w 0x18f4176826b059a 0x1fbc36b80010bee 0x13d40a584ff0caa 0xf6426980eb0696))) (q (q (w 0x47c0f2898b07ba 0x1b5c000827b11ba 0x195432987ef0a82 0xd2c006814b09fe) (w 0x79427a84d3067e 0x262c1ec83dd01d6 0x134c4464001823e 0xcfc000814b0043)) (q (w 0x190a000c11f09ea 0x1cfc012c1af1356 0x1c0a02bc09d00a3 0x1ae07887150b0a) (w 0x1aea03ac1cf0381 0x34e0d789dd0a7a 0x402bc1d900ad 0x6ac27688ca8003)))) (q (q (q (w 0x113c3a182d50a5e 0x19543f786530892 0x3ee4ab827a81d7 0xba41ff80ab0a61) (w 0xf740f280fb05c6 0x341cd898b07b2 0x19543f7833f0042 0x197431586530a82)) (q (w 0x2ae27a84d309fe 0x3600681e501f5 0x1d1438a84ed01a5 0x3040f586c30d8a) (w 0xb8c17483ff0a62 0x150431580ab001a 0x194c32e80eb0fde 0xe6c01084ff0caa))) (q (q (w 0x13d4269833f0296 0x403483d703b2 0xf641ef83dd07c2 0x602b811f1316) (w 0x8606b80e30d5d 0x210202bc57f013d 0x1d5a055c09712ae 0x262c36283e108e6)) (q (w 0xe6c38240d3823e 0x12f429e86ae81d7 0x76439f84ed035e 0x11cc00080eb01a6) (w 0x1c3224001823e 0x47c000814a81a7 0x175a000c11f0ef6 0x16c18340eb8b12))))) (q (q (q (q (w 0x12e410c820701f7 0x6bc03c81c70382 0x1bfc39f87c10d5e 0x22c047840a8227) (w 0x209c33b80ef038e 0x4860d784e90aba 0x260a03ac10300e9 0xe4545413381e2)) (q (w 0x54e146836c8297 0x7ac0e381890a61 0x566527810509da 0x56e527820d0c2d) (w 0x97413081990b91 0x626000804482bb 0x7fe07980ef0c75 0x56e03483d702b6))) (q (q (w 0x1a6406b89c304bd 0x9ae1f086c300e2 0x291443c80710041 0x56c2b481a304d6) (w 0x3cc09940218312 0x404231841c8267 0x9ae083878682b7 0x1b72152c0211411)) (q (w 0x1e640ac874b00da 0xa943e080e30c9e 0x1fbc2a0834d04ea 0x13fc32a8653105e) (w 0xcfc03480210fba 0x6240f284f509a6 0xf8436240218e0a 0xaa622385c6854b)))) (q (q (q (w 0xb56145802d0261 0x193c3a8806d0d89 0x194c2a087570e9a 0x1ccc03886a310fe) (w 0x20bc1a6827502b2 0x13fc32a87ef067e 0x1c643b0806909ea 0x8415284d30002)) (q (w 0xf5c14940218e0a 0x1a4c12f41598042 0x85410282e38b92 0xbae071855f02ba) (w 0x98412e82310d25 0xf4c34989ae85db 0x38c1a5c2ed040a 0x282423787c107b3))) (q (q (w 0x56439887150973 0xa940acc0210002 0x13a42f48866854b 0x154a25ec0690dd2) (w 0x114c228821f088e 0x12f439980710d46 0x1d8c382851907ae 0x564152802108de)) (q (w 0x5660eb86c28043 0x7dc29842a587c2 0x114e1348188888f 0x564237c70500d2) (w 0x1d2a0acc02107c2 0x1c31844bd83ae 0x7b40f985c48a27 0xdb455d87408a5f))))))) (q (q (q (q (q (q (w 0x3627a833f001a 0x14c432780d90f05 0x3413b82e90e72 0x1cfc36183e907ce) (w 0xcfc417834d08de 0x19543f786530a82 0x1a427a84d309fe 0x62401081590e0a)) (q (w 0x1c22006c02103ae 0x1e5a0c4c37d0072 0x36432786db00da 0xd3403480710d72) (w 0x194c417854106a2 0x11bc27f87490caa 0x3439787810f7e 0x13d4269833f02b2))) (q (q (w 0x117c20e400d8002 0x3cc07781c680db 0x52e1be814a82b3 0x1a6207dc51901f5) (w 0x132421c42779102 0xf9e2e7845085d3 0xa940eb85250281 0x36010800d08de)) (q (w 0x231a010c0fb0bc5 0x28bc36d4141820a 0xf841cd839d0d32 0x40c32142a5801a) (w 0x231c10d802087d3 0x44c1d287bf09d2 0x439286ff07d2 0x6bc152800d07ae)))) (q (q (q (w 0x4219869e8043 0x17545124113835e 0x1ba40d7821911f2 0x175410388608433) (w 0xa4431b421b847a 0xdb410381cb0c02 0x86c0e981150232 0x15040ff8079035e)) (q (w 0x36432784ff0ca6 0x13d4269833f00f2 0x9a403e800883ff 0x341d2811303fe) (w 0x1f431841138042 0x84089812104f2 0x86006839307ae 0x574101821305c5))) (q (q (w 0x15741f341138ad6 0x7fe010893682bb 0x80e14689f70e39 0x1c5c327871706da) (w 0x150406c8001067e 0xe9435084ff0ca6 0x7fc27a84d30e7e 0x1912109c021001a)) (q (w 0x1a8410982a580ee 0x84e010800d074a 0x14642a9823d02b9 0x139429b415d8aba) (w 0x15742a982e3847a 0x84c3a483e78a32 0x8437281ff0e7e 0x86006839307ae))))) (q (q (q (q (w 0xba20ffc1d710fd 0xa5c3db8a290232 0x9ea109c36d051a 0xa8c3b886430016) (w 0xe0c4d3864284f7 0x9ee357872504f6 0xd4a174c0770c85 0xb3410980e504f6)) (q (w 0x1dc427e833f0692 0x194c2a08655105e 0x841d181ff09fe 0x1abc0008725070a) (w 0x134c006839b074a 0x194c2a0830309ea 0x134c27a833f09fe 0x7fe0eb875681cb))) (q (q (w 0x84006839b01ca 0x64c0cd814c81cb 0x1b1213dc12b0427 0x4cc0b242cd9092) (w 0x75c16686db0d8a 0x3941f0800d073a 0xa4c0ff42cd8042 0xb343df802107ae)) (q (w 0x133408940e581ca 0x2b438c4113846e 0x1a8a056c6e10d3e 0x1d620ffc0e301b2) (w 0xb403b80ab13ee 0xa3431183f3067e 0xcfc329854106da 0x134c08984ff09ea)))) (q (q (q (w 0x7fc00080ad09ea 0x5140cc88ee8157 0x8dc17685a104be 0x1a7435181138ad6) (w 0x840da85250156 0x7fc00080ad07ae 0x1ba40ae40ab81ca 0x2ac29c82930d46)) (q (w 0xfcc006839307ae 0x2ae01081d701ca 0xf5c3b086e907cd 0x3405583a50726) (w 0x840eb80e501c6 0x1cbc1498718815b 0x1c440898760828b 0x26e437482e28227))) (q (q (w 0x44c28c855d0526 0xe4c1eb8001028a 0x8405380e5036a 0x2b400680ab074a) (w 0x502010c02103ae 0x2b610780ab89da 0x1cc43a5807904d1 0x341d286bb0002)) (q (w 0x269c3c340e58042 0x27dc3e541139086 0x13d41b68957051a 0x13fc3298541067e) (w 0x13d426980dd0226 0xe6c3e080010e62 0x8400683a50d76 0x44e0eb8762801b)))))) (q (q (q (q (q (w 0x3601080e5001a 0x39638a84b90ec5 0x343ee876b0f0d 0x12f401080010e62) (w 0x1f74000873101ca 0x364c58021001a 0x26e4305831707e1 0x39600380088043)) (q (w 0x119c098816706dd 0x1cfa0a0c55b0336 0x27dc369414584d2 0x8c6118814c859b) (w 0x74a171c11903a5 0xfac36143038992 0x8c21d1c00d070b 0xb43004231846a))) (q (q (w 0x114c03e86c887cf 0xe8c4c5800d07d6 0x15fc32b43a39316 0x255c14682cc87d3) (w 0xfac19f82cd86da 0x3427f86530a82 0x1b22219c4f509a6 0x10cc365884512e6)) (q (w 0xf7c1d282770d32 0xb32228c00d07d6 0xb3627f86530a82 0x211453981d70d89) (w 0xe4c22886db0866 0xfac1ef83d70746 0x13d41664433801a 0x1c413b864f0d96)))) (q (q (q (w 0xcfc219870500d2 0xfac1ef83a309a6 0xfac1ef86d1001a 0x262c0008045001a) (w 0x9de0c48750801b 0x1fd422f84e50aad 0xe8e0a58750859b 0x1e5c354857514b9)) (q (w 0x89c17144338ea2 0x1fe421485470f86 0x13d427f86530c66 0xb8e226844b089e) (w 0x112429481eb0155 0x1f0a228c743089e 0xa3414b845393ee 0xfac36a446f86da))) (q (q (w 0x13fc32987f90a8a 0x112c22784f509a6 0x10a422944b9801a 0x1ca4226844b09ea) (w 0xa62214c001001a 0x16d42f781110856 0x48422887d08223 0x47403387050726)) (q (w 0xa343dc84290222 0x18cc36a836d07c2 0x194c3f784b70a82 0x134c19f84ff0caa) (w 0x4d4165844f09ea 0x4394844d0896 0x343a184b90faa 0x1504237406787ae))))) (q (q (q (q (w 0xcfc27f80670ca6 0x439484f509a6 0xfa2033c98b001a 0x1d6c3dc811181ba) (w 0x149c35981f70736 0x1c1c22489550a52 0xb8c3c8411d889e 0x3640ae864f0faa)) (q (w 0x1acc38387b908ae 0x4d61f086d48243 0x1f4403480710242 0x6ac0008729023a) (w 0x1fbc226844f096e 0x19c27f8655105e 0x3419f84d309ea 0x54c214406787ae))) (q (q (w 0x194c319833f0a82 0x47627a84d309fe 0x9d409a814b0f71 0x4394806706a6) (w 0x13d427f8655105e 0x4743c8833f09a6 0x1742000c98b001a 0x3617685d30322)) (q (w 0x10c4361406781ae 0x2314386411d8db2 0x1b42090c0ef0dca 0x2aac21c411d823a) (w 0xf7c000811c826b 0x15bc281411d87d6 0x21b20a9c74910a6 0x74c08a82070396)))) (q (q (q (w 0x5760d787db0436 0x3641bf89a70c89 0x441287468357 0x1d1c412874a8397) (w 0x1f0210dc00104d2 0x4540e9823d1412 0x57427181c5040e 0x44ac415d835e)) (q (w 0xb2e49b873e8533 0x4090821b02ba 0x49c0b185d482bb 0x72c16542e383a6) (w 0x47608e85f90e96 0x1b643b589b10fb1 0xcfc3bf41cb90da 0x17e43a389250597))) (q (q (w 0x1a410d436d8002 0x150410183688437 0x1d2218ac3150c4a 0x24ac361831510ee) (w 0x1d1c3a58299062b 0x17e410d873f0002 0x1b1208ec11d06da 0x6bc27181c5041e)) (q (w 0x235c33c85488437 0x143c0e987e5044e 0x83c1038761022a 0x6bc0e284f910e2) (w 0x10a60628a0c86db 0x18c18788f50025 0x1a1c0d0803f00b2 0x1b0c2a08625151a)))))))) (q (q (q (q (q (q (q (w 0x35c32287e5005a 0x203c39c81ab0e7e 0x6ae1c284f901ae 0x3606e857d0019) (w 0x3760bb815f01d5 0x2874295852703ba 0x3ae287839b0fc6 0x6ae39980690355)) (q (w 0xdfc07180e90c89 0x251406286c28863 0x10c439f839d089b 0x1ccc0d586a1070a) (w 0xcfc27c85f90e8e 0x45403a41ab80d2 0x1f6c3af898310da 0x1d8a03ac1af00d2))) (q (q (w 0x866053820f0432 0x188c227ca91039d 0x138c46281c50206 0x1d603481af00ea) (w 0x1ccc3a5856500cd 0x1d0427d844c88a3 0x12fc281444d9452 0x1cfc1ce8937089a)) (q (w 0x159422886a10862 0x1d43a3874b0e66 0x1a4090811d0356 0x286203ac001067e) (w 0x47619f8a3b073a 0x6ae28781f91275 0x9a4218c07d10d9 0x26c43c3444d8002)))) (q (q (q (w 0x74c11e86310d92 0x23141038103022a 0x1e45178a350242 0x419f84e3035e) (w 0x15bc2894207889a 0x141408e81ab00ba 0x2416e82d105ae 0x138c19f807d011e)) (q (w 0x81c226807504d2 0x52411f84cc80bb 0x150c120805d0286 0x234171878680bb) (w 0x2360df81af00fa 0x25dc3c380fd0ba9 0x6bc0e9808d0ca2 0xe944af8600811b))) (q (q (w 0x2431b86311256 0x138c2f1807d037f 0x9a40468119022a 0x1134103805d00ea) (w 0x9c446981be847b 0x8f4328878704e6 0x138c0d7808d0232 0x1134103805d04d2)) (q (w 0x23c411408d80ea 0x52438a8a130446 0x904134808d027a 0x174103844d09c6) (w 0x4056875e80bb 0x8641f5836c811b 0x6bc09081c50436 0x4046807909c6))))) (q (q (q (q (w 0x260c3ed408d80ba 0x73c29581150a1e 0x2b638681af03d6 0x2b40e0810310d9) (w 0xe9449f88750cda 0x1adc21889e10fb2 0x2b619f80010ebe 0x289209ec89f04d1)) (q (w 0x299c47f81cf0462 0x113a0a4c4e3035e 0x23c49741bf835e 0x4f6056813d0292) (w 0x284c126808f0a09 0x4f43748159099a 0x17404680ad09c6 0x24943a3405d80ea))) (q (q (w 0x1741658001011b 0x29ac18a873e815b 0x2b40ae874b0532 0x2b6000805d0e8e) (w 0x2b209ec08f0a0d 0x1cfa056c05d054a 0xcfc08e81ab02a6 0x189c49b8150823b)) (q (w 0x1cfc3a4893f105e 0xa642818a6b0ab2 0x2b4350811d0e96 0x1743a38075067e) (w 0x19b407540ad8002 0xd4430488750ff2 0x15c403340eb8736 0xe1439f80eb0e92)))) (q (q (q (w 0x29c228800d09f2 0x3639986e5067e 0xc42053c57b0a05 0x1cfc1ef80eb873a) (w 0x13e426f85030afa 0x47639980010e8e 0x1a8408e8ab10e95 0x1d1c0568733001a)) (q (w 0x36000807500ba 0x4144f281cb0ebd 0x9a4008886c80bb 0x28843ed4011822a) (w 0x2ac2f1811500ba 0x1760d7870d0fb2 0x174267813d04d1 0x17619f800109ae))) (q (q (w 0x4605580110bc5 0x23203ac1011209 0x400684d700ba 0x1760688aa6801b) (w 0x2361f080cb1289 0x126a056c339081d 0x24140a6411d8902 0x5ec2f186f1131a)) (q (w 0xe409ec12d0262 0xb43184149820a 0x414441813c82a3 0x106c00e8aa2827b) (w 0x3f40a64153883e 0x5760e281c10362 0x6ae3ac85650f95 0x6c635082170e65)))))) (q (q (q (q (q (w 0x62407183350b99 0xb413941c58296 0x4f6082813d14da 0x72e1f683ef0d05) (w 0x2f2103c41314d9 0x26c436c40bd8132 0x124c20e4219867e 0xc408382830262)) (q (w 0x410c87d88437 0x88e01685c08433 0x107211ec4830539 0x1f6a11fc1070506) (w 0x258c00082190ace 0xa0c13283a88533 0x1e5401c886d020e 0x2342fe88ba854b))) (q (q (w 0xcfc43686d9005a 0x1f643de85810736 0xb2e14c82410002 0xc563e089b10da1) (w 0x32c19cc4a711d1 0x23543f2436d811a 0x1b7427c838591b6 0xc541cd8a0906da)) (q (w 0xf7c1c24315867e 0xdb61f0836c870b 0x216a218c3e114c9 0x2fc2a582ff02f2) (w 0x7b41cc839507aa 0x8ac2d6867903e6 0x235c001808d0196 0xcfc3f286db0c3a)))) (q (q (q (w 0xc520f6c3df0f02 0x340fb84db10d2 0xaba17fc2990596 0x7b447e43158be2) (w 0x249c55687c909f6 0xbfc14c87bf001a 0xdcc33a41ed8596 0x1ef42bf875e8533)) (q (w 0x269c35142cb8002 0x1854417895503fe 0x1d8c1f584f90fca 0xdfc2b186230d8a) (w 0x1d5a0ffc33f0afa 0x3416581ff0af6 0x20043ec41ff83da 0x7fe0f6800103fe))) (q (q (w 0x1f8c165c1eb1379 0x235c3f786790a56 0x1f940d180c10c2a 0x13e428783df128a) (w 0xe6c3af84db067e 0x15a43ed42ff8fb2 0x1d7c00681ff05fe 0x117217fc00103da)) (q (w 0x7bc0bb83738bce 0x149c53887f70fc6 0x1fbc2fd86790a56 0x136c3f2861511ae) (w 0x341ef850f0736 0x7fc0f687610ec6 0xbfc2bd82ff0ac2 0x88e111862283ff))))) (q (q (q (q (w 0x94634982511565 0x46412880130f0d 0x6ac11185650e2a 0xbfc0ff84f909f6) (w 0x23bc4d141ab83da 0x4540e8819b085e 0x41c0968131021e 0xa444ab86190c6a)) (q (w 0xcfc2fe88bb0f8e 0x21b401680010e1a 0x201415241ed8002 0x8643ed81ab03da) (w 0x7b6000875f0002 0xcd40c485cd0295 0xcfc1b686d883ff 0xe6c00681f709b6))) (q (q (w 0x1d7c0f680010fb2 0xe9447b41ed8002 0x136c1f486b700e2 0x1f6c36c83eb0e1a) (w 0x86607189650002 0x23cc128c0670d6d 0x20fa152c70d0a1e 0x1adc34a85eb0646)) (q (w 0xbfe06080d701be 0x1f6c36c83e112ca 0x8643de839b054a 0x71210cc001067e) (w 0x7163ca87bd100a 0x1c3436c8a4304a1 0xa96038831084a3 0x17f406b88bb0d6e)))) (q (q (q (w 0x1b641f084db12ca 0x7141cd82510fb6 0x410c87950072 0xd4441883f48433) (w 0x6ac10c800c84a3 0x7b60f680010fb2 0x127a10cc333081d 0x6ac471432f865e)) (q (w 0x174413041ab83da 0x3c409441ed81ae 0xae4097436d81de 0x2a215cc1191072) (w 0x1a52054c297052a 0x1241ea80d50646 0x1e542ba875f0196 0x239435b83490706))) (q (q (w 0x1263de833f07be 0xa5600085730db2 0x414a855b0fb5 0x8a214ac1ab001a) (w 0x2fc2a5830102f2 0x187446b85ad0cf2 0xf5404687e505ca 0x32c1ed83df067e)) (q (w 0x207a0bcc4f90456 0x21b2114c28d04ea 0xa54000821b8436 0x15dc1ef87bc852b) (w 0xa5e292875f1056 0xb961d683bd0d05 0x5e600181f302f1 0x74423582e3108d))))))) (q (q (q (q (q (q (w 0x1f6c4dc85d5039a 0x1b64016810707d6 0xf5c272870d10da 0x73600081ab052a) (w 0x139449884c114d9 0x1c435b83c103e7 0x7ca171c0010f7a 0x22ec17183110726)) (q (w 0x21b4016810704ca 0x73400087bd09b6 0x2152171c1ab001a 0x32c00181eb1472) (w 0x3419f84f90db2 0x73417182950356 0x5fc00943018002 0x173c345811510da))) (q (q (w 0x82009c70d043e 0x14ec23583b50baa 0x14642728013108e 0x239435b40138e1a) (w 0xc043ed86d90026 0xa540d5800d067e 0x73417183f30002 0x173c1098a828027)) (q (w 0x84c540417f8416 0x5fe22f817f0dc6 0x189c1fb831b14ed 0xe7436c882f07c2) (w 0xd2c35b80c10bd6 0x1d7c386833f00ce 0x6ac00682e30026 0x96a009c2950002)))) (q (q (q (w 0xfac36841cd8462 0xa5655687b68417 0x238c009856d0355 0xb8e03886ba8357) (w 0x97c24e818707a5 0xfd4060831b04c2 0x10442e443019436 0x97c06083f6875b)) (q (w 0x154418b89b8876b 0x26ac31143178a32 0x42411843bd835e 0x74c0c0848687b7) (w 0xfa623385c88303 0x211a226c92b1559 0x1a0a1f4c61b07d2 0x202c17d844f870e))) (q (q (w 0xc5c24283d3108e 0x10442e489b9146e 0x2ea17dc4e50e1a 0x107c20c80170a66) (w 0xa2c10a81748823 0x106420d801f12ba 0x114620984e508be 0x85c35b807101d5)) (q (w 0x35c1ce86b688a7 0x29f411842ff85fe 0x35c44a825d08af 0x1c3436c88e50d6e) (w 0x104c19f84db08a6 0xbec3ed83df037a 0x114e42780010f8e 0x11760d789ab10d9))))) (q (q (q (q (w 0x213c229846b8e8e 0x6d422844538002 0x982237c3490546 0x256a22bc25d08ae) (w 0x8541e982311322 0x1ef222bc41308ae 0x4c3968453013a 0x1b62009c84f0002)) (q (w 0x35c35b845391ca 0xa0c03b84108907 0x10ea208c86d09ca 0x15d4009417b82f6) (w 0x106412a841e8027 0xcfc241845684ab 0xf7c42787c70e1a 0x13e426d82a4894f))) (q (q (w 0x139412a42a587be 0xa961ce82a484ab 0xa9435b82170821 0xf7c25384830826) (w 0x213c3ca87c7067e 0x15dc0e284728823 0x11cc3de41c58f7a 0x15dc071834b0907)) (q (w 0x213c38684110f7a 0x20ac17d87da8823 0x1f1c292841105f7 0xd2c2374411909e) (w 0x1c3419f83df05fe 0x38c386864088df 0x11bc3de84a7909e 0x104417d8575109e)))) (q (q (q (w 0xbee42787c70a4a 0x1c344f0808b08ad 0xa0c085841e8823 0x42c0ba828a88df) (w 0x1d1c2ba8410896f 0xbee42787c705f6 0x104620d89ef0831 0x12e61e9847b1111)) (q (w 0x187a25ec1d90089 0x139453644cf8dc6 0x144e07780f50a0b 0x4ba299c4bd05f5) (w 0x2aca29cc1190122 0x4640978693049e 0xf9a127c88305da 0x93e299824f0072))) (q (q (w 0xbb64418693025d 0xa943c680e308ad 0xbb401c86f30d52 0x8541028217022e) (w 0x1042127c533049e 0x117c27288b50982 0x1ac447287b6854b 0xfac1a5806701c6)) (q (w 0x93c38184bd0da6 0x12e2127c2fb067e 0x81428984118c3e 0xf4c2428a3688af) (w 0x115c1524533875a 0x14f61f088e488af 0x151e37980391105 0x218a2a5c485086d)))))) (q (q (q (q (q (w 0x22d410283d30c3e 0x1f2c28c870308be 0x125a127c24f08ae 0x104222bc61f08f6) (w 0xa9410282110dca 0x4141034411849e 0x1d0410882a4840f 0x12da127c24f0822)) (q (w 0x114420d84190422 0x20f4272841308be 0xbc4186833a8823 0x127c24b80e301be) (w 0x68c22f885504c2 0x11461a482a30822 0x12de0d1836d0971 0x61c176809104bd))) (q (q (w 0xf4c22f8497030a 0x81425b87030346 0x93c151841108a2 0x4e17d80130692) (w 0x1802048c26f13ed 0x189c1fa424f934e 0x20441ce882f0556 0xbee1ef833f0bd6)) (q (w 0xa92009c5750025 0x15d422b44118aea 0x104410283d308be 0x4e00987c30e0e) (w 0x61c18d86270769 0x17ac24b849f105e 0x71422f83df073a 0x716386833f0c3e)))) (q (q (q (w 0x1f6c386861f10c9 0x1c341e98205038a 0x8443a382170d6e 0x1ef20e2c84f0822) (w 0x7142bb829708a6 0x213c19f86b70e8e 0x7162088211042e 0xa5e1768185092d)) (q (w 0xe41e982ed88be 0x1a7c34e84330d26 0xed610b82050a4a 0xe742f588310601) (w 0x1c4269833f07be 0x1c7c0ab87248603 0x10ce01c82ec82af 0x55c21983d90f19))) (q (q (w 0x8141e9861f0602 0xc062a386e082af 0x110420883b502ae 0x55e00981c50002) (w 0xea1ecc8650e61 0x1e4436580af007a 0xcc01c867f0d1a 0x169c2a087e105da)) (q (w 0xe742f586110c12 0xee0b98071067e 0x10cc3c682eb0f31 0x110430f83d90076) (w 0x8140f583d30002 0x55c1da8301042e 0x4220841103ca 0xa5a01dc013038a))))) (q (q (q (q (w 0x1ffc01c83d30d26 0xec39c86e50e2e 0x104410882050a4a 0x4c0e280010882) (w 0x1c342ef403b8aea 0x1ef41ef82fe807b 0xf601e833f01c6 0x1ef436c83e105fd)) (q (w 0x972057c33f01c6 0x1c3401e87db075a 0xf6427803b015e 0x131412d83db0385) (w 0x1c3437188b50c3e 0x213c01e885d0e8e 0xa444088482807b 0x5943ed4157823e))) (q (q (w 0x1d1c057870d02ae 0x97c0c3888882af 0x2bc0ab872d0d26 0x8441e986b70e8e) (w 0x4c01e8205042e 0x15d4427870d0076 0x2be21f8000807b 0x4e009803b007a)) (q (w 0x7a201dc23103a5 0x68c1b6403d871e 0x5964c1871482af 0x125c28d84791391) (w 0x59c0b08175116a 0x104c20d85cb0832 0x11043ac84e508be 0x77c0e94161823e)))) (q (q (q (w 0x188a0bac21303c2 0x1c6422f81c3847e 0x213c3af800102c2 0x8820e2c0130ea2) (w 0xa2c17782f50d6a 0x104c5368419020e 0x10fc3ac845f09ca 0x58438c86e90546)) (q (w 0x53408b854a82c3 0xd240b081c483c3 0x213c009875f0002 0x11ec193849482c3) (w 0x1b8c28d814d1392 0x71622f86e9116a 0x125424b82b302f5 0x9f40e285e308f6))) (q (q (w 0x1d642098a9f0832 0x1ba422284410ea2 0x9ea0bdc45f09d2 0x125c24f89db057a) (w 0x82421f81930ea2 0x104c45a87590bc6 0x414036841b0982 0x1ba422f817b0e32)) (q (w 0x213c009875f0002 0x522036c16109d2 0x1d7a0a4c7190dd2 0x4c399884f03b2) (w 0x117c0e1875082c3 0x5ee00981610e32 0x153423d81930931 0x41c14582f505de))))))))) (q (q (q (q (q (q (q (q (w 0x104c03a8a6d0832 0x10fc17d87590d46 0x58438c817b0546 0xd240d6845f13d2) (w 0x1d7c00086e90a4a 0x1394399806d109e 0x11bc311406d8026 0x11043a887590826)) (q (w 0x4c3af8001088a 0x58603684e9109e 0x58403681490ea1 0x81c3ac41498026) (w 0x1d7c0008149087e 0x1c6403684e9109e 0x532009c01302c2 0x27f41b7806d88ce))) (q (q (w 0x52629d84c10a3a 0xa6a0b0c02f10d9 0x11fc345417b88f2 0x154a0e1c5cf043e) (w 0x1a2c2ea847d089e 0x211c29d846708ca 0x7162ad85190e1a 0x79652b826305c9)) (q (w 0x4c42781d50e8d 0x1dc48141e9808a 0x87e03d86ec840f 0x2872110c1af1355) (w 0x13442c1426389e2 0x9f6276846e84f7 0x16da14bc4d914e1 0x15a44b2429b8a4a)))) (q (q (q (w 0xaf626c84468567 0x5720ffc37d03fd 0x156c0e1415d9426 0xb9606583d48387) (w 0x19aa175c4d714c1 0x1416742ed89ae 0x3ee09d80fa859f 0x25ea054c2670151)) (q (w 0x30c027426789ea 0x13a41e38670809f 0x21e10e80870382 0xb3a061c4e50279) (w 0x50c07d413d81be 0x50e493879881f7 0x1b20e0c2210f0d 0x1b629d836f0a3a))) (q (q (w 0x1cd42ad817f0791 0x8a40a5417f8e1a 0x1220a5c33f0312 0x7ac1c988550436) (w 0x1ef40658003138a 0x7a411583eb09b6 0x1d1c00986d90fb6 0x9d41664049909e)) (q (w 0x20bc1a883530726 0x2ab43e387df0c2a 0xcfc2b9814b0f2a 0x7a41f581bd09b6) (w 0x213c3a386d90fb6 0x11f41e440498092 0x5062ad816b0282 0x19dc0a6803d0041))))) (q (q (q (q (w 0x12fc4d481410baa 0x146438681c3038a 0x3ac35b40218ab6 0xe42fe88bb0042) (w 0x1ef41f0874709b6 0x1240f4884f0db2 0x1e544a687de8043 0x1cd401087c70726)) (q (w 0x136c0f4833f12fa 0x1b643de83e10092 0x792010c84f0e8e 0x213c02480210aba) (w 0xe7406789448043 0xf619f8a2f0d6e 0x86010884f08b9 0x7a400983df0079))) (q (q (w 0x213c3de87db037a 0x7a42748502807b 0x7a422e803d0ab2 0xfb4069403d88e6) (w 0x2ab43a0404987de 0x1f6c0bc86d881d7 0x52e2f1815c8283 0x1ef43be87cd0281)) (q (w 0x8403886b702fe 0x506427803d0026 0x5043a380c30079 0x7c4364141909e) (w 0x15cc1e082cd03e6 0x840a080710d6e 0x444278747109e 0x46427870d007a)))) (q (q (q (w 0x8639284410f6d 0xf639884410f95 0x104c40a81670b95 0x443bd80128283) (w 0x84c47381e082bb 0x5e61ef8a4082d7 0x4e00881d70025 0x2054083851304d9)) (q (w 0x117c209841902ba 0x8fc322417f89ca 0x4c3a0843f0e72 0x57422f80110002) (w 0x109c1b3401182fe 0x52e274814a8027 0x4600880c302b9 0x3c407a85790e29))) (q (q (w 0x13240d981e082bb 0x5fe08c85d503a6 0x78a0e1c237062d 0x21405d41c58036) (w 0x104c4564085807e 0xec41e1868283c3 0x7a60be814c83cb 0x23b20f9c1d70ea5)) (q (w 0x10ea10dc413020e 0x12bc2a2846d0b7e 0x1fe42a083df02f2 0x8a607f8264843b) (w 0x11b411383030879 0xda438987eb051a 0x9962a087f906d6 0xa2414282e104d9)))))) (q (q (q (q (q (w 0x13e408c821c850b 0x1cdc18289f2843b 0xb3e27c83690e26 0x1c4c1b581770fd5) (w 0x15043fc84f9059e 0xf941a0836a859f 0xbfe10d864285f7 0xccc17080070121)) (q (w 0xee420780ed0dea 0x14e2181c57306ea 0x464181814902ea 0x5262b983b909ce) (w 0xb84138826d0ef1 0x3b437a8333000e 0x15cc1ba83b9081e 0x75c374814881db))) (q (q (w 0x3b623980ed01c6 0x11cc076870d0291 0x5d61aa864681db 0x1d5c0d185390c81) (w 0x1ef437f81d7097a 0x52423940ed81da 0x39c07686e50e7e 0x75c39d40e789ce)) (q (w 0x3b600880e70f4a 0x15dc00886f70695 0xc0e27288148293 0x3b43a981490979) (w 0x39c39d87a50f3a 0x75c43d40ed8022 0x39c39d87a501da 0x39c3ce850b0022)))) (q (q (q (w 0xd141ad40ed8022 0xfa20a4c4e70762 0x2a1c1f843178a66 0x1cd42aa83b10a6a) (w 0xe4449434188fe 0x50622f814086a7 0xd021aac4cb03a5 0x1b941e985c90c3e)) (q (w 0xfcc1088215040a 0x10821a0c519116a 0x1724044435986b2 0x58c24d4089842a) (w 0xa121b3c30b08ce 0xb363fa82cd0a36 0xdb639f84bd0f79 0xdbe21085e506c5))) (q (q (w 0x8141e9861f0239 0x1a2c1b388b2823b 0xfb452a420588fa 0x22d426281a886cf) (w 0x1b20d4c4e70422 0x2a0c0a6406d87a6 0x130428e80750426 0x144c3fa82cd08be)) (q (w 0xb8413840758772 0xe3e0d2812e85c3 0x19020ffc0e303fd 0x8144e443ad81be) (w 0x139c1a088470dd2 0x4240a64341836a 0x1b8c26789e51402 0xd043b187150422))))) (q (q (q (q (w 0x474069434188be 0x240208ec2110dca 0x854108836f0dca 0xef4399436f89ce) (w 0x1304261836f076b 0xdbe22f87f510aa 0x1ce438e80270561 0xc9c06086870882)) (q (w 0x34c32083ad0e82 0x84418d86e50282 0x11425e845f023a 0xac61a0874a823b) (w 0x96c1fc822711a1 0x1b94320861f0182 0x42430f81cc8683 0xf7c1a083591426))) (q (q (w 0x1304262850d0562 0x47445a86e3108e 0xe4c22f84f509ce 0x12f41b783c30762) (w 0xfe40aa88e08213 0x4241da411d89ea 0xdb2084c77b097a 0x55608484fd0352)) (q (w 0x4240aa877b0ead 0x4de09b81b08213 0x55636584150d91 0xdaa0d4c0df04bd) (w 0xddc1ad41b1867a 0x6c41af41cd84fe 0x1f7a0d8c07b06ee 0x9fc1fd42b18fd6)))) (q (q (q (w 0xd6619e89128683 0xfcc08485750769 0x1912084c4bd0ef6 0x3041a5435b882a) (w 0x874334875886db 0x2a2403f862286df 0x6c434c43b58ea2 0x9b40f141b18d96)) (q (w 0xf062ba8a74877b 0xd721b6c57506d9 0xe4164435d86de 0x6c21b7c27f06ee) (w 0xc6c1b741b189ce 0xe4c1e383f50d52 0x52419480e48793 0x9fc1bb836f0662))) (q (q (w 0xdaa072c6a90cfa 0x18020a4c60106b2 0xdbc273814900fe 0xdbc36541498636) (w 0x5541c983f50636 0xfc3004155818a 0x85c1a080bb0d1a 0x6c406480e500f6)) (q (w 0x3041da81550792 0x3c402a864c81cb 0xdb40d1800501de 0x21e04386c280ab) (w 0xf0c47d84d501a5 0xc3416683930762 0x68c1e084970636 0xd720aac45f0aea))))))) (q (q (q (q (q (q (w 0xa44329811d0726 0x2ab426a875909fe 0x149406181550e66 0xa8c08484f50022) (w 0x15043fc82b082ab 0x129445889848363 0x6c432984ff0946 0x4741c984550456)) (q (w 0x1494061820301d6 0x3ae0eb82a309ea 0x55208ec0810ed9 0x1b0a075c10901d6) (w 0x3ac0aa81d70186 0x21432240c38212 0x293c3508687078e 0x314064884b026e))) (q (q (w 0xf1c35140eb8182 0x314292805506ba 0x135427f86530192 0x42406180cb01d6) (w 0xdb202ac4f50022 0x30c08486c50a26 0x21c34c40eb80aa 0x15407580cf03ae)) (q (w 0x263c3a840558186 0xa3448840878e72 0xdbc13f831b058a 0x21c061c3770072) (w 0x3ae02a810907e6 0xff41fc83930291 0x194c32e85410c56 0x13d407584d509fe)))) (q (q (q (w 0x9a2075c0550212 0x75c061873910a2 0x154084801101d6 0x2406286c88187) (w 0x304544807f00f6 0x4de06586ca81d7 0x19742a0862b01c9 0x21c26a84ff0ca6)) (q (w 0x15406180eb026e 0x15608483f309ea 0x1b0c35f80810295 0x30e14986c4810f) (w 0x1b0c04381af01f5 0xf5c08480c303ae 0x154504805507c2 0xe413f874e80ab))) (q (q (w 0xcea043c21b06ee 0x125c18682cd0786 0x68c2ba83c1075a 0x1d42061c51308be) (w 0x30c072c759087e 0x15408483f30d7a 0x3ee136841881d7 0x117c209821b0a26)) (q (w 0x42427380eb026f 0x1f2c21f879881d7 0x1d0421f87388293 0x3ac02a81d70297) (w 0x4a202ac1090d7a 0x8242f18213022a 0x144c02a81050156 0x42427381370212))))) (q (q (q (q (w 0xfac25787de80ab 0x3ae3fc85411336 0x258402a83cd0e49 0x4263bd80550eae) (w 0x1af4061413788e6 0x30e09b80550eae 0x15409b81ad00e9 0x15cc03a40c38186)) (q (w 0x30e0eb80c280eb 0x30c39f80810289 0x4dc03a8055026e 0x15417f810880eb) (w 0x15407340c380ea 0x9c4478405580ea 0xdd404081590436 0x30c09b805509ce))) (q (q (w 0x15d43af405580ea 0x212c04b40758ada 0x39e1c583ca8187 0x27f421a88e70299) (w 0x1544260851f0a42 0x8dc2b484770c72 0x4de26884fe8213 0x1d4a0a2c4791019)) (q (w 0x3441fe4155956a 0x6b6100861e82b3 0x80639d80110e79 0x11ca101c3ed0b41) (w 0x15dc37d82098696 0x1bdc104421381c6 0x84c00884a700aa 0x1cea104c57701c6)))) (q (q (q (w 0x14c2109c4d309aa 0x180210bc52d0946 0xd439c421b8442 0x43aa42938d0e) (w 0xb3611086028563 0xa17fc5d51369 0x12ac116432983ea 0x2541148602845b)) (q (w 0x228c3d486f702fe 0x140c23888a682ff 0x137c0bf82cd0e76 0x8a64b1879c82ff) (w 0x1d4c0fb80030d99 0x1e9c166873b1462 0x258c3ce817f109e 0xcee2bd86568663))) (q (q (w 0x1d4c1a5c1f70005 0x1b3452186ab0676 0x258c3ce83310126 0x1bdc0bf884f0f4e) (w 0x23820bfc2cd0e76 0x1fac18e8321064a 0x8ac2c982e50a2a 0xda446b86790196)) (q (w 0x21a43d4432187c2 0x1e741488321064b 0x1e843b4837f1006 0x1e6c27d86cd09fa) (w 0xc920bfc17f0f3e 0x1a3c063818d03ce 0x269c04b87210052 0x87c30186cd0f36)))))) (q (q (q (q (q (w 0x22ac3d381f70d56 0x31e166873b02fe 0x3643ce80030649 0x22ac3d381f7018e) (w 0xb3439d86ab02fe 0xc11440c78d9a 0x31c0fa88690f52 0x55436682cd0e76)) (q (w 0x5560d9861e818f 0x150425989bf06d1 0x4b4016809082ff 0x1543ce418d8232) (w 0x21c1d441b38022 0x10e2043c03904fe 0x80210fc0f101ea 0xa2a100c73d00aa))) (q (q (w 0xbdc0028927114a 0x137c077841f0836 0xb36386822981ea 0x4d217bc45f0605) (w 0x1c0c181c0f501e2 0x75c41986e48643 0x430180ef01e6 0x40f08602864b)) (q (w 0xcc607780050df6 0x1431185470ef5 0xc86190833b8546 0xd6607a80ef09b9) (w 0xcec300843f0649 0x1431182cd0642 0x3bc0798832859b 0x1416686608643)))) (q (q (q (w 0x3d407788ac859b 0xcee0668a32864b 0x421f84410601 0xd762bd892c8603) (w 0x1bec18083250c05 0xdb6002822910da 0x180433483eb0d91 0x8a443684d506da)) (q (w 0x1409987150df6 0xc043304133859a 0x3cc07788330dee 0xd42180c0050dca) (w 0x4cc18043518952 0x3d407781528603 0x71c41982a309c6 0x3cc180870d09c6))) (q (q (w 0x3d607781330dca 0x1c3407a835d0de5 0x78a07ac2cd0602 0x13c40b241338776) (w 0xd42079c0f101e6 0xde429f416589a6 0xdd409941c789c2 0x14840b584348267)) (q (w 0x295423b84c10a3e 0x135c3ec416b8ace 0x1fc1b043018022 0xdb603e866086a3) (w 0x18321c5c0811219 0x161c0dd84b1096a 0x12bc51e43b189ae 0xe6c3ee43b5926a))))) (q (q (q (q (w 0x71600f81c48783 0x36c031830f00b1 0x6560ca85d08787 0x24421e4c8a50fb5) (w 0x1ea218ec3dd063a 0xf0c00343c98792 0x8621e6c3c50766 0xe8448c4219876e)) (q (w 0x1d2a1eac0cd09a2 0xf2413584bd0382 0x9ae0d181288383 0x4ca1a8c28106a1) (w 0xbc164413380f6 0xf262b389e28593 0x127a197c469065d 0xf7c50543d988c2))) (q (q (w 0xc2c17880d287b7 0xefc023430b870e 0x384056404785a6 0xb4e0c3814c815b) (w 0xcae195833301a5 0x199c1eb83750815 0x8043a4832b0756 0x12740b782d2870f)) (q (w 0x1cea169c1df093e 0xcd40a5800d070e 0x97c130822705a6 0x1d1c3a186e50346) (w 0x15fc071847312ce 0xe1e55a8746801b 0x96a1dfc8c107e9 0x8e40f643dd82aa)))) (q (q (q (w 0x65430241ed81ae 0x11842d541958ba6 0xe4c00d83628473 0x1164231827b021a) (w 0xa6c2d5841f0e92 0x9ee209842509d6 0x52a14dc09d0e7d 0x439d43e5866a)) (q (w 0xfb61ba83e98e7a 0xfbe222897d0e2d 0x52a1f8c4f50e79 0x8fa1f7c73907de) (w 0x56c32283070916 0x105c3a084410e2e 0x8fe15b82bb0dca 0x1ccc3618a5114b5))) (q (q (w 0x105c14683370212 0xfbc39f83930dca 0x191414183a8856f 0x1d0422087170072) (w 0x1cf419f823f056e 0x8fe1f8830b07de 0x1cf415bc3df1035 0xe4c18d823f0e96)) (q (w 0x105a11fc3f10e7e 0xe2411f42bb853a 0x1cec10082f10796 0x1b0a183c335047f) (w 0xebc3a586a1134a 0x111438b832b02d6 0xc2c37283070e72 0x8fc1f282010e92)))))))) (q (q (q (q (q (q (q (w 0x8920b5c73b0e7a 0x5412f81df02b6 0x1ccc38b81a304c2 0x1ce4222832b075e) (w 0x1004201820105e2 0xcd40b5823f080a 0xeac1954015847e 0x189211fc01502d7)) (q (w 0x1d2c1ef83f5043a 0x52c222871707de 0x1cfc1c9831b0e72 0x28210ec73d047e) (w 0x13ac20984190916 0xc1e00a821d04fe 0x1ccc084827b0e95 0x1fbc183877b04fe))) (q (q (w 0x1a1c06683ff0c4e 0xe4c18d86e5066e 0xd1410e823f0e7e 0x8fe00a83b30d42) (w 0x110438b8807010d 0xd24372823f0e82 0x5610e82a3002a 0x87400a832701a5)) (q (w 0x294c361401585e2 0x876000873c810f 0x8fe18680a108e5 0xbc406983ab07d1) (w 0x21a11fc23f002a 0x8fc39f83930636 0x8043a484d1002a 0xe4c043423f8e7a)))) (q (q (q (w 0x34a043c74909a2 0x1cfc20183ab14f6 0xbc418d8237010e 0x1cf4000873b0402) (w 0x168a13dc733002a 0x1e0c069852b061a 0xe4c20183bb0756 0x439d82f10616)) (q (w 0x13fc32a87ef0e7a 0x8043a484d1002a 0x9ec11f874109e6 0x9ec043873e84f7) (w 0x5439e82010636 0x12ec0b5873e810f 0x1d2c27f865d0c56 0x1cf4000873b010e))) (q (q (w 0x5411f874109e6 0xc6c100874909a2 0x26c39f40158726 0x543a3873f0806) (w 0x544718746810f 0x5ae23185aa8137 0x229427c82b70e75 0xe4c18d85610e96)) (q (w 0x26c00a8747010e 0x21e36f80158e7a 0xa9204dc70b02c9 0x1d1a0b2c57507a6) (w 0x8fe29289250402 0x98a13dc02f04e1 0x1fbc3fc852701ba 0x225c32a865303ba))))) (q (q (q (q (w 0x13c428784ff0cce 0x98e01589ca81bb 0xa9620680150815 0xade06f81a700c5) (w 0x2f2183c1db0e65 0xedc06940bd8b5a 0x4de09b874881a7 0x51a185c5d104b1)) (q (w 0x61c459414789a2 0x61e28c85530a6e 0x11a069c3ab01a5 0xa2a023c0d900ee) (w 0x7a200cc01905f2 0x101a03bc1df02c6 0xcc1c74163819e 0x9f40a9862c83d3))) (q (q (w 0x190a145c4ed0216 0x188c31887870486 0x261a17cc6030cc2 0xb640e4814d068e) (w 0x106c14e815308c6 0x54e276810b04fa 0x6bc209828b05f1 0xb6607782f68393)) (q (w 0xb64145845f01f5 0x3ee27681af0826 0x76c43641c98392 0x27dc14586230bfe) (w 0x6bc20981c9051a 0x6bc14586308393 0xe6c38742f78826 0x190c364806907d6)))) (q (q (q (w 0x180c330886d0f0e 0x13b44fe81cf10ce 0xbdc20981af0516 0x31450f42f981f6) (w 0x3cc37b86ff07d6 0x1afc37d870d142e 0x72417b82f90e2a 0x1c42079c4ed01f6)) (q (w 0x54c13740fb85b2 0x10dc21a895b01e2 0x11dc0a9c1af0826 0x3ce23980f28393) (w 0x9b420c848911b2 0x11b427684130122 0x104c14581c902a6 0x4ac0794091835e))) (q (q (w 0x122424682b511b2 0xc0c20f841b08ee 0x24407780f1043e 0x13b4209815308da) (w 0x3ce19283028123 0x9b2095c4ed06ad 0x2a5a0a9c41f11da 0x2364318886d088a)) (q (w 0x7044f7845f0912 0x17fc30084770692 0x54c085827113ee 0x104c27681af0d02) (w 0x27bc20c809101e6 0x3cc276841302a6 0x42c0a941c98122 0x13b4209843504de)))))) (q (q (q (q (q (w 0xafa085c09101e6 0x9bc20c848b06ee 0x42c0e4827d04fe 0x13b4209809101e6) (w 0x3ce110826e8123 0x1062085c2b10ea5 0xfb43a34153850a 0x1cec10e87468393)) (q (w 0x54e2758152843b 0x87e3d280110f61 0x5ae275827f02d5 0x9fc0b582c90219) (w 0x1aa086c37703c2 0x5f4477416b887e 0x61a0bec3c914aa 0x5dc50e41878aba))) (q (q (w 0x134c18041e18e4e 0x70e2af81c284fb 0x81a09ec13f0279 0x15fc0ff420781aa) (w 0x73627581cc83ff 0x80a142c55b13f1 0x258c0e442038a3e 0xa2e2af83168393)) (q (w 0x1b20a0c4e50281 0x156c102406d8aea 0x1de03b82d2840b 0xc720bac44b02e9) (w 0x13e4132428f851e 0x86e10d873884cb 0xac63cb843f0f91 0x27dc3a082210c6d)))) (q (q (q (w 0xa7a164c21b087e 0xa7e0eb82c9155a 0x622164c6e70c89 0xb340eb82c901e6) (w 0x4239829f0482 0xa0c15a876681e7 0xe8c3a8884104ee 0xfcc1118759087e)) (q (w 0x3cc37484730002 0x40416a815a81e7 0x1dc19982310313 0x15fc0d1825f04c2) (w 0x7fc239815701c6 0x1de1a4847301e6 0x414554811704d5 0xd9a079c4130256))) (q (q (w 0x287208bc5670a3e 0x17542e340138026 0x5ae0b586f28257 0x88e354843f0d61) (w 0x1c5a13bc0910e71 0x9de13b84450122 0xa0e3cf84410e41 0x1d7c3a980770ea9)) (q (w 0x4402a879e853f 0xa24337841e856b 0x2a12164c4eb020e 0x5d2169c0350102) (w 0x5dc182815f03ba 0x287c3f98a0d0d82 0xe6c28783df09f2 0x7762e68a8a82bf))))) (q (q (q (q (w 0x4d216ac22b0db5 0x1f6209ac1190572 0x18c215cc96300ee 0xbe63a482d98442) (w 0x286a180c7d903ae 0x239406287490bf2 0x19c35c86db073a 0x12f43a440678e22)) (q (w 0x11043e482f785ee 0xc043b080670e5e 0x413e833f0692 0x1efc3ec87dd07be) (w 0xd2417b40678572 0x439784410f92 0x54455742f78fb2 0xbdc180c1a30c62))) (q (q (w 0x19e15c80670b02 0x634158808f0751 0x544318801b003a 0x14f436d401b8e22) (w 0x6c000401d8d72 0x75c13c401b8fb2 0xc0400d87d90ec2 0x23e38881088037)) (q (w 0x1f24047877b0ec1 0x19c00d872f0882 0x238c00dc7d90002 0x23e55a801a80cf) (w 0x1fb400d41518ec2 0x187406580bc84f3 0x5c3f286db016e 0x1e446286310126)))) (q (q (q (w 0x1efc1c9839d0d72 0x2de00d81510572 0xb5405b808d0db5 0x214c0a8833f0a0e) (w 0x23f41ef84f9124a 0x1efc00d80b784f2 0x1cbc0a881d50572 0x6c3e881aa817b)) (q (w 0x35400e4151817a 0x7615c87bf067e 0x2f401981a5155d 0xe044d341ab8c62) (w 0xe7417286b90272 0x6ac31889450db6 0x23f43b084f907be 0xae43df833f0af6))) (q (q (w 0xfda05ec01b017a 0x150431388b70556 0x6ae1ef8609105e 0xa9c1568835116d) (w 0xf7c19f81ab069a 0x19e05e80668357 0x1b6a05ec8690035 0x3543b0813905ca)) (q (w 0x6ac1ce86b901ae 0x136c15c87bf0f2e 0x2fc026852e8273 0x1b6c16a85f70006) (w 0x16b431283fd063e 0x18742a083950732 0x7434b87e5128a 0x54409c835d0ec2))))))) (w 0x2f43ee84f907be 0xcfc3c087d100ce 0x7600d82b90f7e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,4685909879624235917343),(3,119860593524869),(4,10470064156),(6,69521536531968039496376372),(7,7674638256168252850309),(8,16979255381),(9,63477573697288735066695860061899251794),(10,121510062096436),(12,116561655931021),(13,1135043453861421141),(14,9297717507337868451872),(16,8486511172590022500448),(17,136903760986196),(18,15033868384),(29,869292596161462434),(30,9371981909726180876393),(34,1376296),(35,123708816728197),(36,9408852910117267865652),(37,47522051017481406482645614444041871364),(39,47522051017484428944849675546907615249),(40,15033172020),(42,139102516093015),(43,1013416031178473632),(45,16040476847),(46,12986944727637813633041),(50,136904633532488),(53,10939777126),(54,9335151500565344010402),(57,16711123030),(58,141304223694912),(59,123703179010133),(65,140204444541154),(66,66498779238544706290983045),(67,68009936612169125549473844),(68,1148557006153949346),(70,35666890761360860284198943),(71,1135013217291657301),(72,1892533),(77,37783396443447943907213332),(78,1843241),(79,1153027619626959008),(80,15973802153),(81,102265387180181),(82,8117549265122437005452),(83,16712106177),(84,262474421489161483201370275844),(85,12617949353),(86,1153045214430691473),(87,544992185599828041),(88,188022797295667),(91,76171513672770031310250036),(97,7969714090555333836828),(99,16711843924),(105,8302030245798761365556),(110,172884214037729674921246318026000653778972),(114,8486403099393105141824),(115,9298167940976408625307),(116,972870438983204997),(117,124826276812123779788972063),(118,1139537711398125655),(121,127006546501801),(122,1335399),(125,15503483004),(132,140203236270242),(133,954868682239836224),(134,8523355143137142407336),(136,123708011462813),(137,1144019866925080629),(139,140203236532443),(142,14295670948),(144,89620130758708),(149,1153061707238965410),(153,123709353918621),(154,1040455773300588713),(155,113648325013502753336262708),(158,869289845570257029),(160,1139537712002793640),(161,139654687866952),(162,15503843526),(163,14020097521899533074492),(164,9371981927318366920809),(165,8486403092796035375156),(166,102266259734690),(169,1062973771504853198),(170,106114886017186),(171,12953395363),(172,12986944728737795022865),(173,13154754729),(174,15503483006),(175,21104030021518916242819537510156468255),(176,136352931848312),(177,37783433390982036237852701),(178,139101174349986),(180,120960574890165),(181,900809544128471145),(186,4095636594410358423596),(188,15237582626914461999186),(189,127008761307337),(190,5192928277778631289962178324824226),(191,1022615853111144878014089322566),(192,77379738826909367880007848),(193,38388007003775089955758153),(195,77078356151935925957132450),(196,7822338331539808821417),(198,127004935749794),(199,139653412757623),(202,9445602249538553487505),(212,1153027620231053457),(214,869298644079485090),(216,124826276812127629019258942),(217,1139533859148005463),(219,1121527164602957921),(222,139654620700759),(223,869298644079419554),(224,139649050722388),(225,140204712779969),(226,990910679572848773),(227,623997043697225916068012851396),(228,1013429225250422836),(229,9408956494009484279928),(230,120960574963913),(231,869298644079460514),(238,633893310161398322718722752648),(240,115457101809206639326847023),(241,990910679573102740),(242,9335169515514951745656),(243,314474552120375782775898505247),(244,11342758033),(246,9445881489758954471581),(248,14020088509750529450013),(249,954868682239672373),(255,123708548587689),(256,139100301500468),(257,1153061707440677057),(258,1148557007093473442),(259,990895282651799685),(260,16980385985),(261,1008876141962584151),(265,116560313131125),(267,1711436585126035516),(268,9445746394417000456352),(269,13422362676),(270,1117009267900874804),(271,139104865648760),(272,1482885),(273,8486403079601895841820),(276,2039971),(278,130870610820823696716103700),(280,106115691282594),(281,92368708640808),(284,134155922415812),(286,1148549312122781895),(287,16980017204),(289,38388006895679902000398401),(292,7707850503867137802206320746463292),(295,7969894252687471648840),(296,287231409033736142291944996884),(298,9335070422577039343748),(305,62870636635070971340005509),(306,15238051027666000920663),(307,4464634540575400058962),(308,12148088980),(309,106114214838436),(310,13221773444),(311,13355991172),(312,14161297540),(313,1859716),(315,8523296574346384711732),(317,116011966939273),(318,136347294294101),(321,8486457129394494054484),(322,1148557009576493229),(325,9408979022453518377122),(327,436896997912944672),(329,810723254305456144),(330,1008916279036002400),(331,14020088513049064284205),(332,14130728428601531318340),(333,98962489376809),(334,13826064583),(335,1117016416874659904),(336,15436726471),(338,77379554490087313092378676),(340,9445881505701604638784),(345,140200685936800),(346,1139537157682937943),(347,936854835097075848),(348,1135030809477701717),(349,140203236376776),(350,14020088505352482988085),(356,990909027352477829),(357,869291495843684413),(358,1573027),(359,1022576859608056048778350182404),(360,13758644356),(361,959377233696522385),(363,13892862084),(364,16912916604),(365,12617949332),(366,14698168452),(367,123708548628676),(368,981900731069595780),(369,9371648620261259255829),(371,12986944728738600427593),(372,123155839623264),(373,15385147560759206117436),(374,15385147574503101579341),(380,16912449588),(381,1540300899468664919),(383,9445881514497831960738),(387,864790092622233641),(389,58337681351883070110957725),(392,35667591746645609616678932),(394,12654934852911363571780),(400,14295670947),(402,14295834787),(404,4685909879623765975069),(405,1013429776953016372),(407,1153034218039017645),(408,1040442025780912232),(412,309520979644560129890420490272),(413,12986944728737324965905),(416,120960574890132),(421,4686035998006323879967),(423,1531274456545656852),(424,9002984002601856082053),(425,110513871986854),(426,14161526950),(428,15839436963),(429,990909029500223540),(434,102763306875732796166021140),(436,188022797295686),(438,12147925078),(439,117111948648617),(440,9445746397716005167305),(441,4021867631414518071340),(445,13872496543863466156105),(450,2576175540341175249066434193170492),(451,106114952658996),(453,117110606307506),(456,9408852908469007302810),(468,1035946675041501320),(470,139101174251665),(472,37782326446705681499455508),(474,2535593383625649680657895517315101),(478,8117540287060575944836),(479,309521886338924840862301683772),(480,9372080965826292457557),(481,62569032400989367489888392),(486,4482939943200919493154118489407621),(487,1135030266232471708),(489,1139516821281816738),(490,309521584181288440345229762577),(492,140751448678576),(493,314474553190431071833931874336),(494,9445602264933595504802),(499,109962505297992),(520,16980123836),(522,120960574890117),(523,17114652870),(526,15839297700),(529,130857387319462),(532,314474553190431071832119697437),(536,12986944727638753157151),(550,136905574113449),(565,16643981364),(568,11274821685),(569,1843368),(570,1648386740299874350),(579,1035932379846656168),(596,4612231011163079073852),(606,11275280437),(614,1556643),(640,16711950552),(642,16980394148),(649,2072739),(651,1013427027099844741),(657,1153061708783009985),(672,3383639),(706,17114652838),(710,1126034062429536443),(711,1148524019999588512),(712,136905037201604),(713,14093884498192089227295),(714,3547445),(715,38386973855493775927328800),(720,1153061709118423233),(722,12617949317),(724,972894628238917765),(726,3547423),(734,1769972931565568044),(737,14499618272979467206722),(740,1148524020670759074),(741,9003074081739215569064),(744,869298643609600157),(751,1153027620096721056),(757,12544222866021097578525),(761,257520848090832965900962103304),(762,3514697),(768,13422854216),(769,14228160596),(770,9445602263832338890897),(771,77380661164111952100982929),(775,314474552673922235021151223861),(777,194070111248454),(779,1148539963723579554),(784,4949465081598539522601394424545442),(785,12885983296),(789,3514721),(792,16912515196),(793,3383655),(795,15436120166),(796,1148544911525945506),(800,139101174251680),(801,15033466976),(802,12080676916),(804,117112082866324),(806,9664757776),(811,1153027618351874205),(812,1540287703718486089),(813,1616858794599284840),(816,1081430),(817,1153061707843117231),(819,4686036011203080994878),(820,4464634540025644245065),(825,123709353959560),(831,85771571437601),(833,1117012568181407864),(836,12147925076),(837,9445881522748464136354),(845,1035946675846848648),(850,1148541614803321039),(851,37782732284096247601995805),(864,314473646569853338256736239648),(867,16980394180),(868,1081374),(883,15101141125),(885,2854839791713484819174314355452319999552110624),(887,1860043277261791305),(892,14020097521897922011165),(894,633902378470284644474674446456),(896,15385147558010427047996),(900,1013428676904665224),(905,14094852773213029253207),(909,309521583664748079435978604576),(910,8486403092793753395252),(915,14093884498192559169598),(922,17114833116),(947,972888031303368836),(950,12148048020),(953,1098977826223325317),(955,1540353676026765394),(957,11275280449),(961,810733703222796349),(963,17046732926),(1007,12618036868861838114889),(1009,14093884498194169839678),(1010,1540295950055694421),(1011,940937193163764747767149928516),(1015,3416445),(1016,309520072655047512638869700640),(1018,140754468946140),(1019,14093884498193632993367),(1020,3383679),(1021,14056991008397483294782),(1022,314474553190408551085338230815),(1025,119305065365576),(1027,977380080823631924),(1033,274854729019115366590001463342),(1034,134156258173092),(1038,314473646569911886701293961248),(1040,36573474423088291454156820),(1044,119303454752840),(1045,1157494381789249600),(1046,106115020243101),(1047,3416405),(1051,7084252354570109820981),(1054,1035937876733272169),(1063,2072825),(1067,139104663568468),(1068,139104663273524),(1069,262470492037476332793191841836),(1071,1153027620231151785),(1075,134153036538004),(1076,2089209),(1078,16644079736),(1082,3514709),(1084,810736450055700532),(1086,88517129191488),(1087,88521222914112),(1090,3449209),(1095,1153027620230996128),(1097,106114214838408),(1099,4686036011203080978492),(1102,972894631594893460),(1104,134155586904269),(1105,2040024),(1106,2040021),(1108,972865490979455109),(1115,12618144956902162473030),(1116,227055460081734),(1117,136354877857879),(1119,15385147574505182036028),(1121,309521886338924839761984585760),(1123,134153036538020),(1131,3514711),(1133,14020097521899197399100),(1136,292183169190877664491053039648),(1137,2097401),(1140,309521886338924840862301519904),(1141,140753461969069),(1142,124259109470341),(1143,1148555905367113890),(1146,13825794191),(1149,299617157098853710880593018912),(1160,3579091736498750930976),(1162,972894631460675720),(1165,1040437078246555688),(1167,102763306898245296610058260),(1168,1134975282328379425),(1169,140754200232117),(1170,136901278269492),(1171,2040009),(1177,2535603292888472296343974051045405),(1182,38388006841633956014825492),(1186,35666890770370808653692960),(1187,15503769766),(1188,16443228326),(1189,7707952018577025806112528507043900),(1191,29319919505393919335858193),(1194,12544348966810663952413),(1195,1540287703248683081),(1199,35062649212482430412857364),(1201,2040033),(1206,114852565098911130903347229),(1207,126455716839591),(1208,1035932379846680744),(1209,972888031169323141),(1212,127006345150639),(1215,972894631594852533),(1217,140200686010534),(1223,1008923427472842921),(1225,38388007003775639711350813),(1226,954832946366963796),(1227,886400735498763035596462563366),(1230,77380661420818231446536354),(1231,77380661294719091952861344),(1232,314474553190408551085539557407),(1234,38388006850642804872568861),(1235,972870438983278725),(1240,4686035992509906690079),(1243,6493974569610130817105),(1248,314474553264218049228617269280),(1255,14130629332913497563162),(1258,14020088509750529458235),(1262,1148539963723653282),(1263,869298644079050780),(1267,1153061705292939440),(1270,905332389907144840),(1271,1613989),(1274,5111771402567281864138860839272596),(1278,15503999151),(1279,119860593524822),(1280,1153027620096835759),(1283,117110941851805),(1284,17046446175),(1290,7822068058931142991945),(1310,35666890761360860283920413),(1313,4686035998005518393373),(1315,8117540287063193264261),(1317,38386973864503724296781856),(1318,2535593389368158013301776670228512),(1324,1153061707440578750),(1331,1121499673456427156),(1343,1153061706232570032),(1344,140753327743152),(1349,1013428676904648840),(1350,12986944728737324982289),(1353,15839035461),(1356,5172633490888915223061777730953298),(1366,15503786153),(1367,96768365756549),(1370,2040001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc04789210ec1 0x6c05b801d0572 0x22e200dc2b90f7e 0xdaa00ec29107be) (w 0x13625284a107be 0x1912033c1191125 0x25a047c739005e 0x31406e40b780f6)) (q (w 0xf7c0f040bd87f2 0x52c4348746817f 0x255a06ec4250546 0x4e61bd86530a82) (w 0x159c10c80490549 0xcac475817c8093 0x1b9423b81170aaa 0x23c33941178ace))) (q (q (w 0x1dc39e408f8e76 0x1d040a580dd011e 0x3764b18747022e 0x1fbc3c1850d0a55) (w 0x36443c83930a9e 0x124352847d0caa 0x13440e48567026e 0x1cfc4b187470e92)) (q (w 0x4de2b38370822f 0x121a0a8c28703c5 0xf8c360417d80b6 0x1b0c0d5c22b0196) (w 0xe1c399850f09f2 0x184c21841c989fa 0xe6c0e4421987c2 0x1cec4b1873f124a)))) (q (q (q (w 0x726451873d06f2 0x7260e488690e95 0x9e60e481db0e8d 0xe6c064815f0b2d) (w 0x1d2c34386c3067e 0x14c030415f8e7a 0xcdc06f81a7006a 0x10940bd89fd02be)) (q (w 0x1d1c109873b0536 0x104c13c87330392 0x872030c23f0e92 0x1d1c08f806104ee) (w 0xe4c05e40618392 0x197419e862b06c6 0x13c43a184ff04ce 0x7243a384d107be))) (q (q (w 0x43400a8340817b 0x13ac14480bd04ee 0x1d1c10087490e7a 0x1914361807f0392) (w 0x1d2c14d811f0482 0x7243a3830700c2 0x2f6083864480c3 0x1c5c086c6e5031a)) (q (w 0x23bc2c6406180c2 0x424183411f829a 0x43438b80610dca 0x232030c1c90e8e) (w 0x6c19f873f0736 0x13cc39e820100ee 0x7243a380610e82 0x21c1b7408d8d86))))) (q (q (q (q (w 0x19a444e8738810f 0x1914361807f07d6 0x1cf4030874106ea 0x1cec100874909a2) (w 0x4360e48747011a 0x1b0c52383930355 0x19143508739100e 0x1cfc1ef81630cd2)) (q (w 0x1d24268850f021a 0x1d04279873d0402 0x1cec0e4874700c2 0xa3410c410d811a) (w 0xbc1c980150582 0x1ce44038281082a 0x191436183e10cd2 0x134439e80610e82))) (q (q (w 0x23439d82010e92 0x5639f81c90e8e 0xbe42c83b9030d 0x78a043c0870e39) (w 0xabc1c882750146 0x17d439c831b0656 0x4fc32e81370812 0x12409584ff01a6)) (q (w 0x21c2b380dd022e 0x13cc3bd83750e7a 0x13441f980610e82 0x541eb802f0e92) (w 0x23439d810d0e96 0xbe0e487470dca 0x19a4024c08f0e71 0x1cf4268802f0e82)))) (q (q (q (w 0x7243a382010e92 0xbe046801500c2 0x1d0402484f30271 0x134439e833d00c2) (w 0x23401782010e92 0x5600a81c90e8e 0x31440382930185 0xf841fc80c10192)) (q (w 0xd6c3348738805f 0x1d041c9839b0e76 0x8043a484d100c2 0x1d2a024c1c90e8e) (w 0x1843a081830ad2 0x8043a480150e66 0x1912043c1c90e8e 0x110438b81a304c6))) (q (q (w 0x654043802f0002 0x32406286870d42 0xfd41fc831b0182 0x1843a086e50092) (w 0x7243a380150e66 0x2f4098402f87c2 0x110438b81a30072 0x7243a380610e82)) (q (w 0x13fc39c80150e66 0xbc314888506f6 0x13cc100874909a2 0x7243a380610e82) (w 0xc4557402f8e7a 0xbe01786c28093 0x5439981ff0295 0x1843a084410e2e)))))) (q (q (q (q (q (w 0x1dda043c1c90e8e 0x5bc2948617095e 0x1fbc2a0849f08b2 0x1954329832b03d6) (w 0x1d2c27f820313ce 0x13cc37281a3001a 0x1d2426880610e82 0x1ccc2bf87470412)) (q (w 0xbc39f8087002a 0xbc39f84730392 0x9341ec400d8e7a 0x62400c82ef02e2) (w 0x68c231810102b6 0x9740d6825e802b 0x884330402f8af6 0x21e2c7800c80c3))) (q (q (w 0x25c2046c88f08e5 0x32047c25f02aa 0x84400640a3839e 0x1aac1cd89de817b) (w 0xe841ce87a68187 0x1543c540c38186 0x13d427f40d38f2a 0x436048800c81bb)) (q (w 0x230a08bc3b702a1 0x135c0fe85eb095e 0xe6c1ff8627105e 0x15ec049809e826f) (w 0x95c0458a668273 0x1e9a09fc923035e 0x292a0a5c7b30036 0x5461cd833f07be)))) (q (q (q (w 0x30c1ed84a51289 0xf7c0a581eb041e 0x5561ee81808187 0x56e27a84f30f59) (w 0x1ea20afc19f065d 0x11ca0b7c7b500ee 0x1dc3cf417183fe 0x13c346417b8f5a)) (q (w 0xe4c1d385ad015a 0xfac3f187fd0cf6 0x8dc0a786cb0f32 0x1e443b282270462) (w 0x13d4104879709a2 0x1aa41f983491052 0x1bcc2ef81eb0222 0x1e2c071808d0afe))) (q (q (w 0x1e2a046c1710afe 0x5c4046878900ee 0x2b642f8154811b 0x13d40a7c33f1479) (w 0xe743c586cb02ab 0x26e0fe809a82e3 0x20f20b8c1710d51 0x1e2c1c18001049e)) (q (w 0x1e340b880d70692 0x606000878a82e3 0x6040b884bd04ed 0x19a0c0cab5011a) (w 0x5c40c0806787ce 0x320b8c08d156a 0x19c25e4181897a 0x7ac1d08428830f))))) (q (q (q (q (w 0x281c1c586a90d96 0x1e340c3800d035e 0x13440b88789011a 0x1e6437986410f2e) (w 0x27c0c041878ad2 0x19e3798067030e 0x1b2c0698a430f2d 0x1e6204fc0d70d52)) (q (w 0x27e379809f0212 0xe2c0e7824b12f1 0x27c0064181835e 0x1bcc55a80670302) (w 0x5c43c4808d0f1a 0x1e2c1f083b480cf 0x1e5c1d0878f09e6 0x1aa4365878d01a6))) (q (q (w 0x27e3c4821b01ae 0x1e6435481eb1325 0x163c503838b107a 0x1e3400681af131e) (w 0x1bcc32087970f12 0xdac1a180a881a7 0x2c3c58a0906d2 0x34a054c7910c02)) (q (w 0x19c55a809f097a 0x2a2069c08d02e2 0x194c1cf83970a82 0x134427984ff112e) (w 0x1802054c1eb0f32 0xe84354807b0592 0x109c1b441818726 0x19942a087f90fee)))) (q (q (q (w 0xf7c05481810a56 0x1e3c12c81eb0f16 0x1e6428781a309a2 0x1bcc32087970566) (w 0x4040e8826a8153 0x27c06980a90462 0x2ad40b8878900ce 0x19e046878d0de6)) (q (w 0x216a04fc1bf0155 0x71413840a9845e 0x225a069c4ef06be 0x53a0b8c6670596) (w 0x180c36480090736 0xe84355414f8cc2 0xe4c0b441818736 0x134427883db0186))) (q (q (w 0xb6c03080c383d6 0x24ca0b4c0c10116 0x7ac36786ad0742 0x8840a74187841e) (w 0x61c061867f05a6 0x143c26884f1041e 0x53a061c5431412 0x6bc1c584f10b4a)) (q (w 0xb640b480c3105a 0x9400681af00ce 0x25ba012c00d011a 0x30e12d885f0c72) (w 0x27d43d580010f39 0x130c1c6808b0126 0x198c4ce85230042 0x83c0e781bf08fe))))))) (q (q (q (q (q (q (w 0x163c4ee89830186 0x1bfc3e082370ad2 0x6044744021835e 0x22c04984d113ea) (w 0x14341c680c105b2 0x267429183d70986 0x6bc2b4858f13ba 0x834118820f03d6)) (q (w 0x3c40e78185022a 0x170c22d85bc829f 0x10b418284750c7e 0x7c425685110856) (w 0x1fbc31982170a56 0x13fc1d086550ca6 0x1aec3e5818f09a2 0x1f543c2803d0fba))) (q (q (w 0x5cc4bc8115029e 0x43c07881cf0462 0x83c0f58021035e 0x1c5401d4021841a) (w 0x6bc10680211306 0x70427788c68043 0x27c01e414f8f52 0x1ed201ec0910e2a)) (q (w 0x840a7803d0002 0x1334061403d811a 0xf411b85691306 0x6bc04680250042) (w 0x8442084021801a 0x592010c00d0042 0x1eb2012c513046a 0x6cc3d5403d856a)))) (q (q (q (w 0x125c264817c813f 0x139422f81410b96 0x942ba8021036a 0x10441e98197042a) (w 0x9408a8352804b 0x144c033841107a6 0x238c2488134804b 0x104c0db84710826)) (q (w 0x19e4518091001a 0x1d5419f82990fed 0x238c244859104ea 0x20c3b181b708da) (w 0x24400684db0826 0x1d4c42787610736 0x19e03388a5156a 0xdfc39281d50ead))) (q (q (w 0x228c55a8091001a 0x19e26f844d00ce 0x1852041c23512f1 0xcd40ee4091917e) (w 0x4d60bb81748187 0x4400d84d706c9 0x2d607380b48283 0x39e1cb8511077d)) (q (w 0xb820a7c50f0355 0x443aa4165800e 0x1fe400941698ea6 0xd32009c4f70a82) (w 0xea20b9c33f0736 0xf1c52341758502 0x5f6107800c82ef 0x320c2c07b0c91))))) (q (q (q (q (w 0x13dc0a7407980f2 0xdd403f8116829f 0x3f607e800c822f 0x320c3c20d0019) (w 0x13b400640818102 0x1f603e800c8313 0x320c6c4e30019 0x6bc00641038206)) (q (w 0x6560da8224831f 0x32082c1050019 0x25fc0064197918e 0x6ae433800c833f) (w 0x320d6c6890019 0x1db400641af84d2 0x6de4c7800c8367 0x320dfc2210019))) (q (q (w 0x15c00640ab8156 0x7160da825480af 0x32076c1b501d9 0x3cc00641b58642) (w 0x7263b9800c81e7 0x32030c0610019 0xdb4006411d823a 0x4fe09f800c839f)) (q (w 0x32017c02f0019 0x4e400640d381a6 0x223c00a8230801b 0x56239857f03fe) (w 0x5204dc3a50135 0x1c8a00ac0e30df6 0x10fc22287ad155a 0x3a423941398546)))) (q (q (q (w 0x21f400a837500fe 0x1fe33087ab0482 0x3a625284af02c5 0x25b200dc0110035) (w 0x8ca0b1c4d703fa 0x78e04b81dd8066 0x94415682ab1041 0x6c1cd8001067e)) (q (w 0x19344d3868483e3 0x35c0f189450192 0x2ab434f41e387c2 0xe6c0aa41ff8446) (w 0x78c0ff41558036 0x1a40aa838309ea 0xcfc1f0839b03e2 0xd2403b827d0036))) (q (q (w 0x55600084450546 0xa8c0aa82950e49 0x421f844500ee 0x123c007886c82ab) (w 0x1a5447a8605034e 0x5144a384350ba2 0xa3435b80c10192 0x1f6c3078a4302a2)) (q (w 0x104c08689fd0212 0x3e3e3870d0036 0x1a520a2c1890355 0x25c4368a8d0052) (w 0x11ac03886b701ae 0x20bc312836500d2 0x3c3ef86150a82 0xd241f983e10706)))))) (q (q (q (q (q (w 0x9f400d833f0546 0x1ef43868110801f 0x2ab42394097801e 0x150415187df0f8e) (w 0x1ef419f89550c12 0x6c04b86b7001e 0x1f6c11b899e8223 0x252c08883d707d6)) (q (w 0x25540fe88750cda 0xcfc04b86b7074a 0x38c386827d0036 0x554235800f0f7a) (w 0x543d5400f8f62 0x1ab204bc3490736 0x1d5406b887d07aa 0x55603f87548223))) (q (q (w 0x1e2a0d5c9630f61 0x1ec20f1c7b1124e 0x3dc1d841f19146 0x213c0d287b30262) (w 0x7fe1ce81f500e2 0x98c02c832d11e9 0x7a40988661002e 0x7fc35680d5034a)) (q (w 0x1d540f880230066 0x5e3d881ab0f56 0x11643138a930e01 0x136c0fb87f100ba) (w 0xe6c083832301a2 0x7c4011866100e6 0x5c34887550f62 0x5e0d587ab03c6)))) (q (q (q (w 0x6340e781c90cc1 0x1ec405387b1002e 0x4fa00bc7b109be 0x5c238400d801a) (w 0x2ad43aa401780c2 0x42200bc7b1002e 0xf5c38d40238df6 0x1ecc0f5801700fe)) (q (w 0x27fa019c6fb0112 0x1684154851f02be 0xe843c58a7f0066 0x94c04487b30222) (w 0x56c03f85690df6 0x1ab406080170046 0x1d5406f869101ae 0x1e2c02486608067))) (q (q (w 0xcc22081390e46 0x2b43d6801704a6 0x1d542b482370046 0xacc04740338df6) (w 0x1bec11b80230066 0x2452011c7550ad2 0xce192827b06ee 0xb14179830902c9)) (q (w 0xddc13f84eb0832 0xc9413d8345098e 0x9bc15f40338066 0x1760eb87548093) (w 0xb141e880390389 0xcd413782dd04e6 0x7341a8804905e2 0xddc019819f030a))))) (q (q (q (q (w 0xce13f84eb064a 0x1c4a024c34502c9 0x1ce3fc854107be 0x2962047c0331079) (w 0xc8c0ac40a78ace 0x4464d2801a81a3 0xf3c00c82f50169 0x1e5432c87b0816b)) (q (w 0x28605080448273 0x1ed2055c0ab0089 0x10e209fc7a90022 0x1fc20acc437047a) (w 0x33409b415f819a 0x2d605a80ba819b 0x4de41787ef0fcd 0x4634780110d21))) (q (q (w 0x1522082c1050089 0x4c40224165939e 0x18dc07980448263 0x1c0a079c43f088a) (w 0x1114010418581ea 0x37c50a88fa831b 0x6a0cfc4d10182 0x16b4025417382e6)) (q (w 0x1e741f086cc8097 0x71607a806a8357 0x1e920e4c1b50ded 0x3401741cd8066) (w 0x484118846b001b 0x1ea2017c145030e 0x8444b819f010e 0x72405180830506)))) (q (q (q (w 0x6bc27a818f03d6 0x2f417c818100c2 0x2090c14502fa 0x6bc0228121031a) (w 0xbe0308051005e 0x704286805b1531 0x63c44b84a90a56 0x134427f86550fde)) (q (w 0x24c069405b89ea 0x1ac400e81c1010e 0x3741c983a10ca6 0x23c010805100b6) (w 0x5f40f5806109a2 0x6dc1a480bd05f2 0x20c0c38231023a 0x51401781b50146))) (q (q (w 0x8c40064051831e 0x5140c3802f036a 0x11ca006c05108d6 0x15a006c00d035e) (w 0x21b2017c0e301ea 0x2ad4006807d0042 0x15e0d6800c80a3 0x16e3ed81490001)) (q (w 0x1e4034818112bd 0x6c26b800d0102 0x1e6028806100ae 0x14403c80af0f79) (w 0x1840178057156a 0x3403e80f2805f 0x1f4436405180a2 0x21b2028c051001a)))))))) (q (q (q (q (q (q (q (w 0x1f403080510002 0x14600681ad001a 0x144033807d0c6d 0x14a006c02f001a) (w 0x67409e8063061e 0xbe01480df0276 0x1272028c12d0089 0x11dc15d86390612)) (q (w 0x922029c569082e 0x7e449e40578512 0x9b40ab847280c3 0x1e4166826c80f3) (w 0x2060ab82cc80f3 0x18042228087808a 0x4a2047c26d064a 0x110c02288e30926))) (q (q (w 0x23c38680670c6e 0x3c419283590c02 0x9b2047c9ef04da 0x5e430440af8452) (w 0x135c37d8173067e 0x180c057886d09e2 0x190c1368275011e 0x27bc282863100f2)) (q (w 0x23e13681c504e6 0x1ae27884f300d5 0x4dc22c88150309 0x1ac1cd84ff0caa) (w 0x3ec0c240bd89a6 0x6405a40d384da 0x240c280d70662 0x7dc0fe80690c46)))) (q (q (q (w 0x20bc175834f03d6 0x2f427f81890caa 0x134c06985250736 0x190c4f782750c06) (w 0x21b4035808f00f2 0x6d200cc26d015e 0x9b400c8081097a 0x1b1a00cc0af10da)) (q (w 0x1ae318801904e6 0x6a03cc1d70c45 0x247c00d40818486 0x2be307801a811f) (w 0xea05ac4f903c1 0x13e405f403b831e 0x2fe521801a817b 0x6a069c44906e5))) (q (q (w 0x112c40940f38d4e 0x3ee01f83cc81eb 0x112090c1510035 0x66c022412d8332) (w 0x3fe07f8044826f 0x11207ec0fd0089 0x684022413b8322 0x5160d18044827b)) (q (w 0x1120a4c1a50089 0x64c02241238246 0xde01b804482a3 0x11201cc0390089) (w 0xac022402d805a 0x40e08180448057 0x11208ac1150089 0x40402241198232))))) (q (q (q (q (w 0x41e08380448203 0x112018c0310089 0x4a40224125824a 0x49e09380448253) (w 0x107a022c12f0089 0x112097c189020a 0x46421c4157828a 0x76c006862282e7)) (q (w 0x27b20bec1d902f3 0xe41624037806e 0x636275841e8303 0x3c607780f10251) (w 0x4a606b82310615 0x334004811500f2 0xc6c321864d0202 0xb7c01b8131008a))) (q (q (w 0x180409780390586 0x9cc00c806b087e 0xde30180f104de 0xbfa03cc3770589) (w 0x10bc0e0846d0ad2 0x194c3f78633028e 0x37427980ef0caa 0x188c094800903fa)) (q (w 0x4bc148845903ae 0x18dc21f866102a6 0x13440808119022a 0xb5c16e827300d6) (w 0x1804091810f0692 0x3bc137812500f2 0xde428040798032 0x6403c886d038e)))) (q (q (q (w 0xb44138806b0a4a 0x2b203cc0ef05ba 0x77c0ca40cd846e 0x38c2bf826104be) (w 0xe840af40f18266 0x2541b0412383fa 0xc8c091800900f6 0x77432680f10c86)) (q (w 0x75c3118145008a 0x1e4080845904e2 0x634300841901de 0x9cc00c803309d6) (w 0x76403584d10a4a 0x4ba03cc1790013 0x1e404ac2730032 0x76c04a40098012))) (q (q (w 0x18da03cc00d0c46 0x188c0a2803702e6 0x9cc330800103ae 0x9bc03c80090c06) (w 0x1b22004c17d010e 0x14242b08787029e 0xe6c55a86230c6e 0x9c416881c70c06)) (q (w 0x61416e85250032 0x21b44b1864300ce 0x1e1a01bc06b0012 0x1804148808110d2) (w 0x180c01b83810cc2 0x644b18643038e 0x188c31b806b0a4a 0xb741688271156a)))))) (q (q (q (q (q (w 0x244368067030a 0x57413784348013 0xde3c3827308ee 0x1d62035c1d70ec1) (w 0x53203cc067156a 0x5d2043c13702a2 0xe4163409586ee 0x3c608c898281df)) (q (w 0x992091c02d0a2d 0x48c00441258232 0x4be07f81268247 0x22099c1d702a9) (w 0x7643de4147837e 0x53e0ec800c829b 0x23b2081c1030239 0x1d9a08ec413020e))) (q (q (w 0x40c0044095812a 0x5462d480088207 0x1b442c988690f81 0x1edc4ab88d70cf2) (w 0x1e3455a875700ce 0xde43ce833f0036 0x1ef20a9c9271146 0x40a0aac15303b6)) (q (w 0x40aa879d03ae 0x1bba081c1530f7a 0x13d427f86530416 0x1ef404f87bf09a2) (w 0xe404a415582a6 0x1bfc0aa878d1052 0x1ef4000879d084a 0x1d5c00681d902a6)))) (q (q (q (w 0x2560a987bd0206 0x1d5c33681630019 0x143c047806110ea 0x54c3de809f0f7e) (w 0x4140d94061867e 0x1840348071011f 0x10fc3c680330f3a 0x54c3de80950882)) (q (w 0x1a6083800880c3 0x1d5c0a281038262 0x1abc174808f03ae 0x11043c6803900c2) (w 0x54c3de8095087e 0x190c083805080c3 0x25603087b70232 0x254082c02d0011))) (q (q (w 0x2540ec810c812b 0x1843db81530f7a 0x23c03e800880c3 0x54c3de81db00fb) (w 0x25608c8044811f 0x1ef43ab81d7011d 0x196c4cb408f82a6 0x13d4019878d087e)) (q (w 0x1ef404f87bf09a2 0xec20aac7b702a6 0x5760fe8071074a 0x532017c041005d) (w 0x4ba020c00d02a6 0x47c004812d005a 0x46425f84c90996 0x1214211412f81e2))))) (q (q (q (q (w 0x76409780f10232 0x1f040a987bd0dfe 0x55a097c00d00c2 0x43c0208643005a) (w 0x1abc07b815c821f 0x5143ce81ed0262 0x1efc37f85690066 0x1f040a987bd013e)) (q (w 0x10401c800d00c2 0x11b417f400d8f1a 0x2b408a815502ce 0x43c0228131046e) (w 0x3421f80010f3a 0x1bfc2b4812f0f6e 0x1ef403087c10082 0x514020810502a6))) (q (q (w 0x251a006c08f0082 0x45401d40418232 0x2201dc1870146 0x8243a94007800e) (w 0x16002800880c3 0x8c2047c03b0155 0xec12d819701fa 0x343d5403b828a)) (q (w 0x28e0eb807c813f 0x1d443ac843f0215 0x75c14f40a38146 0x26e038809a8157) (w 0x4c2056c03f136d 0x7f41d880f7020a 0x7b41cd822300e2 0x15a40a28005001a)))) (q (q (q (w 0x90401180010036 0x6ac45c40fd8146 0x13fc32987890522 0x1e243cf879b087e) (w 0x3f626a815b01fa 0x4b409d88ef02fd 0x14071823704be 0x5421f82910ad6)) (q (w 0x194c00a80770f12 0x1dc3c4843f09fe 0x135407e801502f6 0xea07ec15b0146) (w 0x8c000816b0312 0x3f412085430ad2 0x1bdc047403b8146 0xee05180fd0076))) (q (q (w 0xdf406c89730011 0x107408386228013 0xbac10b827508b2 0xdaa047c39b0fde) (w 0xf84051c33f0c2a 0x6e40a040fd8d8a 0x3f4417808f021f 0x5a43aa87570296)) (q (w 0x56c27e81d7053e 0x60203ec07d03e6 0xe409889ef0126 0x5142b4823704be) (w 0x15a401d8a7f0542 0x1c2201dc07d028a 0xe41be80e30186 0xec48d858480fb))))))) (q (q (q (q (q (q (w 0x21c04a408f83ae 0x108c0e9823b020a 0x562043c4770232 0xec07884c90232) (w 0x4b40224093811e 0x121401b811f0062 0x25241aa84c90846 0x24c11b811901e2)) (q (w 0x23c01d80050a86 0xdc086803a806f 0xda022c1d9006f 0x114086408f83b6) (w 0x1d4c0a78036808b 0x8dc0d44093811e 0xdc0ed80228187 0x76401040e38002))) (q (q (w 0xdc22284410eb2 0x86071808f008a 0x24a01bc1ef13a9 0x41c09840218042) (w 0x7dc41b40318062 0x23e0808130808b 0x962049c1490129 0x228400340e381ae)) (q (w 0x127c24b84c10902 0x1d5c1cd876081e3 0x1fd422f80f081fb 0x4061e087a881e3) (w 0x3c2086c13b1401 0x1b40a287f50a36 0x55a078c00500ea 0x21401585d1022a)))) (q (q (q (w 0x792015c00501b6 0x514078845f1502 0x216273824100ea 0x1e1e283b3000d) (w 0x174206dc0050b91 0x1430340f1800a 0x4b60028620823f 0x1902097c0050c71)) (q (w 0x1432b413b800a 0x536002868a8283 0xa2a0a7c0050461 0x140444153800a) (w 0x1b6002806c8113 0xeb20aac0050409 0x141de4159800a 0x57e00281ec82bb))) (q (q (w 0x422095c0050255 0x140294109800a 0x33600280cc80a7 0x4a2043c005010d) (w 0x3c3d24005800a 0x58e2b4815e8253 0x20a0b3c5690281 0x3c423d811b0846)) (q (w 0x3c628f86828107 0x21b208dc033043d 0x2143af416b840e 0x1bc0dd4085843e) (w 0xb3c02680b101f2 0x189414885950a82 0xc8c54689110c5e 0x30406b86950d6e))))) (q (q (q (q (w 0x1e5409d81590db2 0x46c3d883df0efa 0x54c04480cc809b 0x1d4042804d0fb6) (w 0x1ec43ec801b10ae 0xf8436c404d8ebe 0xb9c07a406f8f62 0xda417d80b5060a)) (q (w 0x1fe4039862b0272 0x1be4332866d0a82 0x6f43ca877d0742 0x2163d887db07be) (w 0xadc12f816d01b5 0xc8c34a80df023e 0x150431283f70636 0x51402987c70272))) (q (q (w 0x21408285690f2a 0x1b641f083a1018a 0xac43640538f62 0x15043128a8d0d2a) (w 0x4e404a87c68113 0xf843ca81450112 0xf0a044c7b10db2 0x89c34a80e30166)) (q (w 0x1c1ed87fd0192 0x1ec40a280890726 0x5140b140898db2 0x1cc05a80f48163) (w 0x18941cf82910ff2 0x39c461828f1222 0xf8419180c9151a 0x22409440738a1e)))) (q (q (q (w 0x1f6c039869503ba 0x1b6402986b70162 0x13643d8877d0f2a 0xe6c04887e480a7) (w 0x1adc05f81cc8113 0x2da048c7b10fb6 0x2243d240b386ee 0x143c04880d70166)) (q (w 0x1b641f087db037a 0x1ec426c80530072 0x24619c8a4c8113 0x1c4308822d0621) (w 0xcc3d2833f0bd6 0x22405886b70742 0x4c407b86d907c2 0x1ec40a280530072))) (q (q (w 0x14e02684d90ebe 0xe6c3ed81bd0709 0x4e413a83148113 0x1f1c1b182910886) (w 0xd1447a80831292 0x1641e1814f0636 0x3ec15b80a50176 0x69c436803f005e)) (q (w 0x1e9434a80d700f6 0x21404480730d6e 0x1e5426c877d0fb6 0xfe3d886d907c2) (w 0x1a5402cc1a70185 0x4e42a08625151a 0x15a43d883e10f2a 0xe8406280908107)))))) (q (q (q (q (q (w 0x1f1c097815f0d6e 0x136401f85690106 0xfe3d886d907c2 0x1cc34a802910d9) (w 0x1e5426c877d0fb6 0x4243e340298f62 0xfc36c80290106 0x35c4b9886c8053)) (q (w 0x22452188030d6e 0xa8c26c87b10fb6 0x1adc06b8140807f 0x1a5406480910742) (w 0x1b6401f856900b2 0x1bc01484d90f62 0xa63af804d00a6 0xfe14884430be5))) (q (q (w 0x53c03684670dd5 0x96c08680c1044e 0x6c42b80750276 0x1d7c0a283df0fb2) (w 0x1a54017886c809b 0x1b6433c862b151a 0x38c113814f0e4e 0x51402681fd0d6e)) (q (w 0x1e5401481eb0ebe 0x1ec43ed83df037a 0xfc1678624805f 0x1adc01383230676) (w 0x30406b86950016 0x1f6409d815910da 0xf7c3ca875f0efa 0x53c12c404d8fb6)))) (q (q (q (w 0x592021c1a70086 0x3241ef828f0152 0x26436c80430d2a 0x1e9403d80b90176) (w 0xe4c1cd8397073e 0x143c3ca87cd0efa 0x4d40b2405381ae 0xfc40e83df051e)) (q (w 0x1a5401383230192 0x2e405d80990086 0x1b6400787a500f6 0x35c28783df0f2a) (w 0x7ec0fe86b700a6 0x6f4017804d03de 0x1d7c01481eb0fb6 0x4d44e040598f62))) (q (q (w 0xc8c064803f103a 0x9e28783df004e 0x1fbc29384590931 0x89c18c87270cea) (w 0x10c196825900be 0xbf40138695034e 0x1b6400787a5000e 0x1adc06b805300b2)) (q (w 0x143c0fe81ef03f6 0xf7c017804d09b2 0x7ac3af87db037a 0x1e3d887950052) (w 0x20ac10f81c30df9 0xa40f5875f0fb2 0x59a013c0070a86 0x9c0fe86b701ae))))) (q (q (q (q (w 0x1e014875f000e 0x9e3ec821f0066 0xbe1bb816102a1 0xcdc0d3804300c5) (w 0x4840648695006a 0x1f6c36c802f0f4a 0x35c00381eb0f62 0xa401381fd0d6e)) (q (w 0x1adc06b81670ebe 0x1d7c014802703fa 0x1c19486d8800f 0x5ac34a40278fb6) (w 0x7ac31283c701a2 0xd2c00180eb0fb2 0xa4404087a50db2 0x1e543ed83df000e))) (q (q (w 0xe01386b70f62 0x34401680930d29 0x1f1c092862510da 0x1f6c1ef80070006) (w 0x1c0ea87b10f2a 0x1ec0bb815c8007 0x1adc3d28803078e 0xd2c19481210fb2)) (q (w 0x1c3d886d90196 0xe00182a30fb6 0x33c1d080e911c1 0x11f4142814c804f) (w 0x156c39a81e502aa 0x9c3ec802990ae 0x22ec14880f30f4a 0x1e5400180870f8e)))) (q (q (q (w 0x1ec400386d907c2 0x253a013c00703aa 0xc04387c70522 0x1ec436c83e10f2a) (w 0x21b40568910805f 0x1a5406a81dd0292 0x1b6414883e1005e 0x1e5400180870f8e)) (q (w 0x75401386b70f62 0x32c36c4003800e 0xe01980070006 0xe6c26d80cb0121) (w 0x1e9436c801b03ee 0x1ec4003806f0006 0x1e1a480288007 0x1b62013c10502a1))) (q (q (w 0x1ef409187a5001e 0x12c30e400f8006 0x62c43681390016 0x1f1c0d885e1048e) (w 0x1f6c076822b07d6 0x1ec43e6877d000e 0x38434a80c10db2 0x54406c86b703ea)) (q (w 0x1d7c00187bd06ea 0x13a003c795001e 0x19ec1d3818b0b5a 0x164c1f589a103ce) (w 0x3c42a9400b8456 0x3fc09381d1014e 0x159c0e5812b026e 0x21b408b800b0fb6))))))))) (q (q (q (q (q (q (w 0x7d400387d909b2 0x38406c86950d6e 0x1f343be81510182 0x1e54007875f0f62) (w 0xc3de86d906ea 0x4dc0954007820a 0x41c02381310396 0x21c3e380f30d6e)) (q (w 0x1b644d887db0ace 0x1d7c00187bd10da 0x1e9400d833f001e 0x4143d88795000e) (w 0x2e2bf807c800f 0x7443ed80a70541 0x1e9402881110232 0x1d7c4368281003e))) (q (q (w 0x3bc35b86d90016 0xcd401c80091516 0x1ef43d8800706fa 0xc3de809d0006) (w 0x1e45280c68007 0xa004cab50ec5 0x2ad43a8400b92c6 0x7e30a8956801f)) (q (w 0x1b4a014c0690839 0xa017c33f1362 0x2f40694007800e 0x19e401b82970a4e) (w 0x185446b87ef05da 0x21a400488b70a1e 0xe6c19f84db0006 0xa4400380170036)))) (q (q (q (w 0x2600b800300f2 0x6c434802f0f95 0x19c0048017000e 0x1164014402f8006) (w 0x1fbc38082bd04ea 0x5c00d81f70736 0xcfc00f80070012 0x7e0038017005e)) (q (w 0x2600f81d50011 0xc0048963013d 0x24493800e8013 0x19c032400f8006) (w 0x1fea00fc0090006 0xf7c09088db048a 0x7dc1cd84db0a1e 0x50c00b80070036))) (q (q (w 0xc00f84fb10d2 0x340078009002e 0x1f22001c00b002e 0x75c0014007807a) (w 0x2e10487548013 0x1eca007c0610f4d 0x8c3da400b8016 0x2e00587aa802f)) (q (w 0x1d52007c00f0f39 0x8409f401f804a 0x5600a87548047 0xa014c6e70539) (w 0xb4454402f8266 0x124096402d8cc2 0x10400c84790472 0xdd408e84eb0142))))) (q (q (q (q (w 0x180a00cc02f001a 0x10405083130052 0xbc00680770032 0x48c3ac40198006) (w 0x3400c817b0012 0x188a006c003005e 0x25200cc009023a 0x64014c145020a)) (q (w 0xc01081128033 0x10414680ae8043 0x8400181d70ea6 0x174212800d0032) (w 0x75c0b440198006 0x43c29540218296 0xd63328609005f 0xba00cc0290031))) (q (q (w 0xc26a882f0fde 0x35c01640298736 0x1b141f08668805b 0xc00c875909aa) (w 0x22c0838056805f 0x9c43f80450c46 0x1fbc017809f06ea 0x3943a880dd0caa)) (q (w 0x24001801909aa 0xcc001805500d6 0x5140828102804f 0x243aa4027804e) (w 0x90400b402f804e 0x1d6200bc027005e 0xe434d402f8012 0xe4c015403786ee)))) (q (q (q (w 0x1a4409e81710cc2 0x35c3678a09151a 0x1fbc31586f90d5a 0x10fc27f86550cba) (w 0xc0ad84d50f16 0x643d680170a86 0x9c004875500fe 0x1a42015c019006e)) (q (w 0x1b3c5048a8d02b2 0x2c27f865d0c56 0x1e2c21f80090eaa 0x5c2a1815b09aa) (w 0x9c3d980190f5a 0x5e01980030056 0xd2013c05b0f51 0xae19f80138026))) (q (q (w 0x1aec019c1fd0761 0x4c400280f705c6 0x55c0a28115011e 0xe408081d70ec6) (w 0x5bc013801b013e 0xec27e87a90046 0x8e0018019002e 0x1d4c08580fd0055)) (q (w 0xfcc287852509aa 0xbc0eb83df0006 0x8c00b80030032 0x9c055809e804f) (w 0x8400b800309fa 0x28a010c0170006 0x343cf83df0052 0x5c001801902b6)))))) (q (q (q (q (w 0x180a006c0230a1e 0x51400b87890062 0x3401180030306 0xe6c00940278042) (w 0xf7c013833f0002 0x8c287800309aa 0x26543774001801a 0x135421f80dd0ca6)) (q (w 0x27c03b800d0046 0x23400b80030002 0xc000809f0042 0x37400e86528003) (w 0x6c0078025087e 0x904000814b000e 0x5c26a80230042 0x1ab2000c0030032))) (q (q (w 0xe0c21f802d0136 0x1eb43cd84fd0f16 0x2400a87550032 0x1e00180170002) (w 0x1435680710065 0x4c4047811501ee 0x1c01c814502ae 0x1e6c0048755012e)) (q (w 0x42002c001002e 0x5a400f8159151a 0x18ac3678a090006 0x56c26a84ff0cba) (w 0x2c0a580190076 0x1400b80010012 0x10fc01240078006 0x52c0048169000e)))) (q (w 0x5c00087ad000a 0xc0ec80190006 0x28e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507254 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1527,Z2472,Z3670⟩,⟨(R u76 Z501 76),Z1753,(R u120 Z2842 120),Z3898⟩,⟨(R u114 Z922 114),(R u37 Z1962 37),(R (R Z3099 u116 116) u123 123),Z4003⟩,⟨(R u85 Z1166 85),(R u76 Z2269 76),Z3313,Z4099⟩⟩,⟨⟨(R u1 Z100 1),Z1547,(R u114 Z2592 114),Z3746⟩,⟨(R Z643 u5 5),(R (R Z1817 u67 67) u107 107),(R u57 Z2914 57),Z3944⟩,⟨Z1012,Z2022,(R u121 Z3144 121),Z4023⟩,⟨Z1225,Z2345,Z3445,Z4118⟩⟩,⟨⟨Z285,Z1606,Z2656,Z3821⟩,⟨Z777,Z1866,(R u121 Z2939 121),(R Z3963 u79 79)⟩,⟨(R u85 Z1064 85),(R u57 Z2076 57),Z3210,Z4043⟩,⟨(R Z1335 u92 92),Z2371,Z3521,Z4140⟩⟩,⟨⟨Z404,(R Z1658 u92 92),(R u120 (R u114 Z2791 114) 120),Z3866⟩,⟨(R u76 Z821 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),Z3982⟩,⟨(R u85 Z1103 85),Z2167,(R u120 Z3295 120),Z4077⟩,⟨(R u85 Z1478 85),Z2389,Z3614,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1533,Z2482,Z3707⟩,⟨Z505,(R u114 Z1758 114),(R u120 Z2887 120),Z3904⟩,⟨(R u114 Z927 114),(R u101 Z1985 101),(R (R (R Z3103 u92 92) u116 116) u123 123),Z4008⟩,⟨Z1182,(R u101 Z2310 101),Z3325,Z4103⟩⟩,⟨⟨(R u76 Z178 76),Z1557,Z2615,Z3760⟩,⟨Z678,Z1822,(R u57 Z2921 57),Z3949⟩,⟨(R (R Z1037 u92 92) u116 116),Z2044,(R Z3180 u64 64),Z4028⟩,⟨Z1229,Z2354,Z3460,Z4123⟩⟩,⟨⟨(R Z298 u69 69),Z1634,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨Z786,(R Z1870 u116 116),(R u121 Z2943 121),(R Z3968 u79 79)⟩,⟨(R u85 Z1069 85),Z2117,(R Z3234 u64 64),Z4048⟩,⟨Z1339,Z2375,Z3546,Z4152⟩⟩,⟨⟨Z459,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R u121 Z2979 121),Z3988⟩,⟨(R u85 Z1108 85),(R (R Z2192 u11 11) u44 44),(R u120 Z3299 120),Z4081⟩,⟨Z1496,Z2400,Z3620,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1539,(R Z2511 u50 50),Z3715⟩,⟨(R u76 (R u75 Z596 75) 76),Z1773,(R u120 Z2894 120),(R Z3908 u107 107)⟩,⟨(R Z957 u27 27),(R u101 Z1995 101),(R u57 Z3111 57),Z4014⟩,⟨Z1213,Z2325,Z3333,Z4108⟩⟩,⟨⟨Z183,(R u91 Z1580 91),Z2636,Z3769⟩,⟨Z698,(R Z1843 u44 44),(R u57 Z2925 57),Z3954⟩,⟨(R (R Z1041 u92 92) u116 116),Z2050,(R Z3184 u64 64),Z4033⟩,⟨(R u121 Z1268 121),Z2361,Z3475,(R Z4130 u107 107)⟩⟩,⟨⟨(R Z326 u5 5),Z1641,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨Z797,(R u101 Z1890 101),(R u57 Z2947 57),(R Z3972 u79 79)⟩,⟨(R u21 Z1077 21),(R Z2140 u44 44),(R Z3259 u123 123),Z4067⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2379,Z3566,Z4158⟩⟩,⟨⟨Z478,(R u101 (R u65 Z1703 65) 101),Z2824,Z3880⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),(R u57 Z3000 57),Z3993⟩,⟨Z1128,Z2260,Z3303,Z4085⟩,⟨Z1510,(R (R Z2430 u79 79) u107 107),Z3652,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1543,(R (R u114 Z2588 114) u116 116),Z3721⟩,⟨Z618,Z1788,(R u120 (R Z2908 u116 116) 120),(R Z3940 u79 79)⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),(R u121 Z3132 121),Z4019⟩,⟨Z1219,Z2340,Z3390,Z4113⟩⟩,⟨⟨(R u76 Z187 76),Z1588,(R (R Z2644 u116 116) u123 123),Z3810⟩,⟨Z720,Z1853,(R u121 Z2931 121),Z3959⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),Z3206,Z4038⟩,⟨(R u28 Z1300 28),Z2367,Z3506,Z4135⟩⟩,⟨⟨Z400,(R Z1653 u92 92),Z2753,Z3861⟩,⟨(R u76 Z816 76),(R u101 Z1895 101),(R u57 Z2953 57),(R Z3978 u79 79)⟩,⟨(R u21 Z1081 21),Z2161,Z3291,Z4072⟩,⟨(R u28 Z1409 28),Z2383,Z3599,Z4165⟩⟩,⟨⟨(R u76 Z497 76),Z1727,(R u120 Z2838 120),Z3885⟩,⟨Z897,(R u101 Z1938 101),(R u57 Z3011 57),(R Z3997 u107 107)⟩,⟨(R u21 Z1145 21),(R u76 Z2265 76),(R u120 Z3307 120),Z4092⟩,⟨Z1516,(R (R Z2458 u44 44) u64 64),Z3663,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1529,Z2475,Z3672⟩,⟨Z502,(R u114 Z1754 114),Z2849,Z3899⟩,⟨Z923,(R u37 Z1969 37),(R (R (R Z3100 u92 92) u116 116) u123 123),Z4004⟩,⟨(R u85 Z1167 85),(R Z2270 u107 107),Z3318,Z4100⟩⟩,⟨⟨(R u1 Z101 1),Z1550,(R (R u114 Z2593 114) u116 116),Z3756⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1818,(R u57 Z2915 57),Z3946⟩,⟨Z1016,Z2029,Z3155,(R Z4024 u107 107)⟩,⟨(R u120 Z1226 120),Z2346,Z3446,Z4119⟩⟩,⟨⟨Z287,Z1609,Z2657,Z3822⟩,⟨Z779,(R Z1867 u116 116),(R u121 Z2940 121),(R Z3964 u79 79)⟩,⟨(R u85 Z1065 85),(R u57 Z2080 57),Z3211,Z4044⟩,⟨(R Z1336 u92 92),Z2372,Z3522,Z4148⟩⟩,⟨⟨Z405,Z1659,(R u120 (R u114 Z2792 114) 120),Z3868⟩,⟨(R u76 Z822 76),(R u37 Z1906 37),(R u121 Z2976 121),Z3983⟩,⟨(R u85 Z1104 85),Z2168,Z3296,Z4078⟩,⟨(R u85 Z1481 85),Z2392,Z3615,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨Z35,Z1536,Z2484,Z3708⟩,⟨(R u76 (R u75 Z592 75) 76),Z1760,(R u120 Z2888 120),Z3905⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),(R (R Z3104 u92 92) u116 116),Z4011⟩,⟨Z1196,(R u101 Z2311 101),Z3327,(R Z4104 u107 107)⟩⟩,⟨⟨Z179,Z1563,Z2616,Z3762⟩,⟨Z683,Z1824,(R u57 Z2922 57),Z3950⟩,⟨(R Z1038 u116 116),(R u120 Z2045 120),(R Z3181 u64 64),Z4029⟩,⟨Z1235,Z2356,Z3463,(R Z4124 u107 107)⟩⟩,⟨⟨Z305,Z1635,(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨Z787,(R u37 Z1880 37),(R u121 Z2944 121),(R Z3969 u79 79)⟩,⟨(R u85 Z1073 85),Z2135,(R Z3235 u64 64),Z4049⟩,⟨(R Z1340 u92 92),Z2376,Z3559,Z4153⟩⟩,⟨⟨Z466,(R u37 (R u1 Z1678 1) 37),(R u114 Z2797 114),Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1912 37),(R u121 (R u114 Z2980 114) 121),Z3990⟩,⟨(R u85 Z1109 85),(R (R Z2193 u11 11) u44 44),Z3300,Z4082⟩,⟨Z1500,Z2401,Z3632,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1540,(R u121 (R u114 Z2516 114) 121),Z3716⟩,⟨(R u76 (R u75 Z598 75) 76),Z1774,(R u120 Z2900 120),Z3913⟩,⟨(R Z962 u27 27),(R u101 Z1996 101),(R u57 Z3112 57),Z4015⟩,⟨(R u120 Z1215 120),Z2329,Z3337,Z4109⟩⟩,⟨⟨(R u76 Z184 76),Z1583,Z2639,Z3784⟩,⟨Z717,Z1845,(R u57 Z2926 57),Z3955⟩,⟨(R u21 Z1044 21),(R u120 Z2051 120),Z3198,Z4035⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2362,Z3496,(R Z4131 u107 107)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1646,(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨(R Z798 u12 12),(R u101 Z1891 101),(R u57 Z2949 57),(R Z3974 u79 79)⟩,⟨(R u21 Z1078 21),(R Z2141 u44 44),(R Z3260 u123 123),Z4068⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2380,Z3569,Z4159⟩⟩,⟨⟨Z479,(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56),Z3881⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R u57 Z3001 57),Z3994⟩,⟨Z1129,Z2261,(R u120 Z3304 120),Z4086⟩,⟨Z1511,Z2435,Z3654,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1544,(R (R u114 Z2589 114) u116 116),Z3722⟩,⟨Z619,Z1797,(R u120 Z2909 120),Z3941⟩,⟨(R u91 Z980 91),Z2011,(R u121 Z3137 121),Z4020⟩,⟨(R u120 Z1221 120),Z2341,Z3399,(R Z4114 u107 107)⟩⟩,⟨⟨Z261,(R u91 Z1592 91),(R (R Z2645 u116 116) u123 123),Z3811⟩,⟨Z723,Z1855,(R u121 Z2932 121),Z3960⟩,⟨(R u85 Z1060 85),Z2059,Z3207,Z4039⟩,⟨Z1313,Z2368,Z3515,Z4136⟩⟩,⟨⟨Z401,(R Z1654 u92 92),Z2773,Z3862⟩,⟨Z817,(R u101 Z1896 101),(R u57 Z2956 57),(R Z3979 u79 79)⟩,⟨(R u21 Z1083 21),Z2164,(R u120 Z3292 120),Z4073⟩,⟨(R u28 Z1412 28),Z2385,Z3603,Z4166⟩⟩,⟨⟨(R u76 Z498 76),(R Z1735 u50 50),(R u120 Z2839 120),Z3886⟩,⟨(R Z908 u50 50),(R u101 Z1939 101),(R u57 Z3013 57),(R Z3998 u107 107)⟩,⟨(R u85 Z1156 85),Z2266,(R u120 Z3308 120),Z4094⟩,⟨Z1518,(R Z2459 u64 64),Z3665,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1530,Z2476,Z3689⟩,⟨Z503,(R u114 Z1755 114),Z2850,Z3900⟩,⟨(R u114 Z924 114),(R u37 Z1970 37),(R (R Z3101 u92 92) u123 123),Z4006⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3321,Z4101⟩⟩,⟨⟨Z147,Z1551,Z2594,Z3758⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1819,(R u57 Z2917 57),Z3947⟩,⟨Z1018,(R Z2034 u56 56),Z3158,Z4025⟩,⟨(R u120 Z1227 120),Z2348,Z3449,Z4121⟩⟩,⟨⟨Z290,(R u28 Z1612 28),Z2667,Z3823⟩,⟨Z781,(R Z1868 u116 116),(R u121 Z2941 121),(R Z3966 u79 79)⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),(R Z3232 u64 64),Z4045⟩,⟨(R Z1337 u92 92),Z2373,Z3524,Z4149⟩⟩,⟨⟨(R u1 Z411 1),(R u37 (R u1 Z1666 1) 37),(R u120 Z2793 120),Z3873⟩,⟨Z830,(R u37 Z1907 37),(R u121 (R u114 Z2977 114) 121),Z3984⟩,⟨(R u85 Z1106 85),Z2169,Z3297,Z4079⟩,⟨(R u85 Z1482 85),Z2394,Z3618,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1537,Z2486,Z3710⟩,⟨(R u76 (R u75 Z593 75) 76),Z1765,(R u120 Z2889 120),Z3906⟩,⟨Z930,(R u101 Z1987 101),Z3105,Z4012⟩,⟨Z1199,(R u101 Z2316 101),Z3328,Z4105⟩⟩,⟨⟨(R u76 Z181 76),Z1569,Z2618,Z3763⟩,⟨Z694,Z1830,(R u57 Z2923 57),(R Z3951 u107 107)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u120 Z2047 120),(R Z3182 u64 64),Z4031⟩,⟨(R Z1256 u27 27),Z2358,Z3467,(R Z4126 u107 107)⟩⟩,⟨⟨Z308,Z1636,(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨Z792,(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u123 123),(R Z3970 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2138 u44 44),(R Z3236 u64 64),Z4065⟩,⟨(R u91 (R u75 Z1379 75) 91),Z2377,Z3563,Z4156⟩⟩,⟨⟨Z469,(R u101 (R u65 Z1692 65) 101),Z2806,Z3878⟩,⟨(R u21 (R u1 Z849 1) 21),Z1931,(R u121 (R u114 Z2981 114) 121),Z3991⟩,⟨(R u85 Z1110 85),(R (R Z2194 u11 11) u44 44),(R u120 Z3301 120),(R Z4083 u107 107)⟩,⟨Z1501,Z2411,Z3644,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1541,(R u114 Z2586 114),Z3718⟩,⟨(R u76 (R u75 Z600 75) 76),Z1782,(R u120 (R Z2906 u116 116) 120),Z3915⟩,⟨(R u91 Z967 91),(R u101 Z1997 101),(R u57 Z3117 57),Z4016⟩,⟨Z1216,Z2330,Z3339,Z4111⟩⟩,⟨⟨(R u76 Z185 76),(R u91 Z1584 91),(R (R Z2641 u116 116) u123 123),Z3789⟩,⟨Z718,Z1848,(R u57 Z2928 57),Z3956⟩,⟨(R u21 Z1052 21),(R u120 Z2054 120),Z3204,Z4036⟩,⟨Z1288,Z2365,Z3503,(R Z4132 u107 107)⟩⟩,⟨⟨Z363,Z1647,(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨(R u76 Z814 76),(R u101 Z1892 101),(R u57 Z2950 57),(R Z3975 u79 79)⟩,⟨(R u21 Z1079 21),(R Z2143 u44 44),(R Z3262 u123 123),(R Z4069 u107 107)⟩,⟨(R u28 Z1405 28),Z2381,Z3570,Z4160⟩⟩,⟨⟨(R Z480 u12 12),Z1712,(R Z2830 u56 56),Z3882⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),(R u57 Z3002 57),Z3995⟩,⟨(R u21 Z1133 21),(R u76 Z2262 76),(R u120 Z3305 120),Z4089⟩,⟨Z1512,(R (R Z2456 u44 44) u64 64),Z3658,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1545,(R (R u114 Z2590 114) u116 116),Z3724⟩,⟨Z621,(R (R Z1813 u67 67) u107 107),(R u120 (R Z2910 u116 116) 120),Z3942⟩,⟨(R Z985 u67 67),Z2016,(R u121 Z3138 121),Z4021⟩,⟨Z1222,Z2342,Z3415,Z4115⟩⟩,⟨⟨Z262,(R u91 Z1597 91),(R Z2646 u123 123),Z3816⟩,⟨(R Z747 u11 11),Z1857,(R u121 Z2933 121),(R Z3961 u79 79)⟩,⟨(R u85 Z1061 85),Z2064,Z3208,(R Z4040 u107 107)⟩,⟨Z1320,Z2369,Z3517,Z4138⟩⟩,⟨⟨Z402,(R Z1655 u92 92),(R (R Z2776 u50 50) u56 56),Z3863⟩,⟨Z819,(R u101 Z1898 101),(R u121 Z2973 121),(R Z3980 u79 79)⟩,⟨(R u21 Z1084 21),Z2165,Z3293,Z4074⟩,⟨(R u21 Z1449 21),Z2387,Z3604,Z4167⟩⟩,⟨⟨(R u76 Z499 76),(R u114 Z1750 114),(R u120 Z2840 120),Z3896⟩,⟨Z920,Z1958,Z3052,Z3999⟩,⟨(R u85 Z1157 85),(R u76 Z2267 76),Z3309,Z4097⟩,⟨Z1519,(R (R Z2460 u44 44) u64 64),Z3666,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1532,Z2480,Z3690⟩,⟨Z504,Z1756,Z2858,Z3901⟩,⟨(R u114 Z925 114),(R u37 Z1974 37),(R (R (R Z3102 u92 92) u116 116) u123 123),Z4007⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3322,Z4102⟩⟩,⟨⟨Z160,Z1553,Z2600,Z3759⟩,⟨Z671,Z1821,(R u57 Z2919 57),Z3948⟩,⟨(R Z1036 u92 92),(R u120 Z2043 120),(R Z3179 u64 64),Z4027⟩,⟨(R u120 Z1228 120),Z2349,Z3458,Z4122⟩⟩,⟨⟨Z291,(R Z1630 u64 64),(R (R Z2673 u50 50) u56 56),Z3825⟩,⟨Z785,(R Z1869 u116 116),(R u121 Z2942 121),(R Z3967 u79 79)⟩,⟨(R u85 Z1068 85),(R (R Z2112 u73 73) u107 107),(R Z3233 u64 64),Z4047⟩,⟨(R Z1338 u92 92),Z2374,Z3525,Z4151⟩⟩,⟨⟨(R u1 Z414 1),(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u121 Z2978 121),Z3987⟩,⟨(R u85 Z1107 85),(R Z2191 u44 44),(R u120 Z3298 120),Z4080⟩,⟨(R u85 Z1493 85),Z2395,Z3619,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1538,Z2487,Z3713⟩,⟨(R u76 (R u75 Z595 75) 76),Z1770,(R u120 Z2893 120),Z3907⟩,⟨Z936,(R u101 Z1988 101),(R u57 Z3106 57),Z4013⟩,⟨(R Z1205 u56 56),(R u101 Z2317 101),Z3331,Z4107⟩⟩,⟨⟨(R u76 Z182 76),Z1573,Z2619,Z3764⟩,⟨Z697,(R Z1839 u44 44),(R u57 Z2924 57),Z3952⟩,⟨(R (R Z1040 u92 92) u116 116),(R u120 Z2049 120),Z3183,Z4032⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2359,Z3471,(R Z4128 u107 107)⟩⟩,⟨⟨Z309,Z1640,(R u37 (R u21 Z2720 21) 37),Z3840⟩,⟨Z793,(R u101 Z1889 101),Z2946,(R (R Z3971 u79 79) u107 107)⟩,⟨Z1076,(R Z2139 u44 44),(R Z3258 u123 123),Z4066⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2378,Z3564,Z4157⟩⟩,⟨⟨Z476,(R u101 (R u65 Z1698 65) 101),Z2823,Z3879⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u121 Z2982 121),Z3992⟩,⟨(R u85 Z1111 85),(R (R Z2195 u11 11) u44 44),Z3302,(R Z4084 u107 107)⟩,⟨Z1507,Z2416,Z3647,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1542,(R u114 Z2587 114),Z3719⟩,⟨(R (R u76 Z617 76) u92 92),Z1785,(R u120 (R Z2907 u116 116) 120),Z3916⟩,⟨Z969,(R u101 Z1998 101),(R u57 Z3118 57),Z4017⟩,⟨(R u120 Z1217 120),Z2332,Z3341,Z4112⟩⟩,⟨⟨Z186,(R u91 Z1586 91),(R (R Z2642 u116 116) u123 123),Z3797⟩,⟨Z719,Z1849,(R u57 Z2929 57),Z3958⟩,⟨(R u21 Z1057 21),(R u120 Z2056 120),Z3205,Z4037⟩,⟨Z1294,Z2366,Z3505,Z4134⟩⟩,⟨⟨Z376,Z1648,(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨(R u76 Z815 76),(R u101 Z1894 101),(R u57 Z2952 57),(R Z3976 u79 79)⟩,⟨(R u21 Z1080 21),Z2154,(R Z3263 u123 123),Z4070⟩,⟨(R u28 Z1407 28),Z2382,Z3598,Z4161⟩⟩,⟨⟨(R u76 Z496 76),Z1723,(R u120 Z2837 120),Z3883⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z3010 57),Z3996⟩,⟨(R u21 Z1144 21),(R u76 Z2264 76),Z3306,Z4090⟩,⟨Z1513,(R Z2457 u44 44),Z3661,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1546,(R (R u114 Z2591 114) u116 116),Z3742⟩,⟨Z622,(R (R Z1815 u67 67) u107 107),(R u120 (R Z2911 u116 116) 120),Z3943⟩,⟨Z989,Z2020,(R u121 Z3143 121),Z4022⟩,⟨(R u120 Z1223 120),Z2343,Z3418,Z4117⟩⟩,⟨⟨Z284,(R Z1603 u79 79),Z2655,Z3820⟩,⟨(R Z749 u11 11),(R Z1865 u116 116),(R u121 Z2934 121),(R Z3962 u79 79)⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),Z3209,Z4041⟩,⟨Z1331,Z2370,Z3519,Z4139⟩⟩,⟨⟨Z403,(R Z1657 u92 92),(R u120 (R u114 Z2790 114) 120),Z3864⟩,⟨(R u76 Z820 76),(R u101 Z1901 101),(R u121 (R u114 Z2974 114) 121),Z3981⟩,⟨(R u21 Z1085 21),Z2166,Z3294,Z4076⟩,⟨(R u85 Z1475 85),Z2388,Z3613,(R u85 Z1475 85)⟩⟩,⟨⟨(R u76 Z500 76),(R u114 Z1752 114),(R u120 Z2841 120),(R Z3897 u79 79)⟩,⟨Z921,(R u37 Z1961 37),(R (R Z3073 u44 44) u64 64),Z4000⟩,⟨(R u85 Z1159 85),(R u76 Z2268 76),(R u120 Z3310 120),Z4098⟩,⟨Z1521,(R (R Z2461 u44 44) u64 64),Z3668,Z1521⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
