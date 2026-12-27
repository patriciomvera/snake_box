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
private def s2507254 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69825364418591) (lf 14227783764) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 2007267) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107355) (lf 141304358904033) (lf 12685107355) (lf 12685107355)) (node (lf 1053962173398220994) (lf 12886237248) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 13490266249) (lf 1099008066618687652) (lf 15772418144) (lf 13490266249)) (node (lf 1925295) (lf 2040053) (lf 1925295) (lf 1925295)) (node (lf 9298010295745849426076) (lf 3522847) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506252353743) (lf 17046986878) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 14295670933) (lf 1941613) (lf 14295670933) (lf 14295670933)) (node (lf 35737416605713) (lf 17181909236) (lf 35737416605713) (lf 35737416605713)) (node (lf 1153027620096835744) (lf 3375473) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 12618104422856248672326) (lf 123157382692916) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 15100813469) (lf 140203773452495) (lf 15100813469) (lf 15100813469)) (node (lf 1532083) (lf 9445872513900345131228) (lf 1532083) (lf 1532083)) (node (lf 56630687948871) (lf 9664380944) (lf 56630687948871) (lf 56630687948871)) (node (lf 68725718556749) (lf 1597526) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 1089541) (lf 139652943790286) (lf 131955623329876) (lf 1089541)) (node (lf 1384489) (lf 2056403) (lf 1384489) (lf 1384489)) (node (lf 68723839311901) (lf 141304224686273) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832738501) (lf 13423108168) (lf 14832738501) (lf 14832738501))) (node (node (lf 17043571204103) (lf 131407143297191) (lf 16643981419) (lf 17043571204103)) (node (lf 11879686309) (lf 16980549845) (lf 11879686309) (lf 11879686309)) (node (lf 69823216607263) (lf 3375425) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506252353737) (lf 109962437656616) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 10738630792) (lf 16175177901) (lf 10738630792) (lf 10738630792)) (node (lf 132503030849705) (lf 8523849851) (lf 132503030849705) (lf 132503030849705)) (node (lf 1859779) (lf 3539313) (lf 1859779) (lf 1859779)) (node (lf 6510272585) (lf 109964048269376) (lf 6510272585) (lf 6510272585))) (node (node (lf 1335331) (lf 9372026984762365821102) (lf 1335331) (lf 1335331)) (node (lf 1098981675319574692) (lf 9445872510601273245884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1646665) (lf 116558702215196) (lf 1646665) (lf 1646665)) (node (lf 139103322218715) (lf 16643981379) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 13221666949) (lf 1153045214564941984) (lf 15033172054) (lf 13221666949)) (node (lf 96768366002312) (lf 1728691) (lf 96768366002312) (lf 96768366002312)) (node (lf 139101174472891) (lf 141303956119745) (lf 139101174472891) (lf 139101174472891)) (node (lf 14966989007) (lf 1335382) (lf 14966989007) (lf 14966989007))) (node (node (lf 82209907429036952849055752) (lf 62129454243913) (lf 138555109113976) (lf 82209907429036952849055752)) (node (lf 15906349229) (lf 16443416757) (lf 15906349229) (lf 15906349229)) (node (lf 17114325179) (lf 3293515) (lf 17114325179) (lf 17114325179)) (node (lf 14698586323) (lf 136350717116456) (lf 14698586323) (lf 14698586323))) (node (node (lf 85837127663781805736280084) (lf 9298240007368015970476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 132503030833321) (lf 17114816731) (lf 132503030833321) (lf 132503030833321)) (node (lf 117111478853765) (lf 3391869) (lf 117111478853765) (lf 117111478853765)) (node (lf 8120967253) (lf 126456722931776) (lf 8120967253) (lf 8120967253))) (node (node (lf 1859747) (lf 13577312604388730732592) (lf 1859747) (lf 1859747)) (node (lf 1564839) (lf 14093884496544902398014) (lf 1564839) (lf 1564839)) (node (lf 114362699792520) (lf 13422362654) (lf 114362699792520) (lf 114362699792520)) (node (lf 139103322218709) (lf 116561655005256) (lf 139103322218709) (lf 139103322218709)))) (node (node (node (lf 11342520453) (lf 134156258132164) (lf 16107044950) (lf 11342520453)) (node (lf 1417379) (lf 8389566549) (lf 1417379) (lf 1417379)) (node (lf 139101174472877) (lf 3522845) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040845519) (lf 16107462768) (lf 16040845519) (lf 16040845519))) (node (node (lf 12147990677) (lf 1941739) (lf 12147990677) (lf 12147990677)) (node (lf 16040468655) (lf 7986798679) (lf 16040468655) (lf 16040468655)) (node (lf 11806208975238779502624) (lf 3424599) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 990909030104334484) (lf 13087703092) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1318945) (lf 132507192058063) (lf 1318945) (lf 1318945)) (node (lf 8855234388183685070992) (lf 14020088513050675347548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295801989) (lf 3383707) (lf 14295801989) (lf 14295801989)) (node (lf 14967087323) (lf 13422362691) (lf 14967087323) (lf 14967087323))) (node (node (lf 12148088997) (lf 9445818464107209818288) (lf 12148088997) (lf 12148088997)) (node (lf 8120606761) (lf 1153061708313116862) (lf 8120606761) (lf 8120606761)) (node (lf 1679555) (lf 11275624488) (lf 1679555) (lf 1679555)) (node (lf 139103322218653) (lf 131954818023496) (lf 139103322218653) (lf 139103322218653))))) (node (node (node (node (lf 1335429) (lf 69825364353055) (lf 123159530176596) (lf 1335429)) (node (lf 15503532199) (lf 2007251) (lf 15503532199) (lf 15503532199)) (node (lf 16845873339) (lf 141304358772929) (lf 16845873339) (lf 16845873339)) (node (lf 14027432133) (lf 1597475) (lf 14027432133) (lf 14027432133))) (node (node (lf 24740957921293) (lf 134156257886372) (lf 131956428636256) (lf 24740957921293)) (node (lf 1532067) (lf 16712114389) (lf 1532067) (lf 1532067)) (node (lf 1564735) (lf 3244331) (lf 1564735) (lf 1564735)) (node (lf 123709085556937) (lf 98967321215016) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 1319061) (lf 68727060930605) (lf 1319061) (lf 1319061)) (node (lf 62125695639569) (lf 2040052) (lf 62125695639569) (lf 62125695639569)) (node (lf 1614019) (lf 3408241) (lf 1614019) (lf 1614019)) (node (lf 6510272597) (lf 15772057652) (lf 6510272597) (lf 6510272597))) (node (node (lf 123708011454621) (lf 140203773452463) (lf 123708011454621) (lf 123708011454621)) (node (lf 1482805) (lf 9445872513900345131196) (lf 1482805) (lf 1482805)) (node (lf 127007486189767) (lf 136349106503696) (lf 127007486189767) (lf 127007486189767)) (node (lf 68725718556701) (lf 15033983072) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 11074084997) (lf 1843297) (lf 136353669906516) (lf 11074084997)) (node (lf 2751766537) (lf 2056371) (lf 2751766537) (lf 2751766537)) (node (lf 68723570810909) (lf 141304224555201) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906480325) (lf 14227767331) (lf 15906480325) (lf 15906480325))) (node (node (lf 25840603766799) (lf 130857387704518) (lf 16644923512) (lf 25840603766799)) (node (lf 12685025453) (lf 16980549813) (lf 12685025453) (lf 12685025453)) (node (lf 12953575611) (lf 3473729) (lf 12953575611) (lf 12953575611)) (node (lf 123709085524113) (lf 116559507521576) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 17044376608787) (lf 139104396091565) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751783057) (lf 17114833147) (lf 106114751783057) (lf 106114751783057)) (node (lf 1613893) (lf 3252619) (lf 1613893) (lf 1613893)) (node (lf 8120967255) (lf 116561118134336) (lf 8120967255) (lf 8120967255))) (node (node (lf 1351843) (lf 1974385) (lf 1351843) (lf 1351843)) (node (lf 1098981675319574676) (lf 2089087) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114362699792580) (lf 10469687324) (lf 114362699792580) (lf 114362699792580)) (node (lf 123709890977949) (lf 16644595832) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 13221798021) (lf 1153045214564843680) (lf 15435874390) (lf 13221798021)) (node (lf 96768365985928) (lf 1126034062429536434) (lf 96768365985928) (lf 96768365985928)) (node (lf 106115557138605) (lf 141303419248833) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040730831) (lf 15033172003) (lf 16040730831) (lf 16040730831))) (node (node (lf 7674566190327676371080) (lf 62129454243881) (lf 139654620758136) (lf 7674566190327676371080)) (node (lf 15906218125) (lf 8121147479) (lf 15906218125) (lf 15906218125)) (node (lf 17114325167) (lf 3375445) (lf 17114325167) (lf 17114325167)) (node (lf 1744981) (lf 138549740404776) (lf 1744981) (lf 1744981))) (node (node (lf 85837127663781805736230924) (lf 69826572574823) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106114751766673) (lf 17114816699) (lf 106114751766673) (lf 106114751766673)) (node (lf 13490495621) (lf 3416479) (lf 13490495621) (lf 13490495621)) (node (lf 8120868937) (lf 15772155968) (lf 8120868937) (lf 8120868937))) (node (node (lf 29140078370853) (lf 141303419363565) (lf 29140078370853) (lf 29140078370853)) (node (lf 12752142502) (lf 1153061709118554334) (lf 12752142502) (lf 12752142502)) (node (lf 114362699776136) (lf 704542) (lf 114362699776136) (lf 114362699776136)) (node (lf 123709890928797) (lf 13422477384) (lf 123709890928797) (lf 123709890928797)))) (node (node (node (lf 13490004101) (lf 134156258132132) (lf 16643981398) (lf 13490004101)) (node (lf 1532077) (lf 8389566517) (lf 1532077) (lf 1532077)) (node (lf 139101174472861) (lf 3359007) (lf 139101174472861) (lf 139101174472861)) (node (lf 1712209) (lf 16643981347) (lf 1712209) (lf 1712209))) (node (node (lf 14295474325) (lf 1958123) (lf 14295474325) (lf 14295474325)) (node (lf 11745419407) (lf 2039929) (lf 11745419407) (lf 11745419407)) (node (lf 141300197728417) (lf 3473751) (lf 141300197728417) (lf 141300197728417)) (node (lf 1098999269653364884) (lf 109963242962996) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 18144022470673) (lf 132507192058031) (lf 18144022470673) (lf 18144022470673)) (node (lf 8855301943827497320592) (lf 14020088513050675347516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7822338331541218279556) (lf 3441023) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224371956933029675162) (lf 13423370312) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11342749829) (lf 1153054011731607728) (lf 11342749829) (lf 11342749829)) (node (lf 8120705065) (lf 141304359002337) (lf 8120705065) (lf 8120705065)) (node (lf 1695939) (lf 12080021539) (lf 1695939) (lf 1695939)) (node (lf 139103053717661) (lf 136352864600136) (lf 139103053717661) (lf 139103053717661))))) (node (node (node (node (lf 1597573) (lf 140202833862875) (lf 126458065109076) (lf 1597573)) (node (lf 15503581351) (lf 2007219) (lf 15503581351) (lf 15503581351)) (node (lf 1548349) (lf 141304224751841) (lf 1548349) (lf 1548349)) (node (lf 14832771277) (lf 1597603) (lf 14832771277) (lf 14832771277))) (node (node (lf 42333143965709) (lf 1892455) (lf 136354475212896) (lf 42333143965709)) (node (lf 1053944579064430754) (lf 16712114357) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 69823350956063) (lf 3309867) (lf 69823350956063) (lf 69823350956063)) (node (lf 132506252353741) (lf 105564391079976) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1220745) (lf 16980517101) (lf 1220745) (lf 1220745)) (node (lf 62126769446929) (lf 2097401) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630403) (lf 3457393) (lf 1630403) (lf 1630403)) (node (lf 5839167561) (lf 136351522422836) (lf 5839167561) (lf 5839167561))) (node (node (lf 15100813457) (lf 131407143362735) (lf 15100813457) (lf 15100813457)) (node (lf 93091568025196665124454420) (lf 9445872513900345000124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 113263121064130) (lf 92369446043676) (lf 113263121064130) (lf 113263121064130)) (node (lf 68725718491165) (lf 1925315) (lf 68725718491165) (lf 68725718491165)))) (node (node (node (lf 13221568645) (lf 1153045214564942032) (lf 138552693194836) (lf 13221568645)) (node (lf 792726454291169416) (lf 1859795) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115557187765) (lf 141303956250849) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906480269) (lf 14228414548) (lf 15906480269) (lf 15906480269))) (node (node (lf 43432789811215) (lf 130857387704486) (lf 16913358972) (lf 43432789811215)) (node (lf 15906250925) (lf 2007253) (lf 15906250925) (lf 15906250925)) (node (lf 12953575599) (lf 3522881) (lf 12953575599) (lf 12953575599)) (node (lf 132506252353681) (lf 11274993704) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 32437673631771) (lf 16980484301) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607919) (lf 16980599003) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713432342661) (lf 3449251) (lf 112713432342661) (lf 112713432342661)) (node (lf 8120885321) (lf 12885606464) (lf 8120885321) (lf 8120885321))) (node (node (lf 1368227) (lf 111225344864161882050265136) (lf 1368227) (lf 1368227)) (node (lf 1098977826827436180) (lf 14093884496544902529118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 936859236700815496) (lf 136349911810076) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139103053766869) (lf 16913031292) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 7231862348606289805445) (lf 1153045214430625952) (lf 876630) (lf 7231862348606289805445)) (node (lf 10994736881380318609442) (lf 8389599349) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 139101174472885) (lf 3227907) (lf 139101174472885) (lf 139101174472885)) (node (lf 14966972615) (lf 15033720928) (lf 14966972615) (lf 14966972615))) (node (node (lf 46732801187861) (lf 66528037642313) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 8523800679) (lf 11879702695) (lf 11879702695)) (node (lf 1144019871287689390) (lf 3359063) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 102762974726246480931749908) (lf 139649252048936) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 10551960982613844549658) (lf 69826572574799) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 132504104607917) (lf 9372081034554964132026) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295867589) (lf 3539325) (lf 14295867589) (lf 14295867589)) (node (lf 8120967241) (lf 136352327729216) (lf 8120967241) (lf 8120967241))) (node (node (lf 95119098552453) (lf 132507192107217) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362510377) (lf 1153061709118554302) (lf 4362510377) (lf 4362510377)) (node (lf 12175328519692063703106) (lf 16643981342) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139103322218701) (lf 123158724870216) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 110512261111941) (lf 129757540286628) (lf 16912449622) (lf 110512261111941)) (node (lf 1433763) (lf 7852433461) (lf 1433763) (lf 1433763)) (node (lf 7084401006900703232156) (lf 3440927) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62127843385361) (lf 16644333688) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 12147925125) (lf 1925347) (lf 12147925125) (lf 12147925125)) (node (lf 16040583343) (lf 17181909236) (lf 16040583343) (lf 16040583343)) (node (lf 1153027620231151776) (lf 3318163) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1098995421161226388) (lf 116560312827956) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 35736342749213) (lf 140203907735759) (lf 35736342749213) (lf 35736342749213)) (node (lf 1466419) (lf 14020088513050675216444) (lf 1466419) (lf 1466419)) (node (lf 1630279) (lf 3539327) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 14228676692) (lf 1810525) (lf 1810525))) (node (node (lf 11611185285) (lf 1007715) (lf 11611185285) (lf 11611185285)) (node (lf 12819341499) (lf 141304359002305) (lf 12819341499) (lf 12819341499)) (node (lf 1794255) (lf 12080930868) (lf 1794255) (lf 1794255)) (node (lf 9298167940976811278492) (lf 138551887888456) (lf 9298167940976811278492) (lf 9298167940976811278492))))) (node (node (node (node (lf 13020446852) (lf 140202833862863) (lf 15772319828) (lf 13020446852)) (node (lf 1035923583082487970) (lf 2056419) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 35738221977629) (lf 141304224686305) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906513101) (lf 13422362659) (lf 15906513101) (lf 15906513101))) (node (node (lf 112709673787525) (lf 108203214782563847118798918) (lf 136354877866086) (lf 112709673787525)) (node (lf 1417261) (lf 2072821) (lf 1417261) (lf 1417261)) (node (lf 69823216705567) (lf 3473717) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709085556881) (lf 13087604776) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1319049) (lf 16175177933) (lf 1319049) (lf 1319049)) (node (lf 106114751783081) (lf 17181909236) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728707) (lf 3482023) (lf 1728707) (lf 1728707)) (node (lf 8120885333) (lf 13087801408) (lf 8120885333) (lf 8120885333))) (node (node (lf 15101075617) (lf 8855513644349823500462) (lf 15101075617) (lf 15101075617)) (node (lf 103915996995733) (lf 9445872513899808129212) (lf 103915996995733) (lf 103915996995733)) (node (lf 126457663250626) (lf 109961632350236) (lf 126457663250626) (lf 126457663250626)) (node (lf 123709890978005) (lf 16107724912) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 11074183301) (lf 1013431976714698912) (lf 139652204838996) (lf 11074183301)) (node (lf 92919873962120) (lf 1859763) (lf 92919873962120) (lf 92919873962120)) (node (lf 106115557187741) (lf 141303956250817) (lf 106115557187741) (lf 106115557187741)) (node (lf 14027448519) (lf 704547) (lf 14027448519) (lf 14027448519))) (node (node (lf 13825851535) (lf 127008761233574) (lf 136355548954736) (lf 13825851535)) (node (lf 15906218149) (lf 2007221) (lf 15906218149) (lf 15906218149)) (node (lf 17114341567) (lf 3547567) (lf 17114341567) (lf 17114341567)) (node (lf 5839167571) (lf 123156577386536) (lf 5839167571) (lf 5839167571))) (node (node (lf 50029859676187) (lf 16980484269) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766697) (lf 16980598971) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295834821) (lf 3375485) (lf 14295834821) (lf 14295834821)) (node (lf 6510256201) (lf 123158187999296) (lf 6510256201) (lf 6510256201))) (node (node (lf 1466531) (lf 13577312605488242360368) (lf 1466531) (lf 1466531)) (node (lf 1466535) (lf 14093884496544902529086) (lf 1466535) (lf 1466535)) (node (lf 110514207752328) (lf 11274616862) (lf 110514207752328) (lf 110514207752328)) (node (lf 123709890928845) (lf 17047249022) (lf 123709890928845) (lf 123709890928845)))) (node (node (node (lf 9731907717) (lf 1892579) (lf 1925206) (lf 9731907717)) (node (lf 1433773) (lf 8121131093) (lf 1433773) (lf 1433773)) (node (lf 106115557073053) (lf 3522833) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040714439) (lf 1925283) (lf 16040714439) (lf 16040714439))) (node (node (lf 10537312389) (lf 62129453998121) (lf 10537312389) (lf 10537312389)) (node (lf 12819243183) (lf 8523800663) (lf 12819243183) (lf 12819243183)) (node (lf 1581121) (lf 3408215) (lf 1581121) (lf 1581121)) (node (lf 1098999269653364932) (lf 105565196386356) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 10551960982613844549646) (lf 140203907735783) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 132504104607913) (lf 2072701) (lf 132504104607913) (lf 132504104607913)) (node (lf 117111747289221) (lf 3359103) (lf 117111747289221) (lf 117111747289221)) (node (lf 1794139) (lf 139650862661696) (lf 1794139) (lf 1794139))) (node (node (lf 11611218085) (lf 1153054011731837136) (lf 11611218085) (lf 11611218085)) (node (lf 8120705077) (lf 1153061709118423230) (lf 8120705077) (lf 8120705077)) (node (lf 1695949) (lf 11274616867) (lf 1695949) (lf 1695949)) (node (lf 123709890863261) (lf 13422649416) (lf 123709890863261) (lf 123709890863261)))) (node (node (node (lf 110512261177481) (lf 134155586797732) (lf 17046683734) (lf 110512261177481)) (node (lf 1532079) (lf 16980582645) (lf 1532079) (lf 1532079)) (node (lf 9298023808194401632412) (lf 3473695) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709085573321) (lf 16912769148) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 14295408773) (lf 2056427) (lf 14295408773) (lf 14295408773)) (node (lf 1450033) (lf 17181909236) (lf 1450033) (lf 1450033)) (node (lf 1153027620231053472) (lf 3359079) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1098999269653250196) (lf 12080300084) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 35736342749201) (lf 140203907735727) (lf 35736342749201) (lf 35736342749201)) (node (lf 1482931) (lf 139104127525053) (lf 1482931) (lf 1482931)) (node (lf 56630687899719) (lf 109960827043856) (lf 56630687899719) (lf 56630687899719)) (node (lf 68725718605909) (lf 704579) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 12148056197) (lf 2056437) (lf 12148056197) (lf 12148056197)) (node (lf 12685107379) (lf 141304358969569) (lf 12685107379) (lf 12685107379)) (node (lf 1794243) (lf 12885426211) (lf 1794243) (lf 1794243)) (node (lf 9298154428528259072156) (lf 139651399532616) (lf 9298154428528259072156) (lf 9298154428528259072156))))))
set_option maxRecDepth 65536 in
private def p2507254 : Prog := (q (q (q (q (q (q (q (q (w 0x10d620081cb0805 0x10d40e881c70821 0x10d616482f083a3 0xb9a21bc01b000d) (w 0xd4213fc2e904fe 0xa0411142e786a6 0xa3c116421d843a 0xa0612982ee8447)) (q (w 0xb82174c28905e5 0xb3615482cd048a 0xbbe10382050301 0x6e60df82830371) (w 0x6fe15482cb05c1 0xd5a141c03d000d 0xbc41a7843986b2 0xb2415b820105ba))) (q (q (w 0xb9e17383428877 0xb1a1a1c0410375 0xb92163c305053e 0xa8c15e443d8596) (w 0x10fe1818210857b 0x8ba122c2450431 0xac41a144418106 0x10f617d843c8687)) (q (w 0xeea221c0cf0149 0xd02222c3f10082 0xaa4205434186b2 0xcf41984447853e) (w 0x2540ba8325864a 0xcf606f80ea8663 0x11261ce83eb000d 0xeda225c1310149)))) (q (q (q (w 0xf2a1dbc3c100ce 0xf32226c40300ce 0x23a227c41100ce 0xcfa228c06b00da) (w 0x7c421e433f86b2 0xd041ab44538552 0x7640c481808683 0xd5e1098215032a)) (q (w 0x1a22ac0d7027d 0xa8c16143ef87de 0x11660a781bc88af 0x1a22dc2a10585) (w 0xdc024445d806e 0x117e0038437006f 0x87a14fc29f0585 0x4a404a4461829e))) (q (q (w 0xd2c18a4127824e 0x942000c0010646 0xc5610c821f015e 0x3b2191c2d50525) (w 0x1e410d434b81be 0x1196070829288c7 0x4f215fc2a5057d 0x2b413b44678256)) (q (w 0xb4c052446984f6 0x11ae150821885a7 0x252236c0df01d1 0x1fc00340018002) (w 0x11be08680a4812b 0xb4a238c3470689 0xb2c17a42d3847e 0x11d60ac821e88e7))))) (q (q (q (q (w 0x5ca23bc1590371 0x53c0db4479829e 0xce00b803288f7 0x1220fdc1fb0375) (w 0x31409c447d8042 0x120615282c288ff 0x3b2237c11308dd 0x494178448380fe)) (q (w 0x2ec01742f18402 0x2ee18882c4805f 0x5b2242c25305d9 0x13c19844878356) (w 0xd04137404f809a 0xc94093426f85da 0x94011812782ea 0xc960cf816c82eb))) (q (q (w 0x4d215ec3110579 0x8ba04dc0970136 0xa140794135842e 0xb7416484328663) (w 0x10b423743418606 0x45c0524489822a 0x654104410f821e 0x65c134411783b2)) (q (w 0x12400580ec8917 0x4b4087448d807a 0x119a247c13f0282 0x35406680a5021e) (w 0x68c10a4467891e 0xb24137449183ea 0x29409580f284df 0x124e06680d5010e)))) (q (q (q (w 0x13a01bc01b006d 0xac00044958056 0x15c026804b0052 0xb12000c05b00aa) (w 0x2d409f4029861a 0x4b406a80a48057 0x12e09e81410256 0x13624780cd021d)) (q (w 0x1122087c12f01e5 0xa0c1ee83e1038e 0x37c075803d0082 0xa4c18182d4861b) (w 0x5fc23780b5027e 0xa0c1f281470292 0x43408a806701ce 0x5fc19140e7861a))) (q (q (w 0x254149c1470292 0x1a04ac0df0142 0x25423783e5091a 0x37c086811500ce) (w 0xb4c11d82f4812b 0xc0c09f80b508de 0x3b40898067012a 0x25618680e701be)) (q (w 0x8fc11c82e30859 0x11b40a080a9014a 0x3c404a40a18912 0x2a61f08006812b) (w 0x4ac16b830b0141 0xf9414940a1825a 0x43c09580a1000e 0x28603380df091a)))))) (q (q (q (q (q (w 0x3ca073c0410379 0x9c2050c0df0142 0x7fa11fc2d905ce 0x8540b681d90312) (w 0x13a0c4c1a90426 0x16c02880530046 0x13e164823e8047 0x3ca028c0cd08dd)) (q (w 0x282015c12d0056 0x105a04ac45b012a 0xabc04a40a1838e 0x4fc096846e812b) (w 0xabc24141d98282 0x97c12b8086847f 0x4c408182f501e6 0x40e092843a810f))) (q (q (w 0x8fa098c1330895 0xfac099c0070506 0xf1c099428381be 0x25414180fb01be) (w 0xa64081409588b6 0x8fa099c10903c6 0x4240814283807a 0xcbc196410983c6)) (q (w 0x4e2149c35d0272 0xbc0194139824a 0xbdc1778207004e 0xc44160402781e6) (w 0x71c1c6402f854a 0x1ac03780ed0082 0xe72019c391055e 0x2541c08033005e)))) (q (q (q (w 0xe4182811e805f 0xa9407480ed0582 0xbc09b80fb073a 0x264037806b0146) (w 0x7c40dd402f812a 0x29407080868067 0xeea01cc0ab019a 0xfc0248437039a)) (q (w 0x71c1de83b9000e 0xbc07d820b076e 0x444052408781f2 0x21c1df40958232) (w 0x882043c02f01f2 0xfea04cc2ad042e 0x2051c01b038a 0x22c039803102ea))) (q (q (w 0xc5c0e080e502c2 0xcbc19d831f064e 0xd141a481d7068e 0x66c0c8826d0412) (w 0x90416f8211042a 0xa7421382530442 0x80415b82eb035e 0xdb4217805b006a)) (q (w 0x41407a83d50236 0xe6c01783c506ea 0x8b4218842907d2 0x19c024800f0022) (w 0xf1407a83d50012 0x32c1b180a3005e 0x3bc05f80cd0172 0x4fc06e8285051e))))) (q (q (q (q (w 0x10c404a812d0056 0x3d41ea80670856 0xbc1e283eb000e 0x27c0904031810e) (w 0x45c0c44073812e 0x6a421b82150426 0x10ac02681c507f6 0xbac0d9806707d6)) (q (w 0x28c024404d85ae 0x22e1f5800708ba 0x70406c815d090d 0x12419b80ab0022) (w 0x48c21b8353027e 0xb7421d83fb06a2 0xdb403981e3038a 0x1c033804d0116))) (q (q (w 0x6bc1e2829d07d6 0x4141ba8201056e 0x22401882c905ae 0xbc1e280f507aa) (w 0x8cc2134031810e 0x33405c842f045a 0xac09f828f01de 0x61c12840a3825a)) (q (w 0x4410e81730162 0xfec21b8049001e 0x25421881c5009a 0x19c21580310146) (w 0xbc1e280f507aa 0x3e04383eb000e 0x52c0ae84370649 0x7140da81c107f6)))) (q (q (q (w 0xd641a683330672 0xd4000831b063a 0x7d40f4836d0302 0x10a413f81dd03f2) (w 0xe6c1f483eb0856 0xfea018c1af053a 0x40e2836d08be 0x10d41ae832f0642)) (q (w 0x2b41b180310862 0x4b405280a701a6 0x50409e81230256 0x10a415b8201001e) (w 0x19c1cd83e90856 0xbc1e280f507aa 0xfac003800906ea 0xa2c17a4001810e))) (q (q (w 0x4bc09f802b0172 0xbdc0d382ee8013 0xb4c06c80e1004e 0x2ac01c8009014a) (w 0x10cc097813d027e 0x19c21580890002 0xbc1e280f507aa 0x604383eb000e)) (q (w 0x77c1218255024d 0xb6c21a82ed03c2 0xd341a7835b0682 0x10a419a833906b2) (w 0xc4c217839b07d2 0x10cc18584310592 0x440b7400f8606 0xfec0ae84370092))))))) (q (q (q (q (q (q (w 0x19c00781c50382 0x6bc14e83eb000e 0xc0c2198201056e 0x22c1b6400f86ea) (w 0xc2c218800f0216 0x3d41ea80670002 0x6043802f078a 0x9e409580b10149)) (q (w 0x85c115400f827e 0x2ac09080e10926 0x84c0ca8199001e 0xf5421580890342) (w 0xbc03983c501ea 0x90404c8426801f 0x674137804f04a6 0x12a013c2370186))) (q (q (w 0x3d41ea842b001e 0x10bc189802f078a 0xf5415b8201004e 0xf14218829b01ea) (w 0xe406c400f805e 0x2409e813f0156 0x3c2198303025e 0x7cc0f781e70302)) (q (w 0xd8c0dc81dd03e2 0x6c00b800d07f6 0x102c01f80490016 0x22400383750002) (w 0xf5403383eb0856 0x21c01783c501ea 0xbc2000c0870836 0xadc09282c90526)))) (q (q (q (w 0x622d80008013 0xe02005c32f0641 0x3e407a839d0176 0x6017800106fa) (w 0xb4a007c2c905e1 0x5e17c82f704be 0x9e0ec80510095 0x99a015c14502cd)) (q (w 0x5140b2402f8476 0xe60a1815a8063 0x942026c23b04d1 0x1ac040404f8472) (w 0x206152834a80a3 0xfba043c23b0915 0xab4230408b8742 0x28e15684748133))) (q (q (w 0xa0205fc2b101cd 0xadc00740c3856a 0x32e0a18356801f 0x1a069c32f0631) (w 0x5ec00340d987ca 0x3960a3800681bb 0x1a073c143000d 0x51400340e98706)) (q (w 0x3d60a4800681df 0x1a08bc179000d 0xe9c003411982fe 0x47e1ed80068237) (w 0x1a093c3dd000d 0xfb40034143878e 0x51e1f38006828b 0x1a0a4c3e3000d))))) (q (q (q (q (w 0xe140c040078772 0x1600281808297 0x3620a5c3970295 0x1a407440d9872e) (w 0x3a603880f480d3 0x47a07ac3790235 0xe34093411b8712 0x49e1c08142823f)) (q (w 0x51a0a1c39f0289 0xe4405441458732 0x51e1ca81488153 0x1122003c37d000d) (w 0x5ca0a4c42b000a 0x9da0adc1a902a6 0xb920aec247034a 0x2dc06d40b18162))) (q (q (w 0x36e0d48170816f 0x5860e381cd07e1 0xb402a849500ad 0x20c116402d80ae) (w 0x15e096813e80ab 0xcf20b2c2cb05ed 0x9ea08ac2ab022a 0x4c073416784ae)) (q (w 0x214116417580d6 0x14054408584b6 0x3340524179882e 0x1407740cd81aa) (w 0x3560db81ef03ce 0x3d20bdc0bb0749 0x4241da417f806e 0xb1418282ff0766)))) (q (q (q (w 0xeb41d583a30536 0xd9407a803f007a 0xecc1b7804902fe 0x6c07a4109858e) (w 0xaa084c10902ff 0xa8c0de4181832a 0x426084817a8313 0xeaa0bfc17f0091)) (q (w 0x3d401f83ad038e 0x4260bf81090762 0x37c021823f01e9 0x116c1d880f70746) (w 0x4260848067074a 0x3d606f828301e9 0x15a0bfc1f10371 0x12c0888095019a))) (q (q (w 0x3dc07a83a2832b 0x66e22d83b081eb 0x5ee0bd80f581ea 0x5ec1d881c70759) (w 0xea40e683ac82f7 0xeac15e83b10212 0x3d607a83a502f6 0x3d41d781cb0759)) (q (w 0xc240ca40f58336 0x5ee10b821a8213 0x6ea0cac2b50909 0xbca0cdc1b70022) (w 0x81c17c41a784ae 0xaa401941af84ba 0x6ce0ac817e8067 0x1162075c2a501d5)))))) (q (q (q (q (q (w 0xec0fd41b5855a 0x19c10841bb8552 0x6c0ad41c18616 0x2ce059804e82b7) (w 0x75e10282d103b5 0x7660c8819305f1 0x61c0db828905c1 0x5ca0c1c2a90306)) (q (w 0x20c04741db8352 0x786153824483bf 0x7e60f882a9036d 0x7ee0f882fb037d) (w 0x3b208ac0410229 0x82603c80df055e 0x132119c03d023d 0x31c221404d8172))) (q (q (w 0x31e10b84408173 0x8de06f828300d1 0xe211dc29101d9 0x19c09f40398316) (w 0x8b40cb80308317 0x11f401f80688487 0x7341c9838700ce 0x3dc1bb837f0396)) (q (w 0xe2c11b837b01f2 0x1a422b839a80d3 0x38407940698716 0x1a60e3806881c3) (w 0x1a6034845b0735 0xaa0c8c1910429 0x8de0b78173031e 0x9460108245829e)))) (q (q (q (w 0x122034c069071d 0x63405942558032 0x63602082328167 0x60a119c2ad08f5) (w 0x7b41664183830a 0x57e0af822684b7 0xfca113c0670091 0x8420eac1cb03aa)) (q (w 0x1a401141918322 0xb6034802c8047 0x39a034c1c30835 0x72420d42118336) (w 0x1a4205425d87f6 0x15610b805480d3 0x47203ec07d0439 0x100204bc097013e))) (q (q (w 0x27e0b083f303a6 0x5860a8803f0371 0x89a12fc2c90501 0x99e00d8227807e) (w 0x101c134c03f0091 0x28606c80a10032 0x118a06cc00101e9 0x8e6157823d0472)) (q (w 0x6dc0c4803b03f9 0x8e611c80d88313 0xf4c03380a101b1 0x10ac11c83c301ee) (w 0x10aa050c42108b6 0x105c050845b0396 0x8e606282708143 0x14211ec12f05ed))))) (q (q (q (q (w 0x85c10c426d849e 0x29605080a484df 0xc52065c0a10195 0x28401342718142) (w 0x4c60508130804f 0x252025c0a10095 0x28400240958142 0x33605080cc800b)) (q (w 0x42206ac0a101a9 0x28423341098142 0x28605080b884ef 0x2e606f8283028d) (w 0xc4c01342798782 0x9ee0028006804f 0x76a00fc01f02d9 0x4ac05042818042))) (q (q (w 0x15a144c141027a 0xa2408880950142 0x36a04ac06700af 0x1ac07641118042) (w 0x344052406f80de 0x4ac05240c98192 0x9f406140ed825a 0x31c04380548187)) (q (w 0x9de1898276825b 0x1ac1be80810739 0x90e121822e8103 0x5b213ec0870459) (w 0x8520a6c1a3029a 0x4401c41ad835a 0x52201cc21f0436 0xc210dc205040e)))) (q (q (q (w 0x77c11b426184c2 0x84224807b02a6 0x444065828083bf 0x21c22041118352) (w 0xbd40cc8164810f 0xae40af41658596 0x37c141844882bf 0x9b410f4199878a)) (q (w 0x1092136c2a70432 0x1fc10f428181b2 0x3e407a428982a6 0x20c02380908517) (w 0x11440508090808f 0x31e07780c68143 0x8e02980250045 0x3ca012c27d045d))) (q (q (w 0x14e06480ff01fa 0x21413f824b0149 0x2161728287059e 0x3260b2802f08e5) (w 0xa0a0b2c0fd0239 0xabc144424b81be 0x97e15a825e84fb 0xb2031c06304ed)) (q (w 0x70c140402d80b6 0x7141fd81df053e 0x7141fa41df853e 0x71c0ef42778386) (w 0x2f605e812c83bf 0xaa416580b1037d 0x4b60d181728163 0x6fe10b807b0145)))))))) (q (q (q (q (q (q (q (w 0x1c404e80870459 0x2f402a40878106 0x5540a580e6813b 0x40408e40bd82b2) (w 0x23404d80b68203 0x12400980f300ca 0x66c00c817f0522 0x4dc07b8449007e)) (q (w 0x36404181f10552 0xc2c04380568137 0x21e01f8043024e 0xcc148809d01e5) (w 0x364041809b010e 0x26e0df8146810f 0x21e04384250516 0xf04003803f0365))) (q (q (w 0x140634087810e 0x64412d81a50296 0x27618381f1042a 0x2740428053008d) (w 0xc1c0f882a90106 0x39407381f880a7 0x27600280858296 0x8540c8825b034a)) (q (w 0x14a05bc30703e2 0x2dc03380f70702 0xe7402940b781b2 0x2de04380d9016e) (w 0xf3c06b80470211 0x10941ca80f70516 0x362023c087016e 0x11c1be83c100a6)))) (q (q (q (w 0x11e15482c3010e 0x11c20580f70779 0xe3402b405383be 0xf2c145830b03be) (w 0xef4205840300a6 0x1132029c1df008e 0xef4205805301ee 0x100c16381df008e)) (q (w 0x6da029c1df008e 0x21e15481ed0362 0xfd205bc29101e5 0x8140d340f3839a) (w 0x704102809c8213 0x2760fd824d03e2 0x75c1a181bb0201 0xaa40f8843d0362))) (q (q (w 0x55603381908203 0x764174834302c9 0x64410680610326 0x7c40aa4165840e) (w 0x6c410880868323 0x55410a81830292 0xe740f882a900ce 0x52e0a580e4810f)) (q (w 0x3ca088c0670221 0x4541e740f38396 0xebc14580fb0782 0xa3411041158396) (w 0x60e07381b882ab 0x5ce0a7802102e5 0x286050812b01c1 0x272095c0d90229))))) (q (q (q (q (w 0x2f40bf409d8322 0x10f417d81650202 0x7ec12781f10552 0x40401f8084817b) (w 0x10f417d80bd02ca 0x93c12681f10552 0x944079408583f6 0xc2c04a40bd8256)) (q (w 0x9440e683c90712 0x25607b80bd0256 0xd0a061c0c302bd 0xeec22280790476) (w 0xcfc21c80c280f3 0x73403c40c384a6 0x25415481df04a2 0x1e609580bd03e2))) (q (q (w 0x1e40e5809b0229 0x72c0428046812b 0xbf404e408580f2 0x1e40e58047010a) (w 0x3940194047812a 0xaa4020806f037e 0x1e404a812b008e 0x10940e483fa8067)) (q (w 0x11e08680cc8083 0x47a037c2050479 0x36203cc03303be 0xc2c1c8805780ae) (w 0x21c205408580ce 0x2140ef82c70616 0xcc1c68056810f 0x19c04281df010e)))) (q (q (q (w 0x71c1e640578616 0x1c40368242810b 0x1c4035809880db 0xe440e3811f00d7) (w 0x1c6001845b0892 0x112403881cd0235 0xe001839108b6 0x6e2038c1c70151)) (q (w 0x6ac00f408783e6 0x9ac1508270803f 0x5e40ef80e701d2 0xc08c811701ba) (w 0x25422b811e812b 0x2661518188812b 0x3a413582ad04e1 0x1e40e3811f01ce))) (q (q (w 0x46408b80dd02f2 0x1e604a84490006 0x6f204ac067087d 0xf4054409b807e) (w 0x26e0a8809a813b 0x39a043c03b010d 0x1840438049001a 0x1261808166801b)) (q (w 0x9ba043c0650359 0x71c1de40bd848e 0x72c1e040cd877e 0x61413d819f01bb) (w 0x79c06e4101877e 0xefa06ec3bf0202 0x3740664101838e 0xeec0e683be819b)))))) (q (q (q (q (q (w 0x72c1df40cd819a 0x33422d83c481bb 0x43600d80e4819b 0x1fc13e8039047d) (w 0x70c0a34039855e 0x85c01c811f0152 0xe406380d901be 0xe600180df042e)) (q (w 0x39a036c06b00d9 0x1122063c21f0146 0x46c13982bf039a 0xabc063807f0152) (w 0x86401c806d042e 0xabc10b80c702ea 0x31a08ac03900da 0x85c11580ef00fe))) (q (q (w 0x4ae01c806d055e 0x1fc0a2c0790289 0x1b410b82af018e 0x9d40b5407f8072) (w 0x9f40a780ef0432 0x1b4095807f022a 0xe615782170072 0x382036c0850795)) (q (w 0x4041e2407f8262 0x102c0ef841a810b 0x1060798040818f 0x1ba070c3130221) (w 0x8c4061406f85a2 0x8e02d80228187 0x16e18082d10211 0x8b200bc131002d)))) (q (q (q (w 0x2d614382d3016a 0xf52080c0050289 0x32c0ed406d80da 0x116c0e384308197) (w 0x28604180a08213 0xeec1e0817301b1 0x4560ab81b88223 0xf12095c2ad02f5)) (q (w 0x119206ec45b01ba 0x212052c0a505a6 0x3741e0408588b6 0x334105811081bb) (w 0x7341dd800702c2 0xf1404283bd077e 0x4fa003c0dd08b6 0x11e187813d008e))) (q (q (w 0x362042c24b0151 0x7d40bc40cd88aa 0x81c0bc40dd83d2 0xe40034111840a) (w 0x4560f781148073 0x37c09d804301d5 0x42420640df857e 0x72c04240eb883a)) (q (w 0x10bc0e584188263 0x51209dc42308b6 0x10640e3840904ce 0x116c21783f90276) (w 0x107c0e3840e8277 0xdac0e3836882af 0x4ec07080d882bf 0x104c0e3840481c3))))) (q (q (q (q (w 0x21c016835e82c3 0xd740ee81e50016 0xffc10084350876 0x3b409780a706e2) (w 0xa541fb83d90246 0xd9c159805707fa 0xe24025810500c6 0xfcc03380cd0626)) (q (w 0x12e070813b0626 0x2e4031c131000d 0x32a043c0070096 0x140a540a78352) (w 0x7dc0f581008173 0x31606281388197 0x6d203ec0ad00f9 0xfc08a40ad8076))) (q (q (w 0x3860898006819b 0x1a080c2af000d 0x38c090403d807a 0x44e071811c820b) (w 0x1a028c0e300a1 0x2fc00341158902 0x1ce0718072817f 0x1a08ec33d000d)) (q (w 0x8240034121831a 0x4e612580068263 0x1a04bc0e3012d 0x38c1364027804e) (w 0x14e07180528277 0x1a042c085000d 0x37c003409d813a 0x1e023800681bf)))) (q (q (q (w 0x274023c47d01b1 0x53204ec09f00ce 0x43c017801b0452 0xb4c07f82f50152) (w 0x4f40558073020a 0x32c248812f027e 0xc0c03381a3042a 0x27c1c882070222)) (q (w 0x1bc0ff401b813a 0x67c0d180cb01ba 0xc0c00d80950426 0xd8200dc067013e) (w 0x7c10181290046 0xac008819504be 0x28405483730826 0x10e406c802108fa))) (q (q (w 0xb741aa834f01a6 0x10540f1810b006a 0xb24033829707be 0x19c01b80a8803f) (w 0x58c0c04023813e 0x67c0ff816d041e 0x3ac00f817702fa 0x114054801100ae)) (q (w 0x55c023802302be 0x19c20c809d0036 0x12a008c401013e 0x10040e9801104d6) (w 0xfc12a80d88023 0x104409b844f0022 0x2ec20d40118152 0x552008c4110022))))))) (q (q (q (q (q (q (w 0x5600a81bd0166 0x42200dc03f08ed 0x40408e401f83be 0xbe0e2841a8047) (w 0x11e201ac0110799 0x2e2022c06b021a 0x8640b78187031e 0x6c4146814f055a)) (q (w 0x116022806b021a 0xab4022809b0289 0x12e077816a808f 0x5bc0fe80210275) (w 0x6a4077811901d2 0x26c023804b030a 0x11405f80ad0466 0x1160a782ad00d6))) (q (q (w 0x6ba025c1b10171 0x4cc00f40578602 0x1ae0618426803f 0xfe063803f0891) (w 0x7c41ce801b0305 0x5a4020803f018e 0x32404b82e48037 0x15407a403f8596)) (q (w 0x8b4130822e8083 0x1be0ce823880ab 0x1a039c09301e9 0x4e40cc814501be) (w 0x8c070808101da 0x362003c27900c6 0x482003c0070262 0x8e0038085038e)))) (q (q (q (w 0xc05d8027085d 0xf403c802300ce 0xf403c4023800e 0x21c2244027800e) (w 0x9c22d8007007a 0x484003402782d2 0x8c042802704ee 0x3601d800c800f)) (q (w 0x109a011c08f01e9 0x39a013c231046a 0x7840a2403b8006 0xf60a1803b01d2) (w 0x31200dc1cd0035 0x33c07a405f80be 0x1e606880f480c7 0x3d203ac07501e9))) (q (q (w 0x8407a408181ae 0x6600c80f48043 0x3d2041c08301e9 0x1ec07a407780ee) (w 0x7600e80f480f7 0x3d2043c08d01e9 0x224028408d8122 0xa84235821f015e)) (q (w 0x226041822e80a3 0x2a2047c02102dd 0x412048c11b039a 0x114048409381fa) (w 0x244038811e8123 0x23c0e7811a80e3 0x45c04c811f01de 0x46416b803b01ca))))) (q (q (q (q (w 0x112401481470006 0xa601e814500e2 0xec01480e900a1 0x112408a80710892) (w 0x3bc115402980e2 0x3a40a282570006 0x84046403d8116 0x1c6010817080a3)) (q (w 0x222045c083021d 0x90403740898062 0xa400c822680df 0x24603a8086811f) (w 0x74201ac0f70069 0x3cc2084095808a 0x116c2124095812a 0x4e40144095812a))) (q (q (w 0x1e07c8006812f 0x26610b807b0145 0xa204dc2690051 0x20c046409d8032) (w 0x18c00c80908143 0xa3c14880a50052 0x660458083050a 0x22c04182630445)) (q (w 0x20c09a40198032 0x1600280288123 0x95c02484690169 0x28e03381408093) (w 0x1de03b82490255 0xa2036c0f700d9 0x1b201bc061006e 0x54c11b406d8576)))) (q (q (q (w 0xa604f80210052 0x8403380a701b5 0x66001801880cf 0x22c147808300a9) (w 0x23204fc06d0052 0xf4052801d00c6 0x2dc147822304c6 0x4bc041808b0662)) (q (w 0xa400182eb013e 0xe4014403d80da 0x85c02a4039807a 0x3e401c403d8106) (w 0x18e07d803880ab 0x15602a81c70109 0x18c1e580070071 0x574002400780aa))) (q (q (w 0x1612b830100b6 0x7600e807b00e5 0x7410e807d009d 0xe600180d4803b) (w 0x3200bc003002d 0xc024400d8006 0xe001807e8093 0x9411682650111)) (q (w 0x522012c2170106 0x114034404f85a2 0xf4013405584ba 0x1aa013c42f07f6) (w 0x1542198053024a 0x1bc0fd40538836 0xcac2388053004e 0xf541fd842f0652)))))) (q (q (q (q (q (w 0x1542128375011e 0x44c0418002804f 0xbec229803f0162 0x11fc02f81230866) (w 0x10bc22381f1004e 0xdd41b6805d020e 0x1094205808f07aa 0x1ec00a400380aa)) (q (w 0xab4224804302b2 0x1941b180030136 0x154212840b0136 0x27404d4003813a) (w 0x1094205800300c2 0xbc1fd400380aa 0x5602380038006 0x54c03d812d0039))) (q (q (w 0x8400a80c70892 0xe02a84250006 0x1094047802f0815 0x6c20d401580aa) (w 0x2c016401b87f6 0x241ae81e50182 0x49400782010206 0x15c02782f68013)) (q (w 0x1e403a808701e2 0x10cc180821b002e 0xa6c22480cd0012 0xdb4083801b0862) (w 0x164032806106c6 0x106c21483e90136 0xfec00a83d50006 0x27402a842506ea)))) (q (q (q (w 0x240e2840a8013 0x19a004c41b07f6 0x15c015400b8626 0x7c04180f10866) (w 0x544009840b0046 0xdd400583d50892 0xdc0ed807106da 0xc00481a90042)) (q (w 0x402a84250836 0x622d8055084a 0x56c018400381ee 0x62c04980a28013) (w 0x2e0408313001a 0x2006c049034d 0x81c006400f806a 0x12c01c400d8342))) (q (q (w 0x24401d8259017a 0x25404c82ad0082 0x4c17580248027 0x340024013808a) (w 0xf401240058602 0x1400583d6801b 0x4c001800d00ee 0x11404a80010066)) (q (w 0x2408f4005801e 0x142004c041032e 0x65c004800d009a 0x1c04880830082) (w 0x2540e380050002 0xf42002c001001e 0x140b08003011e 0x72c002c001012a))))) (q (q (w 0x107a003c001044a 0xc00383cd0032 0xc04c8126800f 0x20404e80a08013) (w 0x1c17580250012 0x82c0e84007808a 0x40038225000a 0x40e683c8800b)) (q (w 0x3ca003c0450006 0x1140008007011e 0x1c00183cc800f 0xc0ea80108007) (w 0x912001c001000e 0xa400280030042 0x407c8001000a 0x12e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2507254 : (runProg 5 (evenMask 217) (s2507254,get4 s2507254 0) p2507254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h64 h75 h76 h91 h114 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507254 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2401,(R Z4114 u107 107),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,(R u121 Z2932 121),Z930,Z930⟩,⟨(R u85 Z1481 85),Z3298,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3988,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u76 Z187 76),(R u114 Z2592 114),Z4136,(R u76 Z187 76)⟩,⟨(R u85 Z1068 85),(R u121 (R u114 Z2974 114) 121),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1551,Z3467,Z1551,Z1551⟩,⟨Z2045,Z4016,Z2045,Z2045⟩⟩,⟨⟨(R u76 Z501 76),Z2753,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1196,(R (R (R Z3101 u92 92) u108 108) u123 123),Z1196,Z1196⟩,⟨(R Z1658 u92 92),Z3826,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2196 u11 11),Z4041,(R Z2196 u11 11),(R Z2196 u11 11)⟩⟩,⟨⟨(R u76 Z816 76),Z2849,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3205,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1782,(R Z3908 u107 107),Z1782,Z1782⟩,⟨Z2346,(R Z4084 u107 107),Z2346,Z2346⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2434 u79 79) u107 107),Z4120,Z35⟩,⟨Z989,(R u121 Z2940 121),Z989,Z989⟩,⟨Z1516,Z3305,Z1516,Z1516⟩,⟨(R u101 Z1936 101),Z3994,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z305,Z2639,Z4156,Z305⟩,⟨(R u85 Z1103 85),(R u121 Z2978 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1573,Z3614,Z1573,Z1573⟩,⟨Z2054,Z4022,Z2054,Z2054⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u114 Z2792 114),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1215,(R u57 Z3106 57),Z1215,Z1215⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3832,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u44 Z2228 44),Z4067,(R u44 Z2228 44),(R u44 Z2228 44)⟩⟩,⟨⟨Z830,Z2856,Z830,Z830⟩,⟨(R Z1336 u92 92),Z3210,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1818,Z3950,Z1818,Z1818⟩,⟨Z2358,Z4097,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2484 u108 108),(R Z4124 u107 107),(R u65 Z70 65)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u121 Z2944 121),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1530,Z3309,Z1530,Z1530⟩,⟨(R u101 Z1986 101),(R Z3998 u107 107),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z379,Z2653,Z4165,Z379⟩,⟨(R u85 Z1111 85),(R u121 Z2982 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u91 Z1592 91),Z3668,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2096 121),Z4031,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z694,Z2803,Z694,Z694⟩,⟨Z1221,(R u121 Z3143 121),Z1221,Z1221⟩,⟨Z1753,Z3874,Z1753,Z1753⟩,⟨(R u44 Z2235 44),Z4072,(R u44 Z2235 44),(R u44 Z2235 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z2885 u64 64),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z3234 u64 64),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z3969 u79 79),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2367,Z4103,Z2367,Z2367⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R u114 Z2588 114) u116 116),(R Z4129 u107 107),(R u76 Z181 76)⟩,⟨(R u85 Z1061 85),(R u57 Z2952 57),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1541,Z3458,Z1541,Z1541⟩,⟨(R u101 Z1998 101),Z4010,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u76 Z497 76),(R u101 (R u85 Z2736 85) 101),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u85 Z1159 85),(R u57 Z3013 57),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1630 u64 64),Z3719,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2165 u108 108),Z4037,(R Z2165 u108 108),(R Z2165 u108 108)⟩⟩,⟨⟨Z777,Z2838,Z777,Z777⟩,⟨Z1231,(R Z3179 u64 64),Z1231,Z1231⟩,⟨(R u114 Z1758 114),Z3881,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u101 Z2304 101),Z4079,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u114 Z924 114),Z2909,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u28 Z1409 28),(R Z3262 u123 123),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u101 Z1890 101),Z3982,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2371,Z4110,Z2371,Z2371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2402,Z4115,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R u121 Z2933 121),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u85 Z1482 85),Z3300,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z1932 101),Z3990,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z261,(R (R u114 Z2593 114) u116 116),Z4137,Z261⟩,⟨(R u85 Z1069 85),(R u121 Z2975 121),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1553,Z3521,Z1553,Z1553⟩,⟨Z2048,Z4017,Z2048,Z2048⟩⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z2768,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨Z1201,(R (R (R (R Z3102 u92 92) u108 108) u116 116) u123 123),Z1201,Z1201⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3827,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u44 Z2224 44),Z4045,(R u44 Z2224 44),(R u44 Z2224 44)⟩⟩,⟨⟨Z819,Z2850,Z819,Z819⟩,⟨Z1288,Z3206,Z1288,Z1288⟩,⟨Z1797,Z3915,Z1797,Z1797⟩,⟨Z2348,Z4086,Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2435,Z4121,(R u65 Z64 65)⟩,⟨(R u28 Z1003 28),(R u121 Z2941 121),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1519,Z3306,Z1519,Z1519⟩,⟨(R u101 Z1937 101),Z3995,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z308,(R (R Z2641 u116 116) u123 123),Z4157,Z308⟩,⟨(R u85 Z1104 85),(R u121 Z2979 121),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u91 Z1580 91),Z3617,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2055,Z4023,Z2055,Z2055⟩⟩,⟨⟨Z619,Z2794,Z619,Z619⟩,⟨Z1216,(R u121 Z3132 121),Z1216,Z1216⟩,⟨Z1712,Z3854,Z1712,Z1712⟩,⟨(R u44 Z2229 44),Z4068,(R u44 Z2229 44),(R u44 Z2229 44)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z2859,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1337 u92 92),Z3211,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z3951 u107 107),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2359,Z4098,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2486 u108 108),(R Z4126 u107 107),(R u65 Z71 65)⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R u121 Z2945 121) u123 123),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1537,Z3310,Z1537,Z1537⟩,⟨(R u101 Z1987 101),Z3999,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z401,Z2654,Z4166,Z401⟩,⟨(R u85 Z1112 85),(R u57 Z3002 57),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u91 Z1597 91),Z3707,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2117,Z4032,Z2117,Z2117⟩⟩,⟨⟨Z697,Z2811,Z697,Z697⟩,⟨Z1222,(R u121 Z3144 121),Z1222,Z1222⟩,⟨(R u114 Z1754 114),Z3875,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u44 Z2237 44),Z4074,(R u44 Z2237 44),(R u44 Z2237 44)⟩⟩,⟨⟨Z894,Z2887,Z894,Z894⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z3258 u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z3971 u79 79) u107 107),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2368,(R Z4104 u107 107),Z2368,Z2368⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R u114 Z2589 114) u116 116),(R Z4130 u107 107),(R u76 Z182 76)⟩,⟨(R u85 Z1062 85),(R u57 Z2953 57),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1542,Z3460,Z1542,Z1542⟩,⟨Z2011,Z4011,Z2011,Z2011⟩⟩,⟨⟨(R u76 Z498 76),(R u101 (R u85 Z2742 85) 101),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u85 Z1167 85),Z3052,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1648,Z3721,Z1648,Z1648⟩,⟨(R Z2166 u108 108),Z4038,(R Z2166 u108 108),(R Z2166 u108 108)⟩⟩,⟨⟨Z779,Z2839,Z779,Z779⟩,⟨Z1232,(R Z3180 u64 64),Z1232,Z1232⟩,⟨Z1760,Z3883,Z1760,Z1760⟩,⟨Z2325,Z4080,Z2325,Z2325⟩⟩,⟨⟨(R u114 Z925 114),(R Z2910 u116 116),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u28 Z1412 28),Z3293,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u101 Z1894 101),Z3983,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2374,Z4111,Z2374,Z2374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2411,Z4117,(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R u121 Z2934 121),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1500,Z3302,Z1500,Z1500⟩,⟨(R u101 Z1933 101),Z3992,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z262,Z2594,Z4138,Z262⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2976 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1563,Z3524,Z1563,Z1563⟩,⟨Z2051,Z4019,Z2051,Z2051⟩⟩,⟨⟨(R u76 (R u75 Z593 75) 76),(R u114 Z2790 114),(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1202,(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),Z1202,Z1202⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3829,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u44 Z2225 44),Z4047,(R u44 Z2225 44),(R u44 Z2225 44)⟩⟩,⟨⟨(R u76 Z821 76),Z2851,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1313,Z3207,Z1313,Z1313⟩,⟨(R (R Z1813 u67 67) u107 107),Z3943,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2349,Z4094,Z2349,Z2349⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2482 u108 108),Z4122,(R u65 Z65 65)⟩,⟨(R Z1036 u92 92),(R u121 Z2942 121),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1527,Z3307,Z1527,Z1527⟩,⟨(R u101 Z1941 101),Z3996,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z309,(R (R Z2642 u116 116) u123 123),Z4159,Z309⟩,⟨(R u85 Z1106 85),(R u121 (R u114 Z2980 114) 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u91 Z1584 91),Z3619,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2057,(R Z4024 u107 107),Z2057,Z2057⟩⟩,⟨⟨Z621,(R u114 Z2796 114),Z621,Z621⟩,⟨Z1217,(R u121 Z3137 121),Z1217,Z1217⟩,⟨Z1751,Z3861,Z1751,Z1751⟩,⟨(R u44 Z2231 44),(R Z4069 u107 107),(R u44 Z2231 44),(R u44 Z2231 44)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z2882,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1338 u92 92),(R Z3232 u64 64),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z1866 u108 108),Z3958,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2361,Z4100,Z2361,Z2361⟩⟩⟩,⟨⟨⟨Z87,(R Z2487 u108 108),(R Z4127 u107 107),Z87⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2947 57),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1539,Z3321,Z1539,Z1539⟩,⟨(R u101 Z1995 101),Z4000,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z478,Z2664,Z478,Z478⟩,⟨(R u85 Z1156 85),(R u57 Z3010 57),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R Z1603 u79 79),Z3716,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2142,Z4033,Z2142,Z2142⟩⟩,⟨⟨(R Z747 u11 11),Z2814,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1223,Z3155,Z1223,Z1223⟩,⟨(R u114 Z1755 114),Z3879,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u44 Z2240 44),Z4076,(R u44 Z2240 44),(R u44 Z2240 44)⟩⟩,⟨⟨Z921,Z2888,Z921,Z921⟩,⟨(R u28 Z1405 28),(R Z3259 u123 123),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3978 u79 79),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2369,Z4105,Z2369,Z2369⟩⟩⟩,⟨⟨⟨Z183,(R (R u114 Z2590 114) u116 116),(R Z4131 u107 107),Z183⟩,⟨(R u85 Z1065 85),(R u57 Z2956 57),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1547,Z3463,Z1547,Z1547⟩,⟨Z2030,Z4012,Z2030,Z2030⟩⟩,⟨⟨(R u76 Z499 76),(R u101 (R u85 Z2745 85) 101),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u85 Z1170 85),(R (R (R Z3099 u108 108) u116 116) u123 123),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1655 u92 92),Z3756,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2167 u108 108),Z4039,(R Z2167 u108 108),(R Z2167 u108 108)⟩⟩,⟨⟨Z780,Z2840,Z780,Z780⟩,⟨Z1235,(R Z3181 u64 64),Z1235,Z1235⟩,⟨Z1765,Z3886,Z1765,Z1765⟩,⟨Z2329,Z4082,Z2329,Z2329⟩⟩,⟨⟨(R u114 Z928 114),(R u57 Z2923 57),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨(R u85 Z1475 85),Z3294,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1895 101),Z3984,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2379,Z4112,Z2379,Z2379⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z2416,Z4119,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R Z985 u67 67),(R u121 Z2939 121),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1512,Z3304,Z1512,Z1512⟩,⟨(R u101 Z1934 101),Z3993,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z286,Z2615,Z4151,Z286⟩,⟨Z1076,(R u121 (R u114 Z2977 114) 121),Z1076,Z1076⟩,⟨Z1569,Z3568,Z1569,Z1569⟩,⟨Z2052,Z4021,Z2052,Z2052⟩⟩,⟨⟨(R u76 (R u75 Z596 75) 76),(R u114 Z2791 114),(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,⟨Z1213,(R (R (R Z3104 u92 92) u108 108) u116 116),Z1213,Z1213⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3830,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u44 Z2226 44),Z4066,(R u44 Z2226 44),(R u44 Z2226 44)⟩⟩,⟨⟨(R u76 Z822 76),Z2855,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1320,Z3208,Z1320,Z1320⟩,⟨(R (R Z1817 u67 67) u107 107),Z3949,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2356,Z4096,Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2483 u108 108),Z4123,(R u65 Z69 65)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u121 Z2943 121),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1529,Z3308,Z1529,Z1529⟩,⟨(R u101 Z1985 101),(R Z3997 u107 107),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R (R Z2644 u116 116) u123 123),Z4162,(R (R (R Z352 u67 67) u69 69) u79 79)⟩,⟨(R u85 Z1109 85),(R u121 (R u114 Z2981 114) 121),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u91 Z1586 91),Z3620,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2067 57),Z4025,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z622,(R u114 Z2797 114),Z622,Z622⟩,⟨Z1219,(R u121 Z3138 121),Z1219,Z1219⟩,⟨(R u114 Z1752 114),Z3873,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u44 Z2234 44),Z4070,(R u44 Z2234 44),(R u44 Z2234 44)⟩⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z2884 u64 64),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z3233 u64 64),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z3963 u79 79),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2366,Z4102,Z2366,Z2366⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u121 (R u114 Z2516 114) 121),(R Z4128 u107 107),(R u76 Z178 76)⟩,⟨(R u85 Z1060 85),(R u57 Z2949 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1540,Z3399,Z1540,Z1540⟩,⟨(R u101 Z1996 101),Z4008,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u76 Z496 76),Z2666,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u85 Z1157 85),(R u57 Z3011 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1606,Z3718,Z1606,Z1606⟩,⟨(R Z2164 u108 108),Z4035,(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩,⟨⟨(R Z749 u11 11),Z2837,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1226,Z3158,Z1226,Z1226⟩,⟨Z1756,Z3880,Z1756,Z1756⟩,⟨Z2276,Z4078,Z2276,Z2276⟩⟩,⟨⟨(R u114 Z922 114),(R Z2906 u116 116),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u28 Z1407 28),(R Z3260 u123 123),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u101 Z1889 101),Z3981,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2370,Z4108,Z2370,Z2370⟩⟩⟩,⟨⟨⟨Z186,(R (R u114 Z2591 114) u116 116),(R Z4132 u107 107),Z186⟩,⟨(R u85 Z1066 85),(R u121 Z2973 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1550,Z3464,Z1550,Z1550⟩,⟨Z2042,Z4014,Z2042,Z2042⟩⟩,⟨⟨(R u76 Z500 76),(R u101 (R u85 Z2746 85) 101),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1182,(R (R (R Z3100 u92 92) u116 116) u123 123),Z1182,Z1182⟩,⟨(R Z1657 u92 92),Z3784,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2169 u108 108),(R Z4040 u107 107),(R Z2169 u108 108),(R Z2169 u108 108)⟩⟩,⟨⟨Z785,Z2841,Z785,Z785⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3204,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1773,Z3906,Z1773,Z1773⟩,⟨Z2335,(R Z4083 u107 107),Z2335,Z2335⟩⟩,⟨⟨(R u114 Z929 114),(R u121 Z2931 121),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u85 Z1478 85),Z3296,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u101 Z1898 101),Z3987,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2380,Z4113,Z2380,Z2380⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2507254 ok2507254)
