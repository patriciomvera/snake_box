import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2606819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 15906414757)) (node (node (lf 9887797121271134789636) (lf 3359079) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288702989) (lf 8560262142083443753096) (lf 1958119)) (node (node (lf 47832447049751) (lf 10469859356) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 1728595) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 13087703092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977629) (lf 104576584825608357357961242) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 56627600613383) (lf 16912449643) (lf 56627600613383) (lf 56627600613383)) (lf 14295834821) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 3375481) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 1679437) (lf 130857723297968)) (node (node (lf 118209782210711) (lf 15771877406) (lf 118209782210711) (lf 118209782210711)) (lf 30239992635415) (lf 1531270608053633044) (lf 139105067049149)) (node (node (lf 86441664369572614550798350) (lf 123157516910646) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 51132995575837) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 16712016103)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226767) (lf 5436465223) (lf 2056439)) (node (node (lf 50029859676187) (lf 14227767331) (lf 50029859676187) (lf 50029859676187)) (lf 2039991) (lf 1108004270019068102) (lf 8389402689)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 139103053652125) (lf 3375401))) (node (node (node (lf 40134925950981) (lf 3277149) (lf 40134925950981) (lf 40134925950981)) (lf 483375) (lf 44535120453701) (lf 1958123)) (node (node (lf 10182981046450943836164) (lf 136349106503696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106114751766673) (lf 53331750395977) (lf 16980549813)) (node (node (lf 51129237069845) (lf 100066832859176) (lf 51129237069845) (lf 51129237069845)) (lf 8254873627) (lf 123709622493385) (lf 3547567)) (node (node (lf 106113677893777) (lf 16912449603) (lf 106113677893777) (lf 106113677893777)) (lf 12819292335) (lf 6510338081) (lf 3277107)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 11611218085) (lf 138552827412566) (lf 11611218085) (lf 11611218085)) (lf 811075) (lf 1099005867595432100)) (node (node (lf 95118293049477) (lf 3539303) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 745551) (lf 1958063)) (node (node (lf 10671546515) (lf 10603487262) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 5839151123) (lf 13946297033705294348346)) (node (node (lf 52229017165847) (lf 123157382692916) (lf 52229017165847) (lf 52229017165847)) (lf 33538661785629) (lf 14698569883) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 13758931077) (lf 9076843046387410583718)) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228243495) (lf 6241755205) (lf 129757943038128)) (node (node (lf 14563860617) (lf 11275624488) (lf 14563860617) (lf 14563860617)) (lf 1396146124410372118) (lf 9003002018649834406084) (lf 1139548161054572732)) (node (node (lf 720663361889681550) (lf 136351656640566) (lf 720663361889681550) (lf 720663361889681550)) (lf 103915996946589) (lf 139103322218715) (lf 3326241))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 127008023060679) (lf 1908937)) (node (node (lf 12013723795) (lf 10939924496) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 5302181903) (lf 2056419)) (node (node (lf 87421711769747) (lf 15033172003) (lf 87421711769747) (lf 87421711769747)) (lf 1482921) (lf 1108004270018969750) (lf 3187075)) (node (node (lf 10805829789) (lf 14228676692) (lf 10805829789) (lf 10805829789)) (lf 11732417495893935570990) (lf 9298154428528259072156) (lf 3522857))) (node (node (node (lf 11342520455) (lf 3318163) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 12101532526851584983048) (lf 1639370194860736556)) (node (node (lf 12147990677) (lf 10940022812) (lf 12147990677) (lf 12147990677)) (lf 11879653521) (lf 123709085573321) (lf 2040055)) (node (node (lf 51131384569877) (lf 109962437656616) (lf 51131384569877) (lf 51131384569877)) (lf 12819325107) (lf 16711885013) (lf 3211529)) (node (node (lf 15100813457) (lf 123158724870216) (lf 15100813457) (lf 15100813457)) (lf 1581121) (lf 123709890896033) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 136354475212896) (lf 12148056197) (lf 12148056197)) (lf 1859779) (lf 57731273252903)) (node (node (lf 9961593105864873598982) (lf 3342701) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686285) (lf 1679555) (lf 16040714415)) (node (node (lf 14429708439) (lf 100066161770526) (lf 14429708439) (lf 14429708439)) (lf 1387137825643986964) (lf 14698602707) (lf 2056411)) (node (node (lf 52228882915351) (lf 136351522422836) (lf 52228882915351) (lf 52228882915351)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468943) (lf 14832771277) (lf 811059)) (node (node (lf 1777813) (lf 12215148598) (lf 1777813) (lf 1777813)) (lf 16577388711) (lf 9003002017000365523092) (lf 16779231470)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 123709890928845) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 118211393151111) (lf 15638012073)) (node (node (lf 29139004465171) (lf 9664225296) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 16040730831) (lf 1728691)) (node (node (lf 120409073885339) (lf 1925155) (lf 120409073885339) (lf 120409073885339)) (lf 2040001) (lf 136903762043093) (lf 3260675)) (node (node (lf 10805829777) (lf 15033983072) (lf 10805829777) (lf 10805829777)) (lf 11732412989545260630046) (lf 53332690001951) (lf 3309867))) (node (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 114912455614601) (lf 16980484301)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 123709085556937) (lf 2023639)) (node (node (lf 88521223397525) (lf 126455112319016) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 16711885001) (lf 3211535)) (node (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (lf 4362477601) (lf 123709823778976) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 25841275035655) (lf 136354877866086) (lf 25841275035655) (lf 25841275035655)) (lf 11953832472922519257092) (lf 13208337187768711561254)) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 1925327) (lf 16040927409)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (lf 12148056213) (lf 51132995510293) (lf 8389615677)) (node (node (lf 52231030431767) (lf 13087719478) (lf 52231030431767) (lf 52231030431767)) (lf 103916399665309) (lf 68725987057749) (lf 3440925))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 56629748359175) (lf 1908967)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 13758931085) (lf 2056437)) (node (node (lf 972865490509791368) (lf 1335363) (lf 972865490509791368) (lf 972865490509791368)) (lf 16711606453) (lf 1540282755446358086) (lf 16510730430)) (node (node (lf 35736342749201) (lf 126456722931776) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 123709890863261) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 46731190509573) (lf 117657408552976) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783057) (lf 16040714383) (lf 16712114389)) (node (node (lf 981886983952629915) (lf 16644333688) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124083) (lf 15101272279) (lf 3350935)) (node (node (lf 123708011454623) (lf 1597547) (lf 123708011454623) (lf 123708011454623)) (lf 12953575599) (lf 1843297) (lf 3522863))) (node (node (node (lf 7379454313395251101828) (lf 3195235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430754) (lf 7969930299079227113608) (lf 16980484269)) (node (node (lf 47830836371475) (lf 116558702215196) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 14027432081) (lf 16577650871)) (node (node (lf 121508719730843) (lf 138549740404776) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504349) (lf 8255152219) (lf 3408145)) (node (node (lf 1368227) (lf 15772319828) (lf 1368227) (lf 1368227)) (lf 106115691323553) (lf 13060772241828601151522) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 155653) (lf 155653)) (node (lf 29139809902597) (lf 14362173526) (lf 29139809902597) (lf 29139809902597)) (lf 565315) (lf 1099008067021586628)) (node (node (lf 95117487743109) (lf 3408231) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 647245) (lf 16040911055)) (node (node (lf 47832446984199) (lf 15771861020) (lf 47832446984199) (lf 47832446984199)) (lf 6863008549520194945170) (lf 5839167571) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 109963242962996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 14832853203) (lf 3227925))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 16913358972) (lf 56628540203047) (lf 56628540203047)) (lf 117111478853765) (lf 9076870068535266394310)) (node (node (lf 927837191354318991) (lf 3408249) (lf 927837191354318991) (lf 927837191354318991)) (lf 4228259887) (lf 5436448837) (lf 1071986469257216176)) (node (node (lf 118209782145159) (lf 136350046027806) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 12544200348022960848916) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 126456051843126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 68725718556701) (lf 3178785))) (node (node (node (lf 4764917767) (lf 3375445) (lf 4764917767) (lf 4764917767)) (lf 26940786647049) (lf 118211393167559) (lf 15638257865)) (node (node (lf 10134659219) (lf 3342721) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 6376005711) (lf 2023651)) (node (node (lf 10404369013426501156891) (lf 14228414548) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953493673) (lf 972895731106496662) (lf 8120967233)) (node (node (lf 10625612834976808796176) (lf 13422362691) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356146207) (lf 9298167940976811344076) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3342685) (lf 40134926016521) (lf 40134926016521)) (lf 876603) (lf 40136939708425) (lf 1925347)) (node (node (lf 10537312403) (lf 138548129792016) (lf 10537312403) (lf 10537312403)) (lf 12953460909) (lf 44535388905489) (lf 2007253)) (node (node (lf 51131384569883) (lf 105564391079976) (lf 51131384569883) (lf 51131384569883)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 3383707)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 12819292319) (lf 6510321697) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 126458870415456) (lf 12148088997) (lf 12148088997)) (lf 1614019) (lf 1099008066618687652)) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307602444) (lf 876635) (lf 16040714415)) (node (node (lf 14429642899) (lf 10940039198) (lf 14429642899) (lf 14429642899)) (lf 33538661720085) (lf 14430150867) (lf 2072827)) (node (node (lf 52231030448159) (lf 126455917625396) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810925) (lf 16846119067) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 14295801989) (lf 9076870068535266164902)) (node (node (lf 82209907429028706310520840) (lf 3539321) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3154436111) (lf 7315497029) (lf 1007715)) (node (node (lf 1777815) (lf 12080021539) (lf 1777815) (lf 1777815)) (lf 1396149973036613654) (lf 8117540287063797563540) (lf 1139548160517701820)) (node (node (lf 855771900802187414) (lf 138550679928886) (lf 855771900802187414) (lf 855771900802187414)) (lf 139100905971885) (lf 123709890977949) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 118210990497927) (lf 1908905)) (node (node (lf 12013756563) (lf 98965710602256) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 7449862223) (lf 2056403)) (node (node (lf 102815008792731) (lf 15033720928) (lf 102815008792731) (lf 102815008792731)) (lf 2039989) (lf 1108003719927611542) (lf 3195139)) (node (node (lf 88521357631633) (lf 14362001475) (lf 88521357631633) (lf 88521357631633)) (lf 11732417495893935570974) (lf 53332690034775) (lf 3162411))) (node (node (node (lf 13490004103) (lf 3342687) (lf 13490004103) (lf 13490004103)) (lf 1532077) (lf 12101532530700077023240) (lf 2072813)) (node (node (lf 14295474325) (lf 92369446043676) (lf 14295474325) (lf 14295474325)) (lf 12953460881) (lf 14027448521) (lf 16712130791)) (node (node (lf 85837127663781805736280084) (lf 116559507521576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325083) (lf 136904298930377) (lf 3326217)) (node (node (lf 15101075617) (lf 126457259802696) (lf 15101075617) (lf 15101075617)) (lf 35738356260913) (lf 123709823844560) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 138553498501216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 56631493189671)) (node (node (lf 87420906365063) (lf 3244399) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 1925325) (lf 16040960209)) (node (node (lf 14429642887) (lf 105563719991326) (lf 14429642887) (lf 14429642887)) (lf 11363464594523139899412) (lf 14430134419) (lf 2056379)) (node (node (lf 52231030431771) (lf 138550545711156) (lf 52231030431771) (lf 52231030431771)) (lf 106115557187765) (lf 68725718605909) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 7674566190327676371080) (lf 3277179) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122137102) (lf 15906513101) (lf 679987)) (node (node (lf 1319049) (lf 12885426211) (lf 1319049) (lf 1319049)) (lf 9076653868811560468630) (lf 9003002018649834291348) (lf 137455464202430)) (node (node (lf 18144022470673) (lf 116561118134336) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808194401697964) (lf 139103322218709) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 127008023044231) (lf 16712016073)) (node (node (lf 46731190509587) (lf 13087408144) (lf 46731190509587) (lf 46731190509587)) (lf 11215841098488869093392) (lf 14027448463) (lf 9224480056518695862450)) (node (node (lf 120409073901723) (lf 1335403) (lf 120409073901723) (lf 120409073901723)) (lf 2039977) (lf 14564384981) (lf 3293443)) (node (node (lf 12953329823) (lf 15435874371) (lf 12953329823) (lf 12953329823)) (lf 12953575611) (lf 52232909938719) (lf 3326251))) (node (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (lf 1925295) (lf 119311039013061) (lf 16980484269)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 14027432137) (lf 2023607)) (node (node (lf 121506840682651) (lf 11275165736) (lf 121506840682651) (lf 121506840682651)) (lf 1548349) (lf 9150593986187843240136) (lf 3244303)) (node (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (lf 11806208975238779502624) (lf 123709555343520) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 11953868503918561476612) (lf 13208364209916567142438)) (node (node (lf 113810124955783) (lf 3359091) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 1794243) (lf 16040730801)) (node (node (lf 118209782145171) (lf 117658348077086) (lf 118209782145171) (lf 118209782145171)) (lf 9002857884217955877012) (lf 1531274456545771588) (lf 68727731888189)) (node (node (lf 52231030431759) (lf 109963377180726) (lf 52231030431759) (lf 52231030431759)) (lf 139100906021045) (lf 53332555767837) (lf 3490077))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 56630687948871) (lf 16712016103)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 15906611405) (lf 2007267)) (node (node (lf 1269787) (lf 1597603) (lf 1269787) (lf 1269787)) (lf 12953510057) (lf 1540282755446358038) (lf 137455464202430)) (node (node (lf 53328528793617) (lf 12885778496) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244535) (lf 139103322218653) (lf 3227943))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (lf 385069) (lf 8486466154191170060422) (lf 876643)) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 1071971074416623758) (lf 16712114357)) (node (node (lf 981886983818403986) (lf 16912449571) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254890043) (lf 136903762043081) (lf 3416479)) (node (node (lf 10805813393) (lf 1925315) (lf 10805813393) (lf 10805813393)) (lf 12953575583) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 15944059559941) (lf 3228003) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 92484965266054652776169490) (lf 15101206729) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 100067638165556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 6376087635) (lf 3522833)) (node (node (lf 1466531) (lf 136353669906516) (lf 1466531) (lf 1466531)) (lf 12953559217) (lf 1892579) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3326271) (lf 155655) (lf 155655)) (node (lf 10773096719422698307588) (lf 15772336214) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 581699) (lf 1099008067021586596)) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 745549) (lf 16040911023)) (node (node (lf 10256632915856606773254) (lf 136349911810076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1482805) (lf 6107603027) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 116560312827956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 16846135515) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137479) (lf 138555109113976) (lf 56628540137479) (lf 56628540137479)) (lf 13490495621) (lf 9076870068535266394278)) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719375) (lf 6241787981) (lf 130857723101360)) (node (node (lf 10805764245) (lf 138549069316126) (lf 10805764245) (lf 10805764245)) (lf 1396149973036711974) (lf 1531274456545656852) (lf 1139548161054703836)) (node (node (lf 105014166282395) (lf 12214689846) (lf 105014166282395) (lf 105014166282395)) (lf 139101174472877) (lf 105181121531399715726917660) (lf 3211553))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929636) (lf 127007486189767) (lf 15638257833)) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 7449747535) (lf 2023635)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1581237) (lf 1108004270019068054) (lf 211114554818624)) (node (node (lf 10625756967207516225564) (lf 13423370312) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638576148511) (lf 8265136760400524181660) (lf 3457321))) (node (node (node (lf 9740205138888510980100) (lf 3211615) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736881380318609442) (lf 12101532530700077023300) (lf 2056427)) (node (node (lf 14295408787) (lf 86871887822876) (lf 14295408787) (lf 14295408787)) (lf 11879686289) (lf 53331750363153) (lf 2007221)) (node (node (lf 51129505521685) (lf 11274838056) (lf 51129505521685) (lf 51129505521685)) (lf 12819341499) (lf 15101272277) (lf 3457287)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 12819226783) (lf 12986944728738600452128) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 11342749829) (lf 15033262176) (lf 11342749829) (lf 11342749829)) (lf 1630403) (lf 1099008067021340836)) (node (node (lf 17043571204103) (lf 3244397) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 10671546503) (lf 92369580261406) (lf 10671546503) (lf 10671546503)) (lf 1387141674136125476) (lf 14698586323) (lf 16980599003)) (node (node (lf 17044242358287) (lf 12080472116) (lf 17044242358287) (lf 17044242358287)) (lf 68723570810909) (lf 1126020867820241050) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 7822338331541218279556) (lf 9076870067985174806694)) (node (node (lf 82209907429036952849072140) (lf 3162491) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243471) (lf 5167947789) (lf 1007667)) (node (node (lf 1319061) (lf 12080930868) (lf 1319061) (lf 1319061)) (lf 11437260579116744491030) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (node (lf 855771900802154638) (lf 12885450816) (lf 855771900802154638) (lf 855771900802154638)) (lf 139100905971869) (lf 139103053766869) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (lf 97318121824421) (lf 127007083520135) (lf 16712016073)) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 6375989263) (lf 2056371)) (node (node (lf 120407194837147) (lf 15435874339) (lf 120407194837147) (lf 120407194837147)) (lf 1581225) (lf 123709622509781) (lf 3227907)) (node (node (lf 106113677910173) (lf 14362894422) (lf 106113677910173) (lf 106113677910173)) (lf 11732417495893935505438) (lf 53332690034719) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 12101532530700077006856) (lf 1941709)) (node (node (lf 14295408773) (lf 98966515908636) (lf 14295408773) (lf 14295408773)) (lf 7084346957107568115856) (lf 15101206735) (lf 16712130775)) (node (node (lf 85837127663781805736280076) (lf 117659019165736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12550824091) (lf 15101272265) (lf 3178765)) (node (node (lf 1335331) (lf 15772221512) (lf 1335331) (lf 1335331)) (lf 4362592305) (lf 1013430876934635680) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15435915366) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 13208364209916567371846)) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 1695939) (lf 16040960177)) (node (node (lf 14429905047) (lf 10603749406) (lf 14429905047) (lf 14429905047)) (lf 1387141674136010772) (lf 14698569875) (lf 2072701)) (node (node (lf 34636696838159) (lf 105565330604086) (lf 34636696838159) (lf 34636696838159)) (lf 106115557187741) (lf 51133398294557) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 3309947) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 1777825) (lf 12886237248) (lf 1777825) (lf 1777825)) (lf 12953510069) (lf 1761367) (lf 16779231422)) (node (node (lf 35736342749213) (lf 117660629778496) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 123709890928797) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 11879653541) (lf 8486466157489772093634) (lf 15638012073)) (node (node (lf 46732801122323) (lf 109960827043856) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 16040714439) (lf 16980582645)) (node (node (lf 837756402579759250) (lf 1925283) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998272919437480) (lf 123709622509769) (lf 3318163)) (node (node (lf 15100813471) (lf 15436636262) (lf 15100813471) (lf 15100813471)) (lf 12953575607) (lf 52232641437727) (lf 3391789))) (node (node (node (lf 13490069641) (lf 3539297) (lf 13490069641) (lf 13490069641)) (lf 1532067) (lf 114912455598217) (lf 15906480301)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 15101206733) (lf 16577781975)) (node (node (lf 121506572230805) (lf 15771959336) (lf 121506572230805) (lf 121506572230805)) (lf 35738222026805) (lf 1794139) (lf 3293455)) (node (node (lf 811043) (lf 123159530176596) (lf 811043) (lf 811043)) (lf 12953575613) (lf 1013430876934635680) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 30239321546759) (lf 16643981419) (lf 30239321546759) (lf 30239321546759)) (lf 13758963909) (lf 13208364209366475784230)) (node (node (lf 113811198828687) (lf 3391859) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 1925339) (lf 15906709713)) (node (node (lf 100615985488007) (lf 123155906297886) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 12544200348022960848916) (lf 8389369917)) (node (node (lf 86440483642843358226989070) (lf 116560447045686) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100906021021) (lf 68725987057693) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 56630687883271) (lf 15638257865)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (lf 11745419407) (lf 14832738445) (lf 2007251)) (node (node (lf 17044376608787) (lf 13422362659) (lf 17044376608787) (lf 17044376608787)) (lf 1581239) (lf 1540278906820018198) (lf 8389599329)) (node (node (lf 35736342732817) (lf 15772155968) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244511) (lf 139103053717709) (lf 3309863))) (node (node (node (lf 40133315338247) (lf 3195229) (lf 40133315338247) (lf 40133315338247)) (lf 483373) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 46732801122309) (lf 126453501706256) (lf 46732801122309) (lf 46732801122309)) (lf 11879702673) (lf 1712209) (lf 2072821)) (node (node (lf 981886983952621714) (lf 16912769148) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 14564384969) (lf 3482023)) (node (node (lf 12953329821) (lf 16643981379) (lf 12953329821) (lf 12953329821)) (lf 12819325111) (lf 6510338141) (lf 3211569))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 8560262138234951729288) (lf 1648378493627318350)) (node (node (lf 30238650327047) (lf 123155772080156) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 123709085524113) (lf 25233924200)) (node (node (lf 8117288054694580748428) (lf 105565196386356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 8255168603) (lf 3358995)) (node (node (lf 1859747) (lf 138552693194836) (lf 1859747) (lf 1859747)) (lf 12953460897) (lf 15638225093) (lf 3244349))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 136353804124246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 680003) (lf 1062977070576468132)) (node (node (lf 112710479126669) (lf 3506535) (lf 112710479126669) (lf 112710479126669)) (lf 3020201997) (lf 876621) (lf 1958095)) (node (node (lf 10256777031044682629126) (lf 138548935098396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538661834773) (lf 5704933395) (lf 8255135803)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 14832853147) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 14295867589) (lf 8781695141208057757862)) (node (node (lf 26940249612297) (lf 3473785) (lf 26940249612297) (lf 26940249612297)) (lf 7449485359) (lf 5436448781) (lf 130857454665904)) (node (node (lf 1319063) (lf 11274616867) (lf 1319063) (lf 1319063)) (lf 1396149973036711958) (lf 121510599237829) (lf 1139548161054703804)) (node (node (lf 7010483411371519295630) (lf 15772074038) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472861) (lf 123709890978005) (lf 3244321))) (node (node (node (lf 79187223900077411688054791) (lf 3424597) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920940888539839889416) (lf 113812943986823) (lf 2040041)) (node (node (lf 10403111059) (lf 9663963152) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6375989319) (lf 2023603)) (node (node (lf 10404369013426501148690) (lf 14362632278) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688373) (lf 9076770979996205891734) (lf 3162371)) (node (node (lf 10625756967207516209168) (lf 14227767363) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 34638307647519) (lf 9298167940976811278492) (lf 3506473))) (node (node (node (lf 9731907719) (lf 3277151) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 99135754491495030974873608) (lf 1941613)) (node (node (lf 10537312389) (lf 10469269532) (lf 10537312389) (lf 10537312389)) (lf 12953460905) (lf 12396644407632502292496) (lf 16443416757)) (node (node (lf 51129237020685) (lf 13087604776) (lf 51129237020685) (lf 51129237020685)) (lf 12685107355) (lf 14564368585) (lf 3178761)) (node (node (lf 12953329809) (lf 117661166649416) (lf 12953329809) (lf 12953329809)) (lf 7084410014100092207262) (lf 123709890961617) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 15772418144) (lf 12148121765) (lf 12148121765)) (lf 1728707) (lf 1892455)) (node (node (lf 9961593105863934074886) (lf 3309933) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 1695949) (lf 16040911023)) (node (node (lf 12282224791) (lf 98966650126366) (lf 12282224791) (lf 12282224791)) (lf 1387141674136125460) (lf 14295916691) (lf 16980598971)) (node (node (lf 34636696870935) (lf 15772057652) (lf 34636696870935) (lf 34636696870935)) (lf 68723570745373) (lf 1810525) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 1630279) (lf 1908841)) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449600047) (lf 14027432133) (lf 811091)) (node (node (lf 1220745) (lf 12214255651) (lf 1220745) (lf 1220745)) (lf 12819292327) (lf 9002984002601856041108) (lf 1139544861982818492)) (node (node (lf 855771350710796430) (lf 13087801408) (lf 855771350710796430) (lf 855771350710796430)) (lf 139100905906333) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (lf 11342766245) (lf 127008023109831) (lf 16712016041)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 14027448519) (lf 1859795)) (node (node (lf 120407060603027) (lf 15436374118) (lf 120407060603027) (lf 120407060603027)) (lf 16711688361) (lf 119311441764553) (lf 3252619)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 11732417495893667069982) (lf 53332690001999) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (lf 1433763) (lf 114912455614661) (lf 1941677)) (node (node (lf 14295670933) (lf 100066027552796) (lf 14295670933) (lf 14295670933)) (lf 1466419) (lf 14027448465) (lf 2023655)) (node (node (lf 85837127663781805736230924) (lf 123156577386536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845856923) (lf 16711950553) (lf 3244301)) (node (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (lf 4362575921) (lf 123709823844512) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 15772467302) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692805) (lf 13208364209916567371814)) (node (node (lf 113810124972175) (lf 3342703) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 1794255) (lf 16040927441)) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (lf 12685058213) (lf 1744981) (lf 8389615709)) (node (node (lf 52228882882575) (lf 12214362166) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472891) (lf 53332555767885) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 47833655336967) (lf 66527500509225)) (node (node (lf 7674638256168252850312) (lf 3342715) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 15906480325) (lf 2023669)) (node (node (lf 1777801) (lf 1597475) (lf 1777801) (lf 1777801)) (lf 1499317) (lf 52232641372183) (lf 16779165886)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 11342749833) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 29139004465157) (lf 116557896908816) (lf 29139004465157) (lf 29139004465157)) (lf 11879702697) (lf 13893165199) (lf 2040053)) (node (node (lf 981871590655615122) (lf 16643981347) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 136904298930391) (lf 3326211)) (node (node (lf 106113677910161) (lf 1925187) (lf 106113677910161) (lf 106113677910161)) (lf 106115691307167) (lf 12913153249393756454942) (lf 3522861))) (node (node (node (lf 13490266249) (lf 3162467) (lf 13490266249) (lf 13490266249)) (lf 1925307) (lf 8560262142083443769540) (lf 16980484301)) (node (node (lf 30238650327059) (lf 109961632350236) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 123709085556881) (lf 16577781943)) (node (node (lf 103914386186381) (lf 136350717116456) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026781) (lf 6376104027) (lf 3326223)) (node (node (lf 1351843) (lf 126458065109076) (lf 1351843) (lf 1351843)) (lf 12953575601) (lf 1859683) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 16644923512) (lf 56628540153895) (lf 56628540153895)) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (lf 1433647) (lf 1053962173398220994) (lf 130857723298000)) (node (node (lf 118208171532423) (lf 126454441230366) (lf 118208171532423) (lf 118208171532423)) (lf 34638307680279) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 86441664369572614550798358) (lf 117659958689846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 68725718556749) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (lf 26940786663461) (lf 98530627489893313900199942) (lf 15638257833)) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 1695823) (lf 2007219)) (node (node (lf 32437673631771) (lf 13423108168) (lf 32437673631771) (lf 32437673631771)) (lf 1499305) (lf 1540282755446259734) (lf 8389599297)) (node (node (lf 53328528777233) (lf 136352327729216) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 139103053717661) (lf 3326247))) (node (node (node (lf 40134925950983) (lf 3244381) (lf 40134925950983) (lf 40134925950983)) (lf 876589) (lf 1646665) (lf 1941739)) (node (node (lf 10182836931262867980292) (lf 15771762704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686313) (lf 53331750412361) (lf 16980549845)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 8254906427) (lf 16711885015) (lf 3514795)) (node (node (lf 15100813469) (lf 16644595832) (lf 15100813469) (lf 15100813469)) (lf 12819325087) (lf 6510338129) (lf 3244337))) (node (node (node (lf 9887797121270329483268) (lf 3342691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094042157) (lf 8560262142083443769480) (lf 1648378493627121710)) (node (node (lf 47830836371463) (lf 126454307012636) (lf 47830836371463) (lf 47830836371463)) (lf 12550840499) (lf 15101206673) (lf 1121531563521933528)) (node (node (lf 8117414157133615939732) (lf 12080144436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 8255135771) (lf 3490067)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 869299194305052832) (lf 15906709701) (lf 3326269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2384c65d0e11 0x173c29c4a27886a 0x16fc4824a298876 0x28b6281853a9457) (w 0xf4e1e983d904f1 0x1caa517c4b90115 0x1502395c72f0d72 0x2304427472f8de2)) (q (w 0x186435883289463 0x1d743af88850fea 0x87c29f885310aa 0x1fba3aec4350c6a) (w 0x22f445d4a339182 0x181c35d860c9177 0x183616280a08c0f 0x1cc439b86f307cd))) (q (q (w 0x1b143658730946b 0x28e63358724946f 0x55251dc6df0e1a 0x14ea0b8c171018a) (w 0x1af42954a3d8d66 0xbc4193452b8a66 0x1c2c39245338202 0x140c28f4a3f8dbe)) (q (w 0x290e37885449483 0x43400d4a458222 0x40429e4a478212 0x1522525c5031493) (w 0x110c2a1c5430d8a 0xaec197823a949b 0x26fc1a98962949f 0x294e335899294a3)))) (q (q (q (w 0x1c9252ac66b13f9 0xd144b14a578d82 0x15c44f24a598692 0x159c4fd4a5b8ad2) (w 0x27a252dca5b13de 0x27ba52ec5710ade 0x297e52e8a110ada 0x14b2530c70b0e51)) (q (w 0x23044214a6381de 0x14e428e884f909e 0x22f44054a658a06 0x29a61a88a5094cf) (w 0x2704535c66b147d 0xd344bb4a6d9366 0x2472528ca5114d2 0x17aa534c1eb03a6))) (q (q (w 0xf6c0d34a6f89f6 0x25ac2b2896e94e3 0x29d63708a6094e7 0x226c35a4a778742) (w 0x1b5437f489b8ec6 0x29ee36c86fe94f3 0x29f61a4834b12ed 0x16253fc3e504f1)) (q (w 0xf6c39a4a818896 0x221444c88529507 0x2a1e51987e4950b 0x1a043994a89864a) (w 0x2a3645e88449517 0x179428e8a8f90de 0x108423e451d8a06 0x2a4e33586029523))))) (q (q (q (q (w 0x2a564d885671365 0x265254bc6510c05 0x258254cc963067e 0x2a6e54c833d069a) (w 0x21c254ec4490c51 0x299c3f3487190e6 0xd840a34a6787e6 0x11242a3457f8afe)) (q (w 0x2a864528846953f 0x2a8e0b785230f32 0x1792538c1d314e1 0x15b44db4a8f951e) (w 0xd4c4c84aa59362 0x1c9a53eca7d12be 0x112c2a44aa78e16 0x1b9c53145498de2))) (q (q (w 0x2aa60ee88e494c7 0x20223c4c7890209 0x15c44c84aab9466 0xd344754aad9306) (w 0xaac1924aaf91e2 0x7240d44ab1855a 0x2ad627d85f49567 0x2ade47b856d11f9)) (q (w 0x264a55cc2f10621 0x27ea55dc6db0daa 0x1caa55ec99101de 0x1d543c74abf8cd6) (w 0x1d7e3af879a8eab 0x29644be834d12bd 0x1f44434883a8f1f 0x9e23cdc265091a)))) (q (q (q (w 0x2b0e3308ac18d12 0x1c9c3508397074a 0x2b1e225801a958b 0x1ca2564c6890d41) (w 0xe843944acb8dbe 0x1d643e94acd8dc2 0x2a2455c47d384ca 0x1f9c45e88a29513)) (q (w 0x2a261788a88959f 0x1ca2568c3db0359 0x2432569c3ad0dc2 0x227c3c54ad58202) (w 0x257c19f897a8f17 0xd2419b896095af 0xcfc4774ad795ae 0x1d643c84ad991d6))) (q (q (w 0x2b6e45e87e68f23 0x277e4ac89df0035 0x2b764b9833f1349 0x2b7e2e086710e55) (w 0x2b8642588730fd5 0x2b962908ae38622 0x2b9e2ae8571140d 0x2b9c4f7855f13cd)) (q (w 0xf761ee827895cf 0x212a53cc6e914f1 0x7ac4be484b90e6 0x10345634ae99312) (w 0x27fc0f589b4958f 0x77c0ee89b695d7 0x77c0e4891c95db 0x2bc654688a295df)))))) (q (q (q (q (q (w 0x754579c5b30bdd 0x2206460888095eb 0x148257bc66b0d41 0x1f441324af98d66) (w 0x2bee0ea85f28fa3 0x2b4a57ec5870bdd 0x53c2c64aff8b76 0x764568414f8a2a)) (q (w 0x2b4635c87348a2b 0x1f9c193875b0fe1 0x6a3adcab905e2 0x42c3f3c90b122e) (w 0x246a48bc1110226 0x245c4a389cd148e 0x291e210852e922f 0x1bfa580c0750271))) (q (q (w 0xd2c4c24b038dd6 0x1f0c452880c960b 0x2c262108608960f 0x912585c6b3061d) (w 0x22944154b0d83fe 0x2c3e38587309057 0x1f3c588c89f0e99 0xeac13c4b13800e)) (q (w 0x1f0e45287c2962b 0x20da58ac39b1629 0x2c4624680071622 0x20a258bc2f10619) (w 0x163258cc845117a 0xc9258dc14d0b5e 0xebc13c4b1d85e2 0x1d643ab4b1f873a)))) (q (q (q (w 0x1d6614a82788eaf 0x1fd4590c87310a9 0x1d2440984189647 0x2c9e2468833164b) (w 0x147a594c70d0da5 0x1bfa595c59b01b6 0x140c29c4b2d8dae 0x133c33a849e965f)) (q (w 0x2cc620686a70d42 0xaec11a827904a2 0x1ce433287110e26 0x15c0fc86eb0e62) (w 0x1ce230fc6210c3e 0xa4c34f4b33865e 0x2ccc30f4b358d4e 0x1bfa30fc6210dd6))) (q (q (w 0x14fa310c6d90aa2 0x94411a4b339646 0x1c4c13c4b37856a 0x2cee59183289673) (w 0x20ba59ec4cf0d4d 0x11ac3e3882f90e6 0x2a8445f47c78492 0x1d3c3a68006917f)) (q (w 0x1d3e36b86028e9b 0x147a550c1ff0c0d 0x6aa59fc3110d66 0x1d843e44b418296) (w 0x1fda5a1c2490f93 0x8ac13c47f78ec2 0x1d863b087ec968b 0x9923f6cb1304c9))))) (q (q (q (q (w 0x1ac419247cf8f9e 0x20de41b848c9627 0x9e21c9c39304f1 0x16321ccc3a90732) (w 0x18125a3c711029a 0x20bc2324b498cd6 0x20b644c882c9697 0x1482181c0cb0605)) (q (w 0x19e43024b199632 0x2d3e2cb851a969b 0x1d263a48747000d 0x1d1a3e2c8990f89) (w 0x14f23a3c007164a 0xf543994b259676 0x2ce63328b3896a3 0xcaa5a9c4130a35))) (q (q (w 0x1c2c3994b558782 0x2cde0fc8b3696af 0xca25acc2f10651 0x2d23b1c7630fde) (w 0x108424047ef810a 0x2d761ef873a96b7 0x1bfa5afc5bf0a59 0xf0458e4b618ae2)) (q (w 0x2d96285854496c7 0x2d725b3c3670765 0xe344784b698e26 0xcb4591853c96d7) (w 0xe4e1cf8392865b 0xc3a1cfc56914f5 0x1ae43984a7b950e 0x2db6285852e950f)))) (q (q (q (w 0x2dbe35384b30d41 0x2dc629e86af0c29 0x2da5b9c5a31481 0x168c28f4b75812a) (w 0x4fc0a0879a96ef 0x2de634782788283 0x151a5bdc5110a81 0x2df637c811b0a26)) (q (w 0x147a5bfc3d50e69 0xe4a5c0ca2d109e 0x9e21c9c3a11446 0x182a1cac3950746) (w 0x1abc30c4b838826 0x2e1e27d8480970b 0x29045c4c84f0a79 0x18625c5c503086a))) (q (q (w 0x21543588873110e 0x17d2196c53d065a 0x1c7a42ac5b709e2 0x226444248bf917e) (w 0x2e3627685f2910b 0x148a5c7c65313c9 0x2e1429e4b9195c2 0x14fc51888a09727)) (q (w 0x13ec32486a6972b 0x2e662178618972f 0x2d925cdc14b06e1 0x52c0bf4b9d8a9a) (w 0x2bc6578851e973f 0x2e8631b863313d5 0x1a825d1c66b0e4d 0x2ddc4824ba58c72))))))) (q (q (q (q (q (q (w 0x14ba5d3c0cf01d2 0x1a043164ba981de 0x2eb63778bab8bf6 0x2ebe373850b1751) (w 0x18923abc757000d 0x1bd43144bb18dde 0x182a5d9c5fb0c72 0x18c23642938526)) (q (w 0x14e40c8816a976b 0x22f445288510f32 0xf720c8c845108e 0x19b435243dd87c2) (w 0x2116335860a8f33 0x203a423cb1908d1 0x179c352480f9022 0x10d423448a58e4a))) (q (q (w 0x2ede59c87329633 0x2ee627d864308fd 0x9e25ddc5b30a59 0x1c9a5dec3a5072e) (w 0x36c5bb4bbf8dba 0x2f062fd862296ef 0x2ef25c0c5031701 0x20443d04bc385b6)) (q (w 0x2f1639f89248f43 0x1ce439a86891671 0x2da453fca7f178f 0x26aa5e4c6ef0d02) (w 0x182a5e5c9250202 0x2f3e3928bcd8d92 0x2ce413c83df0e69 0x1cdc360873897a3)))) (q (q (q (w 0x247c08089a28e6f 0x183626c860c8e73 0x8da517c02f145d 0x103422e423783f2) (w 0x1156206845488bb 0x115a22cc40d08b1 0x102c2164457881a 0x29362aa8a4c885b)) (q (w 0x8ea11ac1f90469 0x7e411c423b83f2 0x116e206845a8473 0x293a109c1f70425) (w 0x1bb43104a4f83f2 0xc0e1b683028c43 0x19a21b6c553175d 0x7c411446698cae))) (q (q (w 0x89e0f882268453 0x106a17dc1f305f5 0x100c20c441b8806 0x10fe202843e8833) (w 0x19fa220c4050881 0x196433e467f8cb2 0x17e632d85f88cfb 0x81a102c1ef0409)) (q (w 0x47c2a4420783de 0x2c263718b08975f 0x2ea25a6c6dd1699 0x4045aa4ba98dce) (w 0x2f3e36e8bce96ab 0xf4a598c26d1661 0x1d4c0034bd3934e 0x1d2e3a580068ea7))))) (q (q (q (q (w 0x11a003c751000d 0x1df406040478eca 0x3063bf80c08ea3 0x9923b2c7cb04c9) (w 0x1f5414542658f9a 0xa2e3eb828a8efb 0xbea159c7d90565 0x1f8c17d477f8fc2)) (q (w 0xd8e3fc836285f7 0x12323e5c8330919 0x20e424647cd906a 0x1f5e41d848c8fab) (w 0x1602246c83d0919 0x21ec2fc458190b2 0x1f8643f85f88fb3 0x17e23f1c8790bf1))) (q (q (w 0x21dc2fc47f990fa 0x1ad644e86b48bf3 0x1c22419c8b30e11 0x22d43844835916e) (w 0x1c2645687089073 0x1df23a8c8c10ea1 0x22f41b1477d917a 0x1ad645e86b486c7)) (q (w 0x1e7a023c899008d 0x21cc060479f90e6 0x160643985808183 0x1dea3cec8110f39) (w 0x2044145477b9022 0xace40882b28517 0x1eda400c8af1001 0x22bc40e47b7915e)))) (q (q (q (w 0x1d9645787649023 0x17e23e5c8af0f95 0x22bc38445f9915e 0x1eb645887ac8e13) (w 0x1d2a40ec8b110b9 0x22c4132474b9162 0x1f3645887cc84cb 0x1e0a3f1c8b10fc5)) (q (w 0x227c3d74783913e 0x1eee44f87ba8f5f 0x208240ac89f1029 0x227c3ec4821913e) (w 0x1ec644a87b08fb3 0x208a40bc895102d 0x22540034823912a 0x1f5644a87d4800f))) (q (q (w 0x1e1a3bac8690ee9 0x21a440c478790d2 0x1d4e43487529033 0x20123ebc8690fad) (w 0x201c3bb4805900e 0x1ed640387b48eef 0x1efa3cbc8070f2d 0x201c3b547bf900e)) (q (w 0x1ffe40387fe8ed7 0x6a3d4c8070f51 0x125400d480793b6 0x103e207801a892b) (w 0x6a205c40b0035 0x276400d483b926e 0x1006200801a907b 0x6a206c40d0035)))))) (q (q (q (q (q (w 0x124400d44118822 0x126e24d801a8923 0x6a42cc9670035 0x272400d485d938a) (w 0x21ce4d7801a90d3 0x6a43bc9e30035 0x266400d4879939a 0x21f64ea801a90f7)) (q (w 0x6a43fc9d10035 0x234c00d48959302 0x6e47a801a9133 0x127a00cc019093d) (w 0x3c24f489d9276 0x5600a849e801f 0x201a24fc9551139 0x7ec181480792aa))) (q (q (w 0x20ee0f6883a8607 0x100241ec9531079 0x7f420844019272 0x1f860fa87e08823) (w 0x17e23fcc1f50ff1 0x7d43f145f983ea 0x1f660fa87d88fc7 0x217242cc92910b1)) (q (w 0x250c434485d927e 0x21ce49a887290d3 0x21e243bc95d10ed 0x24c443d4879928e) (w 0x21f64a7887c90f7 0x225243fc94b10fd 0x232444c4895925a 0x6e474801a9133)))) (q (q (q (w 0xfca44ec93117a5 0x227e1e085331556 0x22b61c08383120d 0x13ec457c64916b5) (w 0x5400c89de9163 0x1202459ca1f001e 0x109632484fb084a 0x22d61e08101064d)) (q (w 0x8b611686f70c51 0x1aa438782df0761 0x1b74335872b0e4a 0x6445c548b78c96) (w 0x140c06d838d16ee 0x1a7a0c8c5a3086a 0x1ca245ec66d09ea 0x195423f48c18536))) (q (q (w 0x10d44c548c989f6 0x1a0435048d39306 0xb0c1f348f58c8a 0x24de3858b0f0e6a) (w 0x24ee2ea85d30fad 0x1d424aac4ed0bd5 0x227a3a8c2f5027a 0x29ec299489f8702)) (q (w 0x26061e0896785e2 0x1894337822b1671 0x1bbc34088f50e66 0x14c24ccc64b0bf6) (w 0x141458849af8826 0x2be418749c58a0e 0x1fb24e4cadb151a 0x1cd2110c21b0442))))) (q (q (q (q (w 0xb6413c49cd8e16 0xbfc5cd42d985c2 0x275633d873093a3 0x27660f881ef0489) (w 0x276e38685111635 0x78646681e111dd 0x229a466c2f9064d 0x164428d49e38f8a)) (q (w 0x2aae114824494f7 0xf3a57cc6f11399 0x24421e5c3cb04c2 0x18621e7c3d507b6) (w 0x111c23c4b11843e 0x12ec2d688b288f3 0x2c6e3858aa70e52 0x3c00a801910e5))) (q (q (w 0x2f4e10e832896b7 0x1cea5eac3db07fd 0x100c28d4bd78de2 0x19cc5534bd9880e) (w 0x2f525eec3d317b7 0x1d943ed4bdf839a 0x1f2c41f47db85aa 0x2f861f189cc907f)) (q (w 0x7e433082bf1629 0x2f8e3588618857f 0x2f9615182a10655 0x2f525f3c2a30649) (w 0x1a0435241d783ae 0x2fae021861897d3 0x18525f6c3a10635 0x1045f54bef8996)))) (q (q (q (w 0xf8c378873497d7 0xee41924bf18e16 0x2fd61af83cc97e7 0x6825fbc6810d4d) (w 0x1b343944bf9828a 0x29dc4dd4bfb8636 0x1b845fd4bfd9442 0x2ffe340873697f7)) (q (w 0x1a0432184490c45 0x300e01a840a9803 0x22a2602c023048d 0x25741c94c07905e) (w 0x7dc60143938742 0x2d6e4de8b5a9807 0x30263a1873d1381 0x171a605ca831249))) (q (q (w 0x2c3a606c52f096a 0xeac5ed4c0f8d0e 0x85419943ab8dc2 0x304e00c840c9823) (w 0x7345e382e307fd 0xb343e84c1587b6 0x8c431242c98592 0x5443c42318d0a)) (q (w 0x305e5028019001e 0x1c2c1d583dd0e69 0x306e285854a9833 0x22ca60ec5050a35) (w 0x2f1a60fc5c10b5e 0xf4c5db4c2187a6 0x22ca5dbc2e305b6 0x1a045b74c238e1a)))))))) (q (q (q (q (q (q (q (w 0x1a045db8c258c86 0x13ac27988b2984f 0x30ae38787269853 0x2be458782c317a1) (w 0x19cc3934c2d8756 0x300a617c279162a 0x1fdc4444c31802a 0x2e665cc854a9867)) (q (w 0xfca53dc50514f5 0x30d61248b07960e 0x30de28585510a59 0x30e617182db04f1) (w 0x30ee33086650e61 0x304e221844b1825 0x127a20fc41f0901 0x104420681fb1652))) (q (q (w 0x11fc01584769653 0x30f6289840e88ff 0xb7459c8b5d04f1 0x16f451f4b5d85ca) (w 0x25405a4c3f8ce2 0xf943994c4185ba 0x2d743534c438d12 0x311637486fe96bb)) (q (w 0x271a5f7c43317dd 0xb5c13c4c4797b2 0x1a043518b6905be 0x312e11d82589893) (w 0x31361df82230649 0x3122627c2250651 0x11944e14c498c8a 0x3002628c4050806)))) (q (q (q (w 0x187c3124c018de2 0x314e374861f8c46 0x57262ac4d508b1 0x1e340824c57818e) (w 0x13a42f94c59800e 0x317636c852e98b7 0x28e262fc6f316ad 0x318e3868c618dba)) (q (w 0x31963778681176d 0x1512633c66d0d51 0x19e43954c69822a 0x69e04a81a698d7) (w 0x1512636c06b081d 0x31c63768c6f8a26 0xe84639c66b154d 0x4045164c758dc2))) (q (q (w 0x25a4318897098ef 0x31ee39e897698f3 0x31f635b86c30c11 0x14c25c2cb85144d) (w 0x17ec30245318c02 0x18ec2fd874e8c03 0x32063a0897898ff 0x14aa641c50b0a8d)) (q (w 0x13743524c858842 0x322621a853e990f 0xe9c645c5bf14c1 0x18ec2fd861e991b) (w 0x104c294461f8dd6 0x32462858528991f 0x2dc6518888116e1 0x1aa2649c82708d5))))) (q (q (q (q (w 0x48c6414c9589f6 0x320e27d85f28247 0x15ec28f4c978aaa 0x7cc192457b8aee) (w 0x28cc4504c9983e2 0x1b5c2fd86d29937 0x3276376854108b2 0x221410f89d50c39)) (q (w 0xc9c1a987f312ca 0x3d420484050782 0xbc418749d5932e 0x27540888914993f) (w 0x11244e985450b16 0x156c2c486ed0a82 0x125c64e899705e2 0xc1418185890b16))) (q (q (w 0xcc29643038abe 0x275636c855b8a52 0xc0e18183511359 0x25fa64ec64d0dfd) (w 0xc0e1818ca18696 0x17ba651c1eb0bdd 0x16645ec4ca583be 0x32a60628400994f)) (q (w 0x2452655c5711939 0xec4178814d116a 0xd441a589ad12fe 0xa6c42b87f706ce) (w 0x161c36a87290e4a 0x310c48a4cad8b16 0x32b4657c53d0202 0x1ca414d836704f2)))) (q (q (q (w 0x24e420286d50e4a 0x161c2c5840713ae 0x101c2028cae995b 0xd443a089ac995f) (w 0x272c6568cb193c2 0x227a656c9970606 0x245447988d105a2 0x6c40ea81df03d2)) (q (w 0x17bc4d6897f12ca 0x273c1a8834b06a6 0xc0c4e58587195a 0x32b44e74303932e) (w 0x17ba181c3030ade 0x168c5ec4cad83aa 0xc0e37483029967 0x2cac65acae1061d))) (q (q (w 0x1a2439b4cb781b6 0x6b265dc3d91973 0x32a2162c737058a 0x32ec5de4ca981da) (w 0x1ca44eb8939197b 0x32fe4f085870b16 0xdcc39586731841 0x14844268761061e)) (q (w 0x100c20389d71272 0x278436e8cbe9983 0x330e1a68964997f 0x14b265fc73d197d) (w 0x13fc3064cc58dc6 0x245428a83db0e6e 0x28c429e8a4b01ea 0x330a663c407080a)))))) (q (q (q (q (q (w 0x209c2328cc98c6e 0x270c2f884dd198e 0x15942b689cb138e 0x100c20285ef0ab2) (w 0x277465f89cf03d6 0x32fe4cb85870606 0x25fa531c56514c5 0xd0c4b24cc7868a)) (q (w 0x28c445086fc9997 0x13ec2aa85ea999b 0x334621089c2999f 0x334e2c3858b1471) (w 0x13fc2f84cd593c2 0x336627d89c299af 0x33564f086dd19a9 0x10142ac8a4b1395))) (q (q (w 0x101c2028a4899b7 0x26b439f8cd49493 0xc0e18189dd197e 0x188a545c6ef1515) (w 0x1bbc222c68d088a 0x1bbc3408730997f 0x1c2c31989d319ab 0x337e3a189ac99bb)) (q (w 0x338628585531489 0x338e4d68743139d 0x33960ef81d502ad 0x1c4234863712c9) (w 0x339e201840500b6 0x3182674c6dd0e49 0x1cfc4f08ceb8e16 0x3122677c9ad19db)))) (q (q (q (w 0x25944e9866b0dde 0x1cfc31b863113c2 0x228c66d86fd122a 0x2f644218a8d1462) (w 0x15b42f389c71386 0x163c4eb89390aca 0x181412686249893 0x17ec377868111ea)) (q (w 0x18c44b289d30dba 0x19ac37e862f0c6e 0x33c65ec8a8d1146 0xdac679c6870e6d) (w 0x2bec0ab81590032 0x271c67889c309f6 0x27842d985bb0b6e 0x33d62c789d70e7e))) (q (q (w 0x213e524884f17b1 0x339406680c70a89 0x213c4e586f10be6 0x100267bcafb122a) (w 0x13b467cc019001e 0x33d66248cf499f7 0x265c4d68ce319de 0x1b745d14ce38606)) (q (w 0xc3c1c689e119df 0x36c291884d0ec2 0x163c201840705e2 0x56c1b3836f198e) (w 0x332437e4cfd91e6 0x270c54688a319ff 0x33da680c56d17b2 0x16e40078d0109da))))) (q (q (q (q (w 0x163c4eb840119fa 0x272c427891499fb 0x18dc62d89c29a03 0x340e0f58cc30dfa) (w 0x24540a48cf10b91 0x340c2b68cdb1386 0x271c2c789d70032 0x33c606d830e99b7)) (q (w 0x16e44f088f3071a 0x28c44518cdb0b6e 0x21344218a8d0ec2 0x101c28d82f1138e) (w 0x331c4e3858f0806 0x330a66dc9c719fa 0x1cf437e89e119ba 0x273c5ec8a8d1146))) (q (q (w 0x2f6666d89c70b1e 0x273c66dc73d13c1 0x7740e9815699fb 0x339c60386fc9a07) (w 0x4e403989c30c6e 0x11a2673c4011a06 0x341620184050c6e 0x290a683c6f50a8d)) (q (w 0x14bc2158401018e 0x2f642858ca90dc6 0x342667189970606 0x1cc685c2970425) (w 0x10844588b090c06 0x18cc4e985fb0dc6 0x3342686c9650c5e 0x33402d852f1a0a)))) (q (q (q (w 0x1b8c0e98ce70272 0x292429e891501ea 0x22844548a31105e 0x33466548407080a) (w 0x180c39e866b13c1 0x10842fd86e3139e 0x18cc4e189d31a1a 0x334437e862f0c6e)) (q (w 0x2f641a28d091396 0xd344b289970606 0x18544e94ce799c6 0xf6c39b867b0d02) (w 0x22045248d09922a 0x18dc37e88a11462 0x154c2b389cb1386 0x2f641a6896519ce))) (q (q (w 0x265c1818409080a 0x18dc6844bd999c6 0x159c4e589c31492 0x28c420484050aa6) (w 0x15ca673c8a11102 0x1caa684c6fb0be2 0x23cc686c66b074e 0x329c2cd89e11a1f)) (q (w 0x79c6848559139e 0x11a426e806311a2 0x101422f863708ca 0x271c454882f0806) (w 0x228c5468ce7188e 0xe9c35b87289a13 0x245438583db139a 0x166c52489e111e6))))))) (q (q (q (q (q (q (w 0x15744e789cb194e 0x311c68489c30ada 0x228c5468ce7138e 0x339e66188a11462) (w 0x3312668ccd11985 0x32a466889cb0a16 0x166c6234ca999ce 0x7ac0ee89cf11e6)) (q (w 0x1bd454f4cc5938e 0x10242028b10953f 0x1b741d3872899a3 0x329c59589e111e6) (w 0x1c0420385ef139e 0xd144bf82f10d6a 0x271c6738409080e 0xc0c5ec8ca9198a))) (q (q (w 0x338c4518a8d132e 0x7ac2b285ee9953 0x1b7c65e8a60998b 0x33144e7873d13c2) (w 0x336265ec9d71272 0x17d41a689650c6e 0x13d467d4cd983d6 0x15b466489c299f7)) (q (w 0x1adc5304cc999b2 0x24e465d8cc1177a 0x278453b897f13ae 0x36c6874cc18e7a) (w 0x29dc4bf82f11982 0x33244e7873d13c2 0x32a437e8cbd138e 0x2f665ec8ce3132e)))) (q (q (q (w 0x32a639e8a7713c1 0xe9c5de8c4302b1 0x1c2c3788c7306ce 0x24e439e89e10dba) (w 0xe943934cbd93ae 0x19e436e870b1983 0x336639f89ac9993 0x28e2671c70b15fd)) (q (w 0x2f4251cc5b30dbe 0x56c0ab826b04e2 0x342637489d71272 0xd9c58f8c4302b9) (w 0x1c2c68485bf0e52 0x1b544eb89390dd2 0x344632386fe9a1f 0x32bc13c8b1f17b5))) (q (q (w 0x28c445a89150296 0x272c42688430fee 0xbc4688855f0a36 0x100c20389d71272) (w 0x328438586e90daa 0x2982650cd09135a 0x32be5ec89dd0daa 0x1ba4689c70b1885)) (q (w 0x32bc1b38b1f02ba 0x24e46848ca10b1e 0x277468789c713ae 0x32864cb830317b2) (w 0x328436a83a718e5 0x2e8a650cbd913ba 0xd9c1b78ba38daa 0x27741818ca102b6))))) (q (q (q (q (w 0x101429e4ca197b2 0x7445804caf880e 0x34263298c449603 0x2e8a687c7f70a65) (w 0x2e441874ba38e16 0x2e46201840701b6 0x15a41cf85fd0a5d 0x1c942c78b91138e)) (q (w 0xa6c374870b0da6 0xd2c4bf83b105e2 0x31436a814911e6 0xd9c1b980cb019a) (w 0x1fd45908a48818b 0xeb44bf82f1116a 0xd9c062891502b2 0x157c63840c5935a))) (q (q (w 0xd4406289cb018e 0x166c5c840c59746 0x265c0628ca0818f 0x3165ec89dd0606) (w 0x32c2065cc0d0a59 0x3165ec89dd018a 0x273a066c44f0e5d 0x18d466840c5818a)) (q (w 0x2e8e1b587348bfb 0x29fe4eb893914fd 0x12021b7c36f1745 0xd4c4b24ba389e6) (w 0x3112638c5fd181b 0x32c63298ca18dae 0x2f1a668c9d719f5 0x77c0ac826b06d6)))) (q (q (q (w 0x24e466885f315f6 0x2774062856f0dd2 0x17c2062c30317b2 0x16c4295415983ca) (w 0x2f6641784688607 0x33ee2a080550a89 0x47c228c4510a85 0x16ec2db8157002a)) (q (w 0x1af437f4d158022 0x345e2af86ed19f6 0x346636a86ed0dfd 0x345e3238d170189) (w 0x1bfa68dcadf0859 0x182268ec6ed0aae 0x14c2a34d1f885a 0x34860e785ee8a8f))) (q (q (w 0x187a691c5bf1a19 0x15bc4e7461f8d02 0x349e18b86049a4b 0x22046384d298e4e) (w 0x31c628b8c471086 0x44672810d0359 0x56c04dc09b06d6 0x16c42da801502ae)) (q (w 0x163c2c38c71138e 0x31c64e7801113ae 0x9ac1b586e9178d 0x17bc49c81df02aa) (w 0x273c0088c71195a 0x273a638c9d31a4a 0x31c44e18d2514de 0x5cc62d80149a57)))))) (q (q (q (q (q (w 0x34ac2c381570b72 0x34944e7801113ae 0x320a0b9cc711386 0x1bfc35c8735034a) (w 0x270c0b986e90c9a 0x3144e78d2518e2 0x29e20b9c61f132e 0x163c62341a58c9a)) (q (w 0x31c62b88cb08c9b 0x2dc1b7829114fd 0x1ba404981d10166 0x139402d891511a2) (w 0x11942348a4909ba 0x17f4443882f1642 0x303420184050c6a 0x272c0628c711386))) (q (q (w 0x187c4e989971a2e 0x1b8c52340b382e6 0x1c3c2c5815a82e7 0x1b7c0758b5e86df) (w 0x162e1c6830e880b 0x23ca523c5871979 0xe9c53fc2f1196e 0x32a455f897f06e6)) (q (w 0x101c39e89e1148e 0x142c2a98a42948f 0x337c0898a47138e 0x265c05989dd018a) (w 0xe9c53f897e948f 0xdcc3a189ad0742 0x1adc6104a7f880e 0x1d0c4d6867314c2)))) (q (q (q (w 0x29fc39589d71272 0x340c1738bd494ff 0x1d0c66e89ad12ca 0x5e40ad4b5f8dfa) (w 0x2a344518b5f06ce 0x161c4278c47122a 0x145c0088a7f0b1e 0x213e4ee89cb19b6)) (q (w 0x1cdc553869507fd 0x32ec1ed86df177a 0x1cf44d689e103a6 0x271c4eb89390e86) (w 0x2d7e31b86fc94ff 0x55c1b3858714c1 0x278436f8c8d02aa 0x29fc3a189ad0e7a))) (q (q (w 0x44523884f138e 0x265c05989dd018a 0x213e546864c82af 0x1ca41b38cd302b5) (w 0x291e36f85b306de 0x291a53fc44d08f9 0x55c4e780c50022 0x56c04d8014948f)) (q (w 0x245463085870b6e 0x14844218a311492 0xdbc201840713ae 0x36c663409b8022) (w 0x33d204dc8f30136 0xf940d64c8d8b0e 0x55404c81d5021a 0x275c49c8367162a))))) (q (q (q (q (w 0x271c06d897f0022 0x25fc370872911e6 0x3234008836f01b6 0x271c479809b135a) (w 0x1b746694099939e 0x17c427684f5002a 0x28c4524891503aa 0x323404c85211086)) (q (w 0x291c4e3809b135a 0x314201840713ae 0x273c4cb80b313ba 0x16ec675409982ae) (w 0x55c4e780990137 0xdbe36587288133 0x30b22c4c5891485 0x1b2c67d4a478de2))) (q (q (w 0x34542f74c2d8d82 0x156400889d719ca 0x272c2ac81130b12 0x55c4e780c50132) (w 0x162639f89e08133 0x323605989dd0132 0x18dc37e8c071a09 0x16c0348965180f)) (q (w 0x3ac1c688f29963 0x25fc4e382f1061e 0x4e406783450a42 0x272a65ec403080e) (w 0x32be07a8113195e 0x32f42b2864d19cd 0x1d845468a31195e 0x1bf445588a31142)))) (q (q (q (w 0x32c466181eb0c6e 0x15b403588b08c9b 0x52658c64d1386 0x163c2dc8cf709d2) (w 0x7ac4eb8afd0bde 0x271c32689c30ada 0xd140794afd9962 0x4346804cbd8272)) (q (w 0x23cc2d18cbd0226 0x15b465889c715fa 0x7ac32689c300d6 0x17ba086c0090022) (w 0x4344d6464d8b62 0x273c04c89e1191a 0x31405989dd02ae 0x1c2c51c4099932e))) (q (q (w 0x19ac2c78ce88167 0x228c4278ce6818b 0x15b467f89c2821b 0x33b2086c565021a) (w 0x265c08689ad1892 0x55e0f58cd8821b 0x2c5464a82b90d3d 0x55c4f08abf0cd6)) (q (w 0x213e4eb893909f6 0x270c51cc063180d 0x25940f488d1109e 0x54668484f8692) (w 0x301e0778c8495fb 0x213e086884f0bdd 0x137446881e90be9 0x270c6828c5100c6))))))))) (q (q (q (q (q (q (q (q (w 0x25942fe8887105e 0x192432589d31386 0x265c427862f0c72 0x75448a484f821a) (w 0x16cc2c44c499492 0x1bf44518a8d188e 0x2c545534c858b1e 0x19ac354869f0572)) (q (w 0x18bc37289d71272 0x162442785e9190a 0xae40f589ac8573 0x321600a8cf88573) (w 0x270c4688a391995 0x4342f984fb09fe 0x19ac61548d18572 0x13b44eb8afc9473))) (q (q (w 0x16262d4858895fb 0x17ca615c4b115f9 0x162461582b9021a 0xae642788d1135a) (w 0x32122c4c6810d3d 0x30ac2f9484f93ae 0x321615b86a491a3 0x1092228c11308a1)) (q (w 0x44c2a4442580e6 0x323606781388a93 0x4e2658c50f02e5 0x16ec0bf4cbd80b6) (w 0x1c2c6774cc383be 0x332e65a8520998f 0x17ba668c403080e 0x23cc669c1df0b76)))) (q (q (q (w 0x331c1b98cd101b6 0x25fc4cb82f1021a 0x234266cc9c70572 0x23cc0f585ef0b56) (w 0x1c6444d48d181b6 0x23442908cd11086 0x33644f0873f135a 0x4342048403080e)) (q (w 0xae44bf899705e2 0x16d465242b9938e 0x3346388858c91a3 0x336615c80990a1a) (w 0x213c66dc4f50bd5 0x33660868cd912aa 0x30ac4f081570be5 0x43466c85b30b4e))) (q (q (w 0x134439b410d8572 0xae6210847682af 0x23cc615c38d1721 0x33760f585f299b3) (w 0xd2c4bf82f11855 0x274a615c9e111e6 0x19044e18cdf8bfa 0x16ac66c4ce58ca6)) (q (w 0x191c6224cd98b1e 0x1b646224ce78db6 0xe045c889c699d3 0x77c4d688f319d2) (w 0x163c08689dd06a2 0x191c4cb897f05e2 0x27742f585f319ce 0x144467d4b91821a))))) (q (q (q (q (w 0x144672862899cf 0x24544e981a9009e 0x31246578a490bfa 0x277404c8a311102) (w 0x24564cb89c3021a 0x3142524c62f0dfd 0x272c26e8915104e 0x100248acb9119ce)) (q (w 0x14342ad852d01ca 0x16ac6154caf8b4e 0x2646684c2b8b1e 0x28c462485ee99cb) (w 0x14444e58c51104e 0x32bc4e38c2b19ca 0x27744cb8a49122a 0x1c545c884dd021a))) (q (q (w 0x2bf408689dd193a 0x30ac4e349159722 0x1b24367858d0b4e 0x2bf438a8099122a) (w 0x265c08689dd1722 0x220c5468cb2922b 0x23cc27d89c30bfa 0x274c2d385ab138e)) (q (w 0x1b0436286eb0b1a 0x4344ee8099132e 0xbc466c45fd9722 0x1b642c6897f138e) (w 0x245435c86bd0db6 0x2644cb8afd0bfa 0x17f65c8810d13ba 0x1c9236dc5a915f9)))) (q (q (q (w 0x1b6c57e870d0d3a 0x278436a8b910dfe 0x1a7608689dd0bfa 0x1b6c04c858d15f9) (w 0x278434e86c10d8a 0x2cb204ccb910bfa 0x259408689dd0c9e 0x4344ee86e90132)) (q (w 0x17f6415880c8133 0x15bc5c884f50131 0xc3204cc10d13ba 0x144c54f410d8706) (w 0x6962b881a48c9f 0x1a7636c80eb186d 0x1ba436dc6471659 0x187c4408cde8dd7))) (q (q (w 0x270c6538843122b 0x273c2b489c718e2 0x25964cb86eb0132 0x265c63889151385) (w 0x270e2c78cea922b 0x278448a8843188e 0x3034375856912ca 0x13e404380b8922b)) (q (w 0x274e1d68abe92cb 0x292638583ad19dd 0x1a9a54fc37319dd 0x13443504afd89d6) (w 0x192415c4b2d8d52 0x1a8215cc44309d6 0x11642a04b918d16 0xf640ab86a4981b)))))) (q (q (q (q (q (w 0x24e43918bbd05b6 0x213c663868713ae 0x26b44f085ad0b7a 0x2644e787430e7a) (w 0x27824ebc91513ba 0x2644e7873d198e 0x31a615c91513ba 0xe84479897f05e2)) (q (w 0x27846158373074e 0x265c3a1873d135a 0x24544ee8099139e 0x301a063c9d7138e) (w 0x26467e49d78ace 0x271a603c91513ba 0xe9c4798cb714d6 0x25fc1788c2b06e6))) (q (q (w 0x101c3a189ad1952 0x24544ee8099139e 0x26660380c7132e 0x1512063c4211921) (w 0x1b3c30148f38a22 0x1d0c19e89ac922b 0x342c30149978132 0x271e35e86cf0c12)) (q (w 0x2a4a535c0e51961 0x1be41994c078dba 0x16cc36f85289857 0x312637c8b64988f) (w 0x213a628c2d107e5 0x1c942db85a9181e 0x19ac36e86f30e16 0xcf44d6873f13c2)))) (q (q (q (w 0x273c04c834113ba 0x2641a089dd132e 0x1bcc1f18332909f 0x33bc5e186a0932f) (w 0x28f41944bc38cd6 0x3c00c8868947b 0x2742648c9f9002a 0x114c61e49d187be)) (q (w 0x30f637a85430a8a 0x329e07180e710d1 0xca41dd80bb0fd9 0x1a823f6c325189a) (w 0x1cac58f868505ae 0x32be37786229953 0x189431386f508ad 0x18ae377862a8c4f))) (q (q (w 0xd41094cb18d02 0x18143a782951967 0x19ac55f87250d92 0x337e1d688f099b3) (w 0x1d5a116c5fb0459 0x56a672c0d501ba 0x1b1439a4ce986d6 0x13c400a4ced8d96)) (q (w 0xf7462f4cf589d2 0x33de1b2827898bf 0x33e639487250536 0x2dea063c6e3018d) (w 0x33a40d44cfd8de2 0xbd40138c5899d3 0x1464187831505e2 0x4542ac854298b3))))) (q (q (q (q (w 0x8b631f822c99ff 0x1ebc0818bd30409 0x34063e887cf0ea6 0x340e13382710765) (w 0x28c419480450a79 0x40c45588a10fee 0x7bc0f9810c9a0b 0x1fd45908a2c821b)) (q (w 0x345e29981011a2b 0x7d40f884350c31 0x34ae39f89329a4b 0x2e5a696c73f12ad) (w 0x7a405b4b978d02 0x1bcc60c40b789fe 0x7b439f895b1833 0xce619c895712a2))) (q (q (w 0xcd619c83351265 0x2be219cc671154d 0xca2697cc990772 0x1bf2698c6fd1936) (w 0x20ea453c7c5114e 0x20ee00780150032 0x34ce0f484ff0be5 0x229c4ec82d1118e)) (q (w 0x1a1451c8278918f 0x181434f8317041e 0x253427d85fb0cd6 0x18bc31b8633127a) (w 0x255c4938933118e 0x7b41a58349068a 0x2532463c6e112a2 0x34941dc8d359516)))) (q (q (q (w 0x1ad44408c990e02 0x22ac45188a10fee 0xd2449386370dfa 0x15b449e81f503e6) (w 0x25142818335125e 0x255c2b289410ab2 0x2d3219ac8c70ade 0x153c0b948c7841e)) (q (w 0xe846774d378a16 0xcd44a487431266 0xcd6385834b12ae 0x1a0469cc6ef16ad) (w 0x34f63a089329a77 0x10b269fc67b0e6d 0x1b2c2a54d41896e 0x140c35a4d438e76))) (q (q (w 0x25326a2c1f503e6 0x187633d86810c3a 0x34b2520c5991481 0xcd619a895b0696) (w 0xcd619a83451265 0x1bf26a3c0f50a95 0xe344734d498c66 0x7cc06780eb0626)) (q (w 0xc4e19a892b03de 0x24f46a5c56702e5 0xc4e4a08adb0626 0x35361dc82c707fd) (w 0x1fdc3e48c9913b2 0x249c31b86fd1156 0x7741a8834d12ae 0xcf44974d4f9266))))))) (q (q (q (q (q (q (w 0xdcc1c688e71a9e 0xc4c086830d1266 0x1ad42808adb03de 0x7cc0fa83351256) (w 0xc4e3438afc821b 0xc3257ec61f1299 0x2b6c0868d4f8e32 0xcd449581ef03e6)) (q (w 0x311434b8736821b 0x255c2b28afb0db2 0x24cc3a0873f1292 0x242464c83b91282) (w 0x1fc449783290202 0x1a5e0f981f1021a 0x4e26a8c4fb15f5 0x19bc10980ed0052))) (q (q (w 0x1b8c2108b090c06 0x24f44a685670bf6 0x1bf431786370c66 0xd440e9892712ae) (w 0x3d44848697069a 0x7c449783290202 0x1fc44a0833503e6 0x255a086c10d1146)) (q (w 0x4341a0833d1a56 0x13b41178456821b 0x31943538caf0c4a 0x1cfc49986ef0d02) (w 0x18dc4a689270bf6 0x25440f6893d0c62 0x1cf44a4862f0a6a 0x34ae1a88d3c8d2f)))) (q (q (q (w 0xee43748ad11889 0x34ac4a4856f163a 0x191c19a892b03e2 0x34f62b68d509a57) (w 0x404484873d1292 0x7c469589570652 0x349469a4d5183e6 0x22846a288810e02)) (q (w 0x24f434b86fd1146 0x255c64c83b91aa2 0x351234bc10d1a56 0x1a5c3f88adb1a9e) (w 0xcd449581ef03e6 0xcf4499410d821a 0x434497873f0d2f 0x34d61a0892e9a57))) (q (q (w 0x4366958957021a 0x163c3808c6112b5 0x163c5a94d2b8a3e 0x19ac2fd87250c06) (w 0x18bc319894d0dba 0x24bc1dc8c989a8b 0x239c0ee833d07fe 0xdcc1f780db1266)) (q (w 0x27641868311058e 0x1bf445587c90ec2 0x4344ad81ef1a8a 0x7cc44d87011466) (w 0x140c19a892b03ea 0x353e54f830c9a8b 0x7cc37e88ab0ec2 0x24ac086895b03de))))) (q (q (q (q (w 0x15b455a4d51866a 0x25343358ca8956b 0x16ec55a893d0c62 0x34ac06d88e703be) (w 0xd3449987431292 0x35144938d510c5e 0x4344ad895103da 0x7d40f9889b0e02)) (q (w 0x255c28183351256 0x34ae1b98cc69953 0x7cc65487e5061a 0x24ac086895b03de) (w 0x7cc6a74ca9866a 0x1c0419a892b03de 0x213442187611136 0x256c0fa81f31952))) (q (q (w 0xc32654c503021a 0x1d8464c89d907d6 0x349444487f70f92 0x24ac0f781f30c6a) (w 0x16ec39443eb866a 0xc3406d837311ce 0x24ac0f781f30622 0xfac57e4d25866a)) (q (w 0x191c6228571127a 0xd441a98933124e 0x4344ad8ca90daa 0xe7a1f5cca91a6a) (w 0xfac4a0893d8dd2 0x32a63b0888895fb 0x255a57ec64715f9 0x1bf269acafd114e)))) (q (q (q (w 0x353e56d8d459146 0x74c1ff8373061a 0x2bf44ab81ef03e6 0x35461dc83351256) (w 0xb1c6a883ed1265 0x2bf46a7895687db 0xe0464588e69a9f 0xc341b9834d1266)) (q (w 0xfb44ec89271a9e 0x250436f81ef1a6a 0x24ac086895b07d6 0x4044848c99066a) (w 0xfb60f981f10652 0x1d0c4a4856515e9 0xfac4a0810d12b6 0x4044848afd12ae))) (q (q (w 0x24260f981f10652 0x33bc493c6891779 0x25440f6870b1786 0xfb457ac62f13b3) (w 0x4344ad89091266 0x242603b813887db 0x15942d9836f1775 0x2bd4499436f8dbe)) (q (w 0xdbc4a487430dfa 0x2ae418680cf06e6 0x1fc45198adb1142 0x25040f781f307da) (w 0x255c086895b07d6 0xfb619a892b15fa 0x24bc34bc7430d2d 0x2bd657e895707da)))))) (q (q (q (q (q (w 0x239c1c08ca31265 0x24ac1b9836f01d6 0xdbe2d98565066a 0x28fc14d83dd1399) (w 0x25440f686f314c2 0x2bd44a485b30dbe 0xfac4a0810d12b6 0x147a086c3ed125e)) (q (w 0x157c4a243eb95c2 0x25143768d11021a 0x34421f6c6d7021a 0x188257ac6ed0abe) (w 0x254441d46218c8e 0x193e085864e9077 0x3d408a8329125d 0x4344a281f303e2))) (q (q (w 0x1b04365854495fb 0x25141b789411a4a 0x24ac0f7830d021a 0x2d5a5ddc1f3066a) (w 0x220430b867b0de2 0xc4454487e50772 0x7d40f781f303e2 0xcd4495810d128a)) (q (w 0x43457c89449513 0x2eec3a189489787 0x7c458e87f115b6 0xcd449583ed12ae) (w 0x1cc4440861c9917 0x2eec2a187e5085e 0x1be434b89490e16 0x7d40f88c8b125e)))) (q (q (q (w 0xfb44ab810d128a 0x18764ec89330dba 0x187630e83b91785 0x1d0c4998bdd1785) (w 0xfb44ab895103da 0x239c62b8cc28d2f 0x349406d870f0e1a 0x1a5c4a4836f1282)) (q (w 0xc4418680cf06e6 0x44457e87f115b6 0x7bc0f986dd0c3a 0xcd4495810d128a) (w 0x1d0c4ec893286df 0x15644a483ed12ae 0xdbe086894506de 0x255a30ec0350859))) (q (q (w 0x33ba34bc3ed0e86 0xc342a283730d96 0x22ac3fb876115fa 0x4344a281ef03e6) (w 0x255c37e83351256 0x27661b7862f07da 0x2bf608689450de2 0x239c5ddc3a719dd)) (q (w 0x1a5c544893301b6 0x1be437a892f129a 0x251419a892b0d82 0x2a261b7862f021a) (w 0x28e40ee8c3907fd 0x36c1b988e70dba 0x3264188830d0772 0x24cc45587f70ec2))))) (q (q (q (q (w 0x7b40f986970dfa 0xfb44ab81ef12a2 0xdbc31783351256 0x2bf42a989411292) (w 0x25320f6c10d128a 0x33bc31c86cb1732 0x1d84440830d06e6 0x45437e88ab1142)) (q (w 0x7cc0f881ed125e 0xfb44ab81f503de 0xdbc31783351256 0x25142a989411512) (w 0x7b64a48afd021a 0x4344a2855913b1 0x16a441d41f183da 0x15642f78b8d0b6e))) (q (q (w 0x7d6086894503da 0x34bc49786f903e1 0x4344a287e51466 0x24cc4738381061a) (w 0x7b40fa81eb03be 0xcd449581ef03e6 0x7be1d38ade83db 0x34b20f6c1ed12b5)) (q (w 0x11620f8c1ed07da 0x33f467387310d02 0x2e3427a883b0e22 0x7ac2ac8c970be6) (w 0xfb44ab873d1292 0x1bc40f8893303da 0x1fe2086c10d128a 0x10243ec41ed8812)))) (q (q (q (w 0x7ce20487e083e3 0x1f8a0fac4090bf1 0x1b6461b43358812 0x31e2a780c686df) (w 0x193a1f6c56714d5 0x158445844098aba 0x75e17581d68bf3 0x48a327c6dd1471)) (q (w 0x15b421241238df2 0xae62a782b8884b 0x1d422a7c5ad1475 0x6d444f469781a2) (w 0x15262ae85488db3 0x309a3a8c6df1635 0x1b5c66c47d98dde 0x1f8e3708c2e8fc3))) (q (q (w 0x1f823ecc4930fb1 0x165c24647e18c8e 0x1b2c29847f98b22 0x16fc394872b17f6) (w 0x30c2078c0f1075a 0x2e8463c45318032 0x1d1e08687469077 0xdcc28f8ae10629)) (q (w 0x227e39287270b1e 0x23c2458cd1317a1 0x12dc39548e78b76 0x28cc5188a3c9257) (w 0x24ce27e85f4925f 0x18144a0c4b50c39 0x25263798be0928b 0xd661ab83590649)))))))) (q (q (q (q (q (q (q (w 0xa8c4a6cb130c2d 0x1bcc3694951854e 0x156469949578e16 0x276619b89aa92b7) (w 0x21942eb4a399326 0x14f251ec7cd1477 0x14442a54a6b886a 0x164c28d4a898de2)) (q (w 0x1d5c3a38afd891a 0xbe41944b13821a 0x1e0406f4b1b81f6 0x11aa5ccc10d0e92) (w 0x2f0e2188b2f0986 0x139a5eec27d040d 0x24bc4504be1859e 0x309e6668a2c97f7))) (q (q (w 0x1bbc316866116f1 0x3c00c889896f3 0x2e6246fc8df002a 0x17c2617c0fb0206) (w 0x311a618c4f50b72 0xa6467b4c378a9a 0x2acc0be817f0582 0x1342a14ab38356)) (q (w 0x2094220404b8096 0x5060868140809b 0x1d22110c10d0441 0x4340034749821a) (w 0x1d2e086874a800f 0x1d5a4e2c10d1389 0x4343a64757821a 0x1d4e08687528e9b)))) (q (q (q (w 0x1f4a3e8c10d0fa1 0x4343e747d3821a 0x1d9608687648f9f 0x1e6a132c10d04c9) (w 0x434164479b821a 0x1f6e08687da8593 0x31623f6c10d0fd9 0x4346724c47821a)) (q (w 0x4360868d0098af 0x15a62b48553140d 0x277a62cc55f13e5 0x89a63cc0e301ce) (w 0xcfc4d54c8b8f7a 0x326604781a0992f 0x316637d856918b1 0x2fe2661cc570919))) (q (q (w 0x1d343e887930562 0x1d243b342b18ea6 0x8143a987b297f3 0x33663748b0e999b) (w 0x64007801510fd 0x1d5c2464ce5941e 0x34061dd82c899ef 0x220419486b10c2d)) (q (w 0x22ac4508d118fee 0x34b664d86fc9a4b 0x1512697c64b0d41 0x46e28986f90236) (w 0x13ec69ac66b0d51 0x24ae25a892a9a9f 0x1c9c395870d0b89 0x249e4938b569aa3))))) (q (q (q (q (w 0xa7614e829b0309 0x4e25a2c1f91689 0x3122025c1130096 0x8c6664c49822a) (w 0x2c26a9c30d061e 0x355603782d90106 0x10d421b8c5703e5 0x1e263a587889aaf)) (q (w 0x9c613382710761 0x20da6acc0bb1731 0x17b26adc5cf0b96 0x33c26aec4bb0966) (w 0x105467b4d5f8702 0x146c06c80d31ac3 0x10dc218850316e6 0x35962b3852a9ac7))) (q (q (w 0x2cfa6b3c42301da 0x22ac4518761151a 0x35a61738974967f 0x197c33084fb0d3d) (w 0x197c3328bbe9ad7 0x180c30e8604977f 0x35b6331865f0926 0x33926b7c73d1445)) (q (w 0x18e43124d718e7a 0x20dc41084409ae7 0x35d60f888369043 0x197c33286e10e4d) (w 0x35e6080832c9aef 0x278e37e89e30491 0x35a26bdc21f1639 0x191c50f4d698c66)))) (q (q (q (w 0x18141a38cb29afb 0x9b436b86470e9e 0x35ba1a3c6630cbe 0x197c33285c50e4a) (w 0x1274249849919ca 0x11b40ff8b829adf 0x22a43e4882f0496 0x198c32f8b5f1156)) (q (w 0x27b450f806309ca 0x170c0c24b838842 0x32cc18c8d6b1ade 0x124c13686051ada) (w 0x2efc331865f093a 0x87c19e89a69adf 0x1bf445587c90492 0x35bc32489ed00c6))) (q (q (w 0x237c4ba826d145e 0x28be249849d0932 0x27b403188a70495 0x180c305864903fe) (w 0x198c32f8a2f114f 0x127424c88df12ea 0xb1c4534a2f8926 0xbac46f86630cbe)) (q (w 0x287c249849d0932 0x48c5be8806914f 0x10d44d38c170a9a 0x924234821f085e) (w 0x22ac45487c9105e 0x127424c84930dfa 0x10ac50789ed00c6 0x229c2098b830842)))))) (q (q (q (q (q (w 0xb1c1fe83fb145e 0x126417588df12ea 0x287c6b48493093a 0x19943994123868e) (w 0x104c29243478cc2 0x48c35b834687fb 0x2a3428d412387ee 0x124e3308736868f)) (q (w 0x48a24ec21f0491 0xe4c6bb412385ce 0x11921c9c2731446 0x1bbc3994807886a) (w 0xfdc0918a17114f 0x132091c6650cc2 0x32cc301404d8eae 0x3ec29d43f78c0a))) (q (q (w 0x28be27f869e91bf 0x2df6331866118a5 0xbb432f8661145d 0x9b6091827304da) (w 0x287c1368743141d 0x18e409189bd16fa 0x1c92517c63f04db 0x2df632f86650dbe)) (q (w 0x30da5c1c2510c49 0x28bc5d84c378a16 0x35a6331866100ae 0x198c3308a2f1705) (w 0x35a422b86f504da 0x28bc31544998932 0x94c6574a2f8cc2 0x9b43318661145e)))) (q (q (q (w 0x2ec4128826c84a7 0x198412984990c86 0x1bc439842518cc6 0x35b2129c6610cca) (w 0x9b63308b0f0d6e 0x9b224ccd6b16fa 0x283c6b584990b66 0x26f439f87431446)) (q (w 0x1ba461d41238246 0x48e0918a1f04db 0x126617982f50441 0x2e12331c2030495) (w 0x2fe40324a2f886a 0x10f40818b929707 0x2e4e3a189bc970b 0x1cda5fcc64b0245))) (q (q (w 0xc926b4c6610772 0x1fdc4408be397c6 0x1bf445588a11ad7 0x94450b89a7043e) (w 0x1bcc3984d6d9ad2 0x10d433086651ada 0x94450b8253140a 0x2fe44ba864913da)) (q (w 0x3232128c1230c5e 0x140c516851f01ea 0x48c1288d7c945b 0x94608885428247) (w 0x151a5fcc2210489 0x2204517454780ae 0x7fc1864a2f9462 0x197c33086a0991b))))) (q (q (q (q (w 0x28c45354d6d8246 0x35de0ff83149adf 0x197c33285bb0e49 0x35fe02884589afb) (w 0x198433286f316a1 0x36060ff860a96a3 0x222a6c1c2f30619 0x88430c4d858eca)) (q (w 0x36263a982c89b0f 0x1d3241fc83f09cd 0x2df26c5c7cf043a 0xdcc3954b7d8b66) (w 0x363628f830f0b1e 0x363e330866517ad 0x1d5a61dc6f31875 0xd740a14d91808a))) (q (q (w 0x1d845468d8c8287 0x1bf428188ab1146 0xbc41368a1f0cbe 0x198433288a49b1b) (w 0x288a091c1230cbe 0x1b84091465f8e7e 0x10d410f8be28247 0x35a439886ef142e)) (q (w 0x22ac3fb86610cca 0x287c37e88a11102 0x197a332c9a704da 0x26f41368a1f0246) (w 0x19941a489748247 0xf9c57d84fb13da 0x9dc1398493066e 0x48e1a28a0f0246)))) (q (q (q (w 0x2c3c48186b71af9 0x30ec4d382f11abe 0x26f42b289f90cc2 0x1bf445587610cbe) (w 0x287c091898f137a 0x2482139ca0f04da 0x124c1dc83db0a66 0x269c37e88ab0fee)) (q (w 0x263c139827796a2 0x9ce1368a1f0246 0x240a249c0771191 0x27e46c680db19a6) (w 0x30ec4d3865f16fa 0x48c4c78a0f137a 0x9ce139826d143e 0x9cc1368277143d))) (q (q (w 0x2812091c123131e 0x35b2091c12304a6 0x48e09182538c5e 0x11aa139c6ab0c2d) (w 0x2e4c091465f80c6 0xe4a330c26d143e 0x48c4c786610e7a 0x1d321c9c26d143e)) (q (w 0x9dc1c946658206 0x9de330826d143e 0xe4e15482af0c2d 0xc3412282ef1821) (w 0xc32452c7610f92 0x2efa11fcb1d047e 0x1cf46c78a2307ea 0x198413b8a050246))))))) (q (q (q (q (q (q (w 0x6a2091c26d143e 0x1b74302426d80a2 0x198606e874c84ef 0x922091c2530245) (w 0x94e220803d008a 0x309c29c80431ab1 0x1bf44508a310a06 0x131c29e4903909e)) (q (w 0x25d63a3851a9243 0x123420c85771839 0xaf411c498f9036 0x265c1f181ad009e) (w 0x1dfc44d49a7839e 0x2bf2131c65d04c6 0x226a4dec81b0832 0x21842d249ed8af2))) (q (q (w 0x1bbc58747d58faa 0x12242d249f98d02 0x20944318253140b 0x98e32d8262941f) (w 0x244a50bc3a119bd 0x183250fc9951292 0x1cdc0a684fd19ea 0x76428a81ab0be2)) (q (w 0xa8411441d98246 0x2d6a27ec2470496 0x2682306c5ab0b72 0x3a511c8ef19c6) (w 0x1cdc43986871862 0x269c1f18117023a 0x26dc4788913039e 0x45e0918575132a)))) (q (q (q (w 0x34ea08ec045048d 0x97417d49a787b6 0x192469a42fb840e 0x2d4652488ee95fb) (w 0x81c124825b0451 0xfca5bec4fd17ba 0x97412d828507a2 0x175a1e8cbdd040e)) (q (w 0x27025c9c4850906 0x226a5dfc8f113a6 0x1ecc5be4c119072 0x30763a587530f72) (w 0x87c24e8bdd048d 0x30ee3a9804d0f66 0x48c60c8a4911d1 0x91c5ee82489493))) (q (q (w 0x337e5a889aa99a7 0x338e01084630e8d 0x34d6263874b1475 0x264a6b4c66b179d) (w 0x35b64bd890f1292 0x16926bec0191129 0xe8c5e34d8d8916 0x546be4c15982a)) (q (w 0x185427e4d8f801e 0x1e6c13284cb0f72 0x364e123824b0542 0x26526cac73d1325) (w 0x366607d8d97866e 0x33d667a800f1af9 0x35f64cd89491231 0x11da6cdc3371341))))) (q (q (q (q (w 0x23ba6cec64309f6 0x1c2c57f8d9f866e 0x2a9465689129b43 0x11dc321891e995b) (w 0x15b455a84fb03aa 0x21da6d2c9b11b47 0xf6c0ec4da780d6 0x1eac3dd8b7c83b3)) (q (w 0x2df26d4c7cb106e 0x1ed43df875701f6 0x36643a34dab891a 0x226c1908cd29b33) (w 0x1d4c0f987b31b5b 0xcdc4ca80fb0eae 0x36ac4be85030af2 0x36642188463086a))) (q (q (w 0x366602184a912fa 0x7cc3d587bf16f9 0xeb46cf4dab83ea 0x10ec593859514c2) (w 0xeb637084a90b1e 0x1c241e882611555 0x226c6d082d1037a 0x2df40f6848900ca)) (q (w 0x2fc28183ad0882 0x3e451c8d6d1032 0x213c021874701f6 0x204c40887b71002) (w 0x106440d876b0f6a 0x3e46b68d9b0952 0x12a4427874701f6 0x15e46d443ad8086)))) (q (q (q (w 0x307405f8dab1136 0x1ecc2bc8dac817f 0x1d4c24683d183e6 0x10d405f80fb0eae) (w 0x36641d6843108c6 0x10c254884f0a06 0x32b40808d96817f 0x337a1d6c97d136e)) (q (w 0x33ac4c94709866e 0x1c262ca87088ed7 0x6d40a083bd0341 0x1ddc2d28105011e) (w 0x12343cd885b0f16 0x1dde42787cb106e 0x6d41de813f0341 0x9943aa85a5020a))) (q (q (w 0x13f43dc87bd103a 0x1c243bb84c90876 0xb4412382a10086 0x27c2384c24b059a) (w 0x32c23bbcceb1b46 0x27a4505878b8c7a 0x31dc10f87770f6f 0x8541d6876b0e12)) (q (w 0x105c0108027048e 0x203c61380bf0006 0x163c45587a10f92 0x14e421784a90826) (w 0x140c37e88a11462 0xeb66cb897c817f 0x9c12347098e7e 0x338c21a821f0e8e)))))) (q (q (q (q (q (w 0x26dc2178da48eef 0x105c2188cf69003 0x2aae2b68b00903b 0x1ddc40e873f1001) (w 0x164c3848c7701f6 0x22ac3e4884f017e 0x148425484130b1e 0x10c4518a8d0a3e)) (q (w 0x1bf44508a310a72 0x25ea05fcc270a06 0x1d4c1e84709867a 0x140c20b881d0eae) (w 0x10c07d877719c6 0xd1438443d18952 0x260c2b68ca28e13 0x1c241e883451312))) (q (q (w 0x163c45587c9109e 0x1bf44508a310a72 0x260a1e8cc270a06 0x2624476890f03b2) (w 0xf4405f41d9868a 0x228c546851f0a42 0x288205fc5030dfa 0x163c1e8cceb0e7e)) (q (w 0x1bf44518a8d0a3e 0xd144dd48018a06 0x2fc4c688011603 0x10ec10d879a817f) (w 0x32c61ad889a9003 0x2c9c3c880030209 0x1644254884f0ff2 0x337e5df897c8f23)))) (q (q (q (w 0x36664f8878b1435 0x16642c7874319bd 0x34344764cdf8b36 0x163c66f83451326) (w 0x147c05f859b0b32 0x140c37e88a3151a 0x16542d08cf6817f 0x7c6024cdf81b2)) (q (w 0x7c011824a980b 0x10c466f8a169b37 0x163c3708cad14c2 0x2a92656c9b71376) (w 0x17c42f784dd08da 0x168c481801f136e 0x244c0ea8cad1382 0x213c4db8d9718ee))) (q (q (w 0x20bc05d85190b1e 0x28c429c80431152 0x309c28186fd1142 0x288e19b8a22995b) (w 0x27620f1c1e319ad 0x20fc2364d9f8e7e 0x288c6cf483f8862 0x92405680649447)) (q (w 0xf0c1de82290592 0x1324218843b0342 0x1ee41318cdf0982 0x1d2c3a980070ed2) (w 0x5940b381610f12 0x2ec4278a2301b2 0x22ac3bd87a10f92 0x228451885390086))))) (q (q (q (q (w 0x59e61385030dfa 0x23141dec1d519ad 0x274c260c8fd11ca 0x284c1de88e28ed3) (w 0x335c46a48c5924a 0x197432d889a91ab 0x235655a88d48cb7 0x196c41f87b703be)) (q (w 0x1304462859f0b26 0x854190821f0ed2 0x8c6cd824705a2 0x163c4278903003e) (w 0x22ac3e48c270a32 0x14e421788a9105e 0x28c40b38c770a06 0x7ca3b4c6fd1142))) (q (q (w 0x196c44d8cdf0876 0xfcc1dd831f1072 0x16540b481650a06 0x3643a987570b46) (w 0x23120b4c0430176 0x168c0b482d11386 0x32b40b38c770ed2 0x309c2c780bf109e)) (q (w 0x28c429c88ab101e 0x59e28186fd1142 0xa740a585fb16f1 0x244c4dc81c902fe) (w 0x285c63b821f0e5a 0x365c478870b0dc2 0x10bc06789351382 0xa7610a85030a72)))) (q (q (q (w 0x16c2318aa51459 0x14e44518a8d0a36 0xc7e28188a11462 0x1f3a396c4150919) (w 0x9fc18a48398596 0xa0c125483f8402 0x274e6ab889a8507 0x234a511c0251839)) (q (w 0x182c30385fb0c92 0x13ec3248476945b 0xcf44d24b798ada 0x118c21a84fc98ef) (w 0x36860568b829b3f 0x26aa6d1c33d1341 0x16541c84da5867a 0x16604980589b53))) (q (q (w 0x1f3c40087bb09f9 0x289c5934801848e 0x104c6b44dad9452 0x36be2fd8cae9ad3) (w 0x286c6d8c6390d02 0x20742c98d691b67 0x163c0ff8747086a 0x1d1a6b4c42f0952)) (q (w 0x1d2c3dc8d691b3e 0x12a445587c9109e 0x228c546851f0a42 0x228451885390086) (w 0x35a661385030dfa 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(35,128450951049373550557331463),(37,972895727750643847),(38,252563344724350999821138575364),(44,59847953106111429574983815),(76,1491011),(77,16980385949),(89,16980386005),(91,1013406682913554568),(95,299612925046751752641841537044),(96,129660319644891343849947155),(98,16980590685),(99,120960709206217),(101,5111771402567281864138860839272596),(102,1040450275608510671),(120,1139544860438995101),(134,3456759799952514301659015063176339587286056964),(139,38219199542217664878909768051053543452),(141,118761685704851),(142,89464347894028006462652423),(145,235),(160,2150128559605231334346751075393563),(161,10404369016175280226331),(167,1126020867819806867),(171,14027448510),(172,1013430876397641885),(179,261366934033114456249207705056690647236649),(180,37728579259435194049059153573550720178993429143573),(184,837758051981418645),(185,972894631594893460),(200,2535556242401824443232662807896093),(210,16980582601),(211,57430433512784046031290513),(235,106115489849489),(236,544751953490819334076295790620),(240,7121262956098378498064),(241,123709823361169),(246,27112816739),(247,139101979811997),(248,26643054691),(249,27381252195),(250,26106183779),(258,1315075283132653572),(259,1315079681447600132),(265,810742502202318980),(272,2150190453584585897409895756611588),(275,10847144907794660253702),(276,10847144912193109417990),(278,127006882062505),(280,9076843046387410460847),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(285,1035927981531652230),(287,6288309566936781686715703032684585),(296,118761685827743),(297,6612798422729536300421297610293289),(305,124836348752399673659392018),(306,1769972931565568044),(310,7342524804698291224711),(312,864795044384989340),(313,13208422760010325221414),(315,1139540463667921060),(321,89464532510089730620424200),(325,130870204740245898366582796),(329,9003029029250066129060),(334,31242050841286822339086255767282283432022171156501),(344,1753257968495126248690778603419513006452332608870556942340),(345,130870278536229392593764366),(348,118211795869897),(351,1139542110049312935),(354,855780147206545558),(356,14905446628855839596585),(364,8633945523490613641361),(381,1000343805319901705229530447876),(385,8302007727800557535380),(393,127557242003632),(399,62643763920177891890708009513445228553),(406,2109625640725028670359478737354774),(410,26374619235),(412,139104597156028),(419,1878051627853299780),(428,1396149423549374502),(433,126035017979635242799349786),(438,118211795779765),(439,1121517267924459668),(457,13208337187768711503919),(458,8633945525139679756445),(460,8633927506343123763357),(463,136905708339413),(469,16980025517),(470,105557411676212),(478,123709823377553),(485,1432179870104207390),(487,106115690315806),(488,120954400104513),(489,1053948428495978658),(494,1053947328447479970),(501,1391662868097286164),(502,14295834771),(507,73753182904654541010337960),(510,1531332181376016404),(512,80273342496835),(514,1139529467276443805),(516,127008023060627),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(524,1459208065542299652),(525,1459212463857246212),(527,70125667467949770584162437),(530,15101141125),(534,954875284611965060),(543,12027664488512367419398),(544,12027736546106405347334),(546,9076843046387410657481),(552,118761685901447),(554,1035945575865450695),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(572,65289669037080275546341511),(575,8560262142083443769477),(582,15053020595190753755202),(584,923326993851793540),(585,1013428676904665257),(586,932334193106534532),(588,2150190453584401461496005454520324),(589,986377388634980484),(590,89464348038150891925479432),(591,119860593524899),(608,8117270006752644136976),(638,6004321182859828938078344638955526),(650,1013416029701980302),(654,1967626492090101650069814245589012),(661,990910679573102740),(664,8634058124478226407589),(665,11437373172956055117855),(673,118761685827734),(675,9076770979996205637767),(676,14430052487),(679,16980336853),(685,9003002018649834406021),(692,119311306784854),(701,1531276106215890964),(703,1270082716897075218),(704,129661795582611912733114394),(708,129757943226576),(709,11363757328498918924308),(764,123709353959560),(766,2695489),(768,1099008067021627556),(771,129757942939812),(774,8302030241949530955840),(782,954875284611965093),(783,2040039),(784,16711868629),(787,589329584920792348176835461254),(789,1071984270166769830),(806,1013428677710028960),(807,16980082875),(813,227056332455986),(815,99135754491495030974652433),(816,119989023840511190087385094),(817,89464347812967061796225029),(818,119989097627488584571437060),(820,200118431744044),(830,201218077802574),(831,201218077605934),(843,124824616379946375282081811),(846,1121517267924459677),(858,1878068121400131634),(876,26296534901074886576562205),(877,16712122584),(885,2040024),(900,12952453172),(917,139104060407996),(918,1010191111911886874112713859138),(919,118761685926086),(923,1949886),(924,8486322015906839584791),(931,22972247214609227875139588),(932,1751936540138848260),(933,1769950938648330244),(934,1787965337157812228),(935,1121526065158439108),(936,9335169511116435325048),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,8633927509091902857378),(941,2287643992258964013076),(942,31133308234815862091358230),(943,3514653),(944,3547445),(945,1860016886029533206),(946,1751958533056086060),(948,16534586608963767646715853260134045717521653530645),(949,120958359666740),(954,3318031),(955,3300651863962746538902743577775959869596254214),(957,3547409),(958,126034501461787381667758092),(959,14757656497436332810258),(961,3252501),(963,3318037),(964,19949268407121976427069444),(965,127007083511974),(967,4295393320),(968,144295842350401367136423780695449039724550),(971,3350811),(972,130855844028592),(973,262470492037476332793191841836),(974,3547421),(975,3514655),(976,3547423),(980,3350817),(982,3219749),(983,3252517),(984,3285285),(986,3350821),(987,8265033149014409478216),(989,3252519),(991,3350823),(993,3449129),(994,3481897),(995,257515709381291302889053274120),(996,3547433),(997,14352044320389790793794),(998,14499618272979467206722),(999,1783483730447679532),(1000,1819512527466643500),(1001,1842030525603495980),(1002,2515281263158786803703400460992540),(1003,14942340130748496445506),(1004,1040444227354894498),(1005,32038895664264827462058000),(1008,1139547609687818408),(1009,76473782516606729610182818),(1011,711649014467035166),(1014,3456759802610970310560007358970267057571020804),(1015,62870636653085369849487502),(1019,3547447),(1020,123314344747336099095494722),(1023,3350845),(1024,14864826765335248287130871984583288696117645338179551306514438),(1026,3350847),(1027,99135754595085519656919108),(1031,3547457),(1032,3187015),(1034,3252549),(1035,3285317),(1036,3318085),(1038,144294679154210597108698960016868626284550),(1040,2150187984958800258232302042628102),(1041,3285319),(1045,3449161),(1046,3481929),(1047,3514697),(1049,1801508028924248122),(1050,1837536825943212090),(1051,14610298737421724516418),(1052,119687567112827634096349201),(1053,1035937876733272169),(1054,80273342496875),(1055,11363433067126389547028),(1058,1139544861311533220),(1059,257517220870620737397615394824),(1061,3514709),(1063,67),(1066,9335065929974206242976),(1068,756685010740740136),(1070,900800198816596040),(1076,954843394345042004),(1080,3514721),(1081,864771401797632064),(1083,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1087,1008886589873487968),(1088,3383655),(1090,3481959),(1098,810728206269186100),(1100,657604719426961424),(1101,1860053722890649650),(1102,869299743658180662),(1103,5132068673496697549942326563209236),(1106,589409937122046760968407870430560546791460),(1107,137454927274174),(1110,1134992872366907445),(1111,972894631460675720),(1112,9335160515459770761375),(1113,1117012568181407864),(1114,11437373174605322534943),(1115,76472675594872015193186460),(1117,3416445),(1118,130857454805197),(1119,12581242475300793319484),(1120,9335178535360200933549),(1122,9298149873243799142416),(1123,1139538264241643693),(1124,8302007721203017785480),(1126,1396149973036482579),(1128,123709555384477),(1129,8486403092793753395252),(1130,1013430873175425040),(1135,12617996332616565317651),(1139,9335065932722111774748),(1145,1108005919353659542),(1146,129757875667113),(1153,2454429081982990357641964999057412),(1156,7969898756287098962068),(1162,1099008067021463748),(1163,83021986971678),(1168,12618000836216192884758),(1171,76473634942657988828569762),(1173,139101979844796),(1175,15237433991081509568534),(1177,8302025743848065728657),(1179,9335160492370966266014),(1181,122407650373614628820762655),(1182,16712007893),(1184,995412079304810661),(1186,604186074354930022499361554629),(1188,16980041887),(1190,886458763938104537795170590758),(1192,886458763716739078921877053478),(1194,123709823844559),(1195,9335151503865019818162),(1197,15101255825),(1202,7563957791726800871560),(1203,26296424243129542303277076),(1210,56494056013017053014136944502079799300),(1216,26296534923593984560586772),(1223,67797524066767954539052582949081333764),(1227,824256599485046934),(1228,1040435979339767970),(1235,139103724642463),(1239,9003002017000365129797),(1246,555397317540356100734312358901908198932484),(1249,2072669),(1250,262468981064678267941168398340),(1251,8560239617486827618436),(1252,15384967400829514850324),(1254,16980558014),(1256,9224218816401206665373),(1257,562166742645106171718603322591614733795349),(1258,9187469459386929922181),(1259,120960574890165),(1260,138550612820022),(1261,1139531116677685405),(1263,1116972980930379896),(1265,4464580466589988864008),(1270,15237452008780970213426),(1276,2072807),(1282,105181121531399714988720156),(1287,37271592431024742972193084475093835429611324121116),(1291,1139514621720789020),(1295,1139516263136411678),(1297,3300651863796227931292824015852478074512801798),(1299,12618036868861838114889),(1300,12618036870511105556559),(1301,9335169515514951041052),(1302,604186073026557252264943738932),(1303,124825428261900238379884582),(1304,3383639),(1305,3383607),(1306,9224443999131689926814),(1307,1949907),(1308,138546787041332),(1309,14462679751585358790686),(1310,262472306053458110236139733022),(1311,139104060408021),(1312,12544348973408069525524),(1313,118761685926038),(1314,118761685926047),(1315,9335106461819485831327),(1316,139100503318556),(1317,12617964806318856790047),(1318,1013428127551529110),(1319,126456656355462),(1320,8053588008),(1321,130304208502836),(1322,130306355986516),(1323,1139546511787262172),(1324,12147228712),(1325,119305065365576),(1326,136903761068104),(1327,119305065463880),(1328,139104597278908),(1329,1013430876733325493),(1330,28413151353713249686683668),(1331,11400380605617169367072),(1332,106113677393950),(1333,12618036865013211799574),(1334,990897479459962944),(1335,123709823844553),(1336,869282149592907918),(1337,977373484559269928),(1338,139102986404021),(1339,139102986444981),(1340,139104932921560),(1341,1531277205727518788),(1342,8053489704),(1343,70126220906298579530875015),(1344,64987179143083960426365063),(1345,137455463833759),(1346,2941271),(1347,16510787822),(1348,120410953269398),(1349,16779108542),(1350,3416405),(1351,12581116359116990316576),(1352,8560262144832222838920),(1353,1139544861714432196),(1354,977386677893398592),(1355,9003074081740625051817),(1356,105557411676200),(1357,4295409704),(1358,74357498236005668642955430),(1359,16980590653),(1360,129757942939685),(1361,1866192158128120523177374324523020),(1362,977386678698704960),(1363,139104597409980),(1364,869283249371987996),(1365,8301940144115641647249),(1366,977380083239551028),(1367,85766202261532),(1368,1396146124410445839),(1369,4746628589839175815179343798386836),(1370,123709823721632),(1371,977366887489404956),(1372,1387138925356941332),(1373,136905640345652),(1374,1116974629257904180),(1375,16980345020),(1376,1076488966285656226),(1377,131404123177122),(1378,626473226745202418460998893730),(1379,7933005284632488460420),(1380,129757942775983),(1381,1139548159443902652),(1382,1139548159443738805),(1383,3088693),(1384,16510787774),(1385,1139548159443640477),(1386,6198817625339981004823),(1387,3624304680),(1388,85765531172892),(1389,3416373),(1390,7181090856),(1391,139101979771037),(1392,2793781),(1393,1535756613347213332),(1394,25692699239112873404039188),(1395,119305065381960),(1396,810736450055700532),(1397,963858837386477632),(1398,88521222914112),(1399,88521222914078),(1400,1697907642758479892),(1401,1139534415280119968),(1402,16712106199),(1403,139104194724016),(1404,16980304062),(1405,123709555343519),(1406,139102181204144),(1407,1139548159779184797),(1408,12147580992),(1409,1121530463204991192),(1410,136903425425460),(1411,10957658747848140128288),(1412,1044959372659728548),(1413,1387154318989631508),(1414,10921215642752396894246),(1415,16980558062),(1416,108202698242201285109932073),(1417,3791296842547661555304992802129661419673665540),(1418,9335106447525834768546),(1419,1387141674270367780),(1420,99135754595085519187116040),(1421,1396163716931960851),(1422,1396149973036736550),(1423,9335106447525364908189),(1424,3514711),(1425,2810167),(1426,26297162157928486757777430),(1427,262470492037476336092465086468),(1428,42041825443638678169279933591151755396),(1429,12544222866021097578525),(1430,129757943029936),(1431,1540282755446382662),(1432,8781695134059420057773),(1433,1400671166997774358),(1434,130857454665901),(1435,100067437764742),(1436,138000387637410),(1437,1544764912113598486),(1438,1071984268556165296),(1439,13909259409475521249300),(1440,7010605009111549714582),(1441,15975348768584749072392),(1442,8634116660276118233255),(1443,990912328638914717),(1444,1139544861714432164),(1445,15827774833589406449732),(1446,1139538264241578148),(1447,12544222866021097775172),(1448,1139510773430009884),(1449,1531332181376016466),(1450,11437373174605322436639),(1451,139104731644094),(1452,1396146124611698710),(1453,981897982156210240),(1454,609138439048795341655966474385),(1455,206716306792489),(1456,1121531563521933513),(1457,11437274089915827929119),(1458,1108004270019092630),(1459,9298023808193998979227),(1460,135255903658143),(1461,7084252354570109820981),(1462,9002984003701568995476),(1463,130857454641328),(1464,124825649627337670324174870),(1465,12544348967910376710164),(1466,62870636662092569238446216),(1467,12544348966810663952413),(1468,123708548628676),(1469,1108005919353659590),(1470,402943177485957363023024755741180993519620),(1471,137455463833783),(1472,3468402264857574031380),(1473,21763099804354644795244548),(1474,886468435123296013547863326727),(1475,8560302678878136598664),(1476,1535775307192647702),(1477,31133234447846165530722324),(1478,123709555335328),(1479,1121524414547656776),(1480,1062977069301235887),(1481,1576312652513779742),(1482,1697908742404227094),(1483,127008694149296),(1484,19949194611137382822494212),(1485,75564874335441879278280861),(1486,1108009217821417622),(1487,66497856896837421320347796),(1488,1035937873579024425),(1489,8560262140434176311432),(1490,130857723289776),(1491,841874186793267153695102640210),(1492,972894631594852533),(1493,135255433986214),(1494,15503769766),(1495,972895730502197383),(1496,1071984270166999206),(1497,127008023036070),(1498,99135754491495030840434705),(1499,9076870069632227483810),(1500,8523409190730717511816),(1501,139104999710877),(1502,9335106449725394895010),(1503,8117432183074782183452),(1504,1108016365787996358),(1505,846850122625723134857041223688),(1506,1134993975636664350),(1507,135252682309794),(1508,1053969317941756063),(1509,9297978755151536250903),(1510,1130537662727880868),(1511,1139540462862368932),(1512,9076852022246959759519),(1513,11437229051169969717255),(1514,869298093987987615),(1515,137454927143102),(1516,15827774829740914409480),(1517,139104597016749),(1518,1315079681783144452),(1519,869298093987979421),(1520,831924723608170158329017245737),(1521,886458763716739087169086742566),(1522,1396146124343336982),(1523,11437229051170506792998),(1524,129757875929264),(1525,13208337187768711176199),(1526,76473560971027511392895124),(1527,108202698242201286787850313),(1528,139102650818719),(1529,1396220891536703526),(1530,11732683208822041722910),(1531,127558852673712),(1532,3300654586388159899674493626128887334977028100),(1533,13909268417774421852182),(1534,990891432146198592),(1535,1892542),(1536,127008761372873),(1537,108312969494662),(1538,10920940888539839766533),(1539,139103792021700),(1540,138551350992993),(1541,9298285048309339881502),(1542,609136020532996765652872659078),(1543,16980558031),(1544,1022660578532739117140299694130),(1545,579421832775745762476176982148),(1546,9076667383457659478173),(1547,981902380337037398),(1548,1139539360867590306),(1549,1108003720128938134),(1550,402911604467305548627056548968544038076420),(1551,9335169515514481582200),(1552,1108014164147011746),(1553,9335183041156771053688),(1554,127007351972016),(1555,4464580491881843695638),(1556,1117012568382709880),(1557,7932955736241568268438),(1558,138003206561927),(1559,215421516141055859897210675204),(1560,123708816752797),(1561,2941239),(1562,2109531549725444853037173026586632),(1563,1139534415213011140),(1564,1053948428160475298),(1565,27038940035552090550680900675133361399526603145220),(1566,8523368657781697724548),(1567,16980287693),(1568,7674633752569565028492),(1569,137455463686303),(1570,136905574121688),(1571,51177164312283063796289460847652298758),(1572,118761685950647),(1573,4706088535477877643381044008779910),(1574,11437445232199360462895),(1575,11437445226701466550279),(1576,96716463925156081215733777),(1577,1121527164670107874),(1578,1076486768202145926),(1579,15089819494550180372486),(1580,136903760986196),(1581,1013428677307343008),(1582,9187451443338951557268),(1583,9335124486663490076834),(1584,16980590812),(1585,16980345051),(1586,1053969319351165090),(1587,127557309145264),(1588,1108004270019068087),(1589,139102986404013),(1590,7785431311700773118084),(1591,1108004270018576531),(1592,2040009),(1593,16980541628),(1594,16980123829),(1595,12952887350),(1596,1116979029250982008),(1597,1116985074954018856),(1598,135805256892580),(1599,136905037242564),(1600,1134999471584190504),(1601,123709555286176),(1602,1071986467646464175),(1603,130857722839121),(1604,12618036868861838041110),(1605,14905428604010761609222),(1606,1387199398966370354),(1607,9003002018649834405957),(1608,981901280825409620),(1609,15200585535083281694728),(1610,1062977070509400240),(1611,138549807513654),(1612,389327891109150983242244042177918917541894),(1613,3088695),(1614,1121531563521802441),(1615,1387141674270367764),(1616,16712007896),(1617,123709823844545),(1618,123709823844509),(1619,954849442665644116),(1620,2941237),(1621,136905708437705),(1622,2141117923599273625593509519824409782968025109),(1623,1071984270166999238),(1624,15237452002731642806322),(1625,887308094182588581),(1626,1535760461839351828),(1627,29319587441475446460792861),(1628,1556655),(1629,1581231),(1630,972865490509791241),(1631,1044962122311262409),(1632,9335178535360133603501),(1633,2150158272886700134584118252052486),(1634,123709823819969),(1635,2072764),(1636,16980123821),(1637,25692699239116721896177684),(1638,19948899517284195091136516),(1639,123709823836361),(1640,120960977617050),(1641,732948758678933967724783665156),(1642,2048231),(1643,123709823385745),(1644,16980582638),(1645,123709823844557),(1646,123709555343553),(1647,2150165700526935801809428260470790),(1648,14430150815),(1649,22972210321121080456060934),(1650,1008926177124515936),(1651,1108005919353659527),(1652,539799589239986660098893299854),(1653,2072796),(1654,1728702),(1655,16980590780),(1656,11363577188362316300317),(1657,1695934),(1658,4746640986166338136201148935602228),(1659,262470492037476332790507159556),(1660,626473226745193404664540151970),(1661,1108004270019068039),(1662,120411020517574),(1663,123709488152759),(1664,122105418783589787157012521),(1665,1135012671898681519),(1666,13909236889828251287559),(1667,8523368657784919343254),(1668,136905573990601),(1669,1067452079008948356),(1670,139102986444957),(1671,15975272215088604815391),(1672,1072180899670766655730818007062),(1673,139104731127967),(1674,1400671166997897238),(1675,28412966877252667945951263),(1676,1139547610493419735),(1677,76472380410940788137238660),(1678,1121530463204942039),(1679,604184865207686419244234604676),(1680,1013430876934234269),(1681,139102516682909),(1682,113945317250806005604073494),(1683,9003074085040837599413),(1684,76473782561670217097560245),(1685,2072637),(1686,20871848040),(1687,130857722839209),(1688,4464580470438883541014),(1689,15101264017),(1690,1947346557761475259192859433156612),(1691,118211795820692),(1692,139104194715838),(1693,16980435134),(1694,15101141151),(1695,1556591),(1696,1067469673342738564),(1697,9076870059187202670742),(1698,27918278760),(1699,1108003719927611415),(1700,206716307038249),(1701,117112082866324),(1702,869298092913451057),(1703,1139538264174698672),(1704,626471413061271037147977580700),(1705,6247145584145743035067464222392326),(1706,4746561748331088951190638287765637),(1707,245138425051357206955090681877),(1708,19949194611138482535448580),(1709,119687567288493311217205314),(1710,1067476821242126496),(1711,11363577191111095369757),(1712,17614096571487847391846150224063021060),(1713,462804790350073675779050220645598882185245),(1714,990909029500354708),(1715,120960574890117),(1716,164714279970281724256021427350356080345092),(1717,1072180899449401205105204060198),(1718,810716106271916062),(1719,15237474523479968129046),(1720,8265123243004034785401),(1721,1108016365720846502),(1722,32040297801484556246286402),(1723,1387199398966370324),(1724,2109625640725028670359478737354783),(1725,11437445230550093045801),(1726,1139520661719793694),(1727,1035941177416278159),(1728,1099008066618687525),(1729,1387141674538803236),(1730,1643872141999194156),(1731,3991977687542609296293890848450006720660520964),(1732,2150098845719447346883892655210500),(1733,17613609726801645310645872814238875652),(1734,105181121580940961096761372),(1735,8634058124478226268212),(1736,15089756444154457636868),(1737,147287522707013276751996913413756431298425727676533876182610935814),(1738,1135006070264832052),(1739,105565263495222),(1740,9298050817143620812872),(1741,10920940892388331790341),(1742,8523409190730717511876),(1743,402943173672822258811090086770538495377414),(1744,3033010249321970167507165673436066461463396356),(1745,123158255108150),(1746,138551418126390),(1747,9298064316948259307644),(1748,6409548471994553624578206632198188),(1749,49183545467210357991900559577781944324),(1750,3813571725788089107333393797819686290174001156),(1751,130857454854342),(1752,1892550),(1753,138551753670758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2606819,get4 s2606819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2606819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc27a80150141 0x48c2f881ad09da 0x1cdc388868903aa 0x249437983e30e6a) (w 0x1c7455f8a131356 0xbd407c830f06e6 0x36a26dac58f01ea 0xfbc3b288010ff6)) (q (w 0xbcc38e883f0542 0xc4418a82470496 0x213c6b482030042 0x14e46da80430952) (w 0x147c29088a11462 0x1d8428188a3151a 0x309c37e88ab0f92 0xcf41e889ba8ff7))) (q (q (w 0x147c2c787fb134a 0x140c37e88a3151a 0x205c218841887a3 0x169442d88610f96) (w 0x10d46ba47fb8952 0x10ec0fa48178862 0x205c20c8b271026 0x12a43fd871b1136)) (q (w 0x205c3eb8c1090c3 0xf4405f4c118862 0x2e0c0dc83f287a3 0xb243e782490786) (w 0xf0e42787530e9a 0x226c3808c611b65 0x10bc28184351aae 0x8841e14d698e7e)))) (q (q (q (w 0x77c55a43c3909e 0x33ac509890713e2 0x228406d83091ad2 0x1cfc2c7884f0dfa) (w 0x35d65d68a1a9ad3 0xb24122821519d6 0x20d26d4c73f05e6 0xc3444d83750af2)) (q (w 0x140c21a8d571b52 0x22ac3b087c91142 0x1d4c62b842f0dfa 0x1cfc2c780d501ba) (w 0x26ac37988a49b53 0x6e41f983b919d6 0xc1c164824b1706 0x1d4c3e4880f05e6))) (q (q (w 0x283a6d9c73f109e 0x914110804d0906 0xc341f7837f06ea 0x37406d8da91b66) (w 0x22ac3b087c901aa 0x163c4278c570dfa 0x1e2407a8d690e7e 0x213c02180d501ba)) (q (w 0x283c2438d8c941f 0x315c43180db0e7e 0x1d12507c84f0086 0x140c6ab889b0e2e) (w 0x7b26b4c3091186 0x1c5c4de889b0876 0xcca6c6c5030b3e 0xe9c4ca4da98de6))))) (q (q (q (q (w 0x7ac2fa4db391de 0xf5449a83dc9b6b 0x36343a24db78246 0x22841848d691b1b) (w 0x1d4c37e88a3151a 0x315c46180dd01aa 0x164c41b4db9909e 0x10c43a28dbb8b3e)) (q (w 0x37462b88c30e9a 0x36dc6d44dbd81aa 0x26c45528bb89b7f 0x8541ea87b71372) (w 0x1bcc3e48245114a 0x20e61678838914b 0x229410a8bad1345 0x16c5c18839048a))) (q (q (w 0x167c4de843b09fa 0x140c17983070e8a 0x1d3421788a3151a 0x1d2c3dc8c571186) (w 0x36e46de80d501ba 0x213c37e88ab0f92 0x2a344508dbd1b1a 0x3543a986fd1146)) (q (w 0x213c62b88c301ba 0x269419e89ba914b 0x3d450788a5137b 0x1bcc5d548a58086) (w 0x283e39f89ab1436 0x7f42fd8b1f11fd 0x1b743358cef0c16 0x283c2098bab8246)))) (q (q (q (w 0x1f3c124829f042a 0x226c38087070592 0x118c6ab8415106e 0x36c2818431086a) (w 0x1bf445587c91142 0xc2410081ff085e 0x27a42dd88f6941f 0x19ac3248606975b)) (q (w 0x7fc6758bad1773 0x284c5bc89f09b73 0x10bc06d8a0f1b72 0x37406a87530e9a) (w 0x146c209884f0086 0x1bf44518a8d114a 0xf0a507c73f0a06 0xbcc18382c90efa))) (q (q (w 0x2fe21e1c84f0ea6 0xc341f7837f06ea 0x12ac256804d0786 0x283c6cf87470906) (w 0x22ac3b087c9101e 0x10c3a587b90f12 0x146c42780d501ba 0x1bf44518a8d114a)) (q (w 0x26c51043c38a06 0x36c1e18a0d1202 0x228451885390e7e 0xf0e28186fd184e) (w 0x20dc44d87030e89 0x140c2188d57082a 0xcf44d8477d8612 0x2de46d14a0f9336)))))) (q (q (q (q (q (w 0x28c429c842f063e 0x2a3428d84131142 0x6c450785031146 0xabc15382b10492) (w 0x1aac3e782210c2e 0x1f243a2871f0e0a 0x220445d88ab0f42 0x12144de874d0f12)) (q (w 0x1d1c241804d0956 0x10c4518a8d0a36 0x28c429c884f184e 0xa9e28186fd1142) (w 0xa9a158c8e7136d 0x1d34100830b0efa 0x315c46180dd01aa 0x229428d884f0086))) (q (q (w 0x309c4508a310a72 0x140c37e88a3151a 0xc7e06d83c3137a 0x26f4153837b0441) (w 0x146c3a38483009a 0x309c02188a3151a 0x22845188539109e 0x239e3a285030dfa)) (q (w 0x914473838b0515 0x367c3a384ad0956 0x22ac3e4874b0f72 0x228451885390086) (w 0x2a3428d884f184e 0x1d1428186fd1146 0x91c41c8b828517 0x1d3415388e706f6)))) (q (q (q (w 0x1d2c3dc8d9f137a 0x228c546851b109e 0x28c429c8c270086 0x22ac3e485031142) (w 0xa9e14587450dfa 0x5141e481c71931 0xa9c12e825b059e 0x200c3c487a10516)) (q (w 0x1d343d387930ee6 0x367c3a384850906 0x22ac3e4874b0f72 0x228451885390086) (w 0x228c546851b184e 0xc7c42785030dfa 0x3740218c571186 0x14e4452884f01aa))) (q (q (w 0x1bf461388a11462 0xa2e06d83c30a06 0x20e41508b83048d 0xa9e427874d0f9e) (w 0x13f2167c37b1b05 0xa2c1e8431f9706 0x163c0b3876a8517 0xfcc0c7816c82cf)) (q (w 0x81c5ee8385050e 0xddc11043c3836a 0x2b40ca83f3070a 0x213c12582451706) (w 0x4fc0b64195836a 0x1340ca83ef0592 0x1d1c24184a3095a 0x1ecc13183c31b3e))))) (q (q (q (q (w 0x1d4c00381b50f72 0x946ac87890e96 0xa2c42781670a36 0xf4405d873f07d2) (w 0x1dec3ce87c9101e 0x10c4518a8d1156 0x1bf44508a310a72 0x6820cacc270a06)) (q (w 0x5940b08cdf0992 0x26dc5bc89b082c3 0xdde5bc899a82cb 0x358c0b2833d1342) (w 0x10bc3a2871f0e06 0x104c42787571186 0x288a1c2c5030a36 0xe121e1c43508c6))) (q (q (w 0xa1414483c902c2 0x98c103825d04b6 0x1d4c00388030f66 0x8c6ac87890e9a) (w 0x22ac3d080bb109e 0x10c45188bb151a 0x1bf44508a310a72 0x25f20b0cc270a06)) (q (w 0x1c2638483c9995a 0x200e3ab88c30e89 0x2a34384851b004a 0x14e442780431146) (w 0x140c37e88a11462 0x1f3a452cc270176 0x6340b6838f06fa 0x2e0c10d81b3015a)))) (q (q (q (w 0x213c3a6824b048a 0x1c141be871e831b 0x1f3c1c7838486fb 0xe161be884f0e9a) (w 0xdf41c2825b054d 0x12b402688a5031a 0x98c24184a30956 0x35643c480070e8e)) (q (w 0x1c2428d80250786 0x1f2405d884f02c2 0x2a34455877b0f3a 0x14e402188a31176) (w 0x140c37e88a11462 0x2a946ce4161984e 0x6364db89b11372 0x654145816107a1))) (q (q (w 0x6562418a0482c3 0x98e15482ab0341 0x91415282a30341 0x98e3d087c904c6) (w 0x912145cda10491 0xa964278221054e 0x8a2145c84f0515 0x10c421a848d0f7e)) (q (w 0x20740f689ec8553 0x196c28f85210952 0xe1621a850305e2 0xf4658e824108d9) (w 0x20d42d283bb094a 0x140c6ab889b0af2 0x1c2628c886305e2 0x1efe12282170f9d))))))) (q (q (q (q (q (q (w 0xc341f7837f06ea 0x2ac415948a585e2 0x43416483bf042e 0x226c20a881d0e0e) (w 0xe143848d570a36 0x1fdc21884350cfa 0x22a441788a3151a 0x1d4c28188a10cb6)) (q (w 0x1d846af8757112e 0x80417886fd1156 0x148425487468cfb 0x87c3f647098a3e) (w 0x120c0ca897491cf 0x1c24473804d12eb 0x357c45282010cfa 0x1d843e487f70e7e))) (q (q (w 0x196c4518a8d1156 0x140c37e88a105e2 0x19f63ab88630e9a 0x15e4452c35b1069) (w 0x35a418689d313db 0x22ac3b0884f1b76 0x1bf445082f10cb6 0x1f3a4e9c4310a06)) (q (w 0x226c10b827f06b6 0x7b4123824b061a 0x274c28d84630efa 0x1d843e48435070a) (w 0x196c4518a8d1156 0x140c37e88a105e2 0x1d5c46187530e9a 0x36323bec84f0cfa)))) (q (q (q (w 0x1d4c45082f10cb6 0x1df433e87571186 0x213c37e88a3151a 0x1c8c30549d38a06) (w 0x213c4014a058dba 0x185c157810c941f 0x283c38f86ab0e0a 0x12ac026821f1af6)) (q (w 0x274c28d87470906 0x22ec3fb82010616 0x2284178865b1102 0x2a343be87090cfa) (w 0x40c37e88ab1146 0x274e281884f01f6 0xe2c44d82a503d9 0x196c401871906f6))) (q (q (w 0x1c66427875305e2 0x200e49285bb11c9 0x1df44e987190619 0x40c07d884f0cfa) (w 0xbc445587610f92 0x19f628186fd1142 0x1c6606e82031571 0xdfc1ba82c90f7d)) (q (w 0x2c723bec2f1061a 0xd7c1e847bf8482 0x15e42d28835094a 0xf4606d88630a32) (w 0x85c58e82a30491 0x10542468707021a 0x8041e8851b08c6 0xf4621882f10a06))))) (q (q (q (q (w 0x146c13f84630495 0xc341ad89ed0722 0x36c178850307a2 0x1c0c396851a87a3) (w 0x355c44d83d11b76 0x1ff428182f10cb6 0x218c4ba43d18862 0xab404845798eae)) (q (w 0x1d8438c867c855b 0x231233ec6fd1156 0x344c48f472d99d6 0x1b0c0fe85fb162a) (w 0x33bc3358a2d140a 0x35d43fec1230dba 0x1c043968975885e 0x92410a83211136))) (q (q (w 0x104c23184610156 0xa1c0488cdf0a36 0x81c5ee825b04be 0x404450850303fe) (w 0x2a34455877b0f92 0x1d343b986fd1146 0x1d4c0f684310f66 0x24621a810301f6)) (q (w 0xc8428d865b19bd 0x2ae125824508c6 0xc840b6857f1135 0x118c20a824700fe) (w 0xb441f881670a36 0x1e7408083e907de 0x7b43a687930ede 0x24405584350ea6)))) (q (q (q (w 0x19f405f89030862 0x228c5468a310a72 0x3ec08188ab0f92 0x58461386fd1142) (w 0x230c3a28503109e 0x309c07d81030eae 0x1d1203fc84f02c2 0x244055807f059a)) (q (w 0x228c54688ab0f92 0x230c33e80bf1206 0x3ec42781030eae 0x28c429c8431184e) (w 0x140c0b086fd1142 0x226c3818d6280ff 0x118c66983210cb6 0x7b403f85a30a36))) (q (q (w 0x228c54688ab0f92 0x1ecc33e80bf1206 0x40c42780fb0ea6 0x28c429c8435184e) (w 0x140c0b086fd1142 0x146c0b4874480ff 0x87c02684830e8e 0x230c2818207048a)) (q (w 0x3ec3a987b30eae 0x6f40b640918206 0x121461d81471706 0x5a428d87470906) (w 0x203c08088a10a06 0x2a34455879d0f92 0x1d343c986fd1146 0x1d14427810301f6)))))) (q (q (q (q (q (w 0x1d5c4618285050e 0x24412e80fb0206 0x140c51885391206 0x203c3e488a3151a) (w 0x309c37e88a11156 0x20d444d4147909e 0xc8402681ed0912 0x9740a38245043e)) (q (w 0x22ac3e4880f0122 0x28c429c88a3151a 0x240c28186fd1142 0x213c07d87530eae) (w 0x1d12048cc270206 0xfa40b3414785a2 0x28c429c867d02cf 0x309c28186fd1142))) (q (q (w 0x1bbc541416982c2 0xd14487898b04bf 0x146c38081690792 0x120c0f687471136) (w 0x334c61d821f0642 0x40404881471706 0x228c54688ab0f92 0x28c429c867d017e)) (q (w 0x230c28186fd1142 0x3ec3a987b30eae 0x5846138103109e 0x19fc139409180fe) (w 0x81c142825b0e3e 0x87c5c18839048a 0x12ac0268c3b06fa 0x146c3a38483090e)))) (q (q (q (w 0x22ac3e480910b46 0x220445188bb151a 0x14e433e80bf1206 0x140c37e88a11462) (w 0x1ecc3ab88970e9a 0x40c42780fb0ea6 0x1fe03f8161184e 0xc94048c35f1135)) (q (w 0x26dc1a28988828f 0x96e53488d482d3 0x5b2139cbfd1319 0xbdc1ac832506ba) (w 0x87c5c180a71072 0x120c256804d1876 0x213c3a685190e8e 0x940b3851a850f))) (q (q (w 0x14e433e80bf00fe 0x2a3461388a11462 0x140c0b086fd1146 0x5a453485f082cf) (w 0x163c08081670792 0x2fc03f80250a36 0x228451885390cfa 0x1bf44518a8d184e)) (q (w 0x1f4a0b3c50302c2 0x226c420870517c2 0x164c0f8848d0f9a 0x137425281671b76) (w 0x20bc427843108da 0x9428d8d9b1152 0x87c10b88a3151a 0x7c12383210cb6))))) (q (q (q (q (w 0x1fc01188ab0f92 0x28c429c867d017e 0x58437e88a1184e 0xef448741678a06) (w 0xb443b488cb0f6e 0x22845188539085e 0x5a62c785030dfa 0x59c0b481d90791)) (q (w 0x366c06c810101ea 0x7c123821f042a 0x163c01188ab0f92 0x2fc03f80250a36) (w 0x228451885390cfa 0x1bf44518a8d184e 0x304203fc50302c2 0x207415482f504c2))) (q (q (w 0x213c4de84150a06 0x3ec32d881c82c3 0x213c281816105e2 0x27020b0c4150086) (w 0x2eac4e0416799d6 0xcf45d589aa82d3 0xa7c10b816982d2 0x226c38087070f9e)) (q (w 0x2ec6ab83090e9a 0x58424585910a3e 0x92412581ff0402 0x213c209841708c6) (w 0x2a3459588ab0f92 0x309c29c80431146 0x1bf44508a31144e 0x28820b0c7430a06)))) (q (q (q (w 0x76648089bb1a1a 0x14842c78c570ff2 0x213c3a181610a36 0x10c4518a8d1656) (w 0x28c429c8431184e 0x58628186fd1142 0xbd46088cb1061d 0x9862818817103a)) (q (w 0x196c4dd82f118ed 0x315c13085208553 0x140c2c885970ff2 0xa7c0b443598862) (w 0x6ec44d82d50e02 0x1e240ff82010612 0x1d2c3ee87b909fa 0x20e20b4c84f0176))) (q (q (w 0x40444d81c30e0e 0x17943d2816905e2 0x105440e874b0e9a 0x355c209846308c2) (w 0x147c28d80bb01ba 0x5843a182a906b2 0x22ac3b087c9109e 0x2a3459588a910e2)) (q (w 0x309c29c80431146 0x1bf44508a31144e 0x198a0b0c73d0a06 0x7b20b4c74719c6) (w 0xd6c32d889b1b5a 0x206410087ff0722 0x106418783111036 0xaa6518800305ea)))))))) (q (q (q (q (q (q (q (w 0x26ec4d283d51b51 0xbcc10a82a11002 0x20fc188824705de 0x338c0b482030e32) (w 0x14643a182a90e8e 0x1d843e480f5109e 0x228c5468b2b1156 0x228451885390086)) (q (w 0x58461385030dfa 0x8a2154c5970b22 0xc240a2824504c6 0x682114c7c905e6) (w 0x226c41a836106be 0x1e242f187a10452 0x1d2c3dc874d0f26 0x3662114c84f0176))) (q (q (w 0xd7c58e821518c2 0xbc444d8701106a 0x28a426481ed0452 0x1d4c2c7842f0fee) (w 0x28c429c80430176 0x20e418f4229909e 0x1ee43a682f30612 0x682131c84f0e96)) (q (w 0x20d41b0835f0bc6 0x7b43c482631136 0x68642780bb0ea6 0x20d44f6835f047d) (w 0x7b40d082f11136 0x1fe451484c90452 0x315c3a9874303b2 0xaa429080bb01ba)))) (q (q (q (w 0x1fdc427858f0b22 0x22ac3b087a10f92 0x10c4518a8d1656 0x1bf44508a310a72) (w 0x6860b08c270a06 0x23da0eccbb91361 0x8a65dc8cef074e 0xcf45e5423f83b2)) (q (w 0x1c0411f82639812 0x184c0ff83091136 0x6ec5c182490496 0x22844278789030e) (w 0x2a3459588ab0f92 0x10c28186fd1146 0xaa63a180dd0176 0x8a60ec870b0451))) (q (q (w 0x181c23d86930e6d 0x7fc11489f10c92 0x35ec02d82450772 0x1fdc154849d043e) (w 0x10bc59588ab0f92 0x1d0c241804d0826 0x3743a384a30bca 0x228451885390086)) (q (w 0x309c28f80bb02c2 0x228c546851b109e 0x1bf445488710a06 0x33ba154c07f0342) (w 0xc341778dbf1b66 0xa8416a827b04fe 0x8fc0ff8247042a 0x6ec5c182630e16))))) (q (q (q (q (w 0x1f2407a8789030e 0x2a3459588ab0ec2 0x1f7c28186fd1146 0x61e3a1884f0e9a) (w 0x192430486b715a1 0x17dc0ff822913e2 0x19fc0538617048e 0x35ec4a881c30772)) (q (w 0xaa40c38101043e 0x128c02685e50e86 0x1d1c44b87a70906 0x37462b84130e9a) (w 0x68428f851b0176 0x22ac3e487f7109e 0x2cac45488711102 0x14e402188a3151a))) (q (q (w 0x140c37e88a11462 0x1cf403f8161184e 0x1d0c03f40a780fe 0x1dac1a2829c82c3) (w 0x8c12388a11462 0x7c37e88ab0f92 0x58405380bf1206 0x1fc2cd85990b1e)) (q (w 0x6dc25185e482c3 0x213c1e187890e8e 0x61e02180250176 0x6863b58acd02cd) (w 0x84a0e1cbe91371 0x70c09c8029068a 0x25d40ff80ab058e 0x3d4067884f0a06)))) (q (q (q (w 0x10c408080430176 0x6842e284bb0962 0x264a055c15f0a2e 0x9ec0558c09068a) (w 0x1c0438385750f9e 0x6c432d889b103a 0x179410a82170642 0x10542b981f319a6)) (q (w 0x117c513846308c2 0x176429a85170df6 0x1d343ab84130e86 0x213c05d87530f66) (w 0x9448181870086 0x146c4508a310a72 0x21c428188a3151a 0x1bf445587c91152))) (q (q (w 0x29c05f8161184e 0x6fc5c140ab80fe 0x120c2518c3b0bca 0x2aa0afc84f0e8e) (w 0x240c0c3815f0e7a 0x146c29c80250086 0x1f245468a3110e2 0x228c45088a90176)) (q (w 0x140c37e8c271156 0x58405380bf00fe 0x262c4d3890e80ff 0x27c426e865e814f) (w 0x335c55a85f111c6 0x238c0cc8c508157 0x7a40ea8bc5115a 0x284c05581b103be)))))) (q (q (q (q (q (w 0x2fe2c785371386 0x9820afc2f30591 0x61e4f88161886e 0x270c5108a1316f2) (w 0x213c05f853d085e 0x28c44558761101e 0x15ec454882f1142 0x1484209851f0952)) (q (w 0x1bf44518a8d0a06 0x36a40278238817f 0x1cdc36686890d02 0x238a0e1c6f30e6a) (w 0xe404987910cbe 0x32f2114c9251442 0x106422f846b0ae6 0x8a443b801d01ce))) (q (q (w 0x20540d581ad0292 0x241c41b83e30392 0x33ac51089ab124a 0x14d428b80f50a6e) (w 0x1764254858f109e 0x762ed85cf0ba2 0x80c0b4815f0621 0x58459380030002)) (q (w 0x14f46758a210fae 0x2fc2e78b2b003a 0x1d843e4884f0df6 0x20bc4508a311156) (w 0x12a42c7857b1152 0x2a3428185210a3e 0x2f3a00ec6fd1146 0x19ac55f83731aee)))) (q (q (q (w 0x28342dd8900817f 0x2eb40ff8bb882bf 0x12341798415061a 0xfcc3ab87530592) (w 0x3740c4819901fe 0x36c0af841301aa 0x20720b4c5d30baa 0x2b02114c415086e)) (q (w 0x1b0c5e38b0f06ca 0x2ee430181f7052a 0x33bc33586dd0c92 0x14f2130c1230e16) (w 0x140c2e981690452 0x5a606d815f01aa 0x19ec34486151755 0x137430586a50bee))) (q (q (w 0x91c23582c703fe 0x1e24020803b0492 0x1b74385884f0a6e 0xc246cf42638cd6) (w 0x15f43a5889b0f72 0x14f41148d57086e 0x9845d6816904c6 0x213c2818cef06e6)) (q (w 0x35406e88811462 0x36c0af84130e16 0x36c450a415f99d6 0x14f4535842f0452) (w 0x140c1308d7d04c6 0x172c0b4c413109e 0x270c28d815f0ba2 0x36c4408a310a06))))) (q (q (q (q (w 0x315a0afc0d501ba 0x8a4246853d01fe 0x98e06a8503082a 0x98a13fc56d1905) (w 0x6b2131c5d50ba6 0x43e08783e30386 0x17c447184dd1769 0x98c28d858f19ae)) (q (w 0x9fc4f8810f124a 0x241c510850303be 0x1d0c50941c381b6 0x213c0af89ab0386) (w 0x22ac3b087c9101e 0x228451888a3151a 0x7437e88a9105e 0x252448e401d80fe))) (q (q (w 0x754472415f9342 0x47601e811c853b 0x123462b80ff0a7a 0xaa628185d50ba6) (w 0x14f4020803b048d 0x61c055411d823a 0x270450981eb04fe 0x104c42780bf1442)) (q (w 0x24940e9810e830f 0x174405f89c11356 0x163c20984a9030e 0x140c28f85210af6) (w 0x2a9c3798db2830f 0xf3c36e866b139a 0x9845d6431f943e 0x213c18f826319d6)))) (q (q (q (w 0xc7e20980db137a 0x70e4d581c31425 0x70a18fc84f063e 0xc7c28d858f19d6) (w 0x146a0e1c84f0a06 0x140c675858f02d2 0x24940ee810e82d3 0x5a44e089ab120e)) (q (w 0x3540e185d10b96 0x28c40c380db01ba 0x1f2403f801d1102 0x228c54688ab0ec2) (w 0x1bf4454882f1142 0x1bcc1ea89cc803b 0x8041c48314821f 0x61e17a875682d3))) (q (q (w 0x70e2ea87890a79 0x216c29e80fb0e91 0xc7e25485a50ff6 0x7b21acc0fb0181) (w 0x85c44d84cb0c36 0x4344198385091a 0x1c3a987090eae 0x22a41bc816306b2)) (q (w 0x196c38c88810fee 0xc3c2bd8d051142 0x147c29084a905e2 0x8044518a8d0a06) (w 0x1bf445587611572 0x58407d853c86c3 0x173c6ad8b270e9a 0x15ec2548361063e))))))) (q (q (q (q (q (q (w 0x228c546851f0a42 0x22ac3b087191462 0xbc468288a10cb6 0x11aa0b0c5030dfa) (w 0x130c2bc83bb0f7e 0x21ac2eb8835098e 0x239c0f9889b0afa 0x1fdc45a877d0402)) (q (w 0x20bc4518a8d0f92 0x36c450865b1152 0x3543a6875318ae 0x140c1788d0502c2) (w 0x22ac3b08719109e 0x87c026431f8dfa 0x14f41c2c32906c3 0x140c08085d504c6))) (q (q (w 0x19fa1dec0d505e2 0x87c6bd861b055e 0x226c6ab81ed0793 0x1224242857d131e) (w 0x140c178865b1102 0xd7c41a43ef912e 0x2c7430d81f31136 0x226a1afc2f11102)) (q (w 0x9040f9830d114a 0x15e4235835f043e 0x175c26384c30996 0xfbc1afc86b05e2) (w 0x3543a98c5701b6 0x140c178865b077a 0xd821f8c84f1462 0x40429e832907a2)))) (q (q (q (w 0xbc4518850306be 0x3543a68c5701b6 0xfc428d8577032a 0x2a343e487f7063e) (w 0x2284454882f1146 0x58462b886301b6 0x22ac3b0871900fe 0x140c37e82f11a0a)) (q (w 0xe1218fc84f003a 0x97c50d435f8a6e 0x7fc11f89c11796 0x1c0441a835b061a) (w 0xbc418e81f31136 0x1d0c1af853d0792 0x1fe428d8413082a 0xc7c2e785cb1ab6))) (q (q (w 0x35462b874d112e 0x1fc427816101b6 0x28c44518a8d0fee 0x22ac3b087191102) (w 0xbc468288a10cb6 0x7600e85030dfa 0x1ca447f85bb1415 0x1c2c39a86b70dde)) (q (w 0x20740e1848c82c3 0xbd43a38757137a 0x175a0e1c84f0a06 0x1f343ab886501f2) (w 0x904235423f891a 0x206c0f984190c36 0x22a441788a11102 0x90c12082b284bf))))) (q (q (q (q (w 0x7d410d861a863f 0xc7c23584191026 0x97c40287d30796 0x130c26684cb0baa) (w 0x218444d853d047e 0xc3c100837b0e36 0x22040e1865b0622 0x16645bb88a9105e)) (q (w 0x15ec28f859f0e7e 0x22845188a8d0a42 0x1bf445587611146 0x139a0e1c503109e) (w 0x86423582490596 0x1e6c21b805f1082 0x26da10ccb270f9a 0x2bb446a89a1067a))) (q (q (w 0x106440a88390982 0xec020846b0492 0x131c26185d50a7a 0x213c17989bd0432) (w 0x7b218fc11d0402 0x11ac30d84191032 0x130c265803b0082 0x218410c889b0a7a)) (q (w 0x196c187837b0e36 0x70c08e8201063e 0x2ddc454882f1102 0x167c39f85990b1e) (w 0x2a34290857b0a3e 0x1d8445188a11462 0x213c37e88ab0f92 0x20046c941c38a06)))) (q (q (q (w 0xbcc1c582a1137a 0xc54123824b0d62 0x410180210622 0x15ec2cf873f0386) (w 0x1f24427851f0a42 0x228444088ab0ec2 0x140c37e88a3151a 0x1e246cf853c8387)) (q (w 0x195c25582a90e8e 0xc1c35685190e3e 0xc2408e874b0f72 0x213c06a80dd0a06) (w 0x36ec3c489208433 0x140c08e874d0552 0x167c42780d501ba 0xa8439f89bc8543))) (q (q (w 0x1f2418482190a36 0x228451888bb1156 0x140c37e88a3151a 0x15f444d42198386) (w 0x1e2429e82291aae 0x374518884f04c6 0xaa6281865b01aa 0x1adc361866f0c15)) (q (w 0x1cdc39883d5113a 0x59411086170cf6 0xc1e427842f009a 0x26c4184caed04fd) (w 0x35ca18fc8f1136e 0xd7e37785fb0d02 0x8841af833d1345 0x2dfa1b0c84f042a)))))) (q (q (q (q (q (w 0x78413f43858de6 0x20e41c289a11336 0x65c18f83610516 0x1c14183853d0312) (w 0xc2c38f87010d56 0x213c3a681ff0402 0xaac0c480ac83c3 0x110412280650a7a)) (q (w 0x1f4415282a709fa 0x784186837b0716 0x1d243b387530bae 0x1cf4427874b0f72) (w 0x121425184ab095a 0x1cfc15484190906 0x315c40d882510d6 0x1dec3b087c9109e))) (q (q (w 0x220451888bb1156 0x3744518a8d16ee 0x228410c865b01aa 0x146420985030dfa) (w 0xf3c08b40658386 0x1ae435f86390e6a 0x199c30586070d6e 0x15f444d871f0bee)) (q (w 0x28ea08bc5030ba6 0x37459387cd04c6 0x1cd437789a283c3 0x1c0418f83cf070a) (w 0x106440981f51136 0xec020846b0c36 0x130c26585d50a7a 0x220442781e1098e)))) (q (q (q (w 0x140c518865b01ba 0x2684184899a83c3 0x1c0418f838511de 0x78420a84ab0e3e) (w 0x22a441788bb022e 0x104c4518a8d16ee 0x474185873f03fe 0x19445587c91462)) (q (w 0x1bf445082190a32 0x1fc00e81c30a06 0x14f2032c01d0e7a 0x131c2ea8105820a) (w 0x315c003848d0f1a 0x35406e884f0a06 0x10dc02f8468822f 0xa8c0e3819c83c3))) (q (q (w 0x1c143cd81450596 0xfc12481f11136 0x14f401e8045087a 0x1ea43cb8a3101fe) (w 0x175c32d884f091a 0x213c6dd87cd10ca 0x196c45587a10f92 0x166428186fd1142)) (q (w 0x282a022c59f0aee 0x71434080a904b6 0x1dbc3d387370102 0x226c18f81f1079e) (w 0x26da054c58f0e2e 0x2a20a2c9a1070a 0x14f401d80410c36 0x130c26684cb0baa))))) (q (q (q (q (w 0x78439f8045098e 0x167c1508201022e 0x19428d85990aee 0x37406a82190cb6) (w 0x1dec3e4807f0386 0x22844408a311156 0x745bb88a9105e 0x140c37e88a3151a)) (q (w 0x132c3ab825e808b 0x14f411f80fb0986 0x167c38d88611136 0x2ae42bd830f0b32) (w 0x2ddc518851f0a42 0x1d8438c88a3151a 0x3414450865b1156 0x19628186fd05e2))) (q (q (w 0xa2a054c21f0c35 0x43410b8b1d0546 0x1db417882010102 0xc32040c84f0e92) (w 0x226c38280810e36 0x1cfc0e280a903e6 0x133426585d508ca 0x167c6dd84c70986)) (q (w 0x1f243fb85990a32 0x22a441788810ef6 0x196c4518a8d16ee 0x1e8c3a68c571142) (w 0x341403280d50e92 0x1c64427850305e2 0x20637e88ab0ec2 0x1d4c54687f707dd)))) (q (q (q (w 0x22ac3b0871901aa 0xbc4682806518ae 0x1bf445185031142 0x21ac39e85d6833b) (w 0x23741ca81d68387 0x1bbc47f8739129e 0xa7c1dc81230e6a 0x90c120810d0566)) (q (w 0x1fdc427830d0402 0x1334178831d0ec2 0xa8c12241c58996 0xe2c3e88217163a) (w 0x1c0438281c50616 0x18c0f983551136 0x106429e846b0152 0x120c26384c30996))) (q (q (w 0x146c1de819d0386 0x315c3a9881b0102 0x213c37d806501aa 0x1f243fb830500fe) (w 0x22a441788811462 0x228c546801d16ee 0x22ac3b08719063a 0xbc468288a10cb6)) (q (w 0x7602285030dfa 0x14f4535846316f9 0x1963d982fa808b 0x2064c683371349) (w 0x30609e80f90181 0x3e62c78ceb1471 0x9c438781f70eb1 0x1b743958725179e))))))))) (q (q (q (q (q (q (q (w 0x3e20cec12314a6 0x228c546851f003a 0x1eca07cc5030dfa 0x11ac66984191032) (w 0x130c29e803b0082 0x14f20e1c001098e 0x10dc02f8cd30082 0x70c3eb8b270f66)) (q (w 0xcf44be41c58002 0x177428f41c792f6 0x1bf44518a8d0433 0x14f421e8252847f) (w 0x4740f080ff17ba 0x207c06980d919be 0x1f5c3e687d50f66 0x363a12dc5190a06))) (q (q (w 0x1dac2d485b7181e 0x1bcc12fc1231312 0x71467b42a192f6 0x2692151c5d30baa) (w 0xa9609189531832 0x2ec3d987bd0089 0x24ec0e28b27008b 0x174c2ea80250546)) (q (w 0xaa65248b50854f 0x48c60c8261127d 0xaac130899a8557 0xace26a869e8557) (w 0xa9415384150555 0x104c51c884f0a06 0x28c445587c90542 0x146c454882f1142)))) (q (q (q (w 0x228c5468a391386 0x3062150c5030dfa 0x1bcc5878687093e 0xf0c29e42a58246) (w 0x9442785030f12 0x1b0c0fe88b08597 0xb2c08e81ff140a 0xa9448883ab19de)) (q (w 0x1c2c155815f0b6e 0xaa406984130a06 0x48c51c8d6d19d6 0xa942d4815e854b) (w 0x146c1508a3919d6 0x22ac3e485031386 0x228451888a3151a 0xb2a0afca390dfa))) (q (q (w 0x10540e287d7008a 0x2c9c4278503004a 0x180a022c025109e 0x1b0c30142a18d92) (w 0xaa60698cde854b 0x71c155c3451b2d 0x740af807e838f 0x252448740f981f2)) (q (w 0xaaa0afc5d112f6 0x3e451c815f0e86 0x208207cc01d00fe 0x14f410f82f9103a) (w 0x4042ea8b55116a 0xbe4060415f8a06 0x2a2060c82f0546 0x1cdc4c588d30cf6))))) (q (q (q (q (w 0x1c2c54183db0dde 0xbee1af8a148557 0x85410e821f02be 0x28c445587f716aa) (w 0x1484254857b1142 0x228c54685030a3e 0x1ddc220415f8dfa 0x30440f8003082e)) (q (w 0x9cc0e287d50f9a 0x4042ea853d02be 0x228451888ab0f92 0x163c2bd88a9105e) (w 0x140c28f85210952 0x30637e88a3151a 0x1bbc0afc68f161d 0x180a183cb1504e7))) (q (q (w 0x3ec46643098c72 0x24d418389b886c3 0x48c3708a7714c2 0x9c0108246860f) (w 0x147a1decb1b0eae 0x2a3428183c39386 0x2aa1e4c6fd1146 0x22a44178a3d098e)) (q (w 0x284c49281d51442 0x12a406083c90157 0x147c290857b0b1e 0x228c546884f0a06) (w 0xd7c4c540c18dfa 0x94114804c8793 0xf2e4e1851a809b 0x87410f82fb009a)))) (q (q (q (w 0xf045aa8361042a 0x2a3445587f7109e 0x28c4080853d1146 0xbee28186fd1142) (w 0x23b44c180d30451 0x1ca465183a70ada 0x13a467a43cf931a 0x8a44c1856d0be6)) (q (w 0x16ec2d488ed01a6 0x48c4c683cf0b6e 0x16841d388ec879f 0x146c2c7825b0e52) (w 0x2ba436e870b079e 0x140c4c4898d12fa 0xf1460843cf909e 0xa8c59380bd06c2))) (q (q (w 0x40429e85d30baa 0x5921e8c0251462 0x213c1e88415068a 0x14f41e7842f0fee) (w 0x22a441785030202 0x228c54688a11462 0xbec37e88ab0f92 0x104c06085d50ba6)) (q (w 0x29dc2d08bbe82cb 0x59428d858f04b6 0x213c17d83cf1602 0x228c54688ab0f92) (w 0x175406088a9105e 0x28c4080853d0ba6 0x59628186fd1142 0x85410f835f1435)))))) (q (q (q (q (q (w 0xd144e0425b96aa 0x5944c9825b05f7 0x59637e88ab0fee 0x87412dc03d19a5) (w 0x87412d853c879f 0x96e3d6874b0206 0xd521e8c6790425 0x3e437d831d07d2)) (q (w 0x204410f844087df 0x1ed440983cf077a 0x1214245898f0832 0x92c0ff87fc87e3) (w 0x7cc44d82f70592 0x104c42787570ea6 0x2a2a230c70b004a 0x34c1b088ff0772))) (q (q (w 0x1c2c57f8ceb08c2 0x10dc45587c90fee 0x1bf44508a3114d6 0x2f22230c4630a06) (w 0x247450584898756 0xfc453584611296 0x1fdc42785030a6e 0x228c54688ab0f92)) (q (w 0x9437e88a11462 0x1186091857d0916 0x19ec3588bf30e6d 0x130610f80a90c32) (w 0x7f449b8c4317a1 0xe6c391860b0d86 0x7fc103831b04f6 0xbdc19082c9048a)))) (q (q (q (w 0x7cc675889b05de 0x33c440831d0982 0x1d5c20986e107d2 0x2ec3a487ab0ea6) (w 0x48c3858025109e 0x7445587c90fee 0x2284518853d0206 0x15f423085030dfa)) (q (w 0x118600e807f0916 0x87c51e84150881 0x2f458d853d0cb6 0x96c411800501f6) (w 0x11842eb886510ce 0x7403f884f0a06 0x28c445587c90fee 0x118601286fd1142))) (q (q (w 0x127c43e84890fcd 0x16a400a800f0032 0x4e2244c1230b6e 0x24742b988db03a2) (w 0x16c03184890917 0x2ec3a3845f1786 0x33ac29e80a901ea 0x120c26384cb0386)) (q (w 0x1bec0128461097e 0x213c28185350a2e 0x220451888ab0f92 0x1bf4454882f1142) (w 0x3e40b280c1019e 0xfbe1f7807f003a 0x1bf44518a8d0795 0xd7a1f7c3ef0a06))))) (q (q (q (q (w 0x1eac6698461842a 0xfc421b84630e92 0x140c12d88650bae 0x2a3445587c90fee) (w 0x1bf44508a311146 0x12242308b1a8913 0x118637e88ab0fee 0x29ac58d83f11a69)) (q (w 0x286c244c21f087a 0x1fdc281853708c2 0x228c54688ab0f92 0x118637e88a11462) (w 0x9140ff86390c11 0x226c17b83210592 0x288450d81f30bf6 0x1304266c9930dca))) (q (q (w 0x1d4c43285d70afa 0x2ec081825b0eae 0x213c28184610a7a 0x28c445587c90fee) (w 0x59437e88a11102 0x304012841307de 0x118603f801d01f2 0x1a0426687010e61)) (q (w 0x286c3ab87530dde 0x70c29e80a90176 0x118424184c70996 0x213c2818413004a) (w 0x220451888ab0f92 0x1bf4454882f1142 0x7407c83ef0182 0x2ed44f8446180fe)))) (q (q (q (w 0x2ac25288c5156a 0x118428d858f0aee 0xfbc509892503aa 0x228c546884f0a06) (w 0x59437e88a9105e 0xfbe03f801d01f2 0xd7c230c3451371 0x334c252c2150792)) (q (w 0x10dc23187490f56 0x96c43285d707e2 0x1336518884f0a06 0x5843778a171315) (w 0x34c1b083b9139a 0x14dc2448025099a 0x94518884f0a06 0x29e053897c82c3))) (q (q (w 0x130405389f908c1 0x25f20b0c88102c2 0x2d6a155c90f0556 0xc1c2d485b7068a) (w 0x16c031848b0556 0x2ec3a3845f1786 0x70c29e84c101ea 0x58425f8483098e)) (q (w 0x213c28185350a2e 0x9406788811462 0xaae2fd830882c3 0x9e2183c12307a5) (w 0x48c58f42798246 0xe6609183988613 0x2f221cac1230729 0x48c1ee43d38246))))))) (q (q (q (q (q (q (w 0x11860918bbc87bb 0x2f42244c1231629 0x48c00744cd8246 0xb6609182d8801f) (w 0x6200ac1230029 0x48c52340198246 0x13a60918bb689cf 0x30822bcc1230fc5)) (q (w 0x48c61c45918246 0x165e0918b5c8b27 0x304a2d2c12318c9 0x48c67c45db8246) (w 0x197e0918c5e8bc7 0x14c2331c1231565 0x48c6aa45318246 0x1afe0918b448cfb))) (q (q (w 0x1f6a091c123124d 0x1ebc5f2883904fa 0x4741e7825305ee 0x207c02682291a0a) (w 0x1f243fb850304b6 0x944508a311156 0x146c2c781a0879f 0x1bec28181610e16)) (q (w 0x2a3445587c90fee 0x22a441788a11146 0x3041f781650dfa 0x1fc00e871501f2) (w 0x2fb40ec4161847a 0xbbc190824503fe 0x9fc4c141a18dc2 0x1c16580898c83b3)))) (q (q (q (w 0x226a0a3c2f7028d 0x51c41a88390342 0x1d5c38a8cd31706 0x213c3a487ab0e9a) (w 0x2e0c16a824a828f 0xd6c103816d037e 0x226c41a857f04ba 0x1c540a382170642)) (q (w 0x1eac00387950eae 0x1054256884f0e92 0x1340f9848d0a7a 0x1e743fb8b990eae) (w 0x5842e585cf0ba2 0x146420980cf00fe 0x28c4012825b0fba 0x1bf445587c91142))) (q (q (w 0x213c00e871501f2 0x14f20a3c503047a 0x140c0a38103079e 0x2284518884f003a) (w 0x173c38a80f90dfa 0x8f403f81610b96 0x2fd444d41479602 0x209419a88050343)) (q (w 0x24460842d5903e 0xb542208415102e 0xd8429e865b042e 0x1407d80bd1636) (w 0x7428180a7028e 0x28c445587f7109e 0x1c5407c86fd1142 0x5842e585cf0ba2))))) (q (q (q (q (w 0xc92048c23d00fe 0x186433f86b1055e 0xa2a053c21f0152 0x14dc143832b055a) (w 0x12b45c181bf014e 0x1e7424684a3082a 0x172c2e785d10ef6 0x225c5cc807f02c2)) (q (w 0x140c12d8771077a 0x2e143a487ab19a6 0x2c6c4508a311102 0x87c00e884f0fee) (w 0x1bf445587c9004a 0x51e11e871501f2 0x121c32c87770151 0x87c58d8b85028e))) (q (q (w 0x1f243fb884f0122 0x22844408a311156 0x8f438a80f90dfa 0x2c6c60280de8123) (w 0x2442ee851a828f 0x1bf44518a8d0a06 0x86411e807f02c2 0x1bf44518a8d0a06)) (q (w 0x1d0c11e807f02c2 0x6841b0409182c2 0xef43ab8217017a 0x264a0b0c805004a) (w 0x7439e81a185f6 0x1dfa0dfc23d0122 0x226c06f866906fa 0x9f40fa87871122)))) (q (q (q (w 0x1eac3d987b50f62 0x14f40208cd30492 0x474002843700be 0x19444d42199462) (w 0x1064409881903ea 0x47400280250432 0x15f402240659462 0x140c0e180650cba)) (q (w 0x8f407c801d00fe 0x228c45d88ab0f92 0x22a441788a11462 0x36aa032c5190dfa) (w 0x2f429e889b08c6 0x7428182cb0176 0x28c445587c9047a 0x86601286fd1142))) (q (q (w 0x2f440981f51135 0x15f410c8b130832 0x7403f8503008a 0x1f2411e80f9109e) (w 0x28c44518a8d1156 0x1bf4454882f1142 0x1e22022c065004a 0x24840fac84f0176)) (q (w 0x28c403f8065008a 0x1bf445080250102 0x116281823d003a 0x14f4020803b19a5) (w 0x4745ee82530077 0x7d4220853c8083 0x219c3d688230082 0x121420a85d710ca)))))) (q (q (q (q (q (w 0x1fc28180450906 0x22ac3e4823d003a 0x9437e88a11462 0x7e41af894e808b) (w 0x262457481d880cb 0x14f4217818d068a 0x20e4056411d81fe 0x30743a6837d1706)) (q (w 0x2ec0c481971ab2 0xe141bb40ad909e 0x63444d8701028a 0x110405e881f066a) (w 0x2b429e842f009a 0x105425584ad023a 0x17542e982a70946 0x14640128081008a))) (q (q (w 0x1fc42785030826 0x22ac3bd87c901f2 0x228451888a31176 0x6fc37e88a9105e) (w 0xea022c23d003a 0x1e143e587b1098e 0x406f80810f02 0x6518884f000a)) (q (w 0x7d429e84c71479 0x412002ca31109e 0x1ef43e68755098e 0x7c01184fd0f72) (w 0x28c442780050006 0x226a001c7050002 0x213c5cc80bd0e2e 0x7c01184fc800b)))) (q (q (q (w 0x36ec3dd81f1000a 0x400185d5137a 0x146c2d185770b3e 0x22843e48a8d008a) (w 0x3e437e88ab1146 0x1fc427801d0a06 0xfc2000c1bf047a 0x40c0e2853d086e)) (q (w 0x213c00e807f0a06 0x22ac3e487f7047a 0x228451888a3151a 0xe37e88a9105e) (w 0x1a0431c84ff0b2d 0x244c4dc88cf0dde 0x122c1a2800580ca 0x7e37d85170a6a))) (q (q (w 0x262c01dc3db17fd 0x1400f8045921e 0x334c02d80630916 0x14d428b80f50642) (w 0x22ac3e4801d0df6 0x7e11e845f0dfa 0xe3c38f82890505 0x338c66982170fa2)) (q (w 0x226c17b801f0a7a 0x7cc24687ab0afa 0x1d5c3a487530e8e 0x228c45d807f0006) (w 0x22ac3e488a11462 0x8f4427801d0dfa 0xd14022401f8a06 0x16c031848b000a))))) (q (q (q (w 0x3d4002c45f1786 0x131c0e1853d0e8e 0x14d428b80d3003e 0x213c00e86fb0a06) (w 0x6fc067823d00fe 0x228451888ab0f92 0x437e88a9105e 0x1c7a00fc0250a32)) (q (w 0xf3412e83570cd2 0x7cc0f88805111a 0x85c51e857d1136 0x2e6405e8b1b06c2) (w 0x30bc29e84c70006 0x7403f8503003e 0x1fdc0df823d109e 0x28c445188bb1156))) (q (q (w 0x146400086fd1142 0x8f400e8705004a 0x24411e801d0342 0x208c02081608007) (w 0x219c43587ad066a 0x9451885d710ca 0xc2418485082a 0x213c00e807f0a06)) (w 0x1fdc45081bf047a 0x437e88ab0f92 0x7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2454429084400841996877822163230741),(1,20106683059411697638445642656881295381),(2,1152672663849472007958564389448242548607069251607061642713654769295390),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,50779349004302458756177961),(29,15503728799),(35,128450951049373550557331463),(37,972895727750643847),(44,59847953106111429574983815),(50,1335398),(63,50779349004306307181355049),(72,9334597494032388759593),(76,1491011),(77,16980385949),(83,7424248373700228114256261640806441),(84,108202919607636518030991401),(85,4204033511105163928547239184302359019463712798),(89,16980386005),(91,1013406682913554568),(95,11364333881070241357844),(96,168800160675830036712926324623715286196244),(98,16980590685),(99,120960709206217),(101,5111771402567281864138860839272596),(102,1040450275608510671),(120,1139544860438995101),(124,415985334364876313903940157481),(134,3456759799952514301659015063176339587286056964),(135,16980123831),(139,465523892145839736004465362548655567052806),(141,118761685704851),(145,9335160492920990572706),(160,2150128559605231334346751075393563),(161,10404369016175280226331),(163,421999322016010305014080302859259090272277),(167,1126020867819806867),(171,14027448510),(172,1013430876397641885),(175,139104731586735),(178,168800160675830036712926324623715286196255),(179,120959164973120),(180,11363433064927097757716),(184,837758051981418645),(185,972894631594893460),(195,15089733919010300411908),(198,59849060059348248283381824),(200,2535556242401824443232662807896093),(202,12839492374438441771036),(206,626464158030469690692681564212),(208,138546787123252),(210,16980582601),(211,57430433512784046031290513),(223,36573843403006862437122089),(226,2096699365682465132437167344144998161239391991934338015239),(227,4295409716),(235,106115489849489),(240,99135754523020228232028167),(241,123709823361169),(246,27112816739),(247,139101979811997),(258,1315075283132653572),(259,1315079681447600132),(265,810742502202318980),(272,2150190453584585897409895756611588),(275,10847144907794660253702),(276,2150158273491421285300415744196626),(278,127006882062505),(280,9076843046387410460847),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(285,1035927981531652230),(287,36573843403011260483780628),(296,118761685827743),(301,4382561986972760721196805858379533469094133764),(303,9335160485769735045172),(304,16980189380),(305,465523892145832307759323987083322233970709),(306,1769972931565568044),(310,7342524804698291224711),(312,864795044384989340),(313,16980435119),(315,1139540463667921060),(316,102266259734690),(319,15101141152),(323,1044819714951554060028136349620095256486009498040995073906169627066372),(325,221518342828355277054247029325927264733150741308424196),(329,9003029029250066129060),(334,1013398437313626140),(336,1130537662728175812),(337,17176161203670754364925274384673899612115186154468928288604164),(338,1112523264218693828),(340,262471398990104467994314973190),(341,134156258173124),(344,9335047902374241239068),(345,1062977069368598727),(348,118211795869897),(351,1139542110049312935),(354,855780147206545558),(356,14905446628855839596585),(359,1387177408666705956),(364,869296994543485073),(385,8302007727800557535380),(387,106115691282594),(388,1139514621251829917),(393,127557242003632),(399,864743909845631004),(406,2109625640725028670359478737354774),(412,139104597156028),(419,1878051627853299780),(428,1062178850868946647605405974547),(431,1892518),(432,1396163717401862163),(433,126035017979635242799349786),(438,118211795779765),(439,1121517267924459668),(446,14020088505352482938909),(450,16778797239),(457,13208337187768711503919),(458,869298643609600157),(460,851279847053607069),(463,136905708339413),(469,16980025517),(470,105557411676212),(478,556753465871342752221904209435695251767302),(481,1531362967231807508),(484,98967187406900),(485,1531362967231807556),(487,1270531097783416881660135182073568960751846482679921183761344340598802),(488,9335119953376042066052),(489,127005137059999),(494,105015642783906),(501,1391662868097286164),(502,14295834771),(503,3407751859117066804034576008618025),(504,139883456399158823654544471481173276227535529768110522004404510724),(507,73753182904654541010337960),(510,1531332181376016404),(512,80273342496835),(514,1139529467276443805),(516,127008023060627),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(525,1459212463857246212),(527,70125667467949770584162437),(530,15101141125),(534,954875284611965060),(543,12027664488512367419398),(546,9076843046387410657481),(552,118761685901447),(554,1035945575865450695),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(560,1139516821281816738),(572,65289669037080275546341511),(575,8560262142083443769477),(580,1139514621721690274),(582,15053020595190753755202),(584,923326993851793540),(585,1013428676904665257),(586,932334193106534532),(588,2150190453584401461496005454520324),(589,986377388634980484),(590,89464348038150891925479432),(591,119860593524899),(594,56079388409895),(608,108210298305266001851637801),(614,1107981177388810399),(627,1139528915372753055),(628,1108016363170308258),(650,1013416029701980302),(654,1967626492090101650069814245589012),(661,990910679573102740),(664,981897982156251301),(665,11437373172956055117855),(673,118761685827734),(675,9076770979996205637767),(676,14430052487),(679,16980336853),(685,9003002018649834406021),(692,119311306784854),(700,9335178503470605254818),(701,1531276106215890964),(704,129661795582611912733114394),(708,129757943226576),(709,11363757328498918924308),(712,135252883636386),(713,106115355779234),(722,127006546469026),(749,65894390187793823386845316),(753,76473782561661418252648610),(764,123709353959560),(766,2695489),(768,1099008067021627556),(771,129757942939812),(774,8302030241949530955840),(782,954875284611965093),(783,2040039),(784,16711868629),(787,589329584920792348176835461254),(789,1071984270166769830),(806,1013428677710028960),(807,16980082875),(813,227056332455986),(815,1139541559890772130),(816,119989023840511190087385094),(817,544742584684935975686997459092),(818,119989097627488584571437060),(820,200118431744044),(830,477901076598071986981486837893),(831,201218077605934),(843,124824616379946375282081811),(846,1121517267924459677),(858,1878068121400131634),(863,1040433780048076967),(876,26296534901074886576562205),(877,16712122584),(885,2040024),(898,7181172788),(900,6896229739833882389283882276012036),(908,11363577185613537157125),(917,139104060407996),(919,118761685926086),(923,1949886),(924,8486322015906839584791),(931,22972247214609227875139588),(932,1751936540138848260),(933,1769950938648330244),(934,1787965337157812228),(935,1121526065158439108),(936,9335169511116435325048),(937,1823994134176776196),(939,1842008532686258180),(941,2287643992258964013076),(942,31133308234815862091358230),(943,3514653),(944,3547445),(945,1860016886029533206),(946,1751958533056086060),(949,120958359666740),(954,3318031),(957,3547409),(961,3252501),(964,19949268407121976427069444),(965,127007083511974),(967,4295393320),(971,3350811),(972,130855844028592),(973,262470492037476332793191841836),(974,3547421),(975,3514655),(986,3350821),(993,3449129),(994,3481897),(995,257515709381291302889053274120),(996,3547433),(997,14352044320389790793794),(999,1783483730447679532),(1000,1819512527466643500),(1002,2515281263158786803703400460992540),(1004,1040444227354894498),(1008,1139547609687818408),(1011,711649014467035166),(1014,3456759802610970310560007358970267057571020804),(1015,62870636653085369849487502),(1019,3547447),(1020,123314344747336099095494722),(1021,168797668211071234015058216751266124759044),(1023,3350845),(1025,8302030215556687446044),(1027,99135754595085519656919108),(1031,3547457),(1038,144294679154210597108698960016868626284550),(1045,3449161),(1046,3481929),(1047,3514697),(1050,1837536825943212090),(1051,14610298737421724516418),(1053,1035937876733272169),(1054,80273342496875),(1058,1139544861311533220),(1059,257517220870620737397615394824),(1061,3514709),(1063,67),(1066,9335065929974206242976),(1068,756685010740740136),(1070,900800198816596040),(1076,954843394345042004),(1080,3514721),(1081,864771401797632064),(1083,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1087,1008886589873487968),(1088,3383655),(1090,3481959),(1098,810728206269186100),(1100,657604719426961424),(1101,1860053722890649650),(1103,5132068673496697549942326563209236),(1107,137454927274174),(1110,1134992872366907445),(1111,972894631460675720),(1113,1117012568181407864),(1114,11437373174605322534943),(1115,76472675594872015193186460),(1117,3416445),(1118,130857454805197),(1119,12581242475300793319484),(1120,9335178535360200933549),(1123,1139538264241643693),(1124,8302007721203017785480),(1128,123709555384477),(1129,8486403092793753395252),(1135,12617996332616565317651),(1145,1108005919353659542),(1146,129757875667113),(1156,7969898756287098962068),(1162,1099008067021463748),(1163,83021986971678),(1173,139101979844796),(1175,15237433991081509568534),(1177,8302025743848065728657),(1179,9335160492370966266014),(1181,122407650373614628820762655),(1182,16712007893),(1184,995412079304810661),(1186,604186074354930022499361554629),(1188,16980041887),(1190,886458763938104537795170590758),(1192,886458763716739078921877053478),(1194,123709823844559),(1195,9335151503865019818162),(1197,15101255825),(1202,7563957791726800871560),(1203,26296424243129542303277076),(1216,26296534923593984560586772),(1227,824256599485046934),(1228,1040435979339767970),(1239,9003002017000365129797),(1249,2072669),(1250,262468981064678267941168398340),(1251,8560239617486827618436),(1252,15384967400829514850324),(1254,16980558014),(1256,9224218816401206665373),(1258,9187469459386929922181),(1259,120960574890165),(1260,138550612820022),(1261,1139531116677685405),(1263,1116972980930379896),(1265,4464580466589988864008),(1276,2072807),(1299,12618036868861838114889),(1300,12618036870511105556559),(1301,9335169515514951041052),(1303,124825428261900238379884582),(1304,3383639),(1305,3383607),(1306,9224443999131689926814),(1307,1949907),(1310,262472306053458110236139733022),(1311,139104060408021),(1312,12544348973408069525524),(1313,118761685926038),(1314,118761685926047),(1317,12617964806318856790047),(1318,1013428127551529110),(1319,126456656355462),(1320,8053588008),(1321,130304208502836),(1322,130306355986516),(1323,1139546511787262172),(1324,12147228712),(1325,119305065365576),(1326,136903761068104),(1327,119305065463880),(1328,139104597278908),(1329,1013430876733325493),(1330,28413151353713249686683668),(1331,11400380605617169367072),(1333,12618036865013211799574),(1334,990897479459962944),(1335,123709823844553),(1336,869282149592907918),(1337,977373484559269928),(1338,139102986404021),(1340,139104932921560),(1341,1531277205727518788),(1342,8053489704),(1343,70126220906298579530875015),(1344,64987179143083960426365063),(1346,2941271),(1347,16510787822),(1348,120410953269398),(1349,16779108542),(1350,3416405),(1351,12581116359116990316576),(1352,8560262144832222838920),(1353,1139544861714432196),(1354,977386677893398592),(1355,9003074081740625051817),(1356,105557411676200),(1357,4295409704),(1358,74357498236005668642955430),(1359,16980590653),(1360,129757942939685),(1361,1866192158128120523177374324523020),(1362,977386678698704960),(1363,139104597409980),(1364,869283249371987996),(1365,8301940144115641647249),(1366,977380083239551028),(1367,85766202261532),(1370,123709823721632),(1371,977366887489404956),(1372,1387138925356941332),(1373,136905640345652),(1374,1116974629257904180),(1375,16980345020),(1377,131404123177122),(1378,626473226745202418460998893730),(1379,7933005284632488460420),(1380,129757942775983),(1381,1139548159443902652),(1383,3088693),(1385,1139548159443640477),(1386,6198817625339981004823),(1387,3624304680),(1388,85765531172892),(1389,3416373),(1390,7181090856),(1391,139101979771037),(1392,2793781),(1393,1535756613347213332),(1394,25692699239112873404039188),(1395,119305065381960),(1396,810736450055700532),(1397,963858837386477632),(1398,88521222914112),(1399,88521222914078),(1400,1697907642758479892),(1401,1139534415280119968),(1402,16712106199),(1403,139104194724016),(1404,16980304062),(1405,123709555343519),(1406,139102181204144),(1409,1121530463204991192),(1410,136903425425460),(1411,10957658747848140128288),(1412,1044959372659728548),(1413,1387154318989631508),(1414,10921215642752396894246),(1415,16980558062),(1416,108202698242201285109932073),(1419,1387141674270367780),(1420,99135754595085519187116040),(1421,1396163716931960851),(1422,1396149973036736550),(1424,3514711),(1425,2810167),(1426,26297162157928486757777430),(1428,42041825443638678169279933591151755396),(1429,12544222866021097578525),(1430,129757943029936),(1431,1540282755446382662),(1432,8781695134059420057773),(1433,1400671166997774358),(1434,130857454665901),(1435,100067437764742),(1436,138000387637410),(1437,1544764912113598486),(1438,1071984268556165296),(1439,13909259409475521249300),(1440,7010605009111549714582),(1441,15975348768584749072392),(1443,990912328638914717),(1444,1139544861714432164),(1445,15827774833589406449732),(1446,1139538264241578148),(1447,12544222866021097775172),(1449,1531332181376016466),(1450,11437373174605322436639),(1451,139104731644094),(1452,1396146124611698710),(1453,981897982156210240),(1455,206716306792489),(1456,1121531563521933513),(1457,11437274089915827929119),(1458,1108004270019092630),(1459,9298023808193998979227),(1460,135255903658143),(1461,7084252354570109820981),(1462,9002984003701568995476),(1463,130857454641328),(1464,124825649627337670324174870),(1465,12544348967910376710164),(1466,62870636662092569238446216),(1467,12544348966810663952413),(1468,123708548628676),(1469,1108005919353659590),(1472,3468402264857574031380),(1474,886468435123296013547863326727),(1475,8560302678878136598664),(1476,1535775307192647702),(1477,31133234447846165530722324),(1478,123709555335328),(1479,1121524414547656776),(1480,1062977069301235887),(1481,1576312652513779742),(1482,1697908742404227094),(1483,127008694149296),(1484,19949194611137382822494212),(1485,75564874335441879278280861),(1486,1108009217821417622),(1487,66497856896837421320347796),(1488,1035937873579024425),(1489,8560262140434176311432),(1490,130857723289776),(1491,841874186793267153695102640210),(1492,972894631594852533),(1494,9335047906772287815708),(1495,972895730502197383),(1496,1071984270166999206),(1497,127008023036070),(1498,99135754491495030840434705),(1501,139104999710877),(1504,1108016365787996358),(1505,846850122625723134857041223688),(1507,135252682309794),(1509,9297978755151536250903),(1510,1130537662727880868),(1511,1139540462862368932),(1513,11437229051169969717255),(1514,869298093987987615),(1515,137454927143102),(1516,15827774829740914409480),(1517,139104597016749),(1519,869298093987979421),(1521,886458763716739087169086742566),(1523,11437229051170506792998),(1525,13208337187768711176199),(1527,108202698242201286787850313),(1528,139102650818719),(1529,1396220891536703526),(1531,127558852673712),(1533,13909268417774421852182),(1535,1892542),(1536,127008761372873),(1537,108312969494662),(1538,10920940888539839766533),(1539,139103792021700),(1540,138551350992993),(1541,9298285048309339881502),(1542,609136020532996765652872659078),(1543,16980558031),(1546,9076667383457659478173),(1547,981902380337037398),(1549,1108003720128938134),(1551,9335169515514481582200),(1553,9335183041156771053688),(1554,127007351972016),(1555,4464580491881843695638),(1556,1117012568382709880),(1557,7932955736241568268438),(1558,138003206561927),(1559,215421516141055859897210675204),(1560,123708816752797),(1561,2941239),(1562,2109531549725444853037173026586632),(1563,1139534415213011140),(1566,8523368657781697724548),(1567,16980287693),(1568,7674633752569565028492),(1569,137455463686303),(1570,136905574121688),(1571,51177164312283063796289460847652298758),(1572,118761685950647),(1573,4706088535477877643381044008779910),(1574,11437445232199360462895),(1575,11437445226701466550279),(1577,1121527164670107874),(1578,1076486768202145926),(1579,15089819494550180372486),(1580,136903760986196),(1581,1013428677307343008),(1582,9187451443338951557268),(1584,16980590812),(1585,16980345051),(1587,127557309145264),(1588,1108004270019068087),(1589,139102986404013),(1590,7785431311700773118084),(1591,1108004270018576531),(1592,2040009),(1593,16980541628),(1594,16980123829),(1596,1116979029250982008),(1597,1116985074954018856),(1598,135805256892580),(1599,136905037242564),(1600,1134999471584190504),(1601,123709555286176),(1602,1071986467646464175),(1603,130857722839121),(1604,12618036868861838041110),(1605,14905428604010761609222),(1606,1387199398966370354),(1607,9003002018649834405957),(1608,981901280825409620),(1609,15200585535083281694728),(1610,1062977070509400240),(1611,138549807513654),(1613,3088695),(1614,1121531563521802441),(1615,1387141674270367764),(1616,16712007896),(1617,123709823844545),(1618,123709823844509),(1619,954849442665644116),(1620,2941237),(1621,136905708437705),(1623,1071984270166999238),(1625,887308094182588581),(1626,1535760461839351828),(1627,29319587441475446460792861),(1628,1556655),(1629,1581231),(1631,1044962122311262409),(1632,9335178535360133603501),(1633,2150158272886700134584118252052486),(1634,123709823819969),(1635,2072764),(1636,16980123821),(1637,25692699239116721896177684),(1638,19948899517284195091136516),(1639,123709823836361),(1640,120960977617050),(1641,732948758678933967724783665156),(1642,2048231),(1643,123709823385745),(1644,16980582638),(1645,123709823844557),(1646,123709555343553),(1648,14430150815),(1650,1008926177124515936),(1651,1108005919353659527),(1652,539799589239986660098893299854),(1653,2072796),(1654,1728702),(1655,16980590780),(1656,11363577188362316300317),(1657,1695934),(1659,262470492037476332790507159556),(1661,1108004270019068039),(1662,120411020517574),(1663,123709488152759),(1664,122105418783589787157012521),(1665,1135012671898681519),(1666,13909236889828251287559),(1667,8523368657784919343254),(1668,136905573990601),(1669,1067452079008948356),(1671,15975272215088604815391),(1672,1072180899670766655730818007062),(1674,1400671166997897238),(1675,28412966877252667945951263),(1676,1139547610493419735),(1677,76472380410940788137238660),(1678,1121530463204942039),(1679,604184865207686419244234604676),(1680,1013430876934234269),(1681,139102516682909),(1682,113945317250806005604073494),(1683,9003074085040837599413),(1684,76473782561670217097560245),(1685,2072637),(1686,20871848040),(1687,130857722839209),(1688,4464580470438883541014),(1689,15101264017),(1691,118211795820692),(1692,139104194715838),(1693,16980435134),(1694,15101141151),(1695,1556591),(1696,1067469673342738564),(1697,9076870059187202670742),(1698,27918278760),(1699,1108003719927611415),(1700,206716307038249),(1701,117112082866324),(1702,869298092913451057),(1703,1139538264174698672),(1704,626471413061271037147977580700),(1705,6247145584145743035067464222392326),(1707,245138425051357206955090681877),(1709,119687567288493311217205314),(1710,1067476821242126496),(1711,11363577191111095369757),(1712,17614096571487847391846150224063021060),(1714,990909029500354708),(1715,120960574890117),(1717,1072180899449401205105204060198),(1719,15237474523479968129046),(1720,8265123243004034785401),(1724,2109625640725028670359478737354783),(1725,11437445230550093045801),(1727,1035941177416278159),(1728,1099008066618687525),(1730,1643872141999194156),(1731,3991977687542609296293890848450006720660520964),(1732,2150098845719447346883892655210500),(1733,17613609726801645310645872814238875652),(1736,15089756444154457636868),(1738,1135006070264832052),(1745,123158255108150),(1746,138551418126390),(1747,9298064316948259307644),(1751,130857454854342),(1752,1892550),(1754,1013430876934635713),(1755,105015642783808),(1757,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2606819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2200fca8b1371 0x1c0400f8041868a 0xd8444d82150772 0xa8c0f680bd1636) (w 0x1f243fb884f1276 0x94454882f1156 0xc11e807f003a 0x437e88a11462)) (q (w 0xd140c6401f8a06 0x10bc382801f082a 0x28c400181010a7a 0x140c00086fd1142) (w 0x8f400e81bf0826 0x2c6c10a83c8803f 0x14f438283cf003e 0xc08085d50ba6))) (q (q (w 0x213c00e807f0a06 0x28c445587f7047a 0xe00086fd1142 0x213c51e859f0341) (w 0x8f400e807f0aee 0xc28d81bf0122 0x140c37e88a3151a 0x4e42388628803f)) (q (w 0x17ec377863d0bda 0x26e44d88aa503aa 0x85402089b71226 0x742d18c2f180a) (w 0x1f240df80cf109e 0x2a3428d858f1156 0x130c00184651146 0x14f407a88a9105e)))) (q (q (q (w 0x8f403f801f098e 0x437e88a11462 0x7c24180ab0a06 0x163c0df8091109e) (w 0x2a34001851b0aee 0x1fc28186fd1146 0xd7c4dc401f847a 0x1e0c25281468083)) (q (w 0x17540b285a31b76 0x6fc427801d003e 0x146c45587c90fee 0x1bf44518a8d0006) (w 0x8f403f85030002 0x611e801d0e0a 0xe11e801d038d 0x131c21a83f10bad))) (q (q (w 0x96c43281bf0982 0x2e642d1851b00fe 0x7442787c9180a 0x28c44408b85047a) (w 0x410f8b1b1142 0x2a3400188ab0fee 0x7e28186fd1146 0x62c0cd82870515)) (q (w 0x29ac29e84a3095a 0x140c08082a30656 0x20bc3bd879d00fe 0x1f246028b991152) (w 0x2e1411e801d109e 0x2c6c4508a311102 0x1bf445587f7043e 0x2e642d1851b003e))))) (q (q (q (q (w 0x87c58d8b85180a 0x213c00e85030006 0x1f243fb8001047a 0x28c44518a8d1156) (w 0x1c1437e88a11102 0x740d0823d003a 0x3512000c091047a 0x741d6401f951a)) (q (w 0x145c0024045847a 0x22a441786fb0a6a 0x25f45b988f101d2 0x220426580a9003a) (w 0x28f4263853d01ea 0x16642cf857b1376 0x44518a8d0a3e 0x1fc42780911382))) (q (q (w 0x1bf44508a31047a 0x17ca002c0450a06 0x144d88aa509e2 0x3d4331814d16b6) (w 0x28f425f84c70a7a 0x26ec49a884f1226 0x1fc2bd88a11462 0x3a44db859f0b1e)) (q (w 0x23c4576801d12fa 0x2a3428f859916e6 0x428186fd1146 0x1611e80911382) (w 0xef410a821f0081 0x1fdc00285d5091a 0x270428f859f038a 0x20bc29089bb0122)))) (q (q (q (w 0x228c546857b1152 0x1f244508a310002 0x7402286fd1156 0x140c11e884f00fe) (w 0xd640c98360800b 0xd14002404185f2 0x1360078894808b 0x13dc049814d0292)) (q (w 0x3d446585150356 0x2f0c1ed853d00c6 0x28f448784bf098e 0x28c403f884f0a06) (w 0x1bf4454882f1142 0x8f400e898d1312 0x20402082a28103 0x17bc2b68983082e))) (q (q (w 0x263457488ed0be2 0x163c2cf80451312 0x147c290857b16e6 0x1f245468a31105e) (w 0x228c45088a90fee 0x1cf400186fd1156 0x1fc427801d0a06 0xe0028001047a)) (q (w 0xc07c823f0181 0x8f400e807f0a06 0xefc3e840018002 0x1639f80008007) (w 0x7631e8681195d 0xfa40028c0907dd 0x611e80910002 0x21ea002c33d10f5)))))) (q (q (q (q (q (w 0x21da020c00f0032 0x5443e40458032 0x1bf203fc00f0032 0xbc4682408195e2) (w 0x131c26184648123 0x2ae0488c568127 0x1bbc34086451781 0x1dc32a8b86815b)) (q (w 0x6400a804c817b 0x3060008a58809b 0x2f5434a86990c05 0x1adc3618689072a) (w 0x34e1ed8c150e6e 0x98c4b7827f12d1 0x213c069890d0ba2 0x23ac0ee84131252))) (q (q (w 0x146c060895f01b6 0x22845468a310a3e 0x428186fd1146 0x82433786068183) (w 0x343c45540d38c96 0x34009800481bf 0xd3406040f9802e 0x15f45f78a3c8183)) (q (w 0xa2438f41058d56 0xdc208ec30d1aa6 0x13340a583df0d8e 0x1f3c14f82791672) (w 0x4741b9837b0716 0x244c1e989b9020a 0xc7c3a68263082a 0x354178809111e2)))) (q (q (q (w 0x34c3c78a9b01b6 0x220428d8413004a 0x1d8454688bb1462 0x140c45588a31142) (w 0x24d40008963135a 0x1bf40608c091382 0x2162040c5030102 0x2aa2082c00f0032)) (q (w 0x310c266411d83a6 0x51e1f28cb8828b 0xf9413c41618912 0x105413089b082cb) (w 0x146c62b8413091a 0x228c0488a8d0a3e 0x172c3c78a9b0dfa 0x20400085030b9e))) (q (q (w 0x1c920c4c0c1135a 0x2d1c35b8b5b0966 0xf9467689cd02ae 0x35bc4dc418b8e16) (w 0x1bf408086ef1142 0x62c4898995126e 0x2afc552839d0612 0xac457685f10bde)) (q (w 0x2a3428f80db11e2 0x1e3c19f86fd1146 0x258c49a8189136e 0x428180810182) (w 0xbfc561873a8103 0x140c05540c18d9a 0x6263a180808157 0x2d541b08d910a79))))) (q (q (q (q (w 0x28f424683c10202 0x3c00a80448317 0x1cfc1a48978808b 0x24220c6c0810002) (w 0x184c11341938ada 0x6ac1ef83b2832f 0x3d42d5814d02fe 0x207425f853d008a)) (q (w 0x284c1f485030316 0x264c17888b5124a 0xf7c4ae827882ff 0x114343873707ca) (w 0x27c4069817f0aea 0x24945c98c3104fe 0x241c43588b503be 0x354055809105e2))) (q (q (w 0x26ac4c98a1301b6 0x104c012873f12f2 0x28c428f851b019e 0x228c45087f7151a) (w 0x2640c686fd1156 0x62404080010a06 0x5fe39f8080804b 0x25e20c6c56d0925)) (q (w 0x9418e817f192e 0x1a2424440258002 0x192c335860682ff 0x6fe21b853c8343) (w 0x2b5a05ec56d0179 0x71618281c38002 0x1cda0e3c3e50589 0xf9456a41d987ca)))) (q (q (q (w 0x1a244b8873714d6 0x984244896913f2 0xd24494870b19de 0x2a34518851b0826) (w 0x71437e88a31142 0x71601280010a06 0x268406d809b11dd 0x228c546851f12f6)) (q (w 0x9428181c50dfa 0x192c30141ed8312 0x1c5412f8a530d86 0x40c0df41f18dba) (w 0x40f8895e83e7 0x2a3428d8413004a 0x140c0e286fd1146 0xa7447e41f18312))) (q (q (w 0x26c47541f595de 0x89e000896f0433 0x192c06982a50289 0x252c36e870b0cd6) (w 0xdcc646423f923a 0x36c1138cef0342 0x6240f681f105e2 0x22ac3b080250e16)) (q (w 0x2a3428f851b0826 0x62628186fd1146 0x97a0f6c309157d 0x2b620f8c6f30e2a) (w 0x9844f4422783be 0xc740fa8263044e 0x94e20980db109e 0x2b7c39585af19c9))))))) (q (q (q (q (q (q (w 0xf7434383090ce6 0x96e1f0894b11fa 0x97638a880319d5 0x98c13f8bad19d5) (w 0x36c129825b04ba 0x2a34518851f0a36 0x7c437e88a31142 0x140c4a48b0f139a)) (q (w 0x1d0c42786f30002 0x20401281c50312 0x2060b08a74804b 0x920c4c5dd0049) (w 0x43c741c59386 0x94e1a4896e83e3 0x26da12ec73f03e1 0x412942638e7e))) (q (q (w 0x4675897884a7 0x241a141c0250b1e 0xd24141428799d6 0x1cfc489428384ba) (w 0xa2e39f88728513 0xa0c01285dd1311 0x234c217818c853b 0x22845188cd50a7a)) (q (w 0x75448781010dfa 0xa8e000895f0a06 0x243a152c34d12f9 0x29ac52580f5038e) (w 0x140c139898b11a6 0x105c29042a79306 0x7cc2bb818b0552 0x6720c5c5a10a06)))) (q (q (q (w 0x23b40c580930826 0x22ac3fb83e912fe 0x22a441788a3151a 0xa9437e88a11462) (w 0x260c000895f0bb2 0x1c2c15185ef0ada 0x942c7825d1326 0xa9c0f68283053a)) (q (w 0x15b437e88a11462 0x1c2c14e82a30bde 0x942c7825d1326 0x257a0c5c283125a) (w 0x62c4bd8001067e 0xf840f6418b8506 0x25ba0cec70b0e6a 0x942cc8001069a))) (q (q (w 0x7ce012859904c6 0x97616b82df04f1 0xd62141c65504b2 0x9c3a683610286) (w 0xbc405583110a42 0x1fdc45485030122 0x228c54688ab0ec2 0x72448941438f2e)) (q (w 0xd34478411d823a 0x6240e28a12853b 0x315c290418983e6 0x28f42eb84a910d6) (w 0x50c42f41c58aee 0x15dc0e2819510c6 0x228c54685030122 0x6563d582048287))))) (q (q (q (q (w 0x7ce0f581df11e1 0xa1a102c0011535 0x1cfc10242878e7e 0x119401e81c48547) (w 0x228c546809308da 0x26aa01ec8a9105e 0x24e01282a31386 0x6fa0e2c56d1265)) (q (w 0x105c0c340ff81fe 0x3fc08b8521061e 0x213c2ea848d0a06 0x24a40ce897881ff) (w 0x24c151833f0de6 0xa1c012858f0002 0x24e012858f040a 0x3fc4b4856d14dd))) (q (q (w 0x1d841c08001121a 0x28c44518a8d1156 0x25844a486fd1142 0x26aa07fc00112f2) (w 0x81407f833f19d6 0x163c04985a30b42 0x6240c580250aee 0x146438e830e8127)) (q (w 0x3fe4558761007a 0xca453583c71915 0x3fc08085331276 0x17c42b684dd12d2) (w 0x17642c780010bde 0x1fdc17885030122 0x1bf44508a311156 0xc7404c81f30b3e)))) (q (q (q (w 0x624012818b0126 0x1484013874681ff 0x117c0c980cf1572 0x22ac3b0831d0132) (w 0x45e37e88a3151a 0x6520c3c34d1361 0x311c55c87490716 0x1d8401e8519082e)) (q (w 0x28f426186fd1156 0x167c2bb831d0132 0x3d407d8117030e 0x451e84c70a7a) (w 0x140c04885d90aee 0x167c37e88a11462 0x24c18e809903e6 0x3fc0c480250316))) (q (q (w 0x1c74055830e807b 0xbc42bb85d5091a 0x22ac3b0831d0132 0xf207fc59f0dfa) (w 0x24c01280ff0e7e 0x65c44d403d8316 0x2ac3a588350f72 0x12a429080dd01aa)) (q (w 0xca429e83c7078a 0x175408085330faa 0x15dc000803d0286 0x2440c485d9004a) (w 0xc7404c82f10a06 0x228c54688ab0fee 0x24c37e88a11462 0xd64666403d8316)))))) (q (q (q (q (q (w 0x148401381630712 0xf406d8ab9061e 0x228c4548761151a 0x24417880991156) (w 0x62c049831d0dfa 0x9601280010a06 0x2d6a01ec4d50e61 0x2eec47540938b5e)) (q (w 0x1c2c52c895f1656 0x258c281873d12f2 0x437e88a3151a 0x3fe01387088157) (w 0x198a08bc34d0155 0x13cc5ad85af029a 0x1dc32a847b09d6 0x95c0d04143926a))) (q (q (w 0x4740a185730272 0x33c20988f1085e 0x147c28d8b2b0a72 0x228c4508a8d1462) (w 0x404489878f0dfa 0x145c6048c2701ea 0x437d85030a6a 0x2ac01282050bb2)) (q (w 0x16640b340ab822e 0x1d0c08b80ab0b1e 0x45e0a486628157 0x7540e3848918e5) (w 0x24a44bc890d0dc2 0x3d40e181010692 0x1cfc0008253184e 0x50e01280ab03e2)))) (q (q (q (w 0x1bcc0a4c25f1325 0x1bbc0a4416392f6 0x754067819311a6 0x28c4487851f0a72) (w 0x228407a8101151a 0x58c37e8c271146 0x140c0a1895f1312 0x2ac0f8873f0002)) (q (w 0x50c3b54163804a 0x7c439f81630b1e 0x25bc1a689b68287 0x8a438441638002) (w 0xcfc4d04189804e 0xc420c5c00112de 0x62a07fc52101fe 0x104c11f418b8156))) (q (q (w 0xf2c509800112de 0x284c4518a8d0a06 0x1cfc0c581010dfa 0x2ac0128163184e) (w 0x62e1168a1a82c7 0x6562dd81c703d9 0x2840c285b90029 0xffc13c82d90522)) (q (w 0x13641ca814b029a 0x14540e381ab0e6e 0x258c48688eb07b6 0x1c0c35a41979252) (w 0x36ec28d82291aae 0x65c0c981870862 0x3d40808a310a72 0x309c45188a10e9a))))) (q (q (q (q (w 0x81417886fd0122 0x213c01280010a06 0x7cc06e80d5019e 0x7c0b1814301b6) (w 0xac413981ec803f 0xd3449a89c11372 0x64c0c38435053a 0x40451881970a72)) (q (w 0x1bf461388a101ea 0x36c0f9801f1536 0x940008503019e 0x7e0b181430156) (w 0x148401382851999 0x1d845468ab9061e 0x309c45588a301f6 0x81417886fd0122))) (q (q (w 0x940008503003e 0x25e200fc84f0286 0x8ac18440918432 0x18fc2fd8a610c52) (w 0x61e37785bb0dba 0x266c21a81979346 0x10bc49889ab11de 0x89c0c9833f01b6)) (q (w 0x1cfc07a80010122 0x23aa048c0db019e 0x24a44bc890d032a 0x10d40568a1a833b) (w 0x3d40c9842f13e2 0x71c49f81ec815b 0x247a0dfc5bb1232 0x253a0c3c195030e)))) (q (q (q (w 0x6fc21a818719aa 0x64c21780ad0e16 0x3d4000873f033a 0x24408081f5019e) (w 0x1bf44508a310a72 0x7c61381630a06 0x2ac0a180db004a 0x10d466a88fe815b)) (q (w 0x2b448388f70e16 0x4040fa819d0326 0x406780db0122 0x28c429c873f01ea) (w 0x309c28186fd1142 0x50c0b1801f004a 0x2fc48340918156 0x147c2c788ab0ec2))) (q (q (w 0x2a3428185210826 0x2ae0ef86fd1146 0x165417a81890629 0x213c0558d5f0702) (w 0x1cfc02188ab0ec2 0x2a3428185210a3e 0x412055c6fd1146 0x2441e140ad802a)) (q (w 0x44bc88a3151a 0x7c28186fd0e7e 0x10600a8040820b 0x61e55a833f1335) (w 0x626281851f0b1e 0x65a0c5c18b1355 0x62c19f88ef1262 0x6262178189086a)))))))) (q (q (q (q (q (q (q (w 0x165417a8229030d 0x2ac08281891abe 0x1cfc4558761109e 0x309c4508a310a72) (w 0x147c2c78163004a 0x2a3428180910a42 0x50c00f86fd1146 0x9c1bf8ccc8157)) (q (w 0xbc407d8ab9061e 0x10c04885210156 0x1d845468a310a72 0x309c45588a31142) (w 0x50c427801f0dfa 0x7e01280010a06 0x3582012c109022d 0x5c0124091882e))) (q (q (w 0x2ae27685f0804b 0x192c33586dd0541 0xd244b9410598c2 0x42600f898d0002) (w 0x228208bc0f5132d 0x50e17886fd0cb6 0x2ddc2d1838d117d 0x4240a18adc82c7)) (q (w 0x62818001003e 0x2d3200fca8514d5 0x1a1431241098412 0x61e2d588b28287) (w 0x62613c8b3913a1 0x17d20c5cb351671 0x2b4c482419389fe 0x18120cac58f0b36)))) (q (q (q (w 0x2d4a0cbc66b0c96 0x1d346ad419d951a 0x18140198d40837f 0x15413640338c12) (w 0x7b60a688b28387 0x61a0f8cb890a35 0x107430341878b72 0x1afc0a142058cda)) (q (w 0x111c00a421984f2 0x16a42db804c844f 0x2cac5708d5e8453 0xf0468b422b85e2) (w 0x19a211fc5d1045b 0xf7c5a042539b0a 0x97e27688b284af 0x1a1c136c66f0d49))) (q (q (w 0x2cac2728a8e850f 0x7740f3890511c2 0x8f452842918362 0xa8e27a85f4853b) (w 0xfca152c4f30d51 0xbc445a42a78772 0x292c59188b48553 0x10f421d8cf6855b)) (q (w 0x2b6c54680fe855f 0x174468a88b481ff 0x9c3fd42b18202 0xc44290851f0a7a) (w 0x2b6c5468b211abe 0x140c19387f10fea 0x7b40d542c585e2 0x16a42db88b283db))))) (q (q (q (q (w 0x316c2d488b28597 0x27bc52f88550bde 0x89421e8b2485ab 0xe1dd800285b3) (w 0xb162e983c10589 0x16ec17cc30914c1 0x318427a8c2285f7 0x75416a42ff8156)) (q (w 0x1b240cb42d59422 0x972190c6dd18c2 0xbfc63086a90e1e 0xbfe4ac864b0cd6) (w 0xcd606d83eb1abd 0xd662c785bb120a 0x9e217fc1d505fe 0x71c12b830917b6))) (q (q (w 0x9745c8435b8dba 0x2cb21b0c39d0612 0x19ac1b0864f04ba 0x17042d788b30c96) (w 0x13b427a853086e3 0xc8445b81050e1a 0xa84392432198c2 0xa8636e8677083a)) (q (w 0xdde2e889491245 0x2fa1c7c56f0be5 0x148428f84130b1e 0x16a42db8040817f) (w 0xf0e1848728877b 0x24a14ec6fb0539 0x7dc0cb40938b82 0xf36004842c8797)))) (q (q (q (w 0xb621e7cb3b0a75 0x2b8c28f42d98206 0x1fac4258b2a87df 0x87421b8b2487e3) (w 0x10c62728bb48833 0x10ee66483071399 0x1cd421eccc9060d 0x111e34c84e88883)) (q (w 0x23c404986e9181d 0x1c2c36a872901b6 0x244c08e835a88db 0x87c59280f50202) (w 0xbc40af89b9086a 0x26c43748341132a 0x140c14e8963034a 0x36c478846d0612))) (q (q (w 0xda4369411d926a 0x2d6c13c85830e6a 0x2a9c19c87290cf2 0x1ba438589350daa) (w 0xc3c1f888f086b7 0x26dc1ad83730612 0x1bfc629856f0d1a 0xbc40af863b0bf6)) (q (w 0x1b542818341132a 0x26520afc6e9126a 0x1cd433d83dd0152 0x147c42188810e62) (w 0x2a9c39486790b1e 0xd6e38589350a06 0x1f9451988810981 0xd044ca82f1061e)))))) (q (q (q (q (q (w 0x26e421a835b06e6 0x4740d289b102be 0x1b541a889630dd2 0xd2c4be411d853a) (w 0x47608e815f86a2 0x2b20d2c56b1939 0x100c048429d8b52 0xd6e1a889ba8123)) (q (w 0x26e21b4c673060d 0x15c44d886350c3e 0x1b5437d86ff14a2 0x4761a8811d0c5e) (w 0x4721f8c57112d1 0xda4553411d8dd2 0x1a0c35343699a76 0x1c3c4598c290b26))) (q (q (w 0x32cc66089590e1a 0x19ac3018605083a 0x11b631e85fb0dba 0x47400089590875) (w 0x10b41d2892a88e3 0x180c30280351966 0x17ec36e866b0c72 0x2864377847088f7)) (q (w 0x2412238c11d0002 0xa4614881dd0b36 0x2862242c2b50c55 0xd344f7830508da) (w 0xf44304446d823a 0x11ea1e8c6dd0c06 0xc1428b845f069a 0x11b608e8a1908da)))) (q (q (q (w 0x47423683451321 0x844495842c88db 0x14c427586a8890f 0x180c3868593083a) (w 0x1a1457b448b8c0a 0x1b745a4449388c2 0x129631781f703fa 0x33bc32786c90915)) (q (w 0x1294245c66b0dba 0x124a255c62f08f6 0x18bc25284938b26 0x1a3c69c44c1872e) (w 0x12aa261c43d08c2 0xc1428b834d0982 0x11842c98ac88957 0x18bc3358cef072e))) (q (q (w 0x12ac260c70b129e 0x121c4c144ab88e2 0x19ac24586050c06 0x145c25286dd0bf6) (w 0x131e25584710c5e 0xe5c1d0892d0925 0x12ac238862f098e 0x253c317848a8927)) (q (w 0x124c4f5898b0742 0x121a249c4ab08e2 0x11ec30286030742 0x20ec36e85fb0cd6) (w 0x145c22f834d0c5e 0x11b623684710926 0x19244f789590915 0x122a238c11d13de))))) (q (q (q (q (w 0x1aa223dc9691252 0x19ac55f8d510962 0xd3423d44878dba 0x431980010c5e) (w 0x248a238c46d08e2 0x2cac23dc10105aa 0x1fac519884b0652 0x87c178830f0fca)) (q (w 0x36c281833d1352 0x24141b9846d14a2 0x11c41d08991074e 0x353c4b74493823a) (w 0xbc465b834d12d2 0x140c1fd8a9b155e 0x18bc23883a706e6 0x11b424980010c66))) (q (q (w 0x124c00086330f1e 0x1744148447188da 0x7ac0e98a111246 0x71c49142918a06) (w 0xbc459280f50202 0x140c19e89a9043e 0x29444c88291086a 0x11b466383a108c2)) (q (w 0xa4608e895908e2 0x11c414886310001 0x1924245429188da 0x2134688884288db) (w 0x13ec57e44718a3e 0x3c00a885c8917 0x1b741e544938032 0xcec49843cb83fa)))) (q (q (q (w 0x1c343418b5a8957 0xa344958cef0d42 0x18141fb8603052a 0x26e436e866b0bf6) (w 0x131e317823d0c66 0xd8649a83610125 0x21343b08c9f1535 0xd8447880db0a3e)) (q (w 0x19ac677858f06e6 0x18bc38a850302ce 0x1c2c263896312fa 0xa4408e89bf0002) (w 0x866377821886c3 0x2d6c34284eb0d3d 0x33bc327870d04f2 0x1212266c66b126a))) (q (q (w 0x1a1434f86a108de 0x180c20e84cd0912 0x26c44dc85fb118e 0x18bc49a86370c66) (w 0xa0a242c66b0dc2 0x1a8435482bf08ea 0xe6c31882d71362 0x17ec67789b90912)) (q (w 0x82c0d086050d92 0x24d4335848512c6 0xa444df80010c5e 0x4761b086e1023a) (w 0x68633983df04f1 0xa0e320864313dd 0xa46339828f0d41 0x163215fc2dd16e9))))))) (q (q (q (q (q (q (w 0xb7635e86b902a2 0x197a1b0ca5d0dfd 0x11d618483af0d12 0x1cd2242c68b0d3d) (w 0x2564553867307ba 0x1aa2266c6f30e16 0x181423984f1851a 0x191c2fd8c7f07ee)) (q (w 0x17ec63f8b03128a 0xa5430244f78c8e 0x1b043618cef07ee 0x13f6323866b0dba) (w 0x313458d83bb0219 0x80410187f71af6 0x140c28f83ef109a 0xc221f7c21f05e2))) (q (q (w 0x1b743858aa71886 0x23dc48c85158cd6 0x266c178822b0562 0xd041b08571127e) (w 0x13f437f811d0a06 0x1bfc55686470dba 0xac636e864709fa 0x15d417a84a7055d)) (q (w 0x332c5518a650a3a 0x181c10284130b8a 0x7fc1018a190382 0x163c1b989f9120a) (w 0x33ac5538475113e 0x1b7428185170e16 0x25644ee8a1d0cd6 0xddc2ec8649023a)))) (q (q (q (w 0xfdc2788604855f 0x1c9c2d786c91852 0x192433586dd0e56 0xabe157899086c3) (w 0x33ac3798c0f0595 0xfdc14686048597 0x13c61658a10894f 0x36c482847506c1)) (q (w 0x26444ac84f1055e 0x22ca157c2b113de 0x17042d78c29090a 0xc241fb86c918c2) (w 0x19ac36e8361075e 0x248a1b0c64912b2 0x36c1c082d51302 0x26a41b089050456))) (q (q (w 0x27bc08e8503055e 0x1bfa157c2b11322 0x1b5432984fd07e2 0xabe157897712d2) (w 0x1ac417a82f31b0d 0x5961ef81648563 0x1d3c302892b0c39 0x19ac36a8cef0d92)) (q (w 0x145448f42d58c8e 0x268c115823f11fe 0x8fe08e8503129e 0xbc42e881e10f11) (w 0xc3c513841305ea 0x1d84518882d0c0e 0x210c42481ff0406 0x147c44f8b8b109a))))) (q (q (q (q (w 0x24da0f0c6350a06 0x24c44778515073a 0x1864654830c86c3 0x180c30385f703fe) (w 0x220451480a6873b 0x213442187f71462 0x225c1ce84130a36 0xbc410f82d918ae)) (q (w 0x4741f4850306c2 0x1b54323858f0cd6 0x78406d809906e6 0x26411f8635086a) (w 0x191c2c7866b0682 0xb5439083730daa 0x23f2053c51708be 0xab406d891d0a2a))) (q (q (w 0x268421a82f107de 0x15bc4a58a0d1416 0x47405383410132 0x19ac3f084f70b1e) (w 0x13f436a86470dfe 0x2d2c44340a78a2e 0x181c05484dd0826 0xa3c14a867b0d52)) (q (w 0x243c28a83b10522 0xee41b2832d0202 0xd044bd821f139a 0x24b44c588d30c6a) (w 0x13f427b82d5014e 0x145c33586470fc2 0x117c08e83e90a06 0x6a2053c6d5055e)))) (q (q (q (w 0x16bc18480ad013a 0x243447581790b82 0x10d44b782ad0456 0x4d42b7812b05e2) (w 0x13dc37f896112e2 0x1f8427e82d50682 0x257c494866b0c8e 0x140c28b86d5014e)) (q (w 0x276157845f023a 0xa5401a8d1b090d 0xfdc3018605094e 0x19ac36e86390bf6) (w 0x2cac23a8904814f 0xddc5138851151a 0x286450889590a06 0x145c22f80a7198e))) (q (q (w 0xd54157809d1322 0x29e04e811d07d2 0x18e4300409b8136 0x18d421a8d8683c3) (w 0x80c44081e11432 0x227c42181ff0402 0x147c35882f505e6 0x140c2c783590e42)) (q (w 0x1b7408e89dd143a 0x88211fccc70cd6 0xbcc30c884700c2 0x10d444186b105ea) (w 0x286431789c91996 0x2f3c0f086050826 0x1c3c1d8827b052a 0x140c11f8c610d92)))))) (q (q (q (q (q (w 0x4744ee8a1d07d2 0x331c1b9866b0dba 0x26c4c8890501b6 0xabc04e8977014e) (w 0x12d4550889e8137 0x1c9204ec2a10cee 0xfda053c6770b82 0xec211fc7250d92)) (q (w 0xa5430542a186ca 0xbce1788d5e855f 0xc32153c80f054d 0x17c12442f58402) (w 0xd6603389de865b 0x329a1b0c1030831 0x154c624437781d6 0x8163248204873b))) (q (q (w 0x712078c6e501e1 0x1b5c0d241c583d2 0x65e36e8196834b 0x1112118c6f70461) (w 0x1b7405343af8c86 0xfbe20389c4814f 0x12721f8c4030e8d 0xe640c444038c66)) (q (w 0xbee36e82fa8313 0x3021ccc00d0cf9 0x72433140c18d8e 0x88e1118950880f) (w 0xe6220cc3db1829 0x7ec060439983ce 0x9607180248183 0x35e2071c34b0135)))) (q (q (q (w 0x19ac69444458782 0xd4c07144858d86 0x13ac34586a6890f 0x303c1de8cea893b) (w 0x129e1a889b0877b 0x1bcc278c3dd178d 0x1b04366833289ef 0x146619f809a8667)) (q (w 0xdc64ac837119d5 0x140c11589050136 0x264428c89a91422 0xbfc115c487023a) (w 0x140c28c89a905e2 0x121c08e809b1322 0xb2e16589a885ff 0xb2c08082c50459))) (q (q (w 0xbfc491822b0bb2 0x277450e87151322 0x2a4a115c11d090e 0x35ac42142c58c92) (w 0x30cc30c42cb909a 0x13340bf865e85ff 0x5fe1d586e112b2 0xeac37084850289)) (q (w 0x1c2c4ac862f028b 0x1c2c0ca8b80890b 0x8ac0bf89a90202 0x163c1fe4519890e) (w 0x1fc46758261151a 0x335450c821f16aa 0x1c2c08e84851246 0x27bc115817f1352))))) (q (q (q (q (w 0x19240a243fd890e 0x248c0a2c70b12b2 0x27bc1158519090b 0x3145c04519890e) (w 0x5fc4d4847b0e16 0x31628c84870456 0x5fc4d481010909 0x11ee24389ef0456)) (q (w 0x248c33d81650e6d 0x140c0ca85d108e2 0x5fc4d483ab12b2 0x1c2c66a8a190456) (w 0x5144f74195890e 0x14942098b78828b 0x2a3452f85eb0b1e 0x2d5422287f1085e))) (q (q (w 0x284427d81451246 0x286410f847b032a 0x27bc1fe80c519aa 0x26a4385811d0a06) (w 0x316243822b02fe 0x1114491816119dd 0x286421a8635043e 0x256428180c519aa)) (q (w 0x5fc4d4870b023a 0x25da062c4870456 0x8ac24380c50692 0x5160a681aa818b) (w 0x13ec33582b308b9 0xd7a0b0c6511192 0xadc39b41958576 0x1a24317822b8d42)))) (q (q (q (w 0x19ac324822a8567 0x1c2c67784890d12 0x11140ec89228457 0xacc11589ef086a) (w 0x1a241398a19043e 0x19ac67789a90912 0x474385850302fe 0x1bc09c41d992b2)) (q (w 0x26c0ec89768567 0x36c4c1409b81c6 0x36c47f40e391ee 0x22145f141d99316) (w 0xff642b88530fee 0x36c48283710135 0x2642062c487018a 0x26c06283718692))) (q (q (w 0x18cc505409b890e 0x1aec39340c592de 0xcbc33982910c4a 0x1c2c69d868107ba) (w 0x431784a50dee 0x12bc216432f8136 0x2cdc351844588de 0x1a140a186230466)) (q (w 0x33bc360870f04f2 0xcbc1aa88c7062e 0x17ec0f08603006a 0xfa431786fb0a2e) (w 0x26c00084a5023a 0x1fa01ac66b0dba 0x1d0c0628c0f0b52 0x140c4c581d9013a))))))))) (q (q (q (q (q (q (q (q (w 0x20ec36e811d0c5e 0x33ac385809b0002 0x25bc607829c8287 0x2b6406d809d0e86) (w 0x11d40a1863315ae 0x1c2c3798ceb19de 0x129408e862f0a06 0x401a883b0dba)) (q (w 0x27619b831d0136 0x20ec04e822b06a9 0x4741f486fb006a 0xd604d8001094a) (w 0x27604d87430239 0x17ec0f0829507ed 0x97459882188287 0xd7c12688f483b3))) (q (q (w 0x86633586dd03c2 0x2b8428d4233806a 0x180c0ff8413061a 0xc5e33586dd032e) (w 0x1b0c28a833511f9 0xbc42c78373062e 0x2744d08ceb154e 0x431785031292)) (q (w 0xd41e5866b0dba 0xd2197c09b023a 0xd944e64335867e 0xdcc18b86c3126e) (w 0x33ac55382f10b1e 0xcbc19a809d1342 0xfa4000862f0a06 0x1b7401a809b023a)))) (q (q (q (w 0x1d0c4c4409d8cd6 0x27604d811d013a 0xc5c03f86c3181d 0x163c2d485b706e6) (w 0x268c6758aa705e2 0xef218bc66b0dba 0x65c3b086c3193e 0x227c28f81ff109a)) (q (w 0xdcc675858f0e16 0xcbe33586dd154e 0x63403b822702c1 0xcbc06d80e3156e) (w 0x33ac2d485b70b76 0x14d419a83170c62 0xd4000862f0a06 0x26c04e85d90466))) (q (q (w 0xc84343822881c7 0x122c34f82d705f6 0x262c318898309f6 0xf2c119809d01c6) (w 0xfa4000862f0cd6 0x27601a809b023a 0x19ac000862f1591 0x33bc1cd825d0912)) (q (w 0x26c10581970d92 0xd601a83cb013a 0x7e40fe86811761 0x6400784108137) (w 0x16f4056409d802a 0x230451f40e38b5a 0xb2208ec6df0e16 0x25c0d6416186ea))))) (q (q (q (q (w 0x16a42db8c90832f 0x17ec31e8b08844f 0x16b42de88b28467 0xc5e15b827885f7) (w 0xc861bc83890fa1 0xcbe36f85bf0785 0x127c00a80190815 0x43219ac42b084e)) (q (w 0x53c00c410d8402 0xdd623a8ade829f 0xe6e2d685bd0099 0x213c3a4878101c1) (w 0xef628488de81c3 0x2bca1e1c10317a5 0x35c3a944718aca 0x782190c32101a2))) (q (q (w 0x28ac394447b8dba 0x121636f83730702 0xbea243c50d12ad 0xe9411f448b893a) (w 0x1b7c245866b08da 0x11b41cb859308c2 0x11e211fc64912b2 0x5cc07689df00d6)) (q (w 0x10840ab89cd0d8a 0x143400a447987da 0x28fc29489df0cee 0xfb423c82fb1ace) (w 0x5ca23cc43d0842 0x19ac2108649122a 0x1b7c23c448b8dbe 0x34fc054447992b2)))) (q (q (q (w 0x12be10f892e893b 0x25dc3ae847913dd 0x174450c8101069a 0x33cc17d44799246) (w 0x11e428ac3db19d6 0x48a23cc33d1352 0x256437984cd07aa 0xda626183688a33)) (q (w 0x11e64ac86df08f2 0x27bc18780cf0915 0x2b6c590853f086a 0x40445a87f10fea) (w 0xbc438584850ba2 0x9e43398d2e8987 0x1cdc1f283df04ba 0x25642a788b30d0e))) (q (q (w 0x147661f84c31246 0x1a1c17d858d1165 0x1c2c4e687370d8a 0x147450c4531987e) (w 0x238228ec479137e 0xa3c16886a509de 0x19cc4048aa707e6 0xf7c6bd82791466)) (q (w 0x1a1c39b83b907ca 0x14744bb8ceb05f6 0x12144ac86df0382 0x286426189230e16) (w 0x28da1f2c479137e 0x16fc20282f90d12 0x256436f83e5120a 0xf9637989cc85f3)))))) (q (q (q (q (q (w 0x1c2c2f18c0f05f5 0x101636f86f312b2 0x9c623a827107ca 0x1b7c17c89a9099a) (w 0xbe623c8959060a 0xf864d483e10809 0x1bf217cc9f905f1 0x24bc451853f0c22)) (q (w 0xf963f28adb1462 0x101610f8bfb0df9 0x87c69844798c66 0x10d42458968890b) (w 0x28c4497853f043e 0x130e08086fd1142 0x33c261848b1075 0xf941a68d2b193e))) (q (q (w 0x1182261c5d10202 0x147667784cd9972 0x22ac3fb8d7b0772 0xd3448686330dfa) (w 0x432261c70b0986 0x2a7c64f830d01ae 0x14cc1de8217078a 0x1fdc3b08a31125e)) (q (w 0x130437e88ab1142 0x247c2e8834d12e2 0x1c2c2618a150e72 0x35e18e809905e2) (w 0x4041a6847911d5 0x35c47f88e50ba2 0x129420240d79a46 0x174408083cb1252)))) (q (q (q (w 0x35e06b894f1216 0x38c086c4cd14c1 0xef61ed8cf30dbe 0x3d466381c708c1) (w 0x1bf445587f70652 0x71e178821f0c66 0x71c03f85ad0219 0x30fc36f834d077a)) (q (w 0x35c1ed8cf303a6 0x71e1a68928821b 0x4341dec54f093d 0x30fc06b83db19e6) (w 0x1dc32a8a9081af 0x14fc21784351362 0x174437e88a11462 0x33c64f410d8202))) (q (q (w 0x26c4677848b06e6 0x12bc4b144058c62 0x101437e810d1142 0x4362e8810107ca) (w 0x47439481530761 0x2d6c36285ad0b1a 0xcbc36f8cf30e6a 0x24d43858c3f028e)) (q (w 0x13ac40389b0865f 0xa3c352841309ba 0x20bc64f80cf0a5e 0x1bf445588a90ec2) (w 0x28dc14883730c5e 0x2d6c3398687154e 0x178c1ef85ad04f2 0x4344898147065e))))) (q (q (q (q (w 0x1b7c06b89351372 0x35e61f870b060a 0x163c3918c870bc9 0x22a44388ceb021b) (w 0x11842c986890dfa 0x25843198cef072e 0x23bc2e881b7069a 0x1c2c07c833d1222)) (q (w 0x43c4d142919a46 0x1182087c0d70522 0xcf40204291828e 0x1b7c1488a610b5a) (w 0x1061ed8cf3187e 0x7f44988487093d 0xf6c679804103f6 0x35c61f86df021e))) (q (q (w 0x1bcc6078b5a8083 0x1c542d68a6c821f 0x265461f8035021e 0x43a020c0d70082) (w 0x335402040d78b5a 0x10638582f90e86 0x25dc3ae823f13dd 0x18e40a1423f860a)) (q (w 0x37c37e41438cd6 0xbe608084ae81bf 0x8f41d8c3e914a1 0x248c2e88101047e) (w 0xda44d48a190a2a 0x8fe4ac86df0a32 0xda623083071971 0x33bc1e583e5874a)))) (q (q (q (w 0x4d41ff44058e16 0x11e65538673060e 0x14fc17c843512d1 0x1cda243ca310202) (w 0x19cc18384790d2a 0xf9636f83e5154e 0x242c07c85d1090d 0x1bf445083e5129e)) (q (w 0x27e420285671076 0xf9610f8a2e81f3 0x30fc1de8291198d 0x8fc07c83db19e6) (w 0x2e5437e40f98082 0x35c0b3423f8202 0x30fc38a8487132a 0x26e206bc9130ba2))) (q (q (w 0x1b7c2b380d70286 0x258c26386fd1142 0x153c08740d7860a 0x10d4318823f132a) (w 0x8644898c3f1372 0x174401a80d7152a 0x35e3858cef1226 0xa5458786c30c15)) (q (w 0x19cc5ad8aa70d0e 0x178c13c85ad0a4e 0x35c197814707be 0x1b7c3a18935187e) (w 0x3e43858041060a 0x40459988b481af 0x9c44d4410f85e2 0xc1450c8435021e))))))) (q (q (q (q (q (q (w 0x43e49189bf12b2 0x34ec18e827307cd 0x86669d836507c2 0xd410c810f14b5) (w 0x1c2c49185d119de 0x9e41b38530821f 0x1c2c36f811d0bc6 0xabc13c411d92b2)) (q (w 0x33cc58783df0d86 0xbec29387230d0e 0x25640a386df023a 0x2a9c0d08cf2823b) (w 0x43c0a3811d0ea2 0x10407c80d712b2 0x24b41b440418dbe 0x1c2c67783a1074a))) (q (q (w 0x32244d840d78082 0x1a8443686491462 0x19ac65c82b7021a 0x6dc2e8871502ce) (w 0x244c08080f111e2 0x24d44be84890d12 0x3e413989b881f3 0x33bc4be89350912)) (q (w 0x36dc4e640f98e16 0xeac07c89950de6 0x1d0c02080d712fa 0x24b40a3827881af) (w 0x331c1d083a5072e 0x43669286fc81f3 0x3e606b804101f1 0x2d6c087c3df19e5)))) (q (q (q (w 0x2040a385ad0af2 0x25f449a870b187e 0x1043a180d701f2 0x23c3ba82c881af) (w 0x14fc09f84c9007e 0x2c84168819f0346 0x20243fa83f30f3e 0x40410f82f916aa)) (q (w 0x9cc50c403f8782 0xdcc244829f007e 0x6dc2e88959143a 0x26fc4bb80f1120a) (w 0x33bc491817f1352 0x31d41b889910e16 0xfe06b80411322 0x51c17d810f04f1))) (q (q (w 0x26444ac83ab0102 0xfe01f804101ae 0x1061d283070245 0x2063748647073d) (w 0x23e339828f0d49 0xf9a01fc081007d 0xcd206bc26704d6 0x3e663081050e1a)) (q (w 0x2c9419486af05fd 0x1a1c3798b0e820b 0x4766968b1c821f 0x87c67981678772) (w 0x282c062810f1342 0x33bc2d6814319ca 0x25bc3858c3f19d6 0xfc36f89891422))))) (q (q (q (q (w 0x13bc46d40c58166 0xfcc16382d10d4a 0xf045aa8a331012 0x87c0a3891d036a) (w 0x9cc0878a0b1342 0xdcc2448ce50d12 0x30fc6758aa70b5a 0x23f43358345136e)) (q (w 0xfc36f894b12de 0x2ce05980c501e2 0x3392062c3db19e5 0x3e4078c5ad0b7a) (w 0x9745c8827882ff 0x19ac364870f0212 0xd9412e41098c96 0x1a1c34f86a102ae))) (q (q (w 0x192c0bf810919de 0x2cc01f894b0cd6 0x55e1ec8736807f 0xf2c630810901f1) (w 0xfe059803f0b66 0x55a059c5651b69 0x1b2469340f98d22 0x19ac6308abf0fc2)) (q (w 0x13f41cf41098c8e 0xd4c01f834b0c8e 0x127c207403f807e 0x1c2c21e851c82af) (w 0xfc4a187431366 0x30cc6bd417f806a 0x273433d83b90152 0x27dc21a863519b2)))) (q (q (q (w 0x1ba41a58b050286 0x1b7416a8341133a 0x25ac0bf89fb13ca 0x50e01a803f13ea) (w 0xb9c385864b1589 0x1c543a189b314aa 0x27ea0bfc6dd1286 0xfc4fa817f069e)) (q (w 0xd4c4fd419f806a 0x27d40a1817f0343 0x11820a1c03f006a 0x33ac553822701f2) (w 0x50c33586dd1286 0xa8207cc03f006a 0x23c1b282b70af2 0x13b434387370d4a))) (q (q (w 0x33ac55385bb044e 0x1c5407c8a550e16 0x1b7401a803f1286 0x1b0c091408f8286) (w 0x1924115846d07ee 0x1c5452a8cc9087a 0xd404786dd1286 0x296c53c40f9807e)) (q (w 0x26cc3a189fb171e 0x27d4047845f01f2 0x67c07cc03f006a 0x26cc3a181a08247) (w 0xd44fa80f90246 0x1a1c11340f9807e 0x33ac27d86490d3e 0xfc01a871514aa)))))) (q (q (q (q (q (w 0x9fa01fc0f9011e 0x326c6bd408f83d6 0x10842b3852881f3 0x50e2108d648247) (w 0x260a0bfc0fb0cc9 0x271a0cfc98b0c62 0x5fc62741a181da 0xeec00187cf0ea6)) (q (w 0x2dc4191861a8347 0x7c30c42199102 0x38605d80e0803f 0x12c42f385870b85) (w 0x8ae05c818502f6 0x9e2138c5550a81 0x1c4c11886231662 0x169445386c90e22))) (q (q (w 0x1502118c3d50d02 0x3462139c50b0a9a 0x1a0c5e042918c8e 0xabe35e8540853f) (w 0x147a16ac47f0815 0x85c6c542f99616 0x14ac0d0852885ff 0x27f42fc89f08343)) (q (w 0xb9413c43239426 0x25c0d480b706d6 0x7a427682bf032e 0x188c02b8234812f) (w 0x1b1c5cd40b78c4a 0x32d45bb41a98d82 0x105c57242bf81b6 0x16a4631432f8406)))) (q (q (q (w 0xda667d8458869f 0xdc60fd81fd0da5 0xe5e33983a50e55 0xe864c28035130d) (w 0x32421d2c55518b5 0x18b21d5cc17006a 0xef637a85410d9e 0x11621e5c6f1161d)) (q (w 0x2f6a1efc4cf002a 0x150418383f50d7a 0x17cc1ef86f115f2 0x16a42db855903d6) (w 0x1034207854087c3 0x5400c800f07eb 0x1bd42d485b70ab2 0x15640f58b8d07c2))) (q (q (w 0x7ac2ac85ee87c3 0x101627a804c87ef 0x15640f583e10bdd 0x11862ac8cdc87c3) (w 0xf8424f84d10795 0x11841fb85a90b6e 0xfde35b8a5687c3 0x9c2157c6b7055d)) (q (w 0x102c5bc42718de2 0x3c00c80150bb6 0xf8442a83a5093e 0xe960f58559069e) (w 0xf86346844f195d 0x834304802b04b1 0x57e0af899088f3 0x15e6d8805706bd))))) (q (q (q (q (w 0xed217ac38b05e9 0x92a0bcc17906ce 0x92e1688063160e 0x157423b854705a9) (w 0xb5622486f50812 0x1d3a1dac03f130d 0x191c36b86091a16 0x11fe36b8caa8813)) (q (w 0x3423f839f0859 0x191c3048605096e 0x1ba40fe86d703ee 0x11ea23fc959073f) (w 0x1b7c1b8447b8cd6 0x15642f943718a16 0x122e39f895c890f 0x21cc4a384a5807e))) (q (q (w 0x12be00b8013001a 0x252a1b8c70b06e1 0xf2c24544b78e86 0x4c0068873095e) (w 0x122e4a78681002e 0x5c43984a508fd 0x1192252c013001a 0x110c59444af8866)) (q (w 0x1306009800d002e 0x18bc3188b09127d 0x12da261c1fd03ee 0x19dc30544b78ab2) (w 0x1b740fe81f7083a 0x1304288849e898f 0x150c26386dd0886 0x1574439873f12ba)))) (q (q (q (w 0x3443c86f9022a 0x28d2260c013002e 0x290c22c86cb09aa 0x9d413780130a86) (w 0x122c439860f096e 0x122e00b8013001a 0x7f40fb86dd1089 0x4544cb848a896f)) (q (w 0x21e426081fb03f2 0x7ee00b8013001a 0x122e39f8af912b9 0x15640ea85b70bdd) (w 0x1cfc3a1895d1296 0x21e413a826f07ce 0x4c006801710e6 0x7ee23f84a503f6))) (q (q (w 0x7dc3188205127d 0x21e40fd848a8983 0x3423f84a510e6 0x350a0fdc0170026) (w 0x122e37884d709b2 0x23cc544855d08b1 0x131e3788013093e 0x127a245c48b0359)) (q (w 0x252c378834f181e 0x132639f874312ba 0x1322266c0d50cc1 0x11fc252887903f6) (w 0x4c006801710e6 0x89421c861a83f7 0x1326283851e894b 0xee40fd81d30915)))))))) (q (q (q (q (q (w 0x1e6a245c60f098e 0x24e435785050726 0x1ffc1c8439392a6 0x2cac28f85990ff2) (w 0xc441ab82850726 0xbc44a98939193e 0x228c54688ab0ec2 0xa1637e88a11102)) (q (w 0x25720f7c1ef03f5 0x36c47481ef0e7a 0x122c25084c1050a 0x5c0068879122e) (w 0x7ec1f4890b0026 0x7140ba80f283df 0x135c05084591556 0x15640d681ab0a86))) (q (q (w 0x9bc009800d002e 0x3ce1a889588143 0xee4050894b03de 0x242c0e983050c1e) (w 0x4c00b887903f6 0x28628b800d122e 0x2840bacd7b038d 0xd340fd40a183f6)) (q (w 0x21646a4847e838b 0x28451988a1038a 0x2860068013002e 0x7f40fb86491611) (w 0x116426b81ac838b 0x150c3078013038a 0xd3442c8d7b0772 0x340fd855303a6)))) (q (q (q (w 0x22ac3fb8013002e 0xd444ef84c30dfa 0x4c00b800d03f6 0x21e448b80a110d2) (w 0x242c009800d002e 0xddc2c5801a8143 0x4c0068017019e 0x35ec6a6840283df)) (q (w 0xd3409c885900b6 0xedc39e894b0aca 0x4c006801704d2 0x7ec0e9830504ea) (w 0x1d840f787c90fee 0x257426186fd1156 0x2172137c2f10a2e 0x50c02d84131632))) (q (q (w 0x15942da81390a56 0x16e009800d002e 0x16c0a1c73d1295 0x1d8441781ef04de) (w 0x257437e88ab1152 0x74c178803f0986 0x3cc28b81fb1216 0x130c242405b83f6)) (q (w 0xd441a689df10b2 0x7ec009800d002e 0xbc402d80f504df 0x18cc0e3405b8142) (w 0x3cc13ac1fb0002 0x7ec050805b1286 0x251c080826e80b7 0x5c006886905e2))))) (q (q (q (q (w 0x34dc49f40a18026 0x2e3422c827281e7 0x50c378855303d6 0x257430781fb0026) (w 0x3cc22f86f106e2 0x1bc41b8895d03de 0x1bf4455876105e2 0x3443480a10986)) (q (w 0x277c02d8013002e 0x4c00b800d073e 0x81467984c680b7 0x35ec19483b901ea) (w 0x87c6a488ab0fee 0x7ec0fb834d10b2 0x9d443c82f10c1e 0x341cf89df00b6))) (q (q (w 0x152a050c013002e 0x1cdc365868708b2 0x183c07a86f10e6a 0x71a079c0130772) (w 0x7ec0798329043e 0x16c13a887905e2 0x18c437e88ab0fee 0xe7c4ef80a110ba)) (q (w 0x5d40098017001a 0x1bf445587f703f6 0x277c050885d0c62 0x4c00b800d073e) (w 0x286267845880b7 0x3400b805b0009 0x24b2002c1fb0026 0x160fd8005068a)))) (q (q (q (w 0x131c4a18275128d 0xca407a8205038a 0x183c0fb88ab0fee 0x216410f8005097e) (w 0xbc41a889df069a 0xd1444a833d10f6 0x34009801703f6 0x216431986fd127e)) (q (w 0x7ec1a889df069a 0x16e0068013002e 0x131c17584f90f31 0x14e403188791132) (w 0x131426586af08d6 0x186c30c80f50cf6 0x28c4440882f0652 0x22ac45088a90fee))) (q (w 0xbc402d84331a92 0x225443d821f0c66 0xd1419e89df10b2 0x1425f8351069a) (w 0x4c00680170c1e 0x583f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,14905446628856175190060),(2,1335399),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,127008761258182),(15,2109625644049759195789689912344598),(18,990879889623326867),(25,73753035303672658330419349),(26,16979255381),(29,15503728799),(30,137455463948487),(31,2072663),(32,1139545958608511138),(34,1135026966690889852),(35,128450951049373550557331463),(37,972895727750643847),(38,981897982156111924),(43,1892487),(44,59847953106111429574983815),(50,1335398),(63,1035947774888738918),(64,2040021),(71,15101141185),(72,262470492295739760873408970758),(73,9335047910077265846336),(75,68009715035039967707537544),(76,1491011),(77,15571148963),(78,124809201172684),(80,1035942826683719814),(83,139104999809181),(84,108202919607636518030991401),(85,123709823770784),(86,981897982156013608),(89,1013430876733309121),(91,609138438975003871658447847592),(94,123708548612265),(95,102770059001050325406097428),(96,104465752809644),(98,13893116063),(99,120960709206217),(101,5111771402567281864138860839272596),(102,1040450275608510671),(105,13154754729),(107,864796144030818462),(111,36573843357957120254713887),(112,3099179117818564100100),(113,9335047913926496157736),(120,9335061429123894853728),(124,13909308936427172962345),(127,69287733488148979809861342941117825030),(130,257522661221262924919569956886),(132,1139547611298758824),(134,36574064795469738422878230),(135,16980238519),(139,824256599485046807),(141,118761685704851),(142,4464580474287509905446),(145,1098999269653364937),(160,2150128559605231334346751075393563),(162,8080529676185585819798),(163,1433759),(164,1107984472701927476),(167,9224362942036186472595),(171,65894242622850078675615876),(172,1013430876397641885),(175,98964100087860),(176,122105418783588687511167017),(177,37783433354946641343717405),(178,105014904504479),(179,7047201228890256613414),(180,11363433064927097757716),(184,837758051981418645),(185,972894631594893460),(188,9298154414233064145051),(191,14647106643980540108804),(195,9150598491985956544632),(196,6678505075586893078685),(197,9261337509270817980578),(198,123708548628649),(200,2535556242401824443232662807896093),(201,1013430876934242449),(202,15503712431),(203,7637807818416556523665),(206,1878109352683544658),(207,8486403092796035375156),(208,604184864986343509705763487912),(209,28317776302992558027903688022702974432708674076676),(210,136905708282057),(211,57430433512784046031290513),(212,9113547359708362563741),(223,2150175607069896720337864199553028),(225,896304297448521863),(226,14295834787),(235,106115489849489),(236,4827787959671130970307283213688994),(240,134156258173092),(241,123709823361169),(246,5030547674664027125569636388749432),(248,27808503967456349481631766),(249,123705863176220),(250,88517128732700),(253,1573027),(258,13758963876),(259,1315079681447600132),(265,810742502202318980),(268,1022571721747150195295640870967),(272,2150190453584585897409895756611588),(273,108210298305266000844955695),(275,9335065932723455115348),(276,9335065932723052249140),(277,343040685466027991641699281211697637982344),(278,28412966877254317213392927),(280,9076843046385195868322),(281,127007888842916),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(285,1035927981531652230),(287,36573843389496062548303903),(293,2109551357672841624852033526038545),(296,118761685827743),(297,4021867631414518071340),(299,842261101920100502),(301,76473376643203860638990364),(302,102266461036706),(303,9150598490336890814584),(304,16980189380),(305,1008911878036856928),(306,1769972931565568044),(310,130855843791021),(312,1013428127752855750),(315,1139540463667921060),(316,102266259734690),(319,15101141152),(321,128108607766600),(323,114363102265517),(324,864777998263328798),(325,7084207323526202368121),(328,139104932790487),(329,9003029029250066129060),(334,76472860120867245636517928),(335,1108013067185807558),(336,7084410015749225414812),(337,1013430876934611104),(338,1062977069167222960),(339,15975740591099454292000),(340,11437373174605322559519),(341,134156258173124),(342,26297272838398426908868639),(343,134704671678662),(344,487301963811353665401371977905545115148292),(345,7969714098256210960517),(348,118211795869897),(351,37782068178777850683736093),(354,1139544861311574212),(356,14905446628855839596585),(357,103064763508823717417771046),(359,1387177408666705956),(362,574474001627545014367587459234),(364,3800421137435417001991),(366,1103502869683200157),(377,11363577191111229612061),(378,11363757328498919055401),(380,102770058275970783923052564),(381,9335169515514951745656),(383,2150098843603716459575852614696964),(385,8302007727800557535380),(387,106115691282594),(388,1139514621251829917),(393,127557242003632),(395,860289795288826018),(399,864743909845631004),(400,262463237855265752723526688774),(401,9297771570875100463176),(406,89464347903039054343880711),(407,210474592351280099663320088581),(409,1130507972356915350),(410,119861063303365),(412,139104597156028),(419,1878051627853299780),(423,16980386011),(428,9150242665829321703544),(429,16710983744),(431,1892518),(432,26297162171439285639913479),(433,126035017979635242799349786),(436,609136020532996765652872659143),(438,118211795779765),(439,1121517267924459668),(442,1139523417948831901),(446,14020088505352482938909),(450,16778797239),(455,136904298856608),(458,869298643609600157),(459,139102986444973),(460,7121280977100065587333),(461,9335047913926496256052),(462,14430150839),(464,1139528367697461300),(466,139103322169537),(469,9335034403677772824780),(470,105557411676212),(471,1108012517094449353),(472,12952993832),(474,139102583685172),(478,8781690629361354981542),(481,11437373169107428777991),(484,98967187406900),(485,16980492503),(486,954875284611965063),(487,28412966863738020437475350),(488,76473118397796776538341508),(489,127005137059999),(494,105015642783906),(495,8486484173537817460935),(496,1044962122311327951),(498,1022569908321486752808014635049),(501,1391662868097286164),(502,14295834771),(503,32039670540121858879045636),(504,2804229396311381688324),(506,74356907868102526896226436),(507,139104798736604),(510,103669226418631032005124134),(512,80273342496835),(513,89464975227449398050234376),(514,8302016732800855998516),(515,66496897540043149254246548),(516,9187496469987362930820),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(524,1107991622078161053),(525,1459212463857246212),(527,70125667467949770584162437),(530,15101141125),(534,954875284611965060),(536,99135754568056224505733137),(541,139104731275426),(542,139101174489250),(543,12027664488512367419398),(544,1139548161188569250),(546,954878033323925636),(547,1108013614391238818),(552,118761685901447),(554,1035945575865450695),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(560,123709488234689),(566,1139521219596877986),(568,139103322153120),(570,1139514621855809693),(572,73753035303652865040760965),(573,16980435108),(575,1335416),(579,123709488234656),(580,1139514621721690274),(582,15053020595190753755202),(584,923326993851793540),(585,981897982156275784),(586,932334193106534532),(588,2150190453584401461496005454520324),(589,986377388634980484),(590,108205871086688311559249961),(591,119860593524899),(594,108202919607636518232317959),(595,136902620020800),(597,106114214813750),(599,99135754595081671299113028),(603,16980148387),(612,1531274456545263635),(614,14647097636781151133702),(627,1139528915372753055),(628,1108016363170308258),(632,135252212547746),(635,12282331298),(654,1139548157631774882),(661,990910679573102740),(665,11437373172956055117855),(673,118761685827734),(676,14430052487),(685,9003002018649834406021),(692,119311306784854),(701,1531276106215890964),(704,129661795582611912733114394),(708,129757943226576),(712,135252883636386),(713,106115355779234),(722,127006546469026),(749,65894390187793823386845316),(753,76473782561661418252648610),(766,2695489),(771,129757942939812),(774,8302030241949530955840),(783,2040039),(784,16711868629),(787,589329584920792348176835461254),(789,1071984270166769830),(806,1013428677710028960),(807,16980082875),(820,200118431744044),(831,201218077605934),(843,124824616379946375282081811),(846,1121517267924459677),(876,26296534901074886576562205),(877,16712122584),(885,2040024),(908,11363577185613537157125),(919,118761685926086),(923,1949886),(932,1751936540138848260),(933,1769950938648330244),(934,1787965337157812228),(935,1121526065158439108),(937,1823994134176776196),(939,1842008532686258180),(941,2287643992258964013076),(943,3514653),(944,3547445),(945,1860016886029533206),(946,1751958533056086060),(949,120958359666740),(965,127007083511974),(967,4295393320),(974,3547421),(986,3350821),(993,3449129),(994,3481897),(995,257515709381291302889053274120),(996,3547433),(997,14352044320389790793794),(999,1783483730447679532),(1000,1819512527466643500),(1004,1040444227354894498),(1011,711649014467035166),(1014,3456759802610970310560007358970267057571020804),(1015,62870636653085369849487502),(1019,3547447),(1020,123314344747336099095494722),(1031,3547457),(1045,3449161),(1046,3481929),(1047,3514697),(1051,14610298737421724516418),(1053,1035937876733272169),(1054,80273342496875),(1061,3514709),(1063,67),(1070,900800198816596040),(1076,954843394345042004),(1080,3514721),(1081,864771401797632064),(1083,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1087,1008886589873487968),(1088,3383655),(1090,3481959),(1110,1134992872366907445),(1111,972894631460675720),(1113,1117012568181407864),(1117,3416445),(1118,130857454805197),(1128,123709555384477),(1145,1108005919353659542),(1146,129757875667113),(1179,9335160492370966266014),(1182,16712007893),(1184,995412079304810661),(1190,886458763938104537795170590758),(1194,123709823844559),(1195,9335151503865019818162),(1197,15101255825),(1202,7563957791726800871560),(1203,26296424243129542303277076),(1216,26296534923593984560586772),(1228,1040435979339767970),(1239,9003002017000365129797),(1249,2072669),(1258,9187469459386929922181),(1259,120960574890165),(1260,138550612820022),(1261,1139531116677685405),(1263,1116972980930379896),(1265,4464580466589988864008),(1276,2072807),(1299,12618036868861838114889),(1300,12618036870511105556559),(1303,124825428261900238379884582),(1304,3383639),(1305,3383607),(1307,1949907),(1312,12544348973408069525524),(1313,118761685926038),(1314,118761685926047),(1318,1013428127551529110),(1319,126456656355462),(1320,8053588008),(1327,119305065463880),(1329,1013430876733325493),(1331,11400380605617169367072),(1336,869282149592907918),(1337,977373484559269928),(1340,139104932921560),(1341,1531277205727518788),(1342,8053489704),(1343,70126220906298579530875015),(1344,64987179143083960426365063),(1347,16510787822),(1348,120410953269398),(1349,16779108542),(1350,3416405),(1355,9003074081740625051817),(1356,105557411676200),(1358,74357498236005668642955430),(1372,1387138925356941332),(1373,136905640345652),(1374,1116974629257904180),(1375,16980345020),(1379,7933005284632488460420),(1381,1139548159443902652),(1383,3088693),(1389,3416373),(1391,139101979771037),(1394,25692699239112873404039188),(1395,119305065381960),(1396,810736450055700532),(1397,963858837386477632),(1398,88521222914112),(1402,16712106199),(1404,16980304062),(1405,123709555343519),(1410,136903425425460),(1413,1387154318989631508),(1414,10921215642752396894246),(1415,16980558062),(1416,108202698242201285109932073),(1419,1387141674270367780),(1421,1396163716931960851),(1422,1396149973036736550),(1424,3514711),(1429,12544222866021097578525),(1431,1540282755446382662),(1432,8781695134059420057773),(1434,130857454665901),(1436,138000387637410),(1438,1071984268556165296),(1439,13909259409475521249300),(1441,15975348768584749072392),(1447,12544222866021097775172),(1450,11437373174605322436639),(1451,139104731644094),(1452,1396146124611698710),(1453,981897982156210240),(1455,206716306792489),(1456,1121531563521933513),(1457,11437274089915827929119),(1458,1108004270019092630),(1459,9298023808193998979227),(1460,135255903658143),(1461,7084252354570109820981),(1462,9002984003701568995476),(1463,130857454641328),(1465,12544348967910376710164),(1469,1108005919353659590),(1472,3468402264857574031380),(1475,8560302678878136598664),(1477,31133234447846165530722324),(1478,123709555335328),(1483,127008694149296),(1486,1108009217821417622),(1487,66497856896837421320347796),(1488,1035937873579024425),(1489,8560262140434176311432),(1490,130857723289776),(1491,841874186793267153695102640210),(1492,972894631594852533),(1495,972895730502197383),(1497,127008023036070),(1507,135252682309794),(1509,9297978755151536250903),(1510,1130537662727880868),(1514,869298093987987615),(1515,137454927143102),(1516,15827774829740914409480),(1519,869298093987979421),(1523,11437229051170506792998),(1525,13208337187768711176199),(1528,139102650818719),(1529,1396220891536703526),(1531,127558852673712),(1535,1892542),(1536,127008761372873),(1537,108312969494662),(1538,10920940888539839766533),(1539,139103792021700),(1540,138551350992993),(1541,9298285048309339881502),(1542,609136020532996765652872659078),(1547,981902380337037398),(1549,1108003720128938134),(1551,9335169515514481582200),(1554,127007351972016),(1556,1117012568382709880),(1557,7932955736241568268438),(1558,138003206561927),(1560,123708816752797),(1561,2941239),(1562,2109531549725444853037173026586632),(1563,1139534415213011140),(1566,8523368657781697724548),(1567,16980287693),(1568,7674633752569565028492),(1570,136905574121688),(1573,4706088535477877643381044008779910),(1574,11437445232199360462895),(1575,11437445226701466550279),(1578,1076486768202145926),(1579,15089819494550180372486),(1580,136903760986196),(1582,9187451443338951557268),(1584,16980590812),(1587,127557309145264),(1588,1108004270019068087),(1589,139102986404013),(1590,7785431311700773118084),(1591,1108004270018576531),(1592,2040009),(1596,1116979029250982008),(1597,1116985074954018856),(1598,135805256892580),(1600,1134999471584190504),(1601,123709555286176),(1602,1071986467646464175),(1607,9003002018649834405957),(1609,15200585535083281694728),(1610,1062977070509400240),(1615,1387141674270367764),(1616,16712007896),(1617,123709823844545),(1618,123709823844509),(1623,1071984270166999238),(1629,1581231),(1631,1044962122311262409),(1633,2150158272886700134584118252052486),(1634,123709823819969),(1635,2072764),(1636,16980123821),(1638,19948899517284195091136516),(1639,123709823836361),(1640,120960977617050),(1641,732948758678933967724783665156),(1642,2048231),(1643,123709823385745),(1645,123709823844557),(1646,123709555343553),(1648,14430150815),(1650,1008926177124515936),(1651,1108005919353659527),(1652,539799589239986660098893299854),(1653,2072796),(1655,16980590780),(1656,11363577188362316300317),(1657,1695934),(1661,1108004270019068039),(1662,120411020517574),(1663,123709488152759),(1664,122105418783589787157012521),(1665,1135012671898681519),(1667,8523368657784919343254),(1668,136905573990601),(1678,1121530463204942039),(1679,604184865207686419244234604676),(1680,1013430876934234269),(1689,15101264017),(1691,118211795820692),(1694,15101141151),(1695,1556591),(1699,1108003719927611415),(1700,206716307038249),(1701,117112082866324),(1705,6247145584145743035067464222392326),(1709,119687567288493311217205314),(1710,1067476821242126496),(1711,11363577191111095369757),(1720,8265123243004034785401),(1725,11437445230550093045801),(1727,1035941177416278159),(1728,1099008066618687525),(1732,2150098845719447346883892655210500),(1738,1135006070264832052),(1745,123158255108150),(1746,138551418126390),(1747,9298064316948259307644),(1751,130857454854342),(1752,1892550),(1757,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2606819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ba006c5b50a55 0x169c2f740138962 0x16c42d3849e80b7 0xbf4370895681e7) (w 0x5d614682928287 0x32ba006c5650019 0x1b24388871303b2 0x71e66a86810c8a)) (q (w 0x14ba0ecc03f1449 0xe3415f41ef81da 0x9ce227829e84df 0x41213ac21f16b1) (w 0x150a082c21f086a 0x161c0ae428589aa 0xa4e265867e82bb 0x9214fc37b05fd))) (q (q (w 0x2d9c0c240258392 0x128c20d417d82fa 0x7be21181ee857f 0x58a006c0eb0019) (w 0xa920b1c6ad0d66 0x192c35442a58cea 0x110c00742fd8cda 0x30c69b43578bb6)) (q (w 0xc0e213830286e3 0xdde323856f1941 0x64a1c8c0e70271 0x18841da419383d2) (w 0x2aec57a43939326 0xe4e4c983930742 0x26221cfc2c304f1 0x13e462043a186ee)))) (q (q (q (w 0x8a4151804c876f 0x1012151c34f171a 0x155c375434f89da 0x1a9c14d839e880b) (w 0x100a14dc3650d52 0xfa40af439f80c6 0x108e39e898882bf 0x24b4118c6f70461)) (q (w 0x4319898b0c5e 0x1c44399448582be 0x8d4026848b87b2 0x15c65f8c250d02) (w 0x12141e486ef0b4a 0x18cc4c1898b0bf6 0x24b4000862f0c6e 0x319a1e4c23d02be))) (q (q (w 0x2ba4243448589e6 0x1212243c3e91312 0x33246ca44858c92 0x261c378859102be) (w 0x121a251c92d0792 0x812260c98909f6 0x1214163824503fe 0x261c25184c08987)) (q (w 0xe7c46544a38792 0xb1c2d282eb1316 0x121a1cfc15f125a 0x1daa243c98909ea) (w 0x13060af84b10e7a 0xd742c080bb0af5 0x1d943e587490ff2 0x1eac3da822304fa))))) (q (q (q (q (w 0x118c6698403048e 0x22a44c6897f082e 0x2a3445587c90fee 0x1bf445088811146) (w 0x88e219821f0c6e 0x20dc60280bb0e99 0xc941118a7b0a42 0x1ac435586af0866)) (q (w 0x185c086861b094a 0x19ec340898b043e 0x26344bf866d0d4a 0x2a3445587c90fee) (w 0x1bf445088811146 0x121c26084a10c6e 0x1f241cf83c9130e 0x57c31b86fd1156))) (q (q (w 0x2ee4bd84a31306 0xcaa111c6811749 0xee438883df1a8e 0x1cdc3988a370d4a) (w 0x10bc544435d8de2 0x43430d804d01ea 0x87c1ae867b0d0e 0x18dc33782231316)) (q (w 0xe7c05d85911306 0x22843fb87c91102 0x260c31b86fd1156 0x57c496897b0946) (w 0x1361e489870de2 0x13205dcd951311 0x30c2a2404d867a 0x30f406486d28187)))) (q (q (q (w 0x142c061852d0b0a 0x30e2fd86f50dc6 0xaaa064c6f504e5 0x9ce19a82238cda) (w 0x1162005c00b0185 0xcd667e80c399ce 0x48609086f90a95 0x134439e83cb1325)) (q (w 0x17a4151435d876a 0xa8e1ae89890bce 0x1d0c4be804d0f1d 0x8a44c4839b130a) (w 0x1be4634404d8546 0x36c402b84568453 0x2ee02680ba8547 0xd76026873f1325))) (q (q (w 0xd744c186370f1d 0xd3a05dc0bb09f6 0x161466a435d8b4e 0x1344c98423069e) (w 0x264c27d84228737 0x33ec050439f809a 0xd3c3788cfd0b06 0x264c39e89890bce)) (q (w 0xd3e1cf839b009a 0x108a1cdca370e5d 0x2614026899306ba 0x2ec1a789870002) (w 0x1341d08990809b 0x1344267839a8177 0x25f43a080ba869f 0x1344c8815f0726)))))) (q (q (q (q (q (w 0x2ee5f58c4e809b 0x11021aec6f10875 0xd5c2a1439b8de2 0xe7e0398c6c86af) (w 0x2d3a1d0c6870795 0x18e406443c9882a 0xf7e1da8d948797 0x1362f9804d0bdd)) (q (w 0x16421efc53507bd 0x114c68344038de2 0x11063a089888847 0xafe23582bf08d1) (w 0x1cd42f182c3161d 0x114e36f82c38e16 0x1d8406d8b0b1655 0x11664378a8d10ea))) (q (q (w 0x14b2231c36b062d 0x89c67544878ad2 0x27d401f89f30742 0x89e39f874313fa) (w 0xbe01784b90859 0x1a9c398871304b9 0xd94147831684bb 0x147c25483f0862f)) (q (w 0x7dc23d44a38a42 0x10a430544a592ba 0x25b2214c6e50422 0x2702254c96b006a) (w 0x12e618688ad16d6 0x281a260c50304dd 0x11ea262c9fb006a 0x11ee33582ab1282)))) (q (q (q (w 0x26a263c00500c9 0x131c183409b8c86 0x16002894e89a3 0x7dc335864904ed) (w 0x18c403241fd83fa 0x9de3788b9c80cb 0x13562d385b11165 0xe62078c5b301e1)) (q (w 0x1b8c091439984d6 0xe1638883848247 0xa6a084c6d70211 0x7e416a429b862e) (w 0x68637181a085ab 0xcba082c6350209 0x18c450d432f81ba 0x18c44d144d993e2))) (q (q (w 0x26c0e344ef9336 0x88e20e8222838f 0x54007840d1b61 0x18bc65f84f98032) (w 0x13f604d85fb0002 0x1a8c31282b5016d 0x1466178826e8a2b 0x88c35b86810a29)) (q (w 0x431784fd0cda 0x71e0e385fb09f6 0xebc27c866d0b11 0x431781c70dee) (w 0x26e04d85fb09f6 0x9ba0e3c71119a9 0x71c04d416382c6 0x25e43198a1a8137))))) (q (q (q (q (w 0x5662d58158875f 0x258c1a4851912f9 0xc7e4dc831f0c66 0x42ec808f0e7e) (w 0x13f604d845f0a06 0x104c5e5858f03e1 0x2f469e85eb085e 0x140c01a856d031a)) (q (w 0x18cc4bc80bd89f6 0x401a84fd1436 0x58c4bd418d8136 0x23bc35483430cce) (w 0x1cfc4ca815905ce 0x13ec000862f0a06 0x18cc4b080351356 0x634000809b1346))) (q (q (w 0x26e4319896282b3 0x58c39f83ae82c7 0xf743378c9505be 0xe14388873503f6) (w 0x18bc01a81590de6 0x13c20acc09b0002 0x1a1c022841d01a6 0x13ec379895d04ba)) (q (w 0x18cc4bc81590c5e 0xd4000809b1436 0x286c3198979017a 0x2f604d8001006a) (w 0xb7c14682050159 0x19bc59a8c950d0e 0x12ac0fd416389f6 0x18bc0b184f71252)))) (q (q (q (w 0xc7c4ca8633063a 0x1cfc22f85d9011e 0x56404d80010a06 0x1cfc05e4159817a) (w 0x2f404789b8817b 0x1892047c09b02b2 0x1bbc3648b39056a 0x13b427a84f88137)) (q (w 0x18bc34081c7166a 0xcc439a40bd84d2 0x1c4412c823b149e 0x10b4004800f0056) (w 0x82435484ed09ea 0x20ec16f866f01a6 0x2f63178267017a 0x13dc032c065127d))) (q (q (w 0x145c000808f017a 0x1cdc0ca8b3881a7 0x566032868119aa 0x347a0b1c4ed09b5) (w 0x1a7c353866d049a 0x10b41278608831b 0x1adc361818d09ea 0x8ec59c80090e62)) (q (w 0x63639b85170576 0x14cc28f80db11c9 0x1f943f58a331096 0xd42c785ab0972) (w 0x6120cac2f10a06 0xa220f8c0cf03be 0x7c43ad8bcb0202 0x33441b583b302aa))))))) (q (q (q (q (q (q (w 0x7fc105819f032a 0x22c388873118fa 0x13d427f8015085a 0x20ec317803509da) (w 0x28dc069815909de 0x1cdc0b284d10772 0x404780bd00ca 0x55600480110a2e)) (q (w 0x2ae20f8c19519a1 0x77c0bd424d87d6 0x163c2e4824d019e 0xa245e5424f8a2e) (w 0x28cc134c3270a66 0x77c144c4b90fca 0xbc40f8824f0be2 0x18240ff820b033e))) (q (q (w 0x1adc361842d0116 0xa6c33682e908c6 0x55434f86a704ba 0x18bc28180350012) (w 0x34c0ac84ef1076 0x59426883b9146e 0x23c05e80650e6e 0x124a0aac5170002)) (q (w 0x27a03fc07f0c62 0x136c35382c105d2 0xd4144409f89da 0x6540a741f185e2) (w 0x8340cf849b03e2 0x13bc41d81ff0416 0x53e000808f00fe 0x146c42687f704d1)))) (q (q (q (w 0x33440cf858f05e2 0x11e418b84630636 0x18240198413085a 0x1adc361814f0d8e) (w 0x27c03f87110e62 0x6340aa845b117a 0x28dc1dc84d102ca 0x140c01a85350e6e)) (q (w 0x13bc41d80650c5e 0x34c28b80bd02b2 0x23fa04fc001011e 0x24920a7c8f70c62) (w 0xd4456873f1302 0x9bc4e0415581b6 0xd4000814f02aa 0x60a0aac2f10a06))) (q (q (w 0x1b3c0198609005e 0xdac2d582dd19a2 0xd240cf402f86ca 0x20ec317802f02aa) (w 0x1a1c03f80d309de 0x9e40b284d102b2 0x145c05e809f0d12 0xbe000808f00ca)) (q (w 0x78c04581df0301 0x8340cf8155032a 0xd9401781ff0416 0xee4268816506d6) (w 0x9e406984ef1076 0x1a1c03f80650d12 0x145c05e8159013e 0x552017c001011e))))) (q (q (q (q (w 0x54c0a885f103d6 0x53a019c08f0b0e 0x163c2d5824d01b6 0x180c349803319a2) (w 0x82c106819f085a 0x20ec317850303fe 0x1a2413c80d309de 0x56404f868700fe)) (q (w 0x2f1c36286c30d6e 0x19428b80bd005e 0x312a019c001011e 0x10b401586950012) (w 0x1b0c0198c7d0c0a 0x18bc0178bc70d6e 0x56441d80d300ca 0x23c0008517017a))) (q (q (w 0x67a015c09f0d12 0xd240ef81d502aa 0xb9c06984ef0be2 0x20ec01584f505fa) (w 0x428b80bd02b2 0x36c126402f811e 0x181c0ff820b033e 0x163c2dc84b5029e)) (q (w 0x13bc015866d005e 0x2f406981591076 0x431785030a2e 0x18dc4bc402b811e) (w 0xac4da402f93e2 0x912019c9bf1366 0x18f454e406597ce 0x329203fc6f50bf6)))) (q (q (q (w 0x1bc467d408b8b56 0x27e00985f2811f 0x25e205ec03f120d 0x7240a240d3807e) (w 0x27f40158a08828b 0x1120a7c5650ab2 0x13b4022415189ea 0x5661b482ae82ab)) (q (w 0x1cc20c0c0730721 0x128a0c1c6c70d9a 0xac51240218042 0xd34604418d86ee) (w 0x656512818d1426 0x13420cfcc091425 0xb9c47a89990cde 0x8d424580448393))) (q (q (w 0x1bbc4ae82310fb2 0xd7c65f8c090d02 0x18cc50d85fb00ae 0x18bc0ca8979005e) (w 0x6345098a250002 0x31120f8c61f032b 0x27c436b820d8ae2 0x6540f88a1b0c6a)) (q (w 0x2702118c62f12f2 0x84123424d86a2 0x28cc3e2884b1636 0xc443f287e90fd6) (w 0xbc416c821f15ca 0x8344f840218a06 0x68a106c195020a 0x1fc44e08d7b189a)))))) (q (q (q (q (q (w 0x140c16c80ff06a2 0x83407d82010406 0x1b5c3238a2113c2 0x93207fc2f1032a) (w 0x8045108d7b0006 0x68e4f082030ea6 0xf24126cd5b144d 0x1fc43fa8a8d1642)) (q (w 0x3ec0bf80ff0346 0xb644f08a21041a 0x140c0c68a1305e2 0x65432382030dae) (w 0x10d45b089f081ff 0x182463e85f70c32 0x28a43fc851b0826 0x1fd454688851642))) (q (q (w 0x315c0d187f10fe6 0x1b5c32380ff01aa 0x6544f08a2103fe 0xb644bc821f0462) (w 0x634509899305e2 0x5844e040ff8a06 0x91406e875306a2 0x2b6c3e2830d0622)) (q (w 0x278451087f10fe6 0x25e410f8231032a 0x140c4c982f105b2 0xdfc001416181fe) (w 0x68e51083511382 0x9141a88d011381 0x68c58b87e90f8a 0x278451080dd0ea6)))) (q (q (q (w 0x10540df8a2e8347 0xc443f28021082e 0x5846bd81a315ca 0x8c40ca89e11442) (w 0xbc416c8979043e 0x140c0c68a131326 0x414010416181fe 0x3fc0b080fb01aa)) (q (w 0x264c178823112f2 0x840f88a1a8043 0x1ce0398da68043 0x86010834b0329) (w 0x26aa07fc7110e69 0xd4c0ca80210682 0xc8455c4021832a 0x19c43b4161962e))) (q (q (w 0x3004504418d80de 0x14340188172832b 0x13ac226804510ee 0xfb4039848108fa) (w 0x88c21082330ace 0x286c01089fd0dc6 0x18bc01789790c66 0x18cc50d85fb032a)) (q (w 0x21da017c979005e 0x2bea039c1130216 0x53c326805b02aa 0x53e0ea834b144a) (w 0x55628685a714c5 0x6562b280ef0605 0x1a9a0d1c2b705d9 0x68c0dfc6a50bfe))))) (q (q (q (q (w 0x1cdc51b80d70a5e 0x13b42b286871a66 0xcdc1a28349029e 0x65402286e701de) (w 0x289206bca1302aa 0xd141a589c10e86 0x6561a28c08829f 0x2da06bc14f01ad)) (q (w 0x141c04840b78c72 0x53e292851f0a0a 0x290a0cac1951425 0x68e2ac810b0a26) (w 0x5420f8c27f0329 0x286c2f98b8d038e 0x27041e0832b043e 0x84504855912f2))) (q (q (w 0x1bf445587f7068a 0x44408a89251356 0x6541a4802f01ea 0x35c4fe80211412) (w 0x1b2c1428730841b 0x1bc42ac820d1486 0x27f40108a09032a 0x10a403c422381ae)) (q (w 0xd2409c804b031a 0x290c36781f10346 0x23cc11180451aba 0x28242ac86f1041a) (w 0x65406b89fd0042 0x104c18c860a8097 0x2a3402580cf0a42 0x1b3c28086bd1146)))) (q (q (q (w 0x88c0228d5d1486 0x1564378820d11e6 0x35c4fe80211412 0x335450d404b832a) (w 0x290c365804b1a92 0x28240ca8559041a 0x25e406b89fd0042 0xd2c512404b8692)) (q (w 0x2c32025c04b00f3 0xd94444831b0f92 0x1a241f3821f0152 0x28dc39a8a1b0cf6) (w 0x1b4421782d119aa 0x290c2a188e30d96 0x12c01786f103d2 0x84504834912f2))) (q (q (w 0x270403c80d713fa 0x4d4093812d033e 0x1e4025833713b2 0x7540cf40d78dca) (w 0xd1403c804b01ae 0x1c2c496839a8097 0x1cfc4c840799326 0x49e35e815881af)) (q (w 0x25f41c983770881 0x7820acc6fb02be 0x113c67f415f8dc6 0x656199873a831b) (w 0x6520cfc0e70565 0x185430c867b042a 0xf7c4c441958de6 0x25f20f0c1591322)))))))) (q (q (q (q (q (q (q (w 0x26443a1873d00f2 0x7844c3898902b2 0x1e42b2804c80f3 0x261c2ac804c83c3) (w 0x26440f089850056 0x35a026c07902b2 0x1bc40a440d782b2 0x176406b8993076a)) (q (w 0x13206bc97d00f2 0x176406b83e915d2 0x135c6bf404d80f2 0x1fdc3e4806480f3) (w 0x2e3460b4065842e 0x35e02d8cc50b62 0x1a920a4c9470879 0x1a1c2768737062e))) (q (q (w 0x33bc2d485b7182e 0x1c2c4a38c610cd6 0x7861a2804c82b3 0x7c606d838d193d) (w 0x3140a28c31182d 0x1f3c38c874c841b 0xf141e380f701fa 0x3d447d820d1236)) (q (w 0x35ec19481f105ea 0x87c45587f70ec2 0xbc44e58a031a92 0x2802106c345009a) (w 0x2da106c20d17fe 0x2de37786810bf6 0x2dc50080f91a91 0x8f410683b907b2)))) (q (q (q (w 0x3e61a2804d063a 0x3e607c834d12d9 0x3e607c833d133d 0x35a106c5a71945) (w 0x26d407c89f30aca 0x35e0ac8a090e7e 0x52438589470a39 0x1cf44da8a0901f3)) (q (w 0x35e06b89ff0e86 0x2baa0a4c3430099 0x282406b83e90e7a 0x299c18740d781f2) (w 0x85e06d82f10702 0x1d0c504815913fd 0x35e06b89b50e7e 0x112086c21f0219))) (q (q (w 0x166c4fe4159971a 0x5dc0d383948447 0xf5c1ca41778396 0x72e0898422834f) (w 0x8ce504802113f9 0x23ca127c5630dd5 0xb8c152425d8de2 0x23ec01588f884d3)) (q (w 0x280401589f6850b 0x164c1ca8b9e8513 0x23e20e6c1cd05b6 0x3e2146c5990b3a) (w 0xfc4ff40f9807e 0xace1bb8a12854b 0x18aa0aec15d02f5 0x8215ac683089e))))) (q (q (q (q (w 0x13215bc0351482 0x19c20742c18696 0x330a033c139033e 0x26042e985d5086e) (w 0xc7404c822d055a 0x4c1c7419f85e2 0x1a3439b40138ade 0x167c20a8346845b)) (q (w 0x140c154819f0fe2 0x7cc30685ee833f 0xe2c14f41f391e2 0x35406e831d0132) (w 0x54007815681ab 0x55e3a08a0881bb 0x1ae4157803d024d 0x17cc0ef85c8807b))) (q (q (w 0x49e24b848f0bd6 0x46628981190a89 0xa7e28185990a35 0xabe01a8b730041) (w 0x2b216cc6ed16f5 0x77c57d801309da 0x2942009c56f0116 0x1bec009890d055a)) (q (w 0xbc430f8971086a 0x22e1a089608027 0x4e37d8a7d0026 0x13413782f10115) (w 0x140c009834b11d6 0x4e2ec80350566 0xec2045c0e31595 0x2e3405640e38df6)))) (q (q (q (w 0x1172137c05b0c9a 0x10ac5b641c38386 0x8c639e8230855b 0x25e2159c0e318f5) (w 0xace37882b30876 0x25b425482310001 0x8c628b80e312ee 0x8c611889290565)) (q (w 0x1c2c02083a10115 0x25dc494873d12f2 0x34a045c6f101c6 0x25dc045896d0e7a) (w 0x22e118896b01c6 0x352a069c66f0805 0x164c5ef423181d6 0x145c0458a728567))) (q (q (w 0xba40f5826e85d3 0x33f2174c08b12de 0x2b40e38ce70142 0x7ac2308b8d09ea) (w 0xac4b686f10ab2 0x38c4bb82e912d6 0x25aa050c08b12de 0x1184137896d0056)) (q (w 0x38c4bb81eb0ada 0x22c4b780a109f6 0x28622182508117 0x2b62b384210341) (w 0x25ac00981a512d1 0x10144b686e9049e 0x33ac2db829c8027 0x22c4b141a18742)))))) (q (q (q (q (q (w 0x25b20d2c73f0117 0x6944bc803f0342 0x22a009c01312ee 0x22e009896f0e86) (w 0x6863448c850e65 0xfc4b686d515e9 0x258c640808b12ee 0x25bc045897701c6)) (q (w 0x3a402640138026 0x3a624b83348117 0x2f320d2c3010099 0x1b8c13942518d72) (w 0x9ce080810484df 0x13214ec34f08c1 0x3bc02642e98752 0xbf618d804c81df))) (q (q (w 0x132180c6e50099 0xd24026430d8dc2 0xc6619b804c8623 0x132105c20b0099) (w 0x844026420f841e 0xc6e18283548423 0x132109c3050425 0xdb4026431f9752)) (q (w 0xc9e244804c8643 0x132198cba70099 0x275c026433389ce 0xcde1828d02866b) (w 0x132060c0c10099 0xc141e841898312 0xa8618282a08687 0x5f21a2c3050811)))) (q (q (q (w 0x50c026417d860a 0x5560aa804c8287 0x2b2025c04b0099 0x1564074404d860a) (w 0xc161788cf0815b 0x41c1e283c70fa1 0x1e00387530f1a 0x2763128b6f0139)) (q (w 0x41e06d838d12cd 0x1d4a1a3c6f11835 0x78a196c2ff065a 0x1d0451241e38b56) (w 0x29321a5c03f0693 0x16c42d3801906e2 0x10341384355818e 0xae400a80f3001e))) (q (q (w 0x31c2d385b106aa 0x73c61840c78a16 0xc943588b1084e3 0x22843fb82b99102) (w 0x1c4439843559156 0xd401043698de2 0x16c42d38b5a8043 0xc9405d8006806b)) (q (w 0xdae35985070652 0x12721aac21f06a9 0x22841aa88810772 0xa16142890486ab) (w 0x9ac1d1815d0309 0x2b6c54682f882bb 0x63e0c78b1c85f3 0x87610e80fd0651))))) (q (q (q (q (w 0x63e178818f0651 0xdb623084b11945 0x107433686490c05 0x1574089813886e3) (w 0xa5c109413980d6 0x31f43a78c5d0062 0xc637f86c30d8a 0x281a1bfc351140d)) (q (w 0xd4c503438586ee 0x279c5738d08871f 0xc5c3504391940e 0x1abc595431796ae) (w 0x1fac441884b0c2e 0x23ec06d8d5f05f2 0x1a2410f82f10612 0xc5c4cf8c590cf6))) (q (q (w 0xd0453c858f06e6 0x191c084866b19de 0x25b430f8a01128e 0x1c2c50386e9071e) (w 0x27fc0ab838513fe 0x1b5c1c84109870a 0x187c50081090c6a 0xb041c7896d140e)) (q (w 0xd444da4109940e 0x35c084ca070212 0x26d406b837e82af 0xe1601f80d686ff) (w 0xe0c45685b51425 0xcf464f89a8871f 0xe7c2b388ae8723 0x1321c9c3ed038a)))) (q (q (q (w 0x13ac06e404d8c92 0xfb4286839b8962 0x372026c04d0726 0x2a5c23e84b3099e) (w 0x159c21086e30ca2 0x7141cf850d0d9e 0x4221d4c39307da 0x1321c2c385007e)) (q (w 0xe6c19a404d8752 0xfb42868393009a 0xcd631e8a7e809b 0x120423b806b0819) (w 0x11f403b83448727 0x71420689df0822 0x7bc210831f07da 0x19243718567009a))) (q (q (w 0xc7c1a980308737 0x19242b3804d0dc6 0x4043b140318842 0x26a43f282f1043e) (w 0x1d044df833d0722 0x33c09681c31246 0xe340848a191422 0x26fa096c905144a)) (q (w 0x4b44bb41c38e82 0x4b41a681c2825b 0x112c0188a11144a 0xcd423e85870b5a) (w 0xc7c1cd806b002a 0x48c25881730462 0x19241c984eb09f6 0x159c371804d03de))))))) (q (q (q (q (q (q (w 0xc60e2842107da 0xd3460482630645 0x16b427d851708be 0xe4c27584b1002a) (w 0x7141f686e303de 0x1ac324804d0246 0x4b601884210ace 0xe6e6a483551b49)) (q (w 0x1cf46048a1b005e 0x2d62017c42f0026 0x327c08087e51466 0x29c44d0891d043e) (w 0xe3439f89b7067a 0x25bc1918a0b11fa 0x144096802f13fe 0x161c2d6844b00aa))) (q (q (w 0x1ac00a833508fa 0x33c118851708be 0x13ec09184b102e6 0x7bc324839309d6) (w 0xc40e283ed0dc6 0x10842b3804d063e 0x171c03b8342805f 0x103424d841108fa)) (q (w 0xe4c25884fb005e 0x8c409181ef0c92 0xfb42b3804d063e 0xbe21086e3038a) (w 0xc6287850d01b9 0x1cfc18984e9136d 0xdc4672404d8d0e 0xbf202ac6c90e22)))) (q (q (q (w 0x154414840dd841e 0x155c06182d88247 0x138423240c38dda 0x36c17c412d882a) (w 0x357c35980be82e7 0x125c06140bf81b6 0x83c27b40c38c3e 0x53e266814e838b)) (q (w 0x19c456f81a10611 0x2b3c55c41ef89e6 0xd34009420f8dfa 0x3e61d280f88463) (w 0x2be216cc4710989 0x4a183c397060e 0xcb43e841498292 0xefc1dd831d0132))) (q (q (w 0xa341118906863f 0x2674015899e8447 0x82c009428d9342 0xc8e37d81088417) (w 0x65a196c2f91145 0x30cc588433583a2 0x42c08989de8687 0xa7e14f8020869b)) (q (w 0x21321b8c02f13f5 0xe4e15780631686 0x2682034c0690025 0x87c3e343978682) (w 0x1d7c0c7816a874b 0x2e426980a48753 0x79c13382e10732 0x157c36d41e780de))))) (q (q (q (q (w 0x28cc1d442678dda 0x282a170c7e50fd6 0xe6621784351b62 0xee45ff83551415) (w 0x204c15f8241023a 0xe6429e80fb0e92 0x18dc18e80990406 0x22a441788a11462)) (q (w 0x2d7c45587f70786 0x30140bf43a985e2 0xc7404c821f020a 0xa8c2d28b3c875f) (w 0xec631c8db10d02 0x2f7c1dc80df1239 0x282c4a585a507fe 0x1f3c47e8aed075e))) (q (q (w 0xb3c4db816106e6 0x1cfc55c8065162e 0x18dc506831d0132 0xbd43fb83c30f92) (w 0xbc45af88ab0ec2 0xc7c1d889b682c3 0x282c1208243023a 0xe644098b11057e)) (q (w 0xea435785090e92 0xf0c17a81610406 0x1f243b08881105e 0x22ac45088a90fee) (w 0x26429a800116be 0xbc44a58a0d063a 0x33920b0c63708be 0xda41e5863916de)))) (q (q (q (w 0x9064a585a50d02 0xf641ea81c9016d 0x32fc02a40b79296 0x9044a586390762) (w 0x2dc39986c90d72 0xa7202ac6810dde 0x8c07040b78ab2 0x238401588d68047)) (q (w 0x192c60340e191b2 0x90636e82c48393 0x17cc222869302bd 0x7ac37a8bb30c4a) (w 0x10440fd80050ab2 0x57e20581f91806 0x57c121c6390009 0xfe40df415f8816))) (q (q (w 0x3cc67986870be6 0x2ce20580b30a4e 0x13b424f81c70009 0x2ce213840b0166) (w 0x277c01f873f10ed 0x102c0598935049e 0x11fa059c15f10f2 0x21e405988690056)) (q (w 0x102a059c40b02be 0x12079c61f000a 0x1cf4205815f894a 0x3cc4ef80b310fe) (w 0x3ce43b84b70167 0x3cc01f835d10f1 0xfc43b41bf90ee 0x7260e48344849f)))))) (q (q (q (q (q (w 0x21fc091874313bd 0x2cc0df8873186e 0x48e127887910ee 0x21ca127c6550025) (w 0x48c1d5874306ba 0x125424888770936 0x15641fa429d81e6 0x126c1d582bf8de2)) (q (w 0x48c07984950922 0xa7643b829d10fe 0x104414e81c91165 0x124443b849b0166) (w 0xc8a0e4c0f3092a 0x5c079429d807e 0x2862ae80a0802f 0x9ba079c1fd08d9))) (q (q (w 0x1bc407441fd891e 0x9be2ac836c81d3 0x2b2162c6dd08f5 0x195c12940ad8de2) (w 0x79e00481e684a7 0xf920c8c1910041 0x69c0bb42cf8c6a 0xf635b803c82ef)) (q (w 0x2af2083c1070041 0x76c03341a78662 0xc761a8839080cf 0x1a0cfc19f0041) (w 0xd4c0094007909e 0xb7e16f8012863f 0x4a173c2e70025 0x18fc00943238c96)))) (q (q (q (w 0xcee19d80128663 0x4a16bc2d70025 0x1c4009407780ee 0x1b6036801280e3) (w 0x4a19fc33f0025 0x824009422f845e 0x95612a80128413 0x4a188c3110025)) (q (w 0x8f411b401384b2 0x8d611e8234846f 0x84a11cc23d0471 0x8f41764213847a) (w 0x8f611e831a84b3 0xc9407b82f71b11 0x1f9a176c3c10656 0x18402f82ed0666))) (q (q (w 0x20f410f8245048e 0x125424d83ab0802 0x90442e80170922 0x1f243fb860b03fe) (w 0x6fc43986fd1156 0x48c155887d0646 0x180c317864713be 0xc3420880b30cd6)) (q (w 0x21ea091c1c910ee 0x72420881230286 0x5e43b8017081e 0x1bc41fa41238e7a) (w 0x12442ac8d708287 0x50c00b84950936 0x6fe323814393be 0x38e071874110e5))))) (q (q (q (q (w 0x277a0e4c741002d 0x72443f8d1d0e7e 0x7260df8301002e 0x7260e481e110e5) (w 0x1824120c2970425 0x7240a186d70e9e 0x50e20880b3037e 0x6fe30482410c05)) (q (w 0x5c39e80e313bd 0xafc43f40e38286 0x78414540e381c6 0x1cfc11888728393) (w 0x90c0df4241802e 0x104405986e30286 0x21720a1c8790482 0xac2121c637005e))) (q (q (w 0xc5418781690406 0x6c297838d019e 0x48c43f800d0aca 0x103c21a87611102) (w 0x1443e88ab1142 0x21740df86390dfa 0x20f4200802f0dc6 0x90c00b84110166)) (q (w 0x8d2006c1430482 0x340e4401b8576 0x1a4c2f9400d802e 0xf2c0f586070c4e) (w 0x140fd807f0c72 0x38c2ac81f703f2 0x48c43f802b10f2 0x3443484110166)))) (q (q (q (w 0x3418f89de801b 0x191c0df82c0802f 0x277c20880b30dae 0x27c2006c017001a) (w 0x8240094017805e 0xd444dc407f85be 0xb5c13c40b38c3e 0x2b9c1ab40e385be)) (q (w 0x123c29a895913de 0xe0c64f4123892e 0x5a62ab89548287 0x12605c80490169) (w 0x1cfc05ac055136d 0x226044815c837f 0xd720aec73f1425 0x57405a41c99296))) (q (q (w 0x5763238a10816b 0x19ec3588bf317ad 0x28cc44080a91622 0x10ac19041f7843e) (w 0x7ee1a18d7a83f3 0x90620e86491745 0x24f20c8c1b50321 0x1c7a0aec6fb02ba)) (q (w 0x181426586671b76 0x1aac2fb8b2f0152 0x7ec1fe88bb110a 0xc0ff87f10fe6) (w 0x50c17a8b170fda 0x841c182f1043e 0x2cbc14980a883f7 0x28cc5188881189a))))))))) (q (q (q (q (q (q (q (q (w 0x7ea121c2f10fca 0x224c3a982430c8e 0x4141b0817f01f6 0x28344e782f1065e) (w 0x282c36b84350c6a 0x27d416085030c3e 0x27a41a889b702ba 0x5761cb831f18e2)) (q (w 0x284429a82a50169 0x20c0f340b582ba 0xbc0b089e883cf 0x44fa833d1342) (w 0x2d450581e10c66 0x284429a82a51426 0x284c131823102ba 0x14d40ae8a11054a))) (q (q (w 0x2d607882c28003 0x3c60df89f91425 0x57623784730a81 0x144457c82610536) (w 0x252c37883a119ca 0x10741304161998e 0x574354416182c2 0x100c104866f0c0e)) (q (w 0xb9c2428ce50a22 0x284c39f804d136e 0x18bc4a586f102c2 0x282c31889e90c66) (w 0x44ff404d81e2 0x402680d681e3 0x29e05388fc809b 0x1020aec1c90549)))) (q (q (q (w 0x9d411840418de2 0x6fe2a9854482c3 0x10620e4ccbb0729 0x301410741fb8de2) (w 0x35ec17a80070406 0x1f243fb82f1043e 0x3f437e88ab0ec2 0x3f648e823101ee)) (q (w 0x282c4a58a0d03f6 0x3f2121c53500aa 0x23f40f889f519c2 0x1545058a0d0486) (w 0x1bf445587610a6a 0x1bf445587f702c2 0x368c0f080551416 0x57402680f11426))) (q (q (w 0xc9c25881a080ab 0x1c2c33883390e4a 0xd9432740fd861a 0xccc18c893715f2) (w 0xa94378894b02bb 0x16b44fa41619426 0x268412d8ceb017e 0x1fdc3b08a8d1af6)) (q (w 0x282c6a488ab1146 0xda457c8cd50772 0x2fa121c70b054a 0x22ac4518761151a) (w 0x27e4505425b9a92 0x339461f89f504b6 0x29c15283a10486 0x26dc0b0824319ca))))) (q (q (q (q (w 0x284c15283a10e16 0x24dc16e82c2814f 0x58637885af13b6 0xe844a586df0169) (w 0x1a2418440b58de2 0x2fc191831711fa 0x1d84546866b198e 0x252c37e88ab1146)) (q (w 0x27d405386f1136e 0x57450982a5016a 0x1cfc50982a50de2 0x252c0268055136e) (w 0x2d6c3448368809b 0xe8437880fd064e 0x327c54c40558082 0x104c292884d0ec2))) (q (q (w 0x3522053c3230c0e 0xa5405380b5865a 0x26cc15089b901b6 0x1c2c2d68af919aa) (w 0x23c41b9858f0cd6 0x1041d08ceb0126 0x1aa205fccc700aa 0x2d419180a704aa)) (q (w 0x26cc15580db1372 0x2d6c61f84b50962 0x163c36e866b017e 0x33ac04988f106e6) (w 0x331c02a80410742 0x80407b800680ab 0x2a408682450086 0x1a7c354867b058e)))) (q (q (q (w 0x87c45088810f92 0x1bf445587f71af6 0x24e19686fc8087 0x1d0c01f805501ad) (w 0x156026873d02be 0x1ae11b806b1501 0x26ac1ff821f02cd 0x302419e81dd0462)) (q (w 0x29e025873d1436 0x1aa4352862f0d02 0x136405340bf8e7a 0x13cc02b873d014f) (w 0x44c2a540bf817e 0x1a9400a84cf146e 0x29a086c6f106d2 0x8cc05f810d0d02))) (q (q (w 0x13439e80550a2e 0x1a1c00a8ce70aba 0x8cc37880bf021a 0x13439e80550a2e) (w 0x145c0698232814f 0x29c39e8c0902be 0x26aa053c04d00aa 0x18c19e89e3043e)) (q (w 0x1aa05fca1b0c66 0x2fc4f8833d0226 0xbac34388e30146 0xb9c16d85a509d2) (w 0x7ec37880a7058e 0x57c60485170466 0x72402a804d0e7a 0x1cf402a8c0902be)))))) (q (q (q (q (q (w 0x105c666406b809a 0xbe429284c90712 0x1bf410788a3151a 0x278426c814901b6) (w 0x27c448382230072 0x28e28b833b1356 0x8bc1b482b50139 0xb9c05186810662)) (q (w 0x27628b82330de2 0x26ac35782ff06d5 0x80c19e8b2b0992 0xde43fb8a8d1102) (w 0x228c4508b3f0712 0x36c5af80b51156 0x18dc02b8a1b03c2 0x28844f089f1013a))) (q (q (w 0x241c28b82230042 0x1864241843e813b 0x1abc11083f1103e 0x2cac29284c90e96) (w 0x2cfc54688810406 0xe241bc88a31142 0x18cc06d80b51a92 0x278402b8a1b0096)) (q (w 0x117c01080391442 0x100c029807e8073 0xc4c24280151512 0xe4173824f00da) (w 0x88c483809d158e 0x57c28b823300d6 0x13402a8c090e7a 0x3022004c0090022)))) (q (q (q (w 0x1440d740398462 0x47c389834702b6 0x302c1ed81fb01fe 0x1bc4008815f124a) (w 0x27c421a839a8023 0x441bf8051805e 0x1cf44fe8c090e86 0x3692008c0390c66)) (q (w 0x10d42e88633047e 0x154c67d405386fe 0x27c402986f10a16 0x15c50d89fd005e) (w 0xe402b8a1b0022 0x302439e87430012 0xd52004c04d00aa 0x18cc0284011886a))) (q (q (w 0x286c01783b08073 0xdfc4fe815f0072 0x1cf402a8c090e86 0x5c4fe4039809a) (w 0x1fdc07a8274802f 0x154c45589ab16ca 0x286c0f08b5f073a 0x7f400740518de2)) (q (w 0x142c2a98073019a 0x14c28581be80a7 0x5c028868106d2 0x1cf401c86f113fa) (w 0x5e02680551812 0x2ffc1ec823506bd 0xcbc0214039867a 0xffc4f884470d36))))) (q (q (q (q (w 0xe54261866d124a 0x241c02281fb03ba 0x1abc2178b2b1512 0x1a2434386170c36) (w 0x9d407a87370cf6 0x1f2454688810772 0x228c450811d0fee 0x18cc6a4821f1156)) (q (w 0x26ac17880391436 0x28840af81e1067a 0x145c11986f10042 0x154604873d002e) (w 0x1a9a004c009009a 0x8c200bc687069e 0x13402a8c090012 0x1fdc10f894c8013))) (q (q (w 0xe645088811156 0x3c00a80190019 0x33ac2db85a9001f 0x35c00480158742) (w 0x31ac27b4019807e 0x13627a8b5a8087 0x2b42f5895502a1 0xb7c35440518ab2)) (q (w 0x142029c3230cde 0x14600c80090e7e 0x2b42f589550099 0x13600480510ab2) (w 0x14648388ad02e5 0x1440ef85b902b1 0x12c05686fd1146 0x13642c780090ab2)))) (q (q (q (w 0x13411380190e7e 0xe3406d809280a3 0x18c400c89c103e6 0x242ac89b11372) (w 0x1ae276812680ab 0x1b6191820b0c0d 0x1ce378808f1819 0x182c0e280391329)) (q (w 0x19ec1dc893500da 0x1b2c3678a370e6a 0x12d425d86fd00e6 0xf40358b5b00aa) (w 0x1bc40048559015a 0x26cc00c804d0b1e 0x1444d889b90c62 0x10942a4800c8073))) (q (q (w 0x2401c804d8346 0x8cc39f80328073 0x6400486fb0072 0x494156800c8073) (w 0x9dc285808f0346 0x1cc01e854d171a 0x142c2a680c7007b 0x323a028c0390012)) (q (w 0x137427a84650062 0x13da02ac9550bd6 0xfcc4d582c704da 0x2bec1dc892501be) (w 0x13b46798687037a 0x16d41c78045017a 0x238c02a85a70b62 0x242b285d91a66))))))) (q (q (q (q (q (q (w 0x203c50d8435000a 0x1bf4454882f1156 0x14439f804b01ae 0x1b601c86e30032) (w 0x1b2047c6b7150d 0x6439f89f109b2 0x9ac27b899480db 0x33c0b88761193e)) (q (w 0x17bc02a852d1062 0x2d6c38880310b1a 0x244aa85eb09ea 0x2d6c0aa838d0dc6) (w 0x17ac0f981d509ea 0x242b289550bde 0x15600c89c11362 0x5d4454841317b1))) (q (q (w 0x9b43648b5f00c6 0x1bcc27b873100a6 0x24e04780df132a 0x1e3c6a483550759) (w 0x35c21a80050126 0x233c4dc863100a2 0x2bec48983b91a66 0x1a1c01c80090aca)) (q (w 0x15401a84ed19e6 0x10d400280390012 0x26e4318805101ae 0xe4017806d1362) (w 0xf2c45e8044800b 0xaec0c540358c72 0xd7c01a8457099e 0x71c31c80571b62)))) (q (q (q (w 0x1a0439b8cd502be 0x1cfc00280190012 0x2cd404d87308033 0x6427d8643172e) (w 0x1a04004873f02be 0x22f200cc0050dde 0x71c5ad80358c72 0x1400480190d02)) (q (w 0x2fdc59a809a8073 0x13b431c80458d02 0x140048cd50072 0x8c4002c019126a) (w 0xe60f28c308033 0x14605b80ad001d 0x144002405584de 0x14004826f0012))) (q (q (w 0x1bf400889e480a3 0x35c144828d0056 0x176400c8ba100a2 0x13b414340118012) (w 0x1934106800e8033 0x33cc015c56503d6 0x1460048011000a 0x134417180190055)) (q (w 0x44002800900a2 0x13d433a86a48023 0x1462b28cdc8057 0x71c00784ed04d9) (w 0x2ffc26882e30d02 0xac00280090022 0x1a045ff84d105c6 0xcf400280090022))))) (q (q (q (q (w 0x169c0074011800a 0x14432685ef09da 0x42015c56503d6 0x320a008c00904fe) (w 0x7ac00840518ac2 0x32002c009000a 0x1502004c06900e2 0x1cdc3658c2d18aa)) (q (w 0x3a008c6f10e6a 0x2b403581df013e 0x3fc00740698ab2 0x34fc10c406d99e6) (w 0x7bc00740718772 0x1bc438583a102c2 0x44412e800e8127 0x10a04dc55d0142))) (q (q (w 0xdd423a800f0b5e 0x65c00740438742 0x33aa04ec1d1028a 0x13d4007409f858a) (w 0x3354364804507c2 0x32400740a1838e 0x3a051c68106d2 0x29e1d080fd06d2)) (q (w 0x2cc2051cb6f0145 0x2da41e98daf01c6 0x71c19886810dde 0x17340a78836816b) (w 0x1b2c21781f6816f 0x3d437885450a86 0xaf411c40bd84ea 0xc0417480dc817f)))) (q (q (q (w 0x13e02780be8193 0x24205fc703106d 0x15c00d405f80be 0xbc417a401b86be) (w 0x29c344832680af 0x8aa048c6f1198e 0xd400740a7810a 0x5a01ac681038e)) (q (w 0x1cc438980e30646 0x31c28580730d0e 0x5e26386f10a9a 0x1ce26383310141) (w 0x1b8c1564017802e 0x76c4b240a181da 0x3361918c66818f 0x17e232805f08d5))) (q (q (w 0x34e26386f108a5 0xd2206bc1fd1165 0x1b8c24340dd9386 0xf2c06b40df81d6) (w 0x131c021809281af 0x24e13380dc8087 0x3a061cccf0185 0x155c0b480c319b6)) (q (w 0x2ac138800e8187 0x156465240dd839e 0x3b619f89a881c7 0x13d400781c701d1) (w 0x3f62f5895509f6 0x24c1338a110ab2 0x16644e040938b1e 0xc1a086c9b3136e)))))) (q (q (q (q (q (w 0xf2c01a4111898e 0x156c1a68544823b 0x24142cd89fb0ad2 0x31841d383f70d96) (w 0x14d436e8abf0cd6 0x24c51289bf0b1e 0x142c06f411f9422 0x16642ce89fb120a)) (q (w 0x163c29a8a11023e 0x15642c785ee81bf 0x37c04989bf03d6 0x39467d800c81bf) (w 0x26cc285836f13aa 0x1bb42c788f10b36 0xd4404989b70abe 0xa4408640e581be))) (q (q (w 0x157c2c780e50d3a 0x24e04980df06a2 0x37c049858f0185 0xdec1c587ce8127) (w 0x2bc0cd85e48187 0xe8417d80d2815f 0x37e3a08a2501a7 0x28941d08c1f19d5)) (q (w 0x10c51240e58e82 0x13c61540438e82 0x13e03c81210da2 0xe52086c4c704f1) (w 0x131c1ee411f898e 0x49626387d88243 0x164a093c4c70b21 0x131c2d24149898e)))) (q (q (q (w 0x5462638406829f 0x6220acc4c70831 0x131c04b415b898e 0x2e263800a812f) (w 0xe7a0aec4c702c9 0x131c27b415f898e 0x59626381cc82c3 0x5da033c4c700cd)) (q (w 0x131c1594167898e 0x5ce26383b082d3 0x1120bbc4c703f5 0x131c0204045898e) (w 0x2d626380b48083 0x62048c4c70121 0x2c006418985ca 0x33a402781ac8017))) (q (q (w 0x1be408a88f303aa 0x33fc03c85590236 0x186421983ee809f 0x105c20a86af0176) (w 0x1fac42585251656 0xbe418287f11106 0xc7205dc0db05e2 0x1b8c06580cf05c2)) (q (w 0x15a4074850b0126 0x34c512838d0a6a 0x28446708923036e 0x26fc528821f120a) (w 0x2892065c9a91432 0x2ec1b9838d198e 0x27ec528821f0c6a 0x28740498a190196))))) (q (q (q (q (w 0x26a450889ef120a 0x35c050800a8197 0x142c29a85690396 0x1f403d82fe8017) (w 0x1a040a780a280fb 0x26fc06580a18c72 0x154051c9bf067a 0x7ac5c68035137e)) (q (w 0x1564df80a30ab2 0x181c10482a115f1 0x104c1f48cc70cd6 0x1fac42583230a4a) (w 0x27ec06d809305e6 0x28e482805501be 0x28c10f86350175 0x24c06f89fb0692))) (q (q (w 0x24141c089ef143a 0xb1c06640a380aa 0xee40de84f5042e 0x3f400888e10b92) (w 0x27ec00a895b015a 0x156402a8905002e 0x5e50c80a31422 0x28442ac850b0079)) (q (w 0x2f201eca190146 0x27ec17987e51466 0x156400b8635007a 0x27bc48280a31422) (w 0x15200bca1900aa 0x12ba01eca1101be 0x5c07640a389be 0x12c454488b2815b)))) (q (q (q (w 0x1e605880b900f2 0x139403180af07e5 0x4dc03c40af85a2 0x1b3c1144079826a) (w 0x3a400784b50c16 0x1e4675866b0742 0xa6414a80af11c2 0x331c4918161051e)) (q (w 0xe845f886dd19d6 0x5c4d481150382 0xbe43bc880b08b2 0x28444f78093015a) (w 0x27ec06d80550702 0x28441a48905007a 0x34c04f400f80aa 0x1545088349001e))) (q (q (w 0x3c03980ac801f 0x45413b800e807b 0x5600a800e80f3 0x6cc25a8d810495) (w 0x23842e483b91246 0x1b3c3378011009e 0x5844ad80fd0d7a 0x23cc03c80151486)) (q (w 0x18d44d481150df2 0xe044f78a19002e 0xf40078559120a 0x3e007811d00aa) (w 0x1040794015805e 0x9040148212802f 0x9744598269040a 0x9d41dc80f519e6)))))))) (q (q (q (q (q (q (w 0x7c43f28a331af6 0x27ec3248017144a 0x294419e89a9002a 0x3c2ae8905137e) (w 0x1ec16940159432 0x9943e787dd0e9a 0x4f411283f30502 0xe040c783c1027e)) (q (w 0x277a00bc2f1189a 0x26c08c84f3083e 0x93c378855d175e 0x5c0b7402980ee) (w 0x28cc3af880b02d6 0xbcc3f287eb15b6 0x24c06f89fb01b6 0x7041c08a1d13ba))) (q (q (w 0xa449180ed120a 0x284400a8a19001e 0x4640af8240802f 0x2d8c4918a450136) (w 0x27ec17987e51466 0x1574482821f01be 0x962014c6f1001e 0x331c2428075052a)) (q (w 0x19c40d08241040a 0x22cc1a483e90e16 0x454091825d1852 0x1bc400b80291352) (w 0x157422f8a19002a 0xb5200aca11001e 0x1e2c67e86cf1852 0x190c2248017803a)))) (q (q (q (w 0x134007855d002a 0x307c088400f801e 0xe8c05340158742 0x1bc40ee82eb024e) (w 0x4dc0988553002a 0x10e421980b6803b 0x10c423585e5082a 0x1fd4546882d10e2)) (q (w 0x18c31a87f10fe6 0x1a014c1bb09ca 0x1d8412380570406 0x3dc2f288750f92) (w 0x35ec13a821d0332 0x18c27281bb0052 0x1e178821f0c6a 0x27ec003801d11c1))) (q (q (w 0x277404985350aa6 0x26a40bb8923143a 0x3c00a8a25067a 0xa60448126803b) (w 0x142c2a2810b069a 0x5dc37881dd01d6 0x15142898066807b 0x31c22888b28083)) (q (w 0x49a027cc79025e 0x13c020834d03ce 0x27ec00388e105d6 0x289400e80e9007a) (w 0x248c19e89a9002a 0x26fc52886f102ee 0x28744ee80930a6a 0x1e4f78a19001e))))) (q (q (q (q (w 0x284400380e5001d 0x15740978240800f 0x4e463789de802b 0x9740c088b3002a) (w 0x7742ae845f0246 0x1c00789bf0de2 0xd3463c8028802b 0x5dc00a810b0226)) (q (w 0x3c4df81dd0de2 0x2844021800e802b 0x1e00a800707d2 0x15640718b8d030d) (w 0x1e007800703be 0x284003400b8016 0x27c5124015937e 0x2844003800b0e82))) (q (q (w 0x1cc003400b802a 0xaf411a40158016 0x113c2288163077a 0x38c0c3818d0d06) (w 0x3c0058559002a 0x157400b400b800e 0x1c00586430892 0x764503400784ce)) (q (w 0x1594181400b800e 0x560a3811e801f 0x7b200bc00702e5 0x9c4036401d8072) (w 0x2862014c6f307c6 0xbc401cc10502e6 0x281c4f7833d1352 0x31f2020c007007b)))) (q (q (q (w 0x140c28d80ff0826 0x192410289fb1166 0x2a3458b81ff005e 0x26a413a87f115b6) (w 0x3140038a07067a 0xec50c85dd07b6 0x1c50385d11246 0x140c1b840438082)) (q (w 0x1c503821f079e 0x6c545404f85e2 0x49418988b30e22 0x13c50c8283029e) (w 0x10c22f833d1352 0x1064df8a510082 0x10d431a82cf1925 0x2f52021c4e500c6))) (q (q (w 0x24140758165002a 0x163c2cc859d13f6 0x12b4246401583a6 0x3014011875702da) (w 0xc7458b846500be 0x1f243b0879d105e 0x87c0548889110e 0x286409d867b0c6a)) (q (w 0x177c2f081ab0e6e 0x172c2e7803b0a6e 0x3ec07a8a1d13ba 0x248c1ed81d30206) (w 0x281c19e89a90202 0x2fc38f4023800e 0xee20d86690146 0x11940d58587135d)))))) (q (q (q (q (q (w 0x128427088b30062 0x277428b86e30076 0x59c1db403b943a 0x36c482811f013a) (w 0x204c445803b13f6 0x33c60287490e9a 0x238418e805703ae 0x22e43e087e5104e)) (q (w 0x18d410f82cf0086 0x8c00b8a19086a 0x27bc06283db002a 0x3ec52880f513ba) (w 0x40449181d30206 0x281c020833d1352 0x5600589bf000e 0xb40a580e702f5))) (q (q (w 0x9a40a483fb0426 0x5144598485040a 0x19244fd84c1120a 0x5406283db005e) (w 0x40449181d30016 0x281c19e89a905e2 0x10407a89bf000e 0x6a40ac401594a2)) (q (w 0x248c00bc3db02d2 0x10c50c40238ba2 0x2f540eb814f11c2 0x248c080803c805b) (w 0xcf44d48023005a 0xe3448281dd0462 0x1c50389ef0016 0x2e00a8373137e)))) (q (q (q (w 0x1c51284c5005e 0x2e0406a83ce805b 0x5e00b89be8077 0x5c49181010075) (w 0xbc4fd85030b32 0x8c19e89a905e2 0xb41c689050462 0x26fc00a83730016)) (q (w 0x2e0038a07143a 0x43200ac06f06b1 0x6ac459809502a6 0x5e0e88335035a) (w 0x8e675810f05f5 0x1c503834b0015 0x193402d825e8017 0x7542b28afb005b))) (q (q (w 0xf60058a110077 0x23402e8215008d 0xc8c6a98013086e 0x1352009c1e911c2) (w 0x1b8c2968133171a 0x28442b280090a1e 0x2b6c0a180cf0016 0xfc51282a90fe2)) (q (w 0x26a4528803d1246 0x4a020c007140e 0xbc40058a1113ba 0x2c5c0ff87f30202) (w 0x281c15487f115b6 0x4e4d48a51000e 0x104009802d0be5 0x50c58b80d104fa))))) (q (q (q (w 0x1fc41638a2515b6 0x248c15486d9007e 0x1c5038381007a 0x15944f789a914a2) (w 0x2412009c00b1422 0x1594009802d91a2 0x181a009c00b1422 0x824337823b079a)) (q (w 0x54201ec32300fe 0x432020c0dd029a 0x2d40fa8257007a 0x67c4918271028e) (w 0x2c5088383143a 0x29444f784c1120a 0x27ec01089a905e2 0x4ac0038a070026))) (w 0x7b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,14905446628856175190060),(2,121),(3,14429388853),(4,9799016488),(5,136347495702581),(6,9798992004),(7,123709353992340),(8,1035946675981058238),(9,74961260029902398186496040),(10,1116972981668618360),(11,614079921712886417004654895224),(12,123708951101613),(13,127006412292137),(14,41210631921582847552719897488069410936),(15,2109625644049759195789689912344598),(16,8322211925),(17,1139547059462267000),(18,120956950651027),(20,123707340349597),(21,15101239489),(22,9150598489237646934044),(23,1745097),(24,117112150016204),(25,9150598488138068787264),(26,15503990990),(28,337595668891418004111750679687451310891030),(29,1117016416941498488),(30,614083851090780069373539688488),(31,2072663),(32,8302025712509031465108),(33,255044968012293730547548889105),(34,138004280434896),(36,7674638256168252833927),(37,16912449588),(38,15101255881),(40,123709353959584),(41,13960060968),(44,59847953106111429574983815),(50,130870057143776410199203876),(52,76170813151423672287297693),(53,1135030815652741327),(56,124825428261896388948254775),(62,17613609726801645126155907480527446029),(64,2040021),(69,10537312308),(71,2007278),(72,16980303924),(75,8301967165713405845640),(76,1491011),(78,7527127353424409182353),(85,123709823770784),(89,16710942784),(96,104465618534452),(97,14610384314609596538926),(98,13893116063),(100,801735851965055028),(112,9150598488138068394000),(119,14295408692),(120,15034138720),(124,16980385985),(130,31133049917338539434254358),(131,26297272802364132197392413),(132,14362280022),(134,12483674284),(139,824256599485046807),(144,12819292332),(150,99135754568062822179741766),(160,2150128559605231334346751075393563),(163,1433759),(170,123709756710964),(171,1753174),(173,783720903834050612),(174,12819202207),(176,1499308),(184,837758051981418645),(186,1099002567047127213),(188,9298154414233064145051),(190,5111711971772292256281481385705525),(191,14647106643980540108804),(193,1949875),(195,9150598491985956544632),(196,123708951077009),(200,255041945365640245854876196893),(201,123709823844497),(202,886422498856947899816890613830),(206,1878109352683544658),(207,2150150845246279905318837460312095),(210,12013690932),(211,102767844923409111796301876),(225,1116998269093740641),(227,1892571),(240,1581108),(241,123709756252305),(248,11363757346091440709661),(250,88517128732700),(252,118211795263540),(259,1315079681447600132),(264,11074052148),(278,15503843518),(281,138552828133500),(283,1035927981531652137),(286,1116998272918396969),(288,118761014763656),(293,2109551357672841624852033526038545),(294,65803722637912206327439342975991750722),(296,138004548583588),(297,490934144717930540),(299,842261101920100502),(307,2040023),(313,31133049917338539434254367),(319,15101141152),(322,9150598488138068492316),(334,16980582614),(335,1531277205459083332),(337,127007955992776),(339,15975740591099454292000),(343,1531271707766267924),(347,1531277205459083284),(348,8377402720568368475406257415856166),(352,2039860),(356,14905446628855839596585),(357,103064763508823717417771046),(364,9335169517714041733240),(380,15384998935372755279892),(382,9002857882567748780084),(384,2007092),(392,426024),(396,1499188),(399,2039848),(407,25692699261630871540932613),(411,1135012671898640437),(415,1499176),(421,1116958684795822145),(422,1117010915222388856),(429,16710983744),(433,126035017979635242799349786),(443,2040033),(446,14020088505352482938909),(450,2072790),(457,17281728725311295388871088463302262801),(466,2109625638609076444636702149255176),(484,12544222866021097775177),(554,1035945575865450695),(588,2150190453584401461496005454520324),(595,136902620020800),(608,4612077878327770497053),(610,1139547059529613432),(618,9150598491986426708088),(692,119311306784854),(766,2695489),(771,129757942939812),(783,2040039),(820,200118431744044),(843,124824616379946375282081811),(876,26296534901074886576562205),(937,1823994134176776196),(943,3514653),(993,3449129),(1015,62870636653085369849487502),(1045,3449161),(1063,67),(1113,1117012568181407864),(1117,3416445),(1128,123709555384477),(1194,123709823844559),(1197,15101255825),(1299,12618036868861838114889),(1305,3383607),(1313,118761685926038),(1320,8053588008),(1327,119305065463880),(1350,3416405),(1389,3416373),(1405,123709555343519),(1410,136903425425460),(1419,1387141674270367780),(1434,130857454665901),(1450,11437373174605322436639),(1475,8560302678878136598664),(1477,31133234447846165530722324),(1478,123709555335328),(1560,123708816752797),(1562,2109531549725444853037173026586632),(1592,2040009),(1601,123709555286176),(1640,120960977617050),(1641,732948758678933967724783665156),(1642,2048231),(1643,123709823385745),(1657,1695934),(1680,1013430876934234269),(1689,15101264017),(1694,15101141151),(1709,119687567288493311217205314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2606819 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x95c2f380530219 0xf40048129004a 0xbc4260890503ea 0x28740cf8923028e) (w 0x26a452880210706 0x2c508801313f6 0x264f78007140e 0x24690806b030d)) (q (w 0x67c2608923120a 0x27ec26280210706 0x281c50e89ef0026 0xbc4003800b1422) (w 0x34f4004c9a914a2 0x22009c00b1422 0x77c6414025805e 0x944fd8107120a))) (q (q (w 0x15b400989230782 0x281c4d48a510012 0xcfc0058a11000e 0x4e21a83a48013) (w 0xb44012cd3311c1 0x1c50386d9007b 0xec49185650012 0x2c508802b137e)) (q (w 0x2c5088565005a 0x31400e402b9352 0xe44f7401d87b6 0x1c50389a905e2) (w 0x74491402d8012 0x77c01680f50202 0x26a417884c1120a 0x281c01589fb0042)))) (q (q (q (w 0x760058a11000e 0x8f2009c6350025 0x29200ec009003a 0xa3c04287ef0092) (w 0xae0c2817d066e 0x45a016c33d0039 0x2e2c1778923042a 0xe626081910726)) (q (w 0x11e4fd80db0b46 0x28440038a070aca 0x18d4482801d0016 0x26fc00482d113de) (w 0x5c42f74049805a 0x22cc0188cd10a5a 0x17ac0b084f504d6 0x255400e803b0dc6))) (q (q (w 0x124023800b1422 0x1c503803f144a 0x27bc31a8905003a 0xb44df800905a2) (w 0xfe2d984c48063 0x1264129814106c5 0x119c12484e30436 0x22ec41587c30e3e)) (q (w 0x202c40682030826 0x92c364870102ea 0x23c13d801907e6 0x1a1c0b083b90e62) (w 0x135449184bf19e6 0x1bcc50e89dd0076 0x281c21a8381003a 0xb444f780630c6a))))) (q (q (q (q (w 0xb44df81bd0012 0xfc512858f120a 0x2c5088a190062 0x36c01c4019800e) (w 0xfc512801913f6 0x281c16880310b1e 0x740058a11000e 0x18d401689bf120a)) (q (w 0x664f780091432 0x34ca011c0230989 0xf8c0ca40318aca 0x1ac4491888301ea) (w 0x13040c882f91716 0xc44fd80db0b46 0x10d431a801911c2 0x28440048a071432))) (q (q (w 0x26fc1c089ef0016 0x8c5128905005a 0x11200cc007003a 0x642768cd50c72) (w 0x284401a800b1422 0xfca00cc0190016 0x18d41dc846b0bfa 0x1c4450c8735086a)) (q (w 0x30c426e88b3038e 0xb440dc80ab0be2 0x27bc0048a0700c6 0x1c16c8a250706) (w 0x248c379833d137e 0x640ef801d0052 0xaa016c00b1422 0x64c45980870262)))) (q (q (q (w 0xb447084ff03c6 0x77c16c833d0156 0x7400c8029000e 0x942015c00b1422) (w 0x202c0ff866f033a 0xb440dc83f30496 0xb6451283830012 0x248c19e89bf03be)) (q (w 0x27ec281858f0052 0x1c50389ef0b6a 0x1bcc3988cf30772 0x5843438b350c5e) (w 0xac0c384ed003a 0xa60058a110032 0x584014818911c1 0x7400c802b030e))) (q (q (w 0x5ba00cc00b1422 0x1a5c3af832900fa 0x1f943f583c51466 0x36c2d181f1020e) (w 0x1441c689fb0a06 0x26fc0f580f9144a 0x26a417881010db2 0x1c5038a1d13ba)) (q (w 0x640058a110012 0xa9c426401d8366 0x104c2c285230e6a 0x2e1c2e4850301b6) (w 0xbc324824113f6 0x24141c08007140e 0x15b427d85eb0b1e 0x6cc0058a110032)))))) (q (q (q (q (q (w 0xb4400e80230de6 0x248c00481eb137e 0x6400389051a7a 0x9fc099800b1422) (w 0x940058a110032 0x2c50880190ada 0x760ef827e8013 0x2c50880190012)) (q (w 0x2e1a889948013 0x9ca00cc3511365 0xd44489402385e2 0x2cd409040238046) (w 0x8ca012ccf30d0e 0xc7c00440298e82 0x2404080188057 0xb604080088033))) (q (q (w 0x64016829d0051 0x2200cc0070012 0x64014c0f106ee 0x57404e4019800e) (w 0x10c337866d119e 0x7fc2098d5b0c0e 0x2a3458b829f0792 0x23c4011835b15b6)) (q (w 0x191c1a880210982 0x2cc082817f01ea 0xbc4281832f0012 0x1c08480190056) (w 0x4b41264023909e 0x10d4281882910a2 0x19442b8a26805b 0xf24061830b1ab6)))) (q (q (q (w 0xb45468023056e 0x2cc31a810502fe 0x84427800906b6 0x1c0848503065e) (w 0x1d0400c802b05e2 0x6400381090042 0x241a0800a8047 0x42401087410046)) (q (w 0x1c0148019000e 0x8e3a080f08017 0x240058c71094d 0x42401080010e82) (w 0x241bb8019000e 0x9400d4001800a 0xa8c31c84ed045a 0x13b40228cd4800f))) (q (q (w 0x40484009806a 0x66000804b0017 0x400c83850095 0x6e2b288d08033) (w 0x290a010c0010621 0x15a428581f9069a 0x8a012c0010212 0x18d461a40238a6a)) (q (w 0xe1c03182d1043e 0x241447081b11432 0x6c6998b8d000e 0x15940aa800f1166) (w 0x3bc00c83c10046 0x7844df802f13de 0x4a003c0010a6a 0xae2007c06305a2))))) (q (q (q (q (w 0x7840e140139466 0x14d407880190002 0x9400389230076 0x26a2003c021000a) (w 0x400280070632 0x1ac4359801e800f 0x6e21a821f020a 0x184123802708d1)) (q (w 0x1a00fc8270f82 0x12a003c0010582 0x40ab800b0e82 0x140f089be8017) (w 0x2e000800b0047 0x8c00580050695 0x1c582400b8002 0xb0400540238002))) (q (q (w 0x144fd400b8002 0xbf2011c0070046 0x40d240258002 0xa60008300804f) (w 0x842015c001040d 0x40d3402d8002 0xc60008318805f 0x30201ac00119a5)) (q (w 0x40ad40398002 0xfe00082c08077 0x782021c0010115 0x406440458002) (w 0x11e0028a108003 0x3c400282671421 0xe1c61a40498016 0xee416881bd00c6)))) (q (q (q (w 0x1a400888e1120a 0x26fc4f7863512b6 0x99c2ac804d000a 0x87c38a860f000e) (w 0xf41f94011808a 0x741428387036a 0xf045aa8a331012 0x15b401f8d3d1246)) (q (w 0x3484491401d800e 0x2e3400d81870202 0x77c01f89ef0c6a 0x43438182807b) (w 0x51c020803b030e 0x6c07a81011246 0xf42b78a5f0c6a 0x3c07040018086))) (q (q (w 0x248c57d8d3309ba 0x27bc31a801b0202 0x5a007c007007e 0xdc25e808302ba) (w 0x115402c800d005a 0x75466b8015012e 0x4e10f8012801b 0xb34164866906f9)) (q (w 0x5740d54015911e 0xac012827b02f2 0x9c00a824503fe 0x18c4708cd7001a) (w 0x4c45c87c1006a 0x104c20a87530f66 0xabc28d802f01b2 0x1c5430780290596))))))) (q (q (q (w 0x28742818045043e 0x40c07a85a3086a 0x40449181d501f6 0x92006c6350036) (w 0x43401c81ff06ce 0xc164827b048a 0x210c00f802f0ea6 0xeec03881ab0f82)) (q (w 0x51c11b800d0772 0x40407d892303aa 0x10d400d80f50206 0x297c50e82850c6a) (w 0x74000800f0ade 0x87c307800b0052 0x26400281090a06 0x840248011000e))) (q (q (w 0xca000c0230032 0x1240088001007e 0x8400c8007008a 0x282c30f80468003) (w 0x22001c0010016 0xfc0008a190c72 0x26a2000c0050006 0xc40008005007e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h64 h76 h92 h111 h114 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2606819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z4126,Z894,Z894⟩,Z1659,(R u114 Z2586 114)⟩,⟨⟨(R Z272 u5 5),Z3784,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1079 21),Z1870,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,(R u121 Z1271 121),Z2064,Z3105⟩,⟨⟨Z721,Z4037,Z721,Z721⟩,Z1512,Z2299,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z946,Z4158,Z946,Z946⟩,(R u114 Z1752 114),Z2639⟩,⟨⟨(R Z349 u69 69),Z3858,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),Z1905,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z557,Z3976,Z557,Z557⟩,Z1355,(R (R Z2141 u44 44) u58 58),Z3194⟩,⟨⟨Z748,Z4056,Z748,Z748⟩,Z1539,Z2347,Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,Z992,Z1788,(R u120 Z2678 120)⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z622,Z3995,Z622,Z622⟩,(R u92 (R u76 Z1430 76) 92),(R Z2217 u111 111),(R u64 Z3280 64)⟩,⟨⟨Z793,Z4077,Z793,Z793⟩,Z1559,Z2375,Z3508⟩⟩,⟨⟨⟨Z157,Z3746,Z157,Z157⟩,(R u21 Z1050 21),Z1819,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z481 u12 12),Z3915,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1222,Z2022,(R u121 Z2979 121)⟩,⟨⟨Z678,Z4018,Z678,Z678⟩,(R u21 Z1467 21),Z2260,Z3339⟩,⟨⟨Z817,Z4099,Z817,Z817⟩,(R u127 Z1597 127),(R u64 Z2445 64),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z922 114),Z4131,(R u114 Z922 114),(R u114 Z922 114)⟩,(R u37 (R u1 Z1678 1) 37),(R u114 Z2591 114)⟩,⟨⟨Z290,Z3792,Z290,Z290⟩,(R u21 Z1083 21),(R u37 Z1879 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u76 Z539 76),Z3961,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1296,(R u57 Z2080 57),(R Z3129 u63 63)⟩,⟨⟨Z731,Z4041,Z731,Z731⟩,Z1517,(R u101 Z2320 101),Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,(R u114 Z1757 114),Z2644⟩,⟨⟨Z375,Z3863,Z375,Z375⟩,(R u21 Z1140 21),(R u37 Z1910 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u76 Z600 76),Z3982,(R u76 Z600 76),(R u76 Z600 76)⟩,(R (R Z1365 u28 28) u59 59),Z2164,(R Z3207 u128 128)⟩,⟨⟨(R Z772 u111 111),Z4062,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1543,Z2358,Z3475⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),Z1799,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R u65 Z446 65),Z3899,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨⟨Z645,Z3999,Z645,Z645⟩,(R u92 (R u76 Z1434 76) 92),(R Z2221 u111 111),Z3318⟩,⟨⟨(R u76 Z804 76),Z4082,(R u76 Z804 76),(R u76 Z804 76)⟩,(R Z1575 u63 63),Z2380,Z3515⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3756,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1061 85),(R Z1842 u44 44),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u76 Z497 76),Z3942,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u120 Z1227 120),Z2042,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z690,Z4022,Z690,Z690⟩,(R u85 Z1484 85),(R u76 Z2265 76),Z3352⟩,⟨⟨(R u76 Z821 76),Z4105,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1606,Z2476,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z929 114),Z4138,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u101 (R u65 Z1704 65) 101),Z2604⟩,⟨⟨(R Z326 u5 5),Z3817,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1105 85),(R u101 Z1890 101),(R u127 Z2852 127)⟩,⟨⟨(R u76 Z545 76),Z3965,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2102 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z737,Z4047,Z737,Z737⟩,Z1524,Z2330,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1770,Z2655⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,(R u21 Z1145 21),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z3986,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u92 Z1376 92),Z2168,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z777,Z4067,Z777,Z777⟩,Z1547,Z2366,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1020 92),Z1809,(R u114 Z2689 114)⟩,⟨⟨Z465,Z3904,Z465,Z465⟩,Z1199,(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z654,Z4006,Z654,Z654⟩,(R u92 (R u76 Z1439 76) 92),Z2252,Z3323⟩,⟨⟨(R u76 Z808 76),Z4086,(R u76 Z808 76),(R u76 Z808 76)⟩,(R Z1579 u63 63),Z2389,Z3524⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3762,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1066 85),Z1851,(R u120 Z2793 120)⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,(R u57 Z1239 57),Z2048,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z698,Z4027,Z698,Z698⟩,Z1496,(R u76 Z2269 76),Z3384⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4112,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u64 Z1626 64),(R (R Z2485 u111 111) u128 128),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z4151,Z942,Z942⟩,(R Z1735 u50 50),(R Z2618 u59 59)⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u120 Z2892 120)⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,(R u92 Z1328 92),Z2135,(R u64 Z3162 64)⟩,⟨⟨Z743,Z4052,Z743,Z743⟩,Z1532,Z2341,Z3454⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,Z985,Z1775,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z613 76),Z3991,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u92 Z1424 92),(R (R Z2191 u44 44) u59 59),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z785,Z4072,Z785,Z785⟩,Z1553,Z2370,Z3500⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,Z1038,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,Z1216,(R u101 Z2000 101),(R u121 Z2975 121)⟩,⟨⟨(R Z668 u69 69),Z4012,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1452 21),(R u76 Z2256 76),Z3328⟩,⟨⟨Z813,Z4093,Z813,Z813⟩,(R u127 Z1588 127),Z2435,Z3543⟩⟩,⟨⟨⟨Z190,Z3767,Z190,Z190⟩,(R u85 (R Z1075 u69 69) 85),Z1866,(R u114 Z2797 114)⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,(R u57 Z1251 57),(R u120 Z2053 120),(R u121 Z3041 121)⟩,⟨⟨Z707,Z4032,Z707,Z707⟩,Z1506,(R u37 Z2284 37),Z3393⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4119,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1640,(R Z2511 u50 50),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4127,Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),(R u114 Z2588 114)⟩,⟨⟨Z285,Z3786,Z285,Z285⟩,(R u21 Z1080 21),(R u37 Z1873 37),(R u120 Z2838 120)⟩,⟨⟨Z532,Z3956,Z532,Z532⟩,Z1282,(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨Z722,Z4038,Z722,Z722⟩,Z1513,(R u101 Z2307 101),Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,Z4159,Z954,Z954⟩,Z1753,Z2641⟩,⟨⟨(R Z350 u69 69),Z3859,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u120 Z2908 120)⟩,⟨⟨Z558,Z3978,Z558,Z558⟩,Z1358,(R Z2142 u58 58),Z3204⟩,⟨⟨Z749,Z4058,Z749,Z749⟩,Z1540,Z2348,Z3469⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1001,Z1796,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z434 65),Z3892,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨(R Z642 u5 5),Z3996,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1431 92),(R Z2218 u111 111),(R u64 Z3283 64)⟩,⟨⟨(R Z798 u12 12),Z4079,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1561,Z2376,Z3510⟩⟩,⟨⟨⟨Z160,Z3749,Z160,Z160⟩,(R u21 Z1057 21),Z1822,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z486 76),Z3916,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u120 Z1223 120),Z2024,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z681,Z4019,Z681,Z681⟩,Z1470,Z2261,Z3341⟩,⟨⟨Z818,Z4100,Z818,Z818⟩,(R u127 Z1598 127),(R u64 Z2451 64),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z924 114),Z4134,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2592 114)⟩,⟨⟨(R Z296 u69 69),Z3810,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1102,(R u37 Z1885 37),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z542 76),Z3962,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1305,(R u121 Z2093 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z734,Z4043,Z734,Z734⟩,Z1518,(R u101 Z2322 101),Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u114 Z1758 114),Z2645⟩,⟨⟨Z376,Z3864,Z376,Z376⟩,(R u21 Z1141 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z3983,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R (R Z1366 u28 28) u59 59),Z2165,(R Z3208 u128 128)⟩,⟨⟨(R Z773 u111 111),Z4063,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1544,Z2359,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),Z1800,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R u65 Z449 65),Z3901,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨Z647,Z4000,Z647,Z647⟩,(R u92 (R u76 Z1436 76) 92),(R Z2222 u111 111),Z3319⟩,⟨⟨Z805,Z4083,Z805,Z805⟩,(R Z1576 u63 63),Z2383,Z3517⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3757,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1062 85),(R Z1843 u44 44),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨(R u76 Z498 76),Z3943,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u120 Z1228 120),(R u120 Z2043 120),(R u121 Z3027 121)⟩,⟨⟨Z694,Z4023,Z694,Z694⟩,(R u85 Z1487 85),Z2266,Z3359⟩,⟨⟨(R u76 Z822 76),Z4107,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1608,(R (R Z2482 u111 111) u128 128),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,Z4139,Z930,Z930⟩,Z1712,Z2610⟩,⟨⟨Z331,Z3821,Z331,Z331⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z547 76),Z3966,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1313 u58 58),(R u121 Z2106 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z740,Z4048,Z740,Z740⟩,Z1527,Z2335,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,Z1771,Z2656⟩,⟨⟨Z401,Z3870,Z401,Z401⟩,Z1154,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3987,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1393,Z2169,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z779,Z4068,Z779,Z779⟩,Z1548,Z2367,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,Z1811,(R u120 Z2690 120)⟩,⟨⟨Z466,Z3905,Z466,Z466⟩,(R Z1205 u56 56),(R u101 Z1988 101),(R u121 Z2945 121)⟩,⟨⟨Z660,Z4007,Z660,Z660⟩,(R u92 (R u76 Z1440 76) 92),(R u76 Z2253 76),Z3325⟩,⟨⟨(R u76 Z809 76),Z4089,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u127 Z1583 127),Z2395,Z3525⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3763,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1068 85),Z1855,(R u120 Z2794 120)⟩,⟨⟨Z510,Z3947,Z510,Z510⟩,(R u57 Z1242 57),(R u120 Z2049 120),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z701,Z4028,Z701,Z701⟩,Z1500,Z2270,Z3385⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4114,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1627 u28 28),(R (R Z2486 u111 111) u128 128),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z943,Z4152,Z943,Z943⟩,(R Z1737 u50 50),(R Z2619 u59 59)⟩,⟨⟨Z344,Z3833,Z344,Z344⟩,(R u85 Z1111 85),(R u101 Z1898 101),(R u120 Z2895 120)⟩,⟨⟨Z554,Z3971,Z554,Z554⟩,Z1339,(R (R Z2138 u44 44) u58 58),Z3168⟩,⟨⟨Z744,Z4053,Z744,Z744⟩,Z1533,Z2342,Z3456⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,Z1782,(R u114 Z2675 114)⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R u121 Z2932 121)⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,(R u92 Z1425 92),(R (R Z2193 u44 44) u59 59),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z786,Z4073,Z786,Z786⟩,Z1554,Z2371,Z3501⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,(R u21 Z1044 21),Z1815,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R u120 Z1217 120),(R Z2009 u111 111),(R u121 Z2976 121)⟩,⟨⟨(R Z669 u69 69),Z4013,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1456 21),Z2257,Z3331⟩,⟨⟨(R u76 Z814 76),Z4094,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u127 Z1589 127),Z2437,Z3545⟩⟩,⟨⟨⟨Z258,Z3769,Z258,Z258⟩,Z1076,Z1867,Z2806⟩,⟨⟨Z528,Z3951,Z528,Z528⟩,Z1256,(R u120 Z2054 120),Z3052⟩,⟨⟨Z718,Z4034,Z718,Z718⟩,Z1507,(R u37 Z2287 37),Z3399⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4121,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u92 Z1643 92),(R u121 (R u114 Z2516 114) 121),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3612,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z906 u50 50),Z4128,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u37 (R u1 Z1672 1) 37),(R u114 Z2589 114)⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,(R u21 Z1081 21),(R u37 Z1875 37),(R u120 Z2839 120)⟩,⟨⟨(R Z533 u12 12),Z3958,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1288,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨Z723,Z4039,Z723,Z723⟩,Z1514,(R u101 Z2310 101),Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,Z4165,Z956,Z956⟩,(R u114 Z1754 114),Z2642⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z592 76),Z3979,(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),(R Z3205 u128 128)⟩,⟨⟨Z753,Z4059,Z753,Z753⟩,Z1541,Z2353,Z3470⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1011 u28 28),Z1797,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3896,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 (R u76 Z1432 76) 92),(R Z2219 u111 111),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R Z800 u12 12),Z4080,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1565,Z2377,Z3512⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3752,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1839 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z489 76),Z3940,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u120 Z1224 120),Z2029,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z684,Z4020,Z684,Z684⟩,(R u85 Z1475 85),(R u76 Z2262 76),Z3345⟩,⟨⟨Z819,Z4103,Z819,Z819⟩,(R u127 Z1599 127),(R Z2457 u44 44),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z925 114),Z4135,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2593 114)⟩,⟨⟨Z305,Z3813,Z305,Z305⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R u127 Z2849 127)⟩,⟨⟨(R u76 Z543 76),Z3963,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1519,(R Z2325 u111 111),Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1760,Z2646⟩,⟨⟨Z377,Z3865,Z377,Z377⟩,(R u21 Z1143 21),(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3984,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R Z1367 u59 59),Z2166,Z3209⟩,⟨⟨(R Z775 u111 111),Z4065,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1545,Z2361,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1016,Z1801,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z450 65),Z3902,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1193,(R u37 Z1973 37),(R u121 Z2941 121)⟩,⟨⟨Z648,Z4003,Z648,Z648⟩,(R u92 (R u76 Z1437 76) 92),Z2250,Z3321⟩,⟨⟨Z806,Z4084,Z806,Z806⟩,(R Z1577 u63 63),Z2386,Z3519⟩⟩,⟨⟨⟨Z177,Z3758,Z177,Z177⟩,(R u85 Z1064 85),(R Z1844 u44 44),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u76 Z500 76),Z3944,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1229,(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨⟨Z695,Z4024,Z695,Z695⟩,(R u85 Z1490 85),(R u76 Z2267 76),Z3372⟩,⟨⟨Z830,Z4109,Z830,Z830⟩,(R u64 Z1615 64),(R Z2483 u111 111),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z4148,Z936,Z936⟩,Z1723,(R Z2615 u59 59)⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,(R u85 Z1107 85),(R u101 Z1894 101),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z548 76),Z3967,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2109 121),Z3158⟩,⟨⟨Z741,Z4050,Z741,Z741⟩,Z1529,Z2336,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1773,Z2657⟩,⟨⟨Z403,Z3871,Z403,Z403⟩,(R u85 Z1156 85),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z3988,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u92 Z1421 92),Z2170,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z780,Z4069,Z780,Z780⟩,Z1550,Z2368,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1026 92),Z1812,(R u120 Z2692 120)⟩,⟨⟨Z469,Z3906,Z469,Z469⟩,(R Z1206 u56 56),(R u101 Z1996 101),(R u121 Z2973 121)⟩,⟨⟨(R Z665 u69 69),Z4008,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1442 92),Z2254,Z3326⟩,⟨⟨(R u76 Z810 76),Z4090,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u127 Z1586 127),Z2400,Z3528⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3764,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1069 85),Z1857,(R u120 Z2795 120)⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,(R u57 Z1245 57),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨⟨Z704,Z4029,Z704,Z704⟩,Z1501,Z2276,Z3388⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4115,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1633 92),(R Z2487 u128 128),Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z944,Z4156,Z944,Z944⟩,(R u114 Z1750 114),(R Z2620 u59 59)⟩,⟨⟨Z346,Z3835,Z346,Z346⟩,(R u85 Z1112 85),(R u101 Z1901 101),(R u120 Z2897 120)⟩,⟨⟨Z555,Z3972,Z555,Z555⟩,Z1341,(R Z2139 u44 44),(R u64 Z3174 64)⟩,⟨⟨Z745,Z4054,Z745,Z745⟩,Z1536,Z2345,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,Z1785,(R u114 Z2676 114)⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1167 85),(R u101 Z1940 101),(R u121 Z2933 121)⟩,⟨⟨Z619,Z3993,Z619,Z619⟩,(R u92 (R u76 Z1426 76) 92),(R (R Z2194 u44 44) u59 59),(R u64 Z3276 64)⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,Z1556,Z2372,Z3505⟩⟩,⟨⟨⟨Z148,Z3743,Z148,Z148⟩,(R u21 Z1046 21),Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z479,Z3911,Z479,Z479⟩,(R u120 Z1218 120),Z2011,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z670 u69 69),Z4014,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1461 21),(R u76 Z2258 76),Z3335⟩,⟨⟨(R u76 Z815 76),Z4097,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u127 Z1592 127),(R u64 Z2438 64),Z3546⟩⟩,⟨⟨⟨Z261,Z3773,Z261,Z261⟩,(R u21 Z1077 21),Z1868,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z529,Z3952,Z529,Z529⟩,(R u121 Z1265 121),Z2055,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z719,Z4035,Z719,Z719⟩,Z1510,(R u37 Z2290 37),Z3401⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4122,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u92 Z1649 92),(R u114 Z2570 114),Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z908 u50 50),Z4130,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2590 114)⟩,⟨⟨Z288,Z3791,Z288,Z288⟩,(R u21 Z1082 21),(R u37 Z1876 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z534 u12 12),Z3959,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1294,(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨⟨Z724,Z4040,Z724,Z724⟩,Z1516,(R u101 Z2311 101),Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u114 Z1755 114),Z2643⟩,⟨⟨Z370,Z3862,Z370,Z370⟩,(R u21 Z1133 21),(R u37 Z1909 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3981,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R (R Z1364 u28 28) u59 59),Z2154,(R Z3206 u128 128)⟩,⟨⟨Z771,Z4060,Z771,Z771⟩,Z1542,Z2356,Z3471⟩⟩,⟨⟨⟨Z113,Z3710,Z113,Z113⟩,(R Z1013 u28 28),Z1798,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨(R u65 Z443 65),Z3898,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨(R Z644 u5 5),Z3998,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1433 92),Z2220,Z3317⟩,⟨⟨(R Z803 u12 12),Z4081,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1570,Z2379,Z3514⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3754,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1060 85),Z1841,Z2753⟩,⟨⟨(R u76 Z496 76),Z3941,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u120 Z1226 120),(R Z2035 u56 56),(R u121 Z2982 121)⟩,⟨⟨Z689,Z4021,Z689,Z689⟩,(R u85 Z1481 85),(R u76 Z2264 76),Z3351⟩,⟨⟨(R u76 Z820 76),Z4104,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1600,Z2472,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z927 114),Z4136,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨(R Z323 u5 5),Z3816,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R u127 Z2850 127)⟩,⟨⟨(R u76 Z544 76),Z3964,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨Z736,Z4045,Z736,Z736⟩,Z1520,Z2329,Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1765,Z2647⟩,⟨⟨Z378,Z3866,Z378,Z378⟩,(R u21 Z1144 21),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3985,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u92 Z1372 92),Z2167,(R Z3210 u128 128)⟩,⟨⟨(R Z776 u111 111),Z4066,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1546,Z2365,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1017 92),Z1808,(R u114 Z2688 114)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,Z1194,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z651,Z4004,Z651,Z651⟩,(R u92 Z1438 92),Z2251,Z3322⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,(R Z1578 u63 63),Z2387,Z3521⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3759,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1065 85),Z1845,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u76 Z501 76),Z3945,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1235,(R u120 Z2047 120),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z697,Z4025,Z697,Z697⟩,(R u85 Z1493 85),(R u76 Z2268 76),Z3375⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u64 Z1621 64),(R (R Z2484 u111 111) u128 128),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z4149,Z941,Z941⟩,Z1727,(R Z2616 u59 59)⟩,⟨⟨Z335,Z3825,Z335,Z335⟩,(R u85 Z1109 85),(R u101 Z1895 101),(R u120 Z2891 120)⟩,⟨⟨Z550,Z3968,Z550,Z550⟩,(R u92 Z1325 92),Z2117,(R u64 Z3161 64)⟩,⟨⟨Z742,Z4051,Z742,Z742⟩,Z1530,Z2340,Z3449⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,Z984,Z1774,Z2667⟩,⟨⟨Z404,Z3872,Z404,Z404⟩,(R u85 Z1157 85),(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z3990,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u92 (R u76 Z1423 76) 92),Z2188,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,Z1551,Z2369,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1029 92),Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z476,Z3907,Z476,Z476⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z666 u69 69),Z4011,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),Z2255,Z3327⟩,⟨⟨Z811,Z4092,Z811,Z811⟩,Z1587,(R Z2406 u63 63),Z3534⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3765,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1073 85),Z1865,(R u114 Z2796 114)⟩,⟨⟨Z524,Z3949,Z524,Z524⟩,(R u57 Z1248 57),Z2052,(R u121 Z3040 121)⟩,⟨⟨Z705,Z4031,Z705,Z705⟩,Z1503,(R u37 Z2278 37),Z3390⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4117,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u92 Z1637 92),Z2488,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z4157,Z945,Z945⟩,Z1751,Z2630⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1129,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,Z1353,(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z747,Z4055,Z747,Z747⟩,Z1537,Z2346,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,Z990,Z1787,(R u114 Z2677 114)⟩,⟨⟨(R u1 Z420 1),Z3876,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1168 85),Z1958,(R u121 Z2934 121)⟩,⟨⟨Z621,Z3994,Z621,Z621⟩,(R u92 (R u76 Z1428 76) 92),(R (R Z2195 u44 44) u59 59),(R u64 Z3277 64)⟩,⟨⟨Z792,Z4076,Z792,Z792⟩,Z1558,Z2374,Z3506⟩⟩,⟨⟨⟨Z151,Z3745,Z151,Z151⟩,(R u21 Z1048 21),Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z480 u12 12),Z3913,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u120 Z1221 120),Z2016,(R u121 Z2978 121)⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,(R u21 Z1462 21),(R u76 Z2259 76),Z3337⟩,⟨⟨(R u76 Z816 76),Z4098,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u127 Z1595 127),(R u64 Z2443 64),Z3547⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3774,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1078 21),Z1869,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z530,Z3954,Z530,Z530⟩,(R u121 Z1268 121),(R u120 Z2057 120),(R Z3099 u128 128)⟩,⟨⟨Z720,Z4036,Z720,Z720⟩,Z1511,(R u37 Z2296 37),Z3408⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,(R Z1656 u128 128),(R u114 Z2579 114),Z3604⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
