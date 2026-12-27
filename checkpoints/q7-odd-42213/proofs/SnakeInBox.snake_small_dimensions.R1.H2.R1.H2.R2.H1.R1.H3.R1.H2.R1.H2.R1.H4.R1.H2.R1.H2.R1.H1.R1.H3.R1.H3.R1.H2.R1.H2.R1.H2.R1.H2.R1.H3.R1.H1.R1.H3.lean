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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879653521) (lf 123709890977949) (lf 11274616867)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 1958123) (lf 12885778496)) (node (lf 120407060603027) (lf 127007083520135) (lf 8389369917) (lf 120407060603027)) (node (lf 12148056197) (lf 14698602707) (lf 3408225) (lf 12148056197))) (node (node (lf 13221568645) (lf 1499191) (lf 9298167940976811278492) (lf 15033172003)) (node (lf 46732801155093) (lf 35738356211743) (lf 16040714415) (lf 123158724870216)) (node (lf 855771350710796430) (lf 119311039013061) (lf 8389402689) (lf 855771350710796430)) (node (lf 10920940892388331929608) (lf 9003002018649834291348) (lf 117657408552976) (lf 10920940892388331929608))) (node (node (lf 1122313) (lf 16711606425) (lf 15906414757) (lf 123156577386536)) (node (lf 17044108140551) (lf 12953575613) (lf 2056419) (lf 136353804124246)) (node (lf 53330676293657) (lf 14832771277) (lf 3473689) (lf 53330676293657)) (node (lf 1532067) (lf 136903762043081) (lf 126454038577176) (lf 1532067))) (node (node (lf 110512261177481) (lf 12819325107) (lf 1908967) (lf 105565330604086)) (node (lf 118209782210711) (lf 112713432342661) (lf 16443416757) (lf 118209782210711)) (node (lf 8265006124671624773784) (lf 53331750363153) (lf 3359031) (lf 8265006124671624773784)) (node (lf 11745419407) (lf 14832853203) (lf 126454307012636) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 123709890928845) (lf 12214255651)) (node (lf 7674638256168252833928) (lf 139101174472885) (lf 1941677) (lf 13423370312)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 1139548161054703804) (lf 981886983952621714)) (node (lf 56628540153895) (lf 1744981) (lf 3449251) (lf 56628540153895))) (node (node (lf 13221666949) (lf 12282290327) (lf 1843297) (lf 1925155)) (node (lf 117110136283283) (lf 12953575599) (lf 16040960209) (lf 138551887888456)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 3227907) (lf 35736342749213)) (node (lf 11342766217) (lf 118761685926086) (lf 85772107743256) (lf 11342766217))) (node (node (lf 22541666230281) (lf 12148088985) (lf 1099005867595432100) (lf 138549740404776)) (node (lf 47832447000599) (lf 12953460897) (lf 1859763) (lf 15772418144)) (node (lf 106113677910173) (lf 13758931085) (lf 3440925) (lf 106113677910173)) (node (lf 11879686285) (lf 136904298930389) (lf 138548666662936) (lf 11879686285))) (node (node (lf 9887797121270329483268) (lf 16845856923) (lf 16712016103) (lf 117659958689846)) (node (lf 1253401) (lf 14295867589) (lf 843863) (lf 1253401)) (node (lf 1351843) (lf 123709085573265) (lf 3178821) (lf 1351843)) (node (lf 8781505959783715618958) (lf 1126020867820241050) (lf 10603487262) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 1482805) (lf 123709890863261) (lf 1597475)) (node (lf 12013723795) (lf 103915996946589) (lf 16980484301) (lf 15033983072)) (node (lf 6936696433977169445004) (lf 12101532530700077023300) (lf 2048238) (lf 6936696433977169445004)) (node (lf 100617059360903) (lf 1531274456545656852) (lf 83572547584016) (lf 100617059360903))) (node (node (lf 10134560903) (lf 12282405033) (lf 123709890961569) (lf 16644333688)) (node (lf 99516339626117) (lf 12819325087) (lf 130857723297968) (lf 14227955796)) (node (lf 53328528793625) (lf 1679555) (lf 3547567) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 118211594469526) (lf 98966247473176) (lf 8560081976655523119240))) (node (node (lf 79791760605864921497911300) (lf 16711688345) (lf 128108608413863) (lf 109963242962996)) (node (lf 118208171548823) (lf 1630403) (lf 2040053) (lf 136354877866086)) (node (lf 123705863954577) (lf 16040730831) (lf 3457321) (lf 123705863954577)) (node (lf 15906218149) (lf 136903762026649) (lf 98966515908636) (lf 15906218149))) (node (node (lf 87420906365063) (lf 68723570860085) (lf 1908937) (lf 136351656640566)) (node (lf 1261025489527685128) (lf 1630279) (lf 136905574121688) (lf 1261025489527685128)) (node (lf 1351717) (lf 14027432081) (lf 3293515) (lf 1351717)) (node (lf 35737416572945) (lf 53332555767885) (lf 13087522846) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 1387141674136010772) (lf 139103053717661) (lf 14227767331)) (node (lf 46730922074131) (lf 7084401006900703232156) (lf 16040911055) (lf 16912449603)) (node (lf 52231030431759) (lf 12101532530700077006856) (lf 1949886) (lf 52231030431759)) (node (lf 8486285992611741450374) (lf 8117540287063797563540) (lf 100065222246416) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 12953510041) (lf 123709555343520) (lf 100066832859176)) (node (lf 6641530511650192507012) (lf 12819226783) (lf 129757943038128) (lf 123159664394326)) (node (lf 53328528777241) (lf 1794243) (lf 3408145) (lf 53328528777241)) (node (lf 1532077) (lf 119311441764505) (lf 109961363914776) (lf 1532077))) (node (node (lf 110510650499205) (lf 1116998272919339160) (lf 1044962122311188646) (lf 126455917625396)) (node (lf 118208171532435) (lf 46734143692805) (lf 16980549845) (lf 16912449643)) (node (lf 123708011454621) (lf 1071971074416623758) (lf 3424565) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 136903761928345) (lf 109961632350236) (lf 8707709976289488437388))) (node (node (lf 927837191354310790) (lf 33538661785629) (lf 15638012073) (lf 116561118134336)) (node (lf 14563877001) (lf 127007486189767) (lf 2056411) (lf 14563877001)) (node (lf 12148088997) (lf 8265082710607389065360) (lf 3539285) (lf 12148088997)) (node (lf 11879686313) (lf 68725718556749) (lf 123155906297886) (lf 11879686313))))) (node (node (node (node (lf 1106053) (lf 12953460881) (lf 139103053766869) (lf 11275624488)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 2056427) (lf 15772155968)) (node (lf 120409073885339) (lf 127008023109831) (lf 139105067049149) (lf 120409073885339)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 3514795) (lf 6641602578041397330052))) (node (node (lf 11074117765) (lf 1396149973036613654) (lf 9298154428528259072156) (lf 15033720928)) (node (lf 46732801187861) (lf 12953575611) (lf 16040911055) (lf 126457259802696)) (node (lf 1318945) (lf 8560262142083443769540) (lf 8120967233) (lf 1318945)) (node (lf 10920940892388331913224) (lf 1761367) (lf 123154966773776) (lf 10920940892388331913224))) (node (node (lf 22541666164743) (lf 12953493673) (lf 1099008067021586628) (lf 126455112319016)) (node (lf 30238650343447) (lf 12953575585) (lf 2056403) (lf 138552827412566)) (node (lf 53330676293649) (lf 15906513101) (lf 3490073) (lf 53330676293649)) (node (lf 1053944579064430754) (lf 119311441666201) (lf 10201423896) (lf 1053944579064430754))) (node (node (lf 110512261243017) (lf 12819325083) (lf 16712016103) (lf 13087719478)) (node (lf 118209782145159) (lf 14295834821) (lf 991335) (lf 118209782145159)) (node (lf 1335331) (lf 123709085573321) (lf 3408193) (lf 1335331)) (node (lf 16040452263) (lf 16846135515) (lf 10469859356) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 139103322218709) (lf 12215148598)) (node (lf 10134659219) (lf 106115557073053) (lf 16980484301) (lf 14227767363)) (node (lf 1286173) (lf 8486430125394151096454) (lf 1139548161054572732) (lf 1286173)) (node (lf 100617059377319) (lf 186923151433748) (lf 3187075) (lf 100617059377319))) (node (node (lf 13221798021) (lf 105015642742935) (lf 6510321745) (lf 1335403)) (node (lf 117108525703317) (lf 12953575583) (lf 16040960177) (lf 117661971955796)) (node (lf 53328528793629) (lf 8560262142083443753096) (lf 3252619) (lf 53328528793629)) (node (lf 11879653541) (lf 118761685926038) (lf 86871619387416) (lf 11879653541))) (node (node (lf 40133852274697) (lf 16711590057) (lf 1099008066618687652) (lf 100067638165556)) (node (lf 47832447049751) (lf 869299194305052832) (lf 1728691) (lf 136354475212896)) (node (lf 123705863954589) (lf 14832738445) (lf 3490077) (lf 123705863954589)) (node (lf 15906250925) (lf 123709622493337) (lf 86871887822876) (lf 15906250925))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 15638257865) (lf 123157516910646)) (node (lf 10330320810210796666888) (lf 13758931077) (lf 843831) (lf 10330320810210796666888)) (node (lf 1368227) (lf 14027432137) (lf 3457353) (lf 1368227)) (node (lf 35737416622121) (lf 1810525) (lf 10940039198) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 169328817643540) (lf 139103322218653) (lf 1597603)) (node (lf 14161240211) (lf 139100905971885) (lf 16980484269) (lf 15436636262)) (node (lf 8117414157133615890572) (lf 12101424440460528091144) (lf 16779165886) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 119311307530389) (lf 85771570872336) (lf 127005875364007))) (node (node (lf 11208302727) (lf 12282405017) (lf 123709823844560) (lf 16912449571)) (node (lf 117108525670533) (lf 105015642808479) (lf 1071986469257216176) (lf 15772319828)) (node (lf 53330676293663) (lf 1794253) (lf 3383707) (lf 53330676293663)) (node (lf 10994736881380318609442) (lf 123709622509781) (lf 100065759117336) (lf 10994736881380318609442))) (node (node (lf 110510650499207) (lf 16711491737) (lf 131407143297191) (lf 116560312827956)) (node (lf 118207768879239) (lf 1728707) (lf 16712114389) (lf 138553901154406)) (node (lf 123708011454623) (lf 16040714439) (lf 3506473) (lf 123708011454623)) (node (lf 12684992653) (lf 136904298930377) (lf 100066027552796) (lf 12684992653))) (node (node (lf 113809185431687) (lf 35738221977645) (lf 1908905) (lf 138550679928886)) (node (lf 1261025489527668744) (lf 56630151028807) (lf 2072827) (lf 1261025489527668744)) (node (lf 29140078370853) (lf 15101206729) (lf 3391829) (lf 29140078370853)) (node (lf 11879702697) (lf 68725987057749) (lf 109961766567966) (lf 11879702697)))) (node (node (node (lf 9463472261) (lf 12685058213) (lf 139103053652125) (lf 14228414548)) (node (lf 15944596496389) (lf 9298023808194401697948) (lf 16040911023) (lf 16913031292)) (node (lf 720663361889681550) (lf 119310502125765) (lf 16779165886) (lf 720663361889681550)) (node (lf 8486322024707295297670) (lf 9003002018649834406036) (lf 105562780467216) (lf 8486322024707295297670))) (node (node (lf 11208417415) (lf 16711688375) (lf 1013430876934635680) (lf 105564391079976)) (node (lf 1237015) (lf 7084410014100092207262) (lf 2056437) (lf 126458199326806)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 3457297) (lf 53330676293661)) (node (lf 1925293) (lf 123709622509769) (lf 116558433779736) (lf 1925293))) (node (node (lf 110511187370117) (lf 1116998272785121432) (lf 1071983720075411622) (lf 12080472116)) (node (lf 118209782145171) (lf 11953832472922519257092) (lf 16980549813) (lf 138555109113976)) (node (lf 123705863905425) (lf 1712209) (lf 3473717) (lf 123705863905425)) (node (lf 11879702695) (lf 8265118743802991411352) (lf 116558702215196) (lf 11879702695))) (node (node (lf 44531361882121) (lf 68723570810925) (lf 16712016073) (lf 117660629778496)) (node (lf 50029859676187) (lf 113812943986823) (lf 2056379) (lf 50029859676187)) (node (lf 11342749829) (lf 14430150867) (lf 3359063) (lf 11342749829)) (node (lf 12953460909) (lf 68725718556701) (lf 126454441230366) (lf 12953460909))))) (node (node (node (node (lf 1204357) (lf 7084346957107568115856) (lf 121510733455517) (lf 12080021539)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 2072813) (lf 136352327729216)) (node (lf 120409073901723) (lf 118211393151111) (lf 139104127525053) (lf 120409073901723)) (node (lf 1368103) (lf 14698569875) (lf 3539297) (lf 1368103))) (node (node (lf 13221601413) (lf 12819292327) (lf 9298167940976408625308) (lf 15435874339)) (node (lf 117108257235091) (lf 106115691372703) (lf 16040911023) (lf 13422649416)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 3162371) (lf 18144022470681)) (node (lf 11342766245) (lf 1540282755446259734) (lf 136349106503696) (lf 11342766245))) (node (node (lf 22541666164741) (lf 12953493657) (lf 1099008067021586596) (lf 11275165736)) (node (lf 47830836387863) (lf 106115691323553) (lf 2056371) (lf 126458870415456)) (node (lf 88521357631641) (lf 14832738501) (lf 3522841) (lf 88521357631641)) (node (lf 11879686309) (lf 136903762043033) (lf 15771828248) (lf 11879686309))) (node (node (lf 6198790635083801870468) (lf 16845889723) (lf 15638257865) (lf 109963377180726)) (node (lf 6715326495144419672198) (lf 117111478853765) (lf 991319) (lf 6715326495144419672198)) (node (lf 303139) (lf 14027448521) (lf 3440961) (lf 303139)) (node (lf 16040583343) (lf 14832853147) (lf 136349911810076) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 123709890928797) (lf 12885426211)) (node (lf 12013707411) (lf 139101174472877) (lf 16980484269) (lf 14228676692)) (node (lf 85837127663781805736280084) (lf 8486466157489704943750) (lf 1139548160517701820) (lf 85837127663781805736280084)) (node (lf 127005338443943) (lf 186922681532436) (lf 3416479) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 855784546461073558) (lf 12986944728738600452128) (lf 1925283)) (node (lf 117108257235077) (lf 105015911309471) (lf 16040927441) (lf 123159530176596)) (node (lf 18144022437905) (lf 12175328519692063703106) (lf 3416479) (lf 18144022437905)) (node (lf 97318121808009) (lf 972895731106496662) (lf 10200834072) (lf 97318121808009))) (node (node (lf 40134926016521) (lf 16711590041) (lf 1099008067021340836) (lf 105565196386356)) (node (lf 118207768879251) (lf 565315) (lf 1126034062429536434) (lf 138553498501216)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 3375401) (lf 123705863954585)) (node (lf 12684992677) (lf 136903762026697) (lf 10469269532) (lf 12684992677))) (node (node (lf 95118293082253) (lf 1548349) (lf 15638257833) (lf 126456051843126)) (node (lf 1261025489527685140) (lf 14295801989) (lf 712759) (lf 1261025489527685140)) (node (lf 1466531) (lf 114912724066449) (lf 3162443) (lf 1466531)) (node (lf 26941189333009) (lf 53332555817045) (lf 100066161770526) (lf 26941189333009)))) (node (node (node (lf 873787397950718084) (lf 169328347742228) (lf 139103053717709) (lf 13422362659)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 15906480301) (lf 16643981379)) (node (lf 1302559) (lf 12101532526851584983048) (lf 2048190) (lf 1302559)) (node (lf 127005875298439) (lf 121510599237829) (lf 86871082516496) (lf 127005875298439))) (node (node (lf 13355786375) (lf 16711606453) (lf 123709823844512) (lf 16912769148)) (node (lf 117110136348821) (lf 12819292335) (lf 130857723101360) (lf 136353669906516)) (node (lf 18143888220177) (lf 1695939) (lf 3178761) (lf 18143888220177)) (node (lf 1433773) (lf 119311441764553) (lf 105563317338136) (lf 1433773))) (node (node (lf 110511187370119) (lf 864791196094234776) (lf 1071984270166999238) (lf 117659824472116)) (node (lf 118209782161559) (lf 1859779) (lf 16712114357) (lf 16643981419)) (node (lf 123705863938201) (lf 13893165199) (lf 3309867) (lf 123705863938201)) (node (lf 15906349229) (lf 123709622395033) (lf 105563585773596) (lf 15906349229))) (node (node (lf 96217938927759) (lf 35738221977629) (lf 16712016073) (lf 13087801408)) (node (lf 10805780631) (lf 56630687899719) (lf 16980599003) (lf 10805780631)) (node (lf 29139809902597) (lf 14027399313) (lf 3424597) (lf 29139809902597)) (node (lf 12953460911) (lf 53332555767837) (lf 116558836432926) (lf 12953460911)))) (node (node (node (lf 10000343173) (lf 12148056213) (lf 8265136760400524181660) (lf 14362001443)) (node (lf 29139004497941) (lf 9298023808193998979228) (lf 1958095) (lf 116561655005256)) (node (lf 855771900802187414) (lf 119311039013063) (lf 8389599329) (lf 855771900802187414)) (node (lf 1384489) (lf 9002984002601856041108) (lf 13087408144) (lf 1384489))) (node (node (lf 13355901063) (lf 12282306713) (lf 1892579) (lf 13087604776)) (node (lf 17044108140563) (lf 1581121) (lf 2007267) (lf 14362173526)) (node (lf 35736342700049) (lf 5167947789) (lf 3375385) (lf 35736342700049)) (node (lf 1433763) (lf 136904298930391) (lf 117657945423896) (lf 1433763))) (node (node (lf 110512261111941) (lf 12819341499) (lf 1908841) (lf 136351522422836)) (node (lf 100615985488007) (lf 117111747322053) (lf 2007253) (lf 100615985488007)) (node (lf 123708011454617) (lf 53331750412361) (lf 3506485) (lf 123708011454617)) (node (lf 12819243183) (lf 9150562459341049888920) (lf 117658213859356) (lf 12819243183))) (node (node (lf 82209907429036952849072136) (lf 68723570810909) (lf 16712016041) (lf 123158187999296)) (node (lf 102815008792731) (lf 127008023060679) (lf 16846119099) (lf 102815008792731)) (node (lf 12148121765) (lf 14698586323) (lf 3318163) (lf 12148121765)) (node (lf 11879686289) (lf 123709890978005) (lf 136350046027806) (lf 11879686289))))) (node (node (node (node (lf 1335429) (lf 12282405043) (lf 139103053766813) (lf 12080930868)) (node (lf 7674638256168252850312) (lf 106115557138589) (lf 1941709) (lf 138551351017536)) (node (lf 981886983818403986) (lf 127008023044231) (lf 1139548161054703836) (lf 981886983818403986)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 3482023) (lf 56628003282983))) (node (node (lf 11074183301) (lf 12819292311) (lf 53332690001951) (lf 15436374118)) (node (lf 117108525670547) (lf 12953575607) (lf 16040714415) (lf 136352864600136)) (node (lf 18144022470673) (lf 8560262138234951729288) (lf 3187075) (lf 18144022470673)) (node (lf 11879653543) (lf 119311441649815) (lf 138548129792016) (lf 11879653543))) (node (node (lf 40133852209157) (lf 16711688373) (lf 1062977070576468132) (lf 136350717116456)) (node (lf 30238247673863) (lf 12953559201) (lf 1859795) (lf 15033262176)) (node (lf 88521357631633) (lf 15906480325) (lf 3391773) (lf 88521357631633)) (node (lf 12685025453) (lf 123709622493385) (lf 136349643374616) (lf 12685025453))) (node (node (lf 7379454317793297612932) (lf 12550824091) (lf 15638257833) (lf 116560447045686)) (node (lf 7895918115861830975622) (lf 13490495621) (lf 991287) (lf 7895918115861830975622)) (node (lf 319523) (lf 15101206735) (lf 3506497) (lf 319523)) (node (lf 16040452239) (lf 14698569883) (lf 138548935098396) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 6863008549520194945170) (lf 139103322218701) (lf 12886237248)) (node (lf 10403111059) (lf 139101174472861) (lf 15906480301) (lf 14362894422)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 1139544861982818492) (lf 85837127663781805736230924)) (node (lf 127005875314855) (lf 1531274456545656852) (lf 3383707) (lf 127005875314855))) (node (node (lf 1543577607) (lf 12953510069) (lf 123709890961617) (lf 16643981347)) (node (lf 117110136316053) (lf 12819325111) (lf 130857723298000) (lf 126458065109076)) (node (lf 35736342749209) (lf 1695949) (lf 3514795) (lf 35736342749209)) (node (lf 11342749833) (lf 118761685827734) (lf 10939990040) (lf 11342749833))) (node (node (lf 40134926082057) (lf 16711688361) (lf 1892455) (lf 13087703092)) (node (lf 100615985504407) (lf 1614019) (lf 16980582645) (lf 15435915366)) (node (lf 106113677910161) (lf 14027448519) (lf 3424553) (lf 106113677910161)) (node (lf 11611185293) (lf 119311307448473) (lf 10940022812) (lf 11611185293))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 2040041) (lf 12214689846)) (node (lf 1261021641035644936) (lf 7822338331541218279556) (lf 2039929) (lf 1261021641035644936)) (node (lf 1859747) (lf 15101206733) (lf 3244363) (lf 1859747)) (node (lf 35737416605737) (lf 68725718605909) (lf 105563719991326) (lf 35737416605737)))) (node (node (node (lf 872488965) (lf 1387141674136010772) (lf 121510330736797) (lf 13423108168)) (node (lf 1220629) (lf 139100905906333) (lf 1958119) (lf 16644595832)) (node (lf 52228882915351) (lf 12101532530700077023240) (lf 16779165886) (lf 52228882915351)) (node (lf 6715398561535624495238) (lf 9003002018649834406084) (lf 10939924496) (lf 6715398561535624495238))) (node (node (lf 11208351879) (lf 12953510057) (lf 123709823778976) (lf 98967321215016)) (node (lf 117110136283269) (lf 12819292319) (lf 130857454665904) (lf 138552693194836)) (node (lf 35736342732825) (lf 1794255) (lf 3178765) (lf 35736342732825)) (node (lf 1417379) (lf 136903762043093) (lf 13087473688) (lf 1417379))) (node (node (lf 110512261111943) (lf 1116992775226982552) (lf 1071984270166999206) (lf 123157382692916)) (node (lf 100615985488019) (lf 1613893) (lf 2072821) (lf 16644923512)) (node (lf 123705863938193) (lf 16040714383) (lf 3391797) (lf 123705863938193)) (node (lf 15906218125) (lf 136904298930329) (lf 13087506460) (lf 15906218125))) (node (node (lf 783713206245908614) (lf 68723839311925) (lf 16712016041) (lf 109964048269376)) (node (lf 14563942553) (lf 118211393167559) (lf 16980598971) (lf 14563942553)) (node (lf 11611218085) (lf 15101206673) (lf 3490133) (lf 11611218085)) (node (lf 11879702673) (lf 68725987057693) (lf 117658348077086) (lf 11879702673)))) (node (node (node (lf 11074084997) (lf 9002857884217955877012) (lf 9298167940976811344028) (lf 14362632278)) (node (lf 46731190542357) (lf 1564735) (lf 1958063) (lf 117661166649416)) (node (lf 855771900802154638) (lf 114912455614601) (lf 8389599297) (lf 855771900802154638)) (node (lf 10920940888539839889416) (lf 9003002017000365523092) (lf 109960827043856) (lf 10920940888539839889416))) (node (node (lf 13356032135) (lf 16711606441) (lf 15906709701) (lf 117659019165736)) (node (lf 30238247673875) (lf 11806208975238779502624) (lf 2007251) (lf 15772336214)) (node (lf 53328528744465) (lf 14027432133) (lf 3408153) (lf 53328528744465)) (node (lf 1532079) (lf 123709622509721) (lf 123155503644696) (lf 1532079))) (node (node (lf 110511187435657) (lf 16845873339) (lf 57731273269289) (lf 138550545711156)) (node (lf 118208171532423) (lf 13758963909) (lf 2007221) (lf 118208171532423)) (node (lf 7084274890716363292816) (lf 53331750395977) (lf 3522869) (lf 7084274890716363292816)) (node (lf 12819226791) (lf 9150593986187708924056) (lf 123155772080156) (lf 12819226791))) (node (node (lf 97317584773257) (lf 139101174472891) (lf 15638012073) (lf 126456722931776)) (node (lf 120407194837147) (lf 118210990497927) (lf 2072701) (lf 120407194837147)) (node (lf 11611185285) (lf 14295916691) (lf 3375457) (lf 11611185285)) (node (lf 12953460905) (lf 139103322218715) (lf 138549069316126) (lf 12953460905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8e15182a90385 0x14f4299857b0749 0x1b7621380f10a67 0x143628784bb0a19) (w 0x15ea287c0a10425 0x163c2b0457b8b1e 0x113229ec53d0ac3 0x1442223c447097a)) (q (w 0x1214283444d8986 0xe8425f83988b1f 0xe8627985068733 0xbdc1d746df89b2) (w 0x2dc172839c8dc3 0x1b9604e82128dc7 0x66e0ef82250335 0x197c1d0c4cf0741))) (q (q (w 0x121432f46e78cba 0x1bae24286b68dd3 0x1a1433b83cd0cf1 0xf441ec869c8ddb) (w 0x1a9c1e786b48ddf 0xf342dd46ef8dde 0x1bbe37785c70b72 0x1bc61ec83d70d41)) (q (w 0x1bc436583d50d4d 0x16e41e985be8de3 0x151a378c6f10b8e 0x13cc28545478b1a) (w 0x1bd6057839a8de7 0x15662ac85890a91 0x1bca37bc4850dbd 0x133c27846f989b6)))) (q (q (q (w 0x1bf626984f08df7 0x145237fc37b0755 0x125c28947018556 0x1c162c685728e07) (w 0x110a383c4850885 0x156410b470988f2 0xbf41d64217821e 0x15242c485748e17)) (q (w 0x15d616e83968a93 0xeba386c4f30a11 0x138437a470f85fe 0xb7616e83988deb) (w 0x1c4626a84cf0cbd 0x152a389c4850a19 0x136435a452f8a5e 0x15f42b8454b899e))) (q (q (w 0x1c560d9832d0aaa 0x120438bc49f0385 0x12c413f828d0e33 0xbfc00a471b8a12) (w 0x1c7e25f83ac8e3b 0x1c8614a84db0a15 0x52391c58d0aad 0x143234bc6310d2e)) (q (w 0x1572392c41b0916 0x1ca62bb87278b06 0x1cae1e183d90d81 0x1cac35383c50d3d) (w 0xabe15781c28e57 0x1c722bbc5830aed 0x103c219471d85a2 0x6ce2aa81b28e5b))))) (q (q (q (q (w 0x1c822aac14d0871 0x4041f447218826 0x17c400a4101870a 0x105c16e45f18bd6) (w 0x1cbe171839c85bb 0xcfe19f83430885 0x1cc62d882350b65 0x1cc4120824d0c95)) (q (w 0x153c2c485648e63 0x159617184488a9f 0x13c22c4c4fd0999 0x4cc2d54733879a) (w 0x1cd627985108267 0x1cde14182930385 0x1ce607f840707d1 0x1cee14282970385))) (q (q (w 0x15b204ac20b0129 0x14de19685370b16 0xb6a2b6c20d0999 0x133216dc5270ad2) (w 0x28c1c5456989ea 0x1484330458b87ea 0x1cfe26884f08e7b 0xcea3a0c4870885)) (q (w 0x12dc258834f091e 0x70c0d3874385a2 0x13e427d81df032e 0x5ac28885190906) (w 0x69e2298451007e 0x12ba228c2250a31 0x69a3a2c4b70396 0x13c20d3c45308a2)))) (q (q (q (w 0xedc27844518976 0x13ec0e1474789a6 0x1d2e1a784b68e93 0x151236ec0c50db9) (w 0x27c2e845458a62 0x14ac29480008e9b 0x14ae26884428a53 0x4723a7c53f01e5)) (q (w 0xe042c4475181fa 0x1d4e0c681c28b13 0x157a3aac0a10429 0x27c07945318a62) (w 0xc5602783148abf 0x70a2b7c56f0659 0xfa2140c2910502 0x11123abc4f901fe))) (q (q (w 0x163429f4759890a 0x27c2ec45578aae 0x15ae2c3856a8b1b 0x11123a6c0a10e99) (w 0x4e42ea475b8926 0x1c1429f475d8282 0x149c29280008ebf 0x1d8611d86868a4f)) (q (w 0x14b629685730715 0x15042a8c5870aa1 0x416d85248ae7 0xb6e24187488003) (w 0xe2c292c75f01d9 0x1d8e3af838a8e93 0x1b723b2c1650ea9 0x83413546dd8262)))))) (q (q (q (q (q (w 0x1da627985128ecf 0x1dae33d823b0cd1 0x8523b6c0c50bd9 0xb5c189476f8aae) (w 0x1dc617684488627 0x1c9e2a187270425 0x2123b9c0c50be5 0xbb41cc477583fa)) (q (w 0x1de6171832a8eef 0x13323bdc2e3072d 0xa72133c26904ce 0x1bf2134c29b0372) (w 0xd1c222429b87a2 0xdec1ce429d8892 0x12dc1a184b08efb 0x1e062b980f28eff))) (q (q (w 0x39a3c1c04f0341 0x174a3c2c011001a 0xfec1c54787813e 0x21a3c5c09f0f13) (w 0x10f422c478d80ea 0x1e461c083a88f1f 0x14523c9c0db0d2d 0x1242cf4795854e)) (q (w 0x10f422b459f809e 0x1e661b384388f2f 0xe3a3cdc4010869 0x11c425b438f8e52) (w 0x3f4135479d86e6 0x1e7e1d986fe81fb 0x77c115803b032d 0x1e8624285088457)))) (q (q (q (w 0x145a3d1c0af0739 0x1d408f45178982 0x1e9e03880868f4b 0x112a157c2b5055d) (w 0x97c26647a9890a 0x1eb61bb80888f57 0x2023d7c2db0a25 0x110a3d8c033006e)) (q (w 0x70a3d9c48705be 0x11523dac28d04fe 0x127c16d47b7887a 0x112a3dcc5190a2a) (w 0x1ef628387bb8982 0xb6c0e182b10a29 0x8ae0b5822a8f7f 0xc32107c16d041d))) (q (q (w 0xb44185430d85a2 0xc2616883088617 0xbba1c3c2d3070d 0xeec37042ef859e) (w 0x65e0b581968dc3 0x60a0ccc16b0331 0x5ac0cd418382d2 0x159626e85648337)) (q (w 0x1dc23adc4d70eb5 0x13843d1477189ba 0x1ef626b87bc8f47 0xcb20ddc1bb0e85) (w 0x161c29d432d8ae2 0x150e2c185428a77 0x52196c57d0659 0xb4c00a4335866a))))) (q (q (q (q (w 0xb3e167801485a7 0x522b8c6110029 0xb5400a42d185a2 0xcc6198801485ab) (w 0x5219cc3390029 0x1a2400a457d8c7a 0x161e34680148b07 0x52308c6750029)) (q (w 0x1a3c00a463d8d36 0x198e33180148ceb 0x52344c6930029 0x1a4400a45b78b6e) (w 0x193e32780148d1b 0x522cec59d0029 0x4c19d40158bae 0x175e309833a8027))) (q (q (w 0xcea004c0090675 0x18b42eb400f801e 0x15c60b185708677 0x15f216ac16f05a9) (w 0x185c2c1457d8c06 0x161e30d85868b07 0x18f22ebc60f0c21 0x187c33a46118c6a)) (q (w 0x18b630586628c27 0x16da31ec6270d11 0x188c34645b78b5e 0x193e303864e8cc7) (w 0x522cbc5970b39 0x11c43bc40158b9e 0x1a5a2e7c3730b3b 0x1b5c004800f0026)))) (q (q (q (w 0xdcc173832a8ceb 0xdbc257468988e2 0x125c258468d890e 0x79415d468f88da) (w 0x1a4627987350a2a 0xb6a349c3670865 0x144c22b8489031a 0x11cc21e84970d1e)) (q (w 0x125c0c784568d37 0x143236bc473087a 0x1d7c1c847438832 0xfd404f875f81e6) (w 0x1f0639182128ef3 0xeb23e1c4f30a29 0x26c07947c58986 0x3f610480fc8137))) (q (q (w 0x1ce627a83810e71 0x1f1e04c80bd01d9 0xea23e4c0c30e91 0x10542ba47cb85ee) (w 0x3c00985d68aeb 0x16404447cd8012 0x14c3d3406b80d6 0x1f3e15582ca8f4f)) (q (w 0x1ae03587a70d2d 0x1a5a371c4e10dc5 0x1e4a06cc0d901be 0x123438640df81c6) (w 0x1e9e15b87c28f27 0x1f3a3e8c4970e69 0xadc28a47cf829e 0x1f5624b84b68fa7))))))) (q (q (q (q (q (q (w 0x142a3ebc04f033d 0x1f6626d821f098a 0x11523edc4970a31 0x1f7624b846b05fa) (w 0xb3a3efc37b073d 0x13c07947e18056 0x26604c838a8fc7 0x1f323f0c1690fc1)) (q (w 0x147434346838d06 0x80c2cc47cd8a46 0x1f9e24e87348fcb 0xa4e26d82930f25) (w 0xb2a3f4c01305a1 0xaac0a487b903f6 0x7ac0f781b28fd7 0x126c0c984568367))) (q (q (w 0x24007861283d7 0x1aa0f7c6bf0026 0xdec1d4406b828e 0x14523f6c2ff0d7f) (w 0x1fbe2798293055e 0x19d23f8c37b0761 0x1ee23f9c41b080e 0xa8c3d747f58546)) (q (w 0x67a3d7c1fb03ea 0xdac33a47f78312 0x13dc28447f986ca 0x1cd40f287be8ff7) (w 0x14223fec2930f86 0x1ffe0e18737091a 0x1e5a400c00f0fc1 0x1eda401c469092e)))) (q (q (q (w 0x11a44018497034e 0x201615c87b89007 0x14f6078853d0445 0x14f22a7c54f057d) (w 0xedc1cd48078186 0xa84403480986f6 0x3ae2a180ea900f 0x15ce0d0857301e1)) (q (w 0x202e0fd81f50385 0x120624084830a21 0x1fa2241c3f30ce5 0xcea3f4c2f705fe) (w 0xb54168816d0ad2 0xca401083228ad3 0x2036054839c8653 0x203e17f80e3075d))) (q (q (w 0x144a408c38305a5 0x105436f4813893e 0xae428946df8916 0x66c0d84815893e) (w 0x21c00d8084902f 0x21624b84b28037 0x88e06182a10445 0x69e22a81a708ad)) (q (w 0x107a150c3530615 0x163a199c4250666 0x109627a841f89ae 0x12e240cc4970f5d) (w 0x3541d5481b890e 0x207e249850c903b 0xfc0f184530331 0x1a629b806888a7))))) (q (q (q (q (w 0xeaa29bc05505a5 0x1b404448218706 0x12240be84449047 0x1106220839e904b) (w 0x14aa413c43d0889 0x1922414c463087a 0xb8c1cc482b8a42 0x20be1ad84b4905b)) (q (w 0x69a1d2c2f50749 0xe5a418c463087a 0xf1c3bd483386f6 0x20d61b984b88ef7) (w 0x10e21b1c3630865 0x133241bc3bb06e6 0xa41cd4839887a 0x20f6269883b872e))) (q (q (w 0x1de241fc47509e1 0x55421a47798272 0x210e0a080ec9083 0x211604f83f50721) (w 0x14621ecc3d9107d 0xf2c37a4847893e 0xdcc1dd84328deb 0x2cc17283989093)) (q (w 0x21361bb84369097 0x213e25182f908a9 0x107a428c4970a21 0x127428c485389e6) (w 0x1e8626b87a090ab 0x60a42bc0a30425 0xa3c286485983a2 0xa34284485b890a)))) (q (q (q (w 0x217624984d709e6 0x163a42fc4f30e41 0x13c22c7c40b09b2 0x13cc40a486188de) (w 0x218e1db83aa902b 0x156610985590219 0xea2432c38f0425 0xdac19548678606)) (q (w 0x21ae23d873e90d3 0x10da436c46909e1 0x10241cc486f82b2 0x21ce1de886090e3) (w 0xeaa43ac1510871 0xeba43bc3a9007a 0xedc43b4305860a 0x1c94177487986f6))) (q (q (w 0x21f624b845490f7 0xef4278487f887a 0x220e17784489103 0x69a442c03b0759) (w 0x1112443c5130982 0x11d437d48898436 0x1cbe26e872e9117 0xdec1da84d90ae9)) (q (w 0x22361b2832a8aeb 0xc9a255c4ab0595 0x130c43b488f8602 0x224e20484349123) (w 0x12e22c7c4f30b1d 0x2bc416489583fe 0x225e1bf839a905b 0x12d23fdc4850ff5)))))) (q (q (q (q (q (w 0x34c182489983ba 0x1a2602d8688860b 0x1cba387c0d30e1d 0x13cc3d0489b86fe) (w 0x227e1b78432913b 0x21da450c2e30645 0xe0c38548a38702 0x22961e0886a8e17)) (q (w 0x229e26980ab1011 0x214a454c46f0e7d 0xa5438948ab87d6 0x22be1b284b6915b) (w 0x22c625c83510961 0xbdc1b284711141 0x22ce25084b09143 0x20b245ac30b0751))) (q (q (w 0xb8c419482d879e 0x22de1c083aa9067 0x1e5245cc4c70885 0x216422148bb89e6) (w 0x22f625f84c70892 0x1c1a44dc0a51135 0x13641cb470789ae 0x73c0c148bf8816)) (q (w 0x230e15b822c9183 0x161a462c43d0fb9 0x1acc00780090026 0x3f615880fc8b0f) (w 0x7dc0e182db0502 0xc1c40846b383fa 0xc32408c3af0756 0xc8c1958353006a)))) (q (q (q (w 0x23261e486fc918f 0x734465c02b0305 0x141c26084450a56 0x4ca466c4850e26) (w 0x4c2db41338282 0x16de2e28009001e 0x1da2131c263020d 0x9740e145c5855e)) (q (w 0x233e285850703aa 0x46a419c4dd1065 0xefc1d7411b84c6 0x11dc300426381aa) (w 0x13c17a86dc91a3 0x5940b387d68dbb 0x234e28f862e8faf 0x1e723cbc1930f2d))) (q (q (w 0x124079479d892e 0x235e004857091ab 0x58c28f87ef0c65 0x236611a862f0c52) (w 0x236646c822f0c19 0x3c46dc48b0e19 0x1cd445183530506 0x236431483af0d22)) (q (w 0x58c06987fd09b6 0x235a141c2450c52 0xebc1d583530706 0xd4400447fd8c52) (w 0x33407a85710872 0x233c20783ff0ffa 0x13cc39a87c303ca 0xa0c26d862902c6))))) (q (q (q (q (w 0xa0e242882681eb 0x56e0ad83770871 0x182407a84ed0c39 0x139c30440f591b2) (w 0x18bc3fec8d90ae3 0x3d607a83d711af 0x23763fe82470c5d 0x110c207818105dd)) (q (w 0x1c4c24288c9088a 0x185422f8625087a 0x136c22e824b0c02 0x13c246fc7fd0c5e) (w 0x117446f88e187a6 0x237e3fe862f09b6 0x1ff4317845d11c1 0xa0c31248e389b6))) (q (q (w 0x86c471861508be 0x1174125860111be 0xa0e3fe862f09b6 0x173430c81370abd) (w 0x150c27987211192 0x5940b3819f0aa6 0x16b412586010506 0x18bc46e860d01ea)) (q (w 0x238430a445d8ffa 0x92c300845d009e 0x18bc07a85ad09b6 0x11d4317445d8ffa) (w 0x1efa23ac45d0ffa 0x17a440a87370f26 0x136c31481630446 0x13c0cf854d0ac2)))) (q (q (q (w 0x59c14184750c2a 0x182407a85ad02ca 0x91c30640f591b2 0x23443fe862f01ea) (w 0x3d63fe862f08ba 0x18240cfc4eb0c49 0x5f43ad422391b2 0x201c2f484a50f7e)) (q (w 0x10f44188615009e 0x58c0b3861d0782 0x91c30681410c52 0x92c300824d0b5a) (w 0x236430480f50c42 0x13b426d822309e2 0x58e23788d90c12 0x59e1bd83b50e5d))) (q (q (w 0x148c30682890f41 0x58c31780f50c42 0x125c3b440f589e6 0x91c290860c82c7) (w 0x21b207ac0f50c66 0x189407a8621077a 0x182427684eb0c3a 0xbba07ac4d511b2)) (q (w 0xfcc1c54223868e 0x3d607a88d68507 0x1cba22ec13501e5 0xd4c1844475879e) (w 0x13741cf454d88ae 0x1274457455385c6 0x158640186248abf 0x125c0d345cd88be)))))))) (q (q (q (q (q (q (q (w 0x17a6136889c834f 0x1ed22e6c5cd0fad 0x1ca41c54629893e 0x18bc27485608e43) (w 0x11a40d3456189ca 0x1824401819e834f 0x5043f1419f847e 0x18842d686150142)) (q (w 0x18741de83c50782 0x218407a86050ac2 0x1804268855d0a86 0xf144304609833e) (w 0x187430487650b5a 0x3d430284d10ac2 0x188623787468c13 0x187430486198c32))) (q (q (w 0x173430a46098ac2 0x18042b0861d0782 0x1d542ad8551033e 0x183412885ad02ca) (w 0x1cfc07a86050c12 0x158430e861908de 0x596066870a81eb 0x18bc27187d10c49)) (q (w 0xac177419f81ea 0x1114221841b0ab7 0x12e22b0c4d70a1a 0x18922d6c48b06de) (w 0x18ca2e6c49709c6 0x3d4469419f833e 0x173428c419f833e 0x15c22e6c0f50c5e)))) (q (q (q (w 0x67c30685cd054e 0x1c3207ac0f50c5e 0x134c404419f899e 0x17361bd88628ae3) (w 0x226a300c3b51065 0xf0c0b24605879e 0x173e1e385ce82cb 0x1dea304c2030f9d)) (q (w 0x135c3fd460d89ba 0xf561ea86888c2b 0x1c3a30cc3b51141 0xeec1b1461d8786) (w 0x18961da87ec86c7 0x1ffa317c4d11199 0x11bc317463389b6 0x1f6426184408c5f))) (q (q (w 0xa5420c850b0a1a 0x4c4004441816a 0x607a80008d13 0x1234385c1fd0971) (w 0xe2c39482188e1f 0x141c28483eb04da 0x1d9627686608e53 0xf0433d877b846a)) (q (w 0x1f3e20985d48f27 0x13c426083c10ac1 0x133c33d84850f42 0x13b44568419052a) (w 0x158623782350cc2 0x19ea3ebc3470a19 0x8d4330874709da 0x86c3d047d988de))))) (q (q (q (q (w 0xb5c29584470982 0x19dc242804f0ef2 0x2204278867d0f26 0x92c31d877b0cf6) (w 0x133c2da87d90cf2 0x158623785610baa 0x11143bdc3450ab5 0x158612685608f27)) (q (w 0x13943ecc4e90da1 0x1fee1df815a8fdb 0x41a3fec3810761 0x41e08f8121028a) (w 0x48627284e70cd1 0x19c40a2c4ed0d81 0x104421b47ff8242 0xecc45f480186de))) (q (q (w 0x202617e8790900f 0xe7e25e84c7073d 0x3c6062812f01e1 0x14a225ec0f50a4d) (w 0x3d438a452781ea 0x3d607a81b28a53 0x6ce2e383b90d81 0x6cc1db83d10b79)) (q (w 0x7440e284b28367 0x14425e85348773 0x24007866280a3 0xeaa1e8c6c90026) (w 0x1f5a259c38301b6 0x13d420e44bd868a 0x1da220ec5090a1a 0x2742ed45098c52)))) (q (q (q (w 0x5ac3a945358142 0x204418583ae8c53 0x1c560bf84468d93 0x6fe0da81bf0531) (w 0x215a28dc2af0a35 0x118422b475384ea 0x205609680f28faf 0x22d2419c2d70721)) (q (w 0xbba42bc87906f6 0x232c22148618052 0xdc0834863888a 0x10da083c00b0076) (w 0xdec403489b881a 0x34606883ae900f 0xc2a442c03f1109 0x5c410c48a1807e))) (q (q (w 0x1f0605087c0915b 0x112a457c0390615 0x13c18c48bf82e2 0x1dde05987769197) (w 0x1d4a466c4d70889 0x7840cc48d18a62 0x230c15b811f006e 0x230c2e548d38296)) (q (w 0x1c418645d38ba6 0x235e192808706aa 0x125c46cc2b70a31 0x19843d385ee91bb) (w 0x23861f5871291bf 0x1ee2471c0130c9d 0x238a3f5c7eb0516 0x1722471c009001e)))))) (q (q (q (q (q (w 0x16c42df85a910be 0x19943d385f290bf 0x11ac1b9832291cb 0x23a6429865e91cf) (w 0x8b2475c4650f1d 0x65422c48ed8992 0x23c60ab884c91df 0x9ce0b982730431)) (q (w 0x1b4c479c46110fd 0x23de0ae843a91eb 0x1204153860f055d 0xfe41f7856e91f3) (w 0x23ee47c822c8adf 0x23f62428471088d 0x1a1a3e7c7cf0cf9 0xdc0cc48ff90a6))) (q (q (w 0x9b445687bc9203 0x1c5a3dec4850e26 0x7343dc873504ba 0x13cc3d088fd02d2) (w 0x8c46047178902 0x5cc13c8218915b 0x10f424b87d684f3 0x103c3f388e28faf)) (q (w 0x120432b88e907fe 0x18ac3f7866e9183 0xd4c25747ef8902 0x23a6260844291c7) (w 0x110a481c4a50e69 0x124c0c1490588c2 0x241621e8904920f 0x70a151c4810545)))) (q (q (q (w 0x120439d41c38902 0xa0624082808e77 0x1ed2157c481055d 0x120439b47b58902) (w 0x1efe24087be8e6f 0x3a004c4810011 0x1204009400f8902 0x1ebe24087ae8027)) (q (w 0x1fd2319c4810c65 0x120440547f58902 0x206624088189017 0x233a3f4c4810fd1) (w 0x12042e248cf8902 0x1ace24086b28b8b 0x146a344c4810d11 0x1204314451b8902))) (q (q (w 0x120624085088c53 0x189a284c51d0db1 0x193a484c16b0fae 0x119443e464f8012) (w 0x243600986109217 0x24009800f0c79 0x244624482a2921f 0x193e009800f0c9d)) (q (w 0x111a489c4890889 0x11cc0bb89158912 0x246647c87b8922f 0x15f600480130af9) (w 0x1cdc48dc2b9108d 0xae615c81c2923b 0x243248fc0a10b65 0x195a486c009001e))))) (q (q (q (q (w 0x1cda490c5bf0142 0x4f42c94923893e 0x11cc24284468b27 0x16a405185b0924b) (w 0x247437c474d8e9a 0x247628f867c8df3 0x249e0f981f90385 0xab615982ad0385)) (q (w 0x1a0a159c3530a21 0x3c00a4929880e 0x16ca00ac0090026 0x230432f47878f0e) (w 0xdcc23f84b69183 0x15f6007857c9257 0x70a496c367086d 0x23a23a8c2ad0ea2))) (q (q (w 0x107c239848509ae 0x1fbe3f786d891d3 0x171a2a6c54d08b1 0x1d6a497c5e5013e) (w 0x126c22b475b82ee 0x24ce20086749263 0x3f60e182db01f9 0x1e2249ac74505b5)) (q (w 0x4dc3a445258a4a 0x111249bc5e5125e 0x70a49cc48508e6 0xa4111493b8926) (w 0x233a111c449088a 0x20143df493d83ca 0x24ce2088932900b 0x24fe24382df088d)))) (q (q (q (w 0x24c24a0c4e90cb1 0xc32314c1c30c52 0x250e193832b069e 0x18424a2c13d0b49) (w 0x12d24a3c0d701ba 0x1ffa4a4c49d0912 0x1b5c368494b8746 0x1394276867109d2)) (q (w 0x253639380ec8daf 0xdac25c494f825e 0x13a4401866c92a3 0x1b5e36b84ed047e) (w 0x3b24a9c4ed0cc9 0x8fc3b24955825e 0x14fc391875292af 0x256e276867292b3))) (q (q (w 0x13b4336495d847e 0x13b4335495f89d2 0xffc207867492c3 0x1bce39d86f292c7) (w 0x179405187210ea5 0x22ca4b2c3eb0826 0xa16142873b124e 0xa1430a89271161)) (q (w 0x70a142c473090a 0x4e43a448b19262 0x18446b496787ea 0x235e11f866c80c3) (w 0x235a4b4c25307b5 0x3144aa48d78fa2 0x25ae39d850a92ab 0x24e2494c41b1251))))))) (q (q (q (q (q (q (w 0x93c4ab496d82d2 0x25be11d85b292af 0x21744b8c2a30f85 0xa8a4bac5af12e7) (w 0x25e628a897790ba 0x1d924bac25112e9 0x98426647658482 0x1a0c0e183e10a2a)) (q (w 0x1c3446d850b0926 0x986279860f099e 0x16d21f0c4e90cfd 0x19323b2c9750eca) (w 0x7ec25c45618ac2 0x235609f88d492eb 0x15f241fc3d3107d 0x8ec31c497b87fe))) (q (q (w 0x25fe11d864a92fb 0x260611d860b12e1 0x2602160c2c10f85 0x25fa42ec4ed10ba) (w 0xad43e1497f848e 0x1cec13049818e76 0x10f441884a3094a 0x259c2ea83e10c1e)) (q (w 0xf8606288de84c3 0x28442e84ed04c2 0xf4c33b42618eca 0x3bc1b4804f0872) (w 0x48c09a85450b36 0xe2c3a486830af2 0xfac20787cf07fe 0x1f0c39a893d0cfa)))) (q (q (q (w 0x284307863b099e 0x13cc13089570eca 0x3241f0426190ba 0x158442e876504c2) (w 0x1234151426190ba 0x1586276863887c3 0x58e0b183e10e19 0x984272863112e5)) (q (w 0x110c483844887c3 0x604224459b89ae 0xd9425c476585ce 0x13d440582df0d12) (w 0x202a3e7c4450886 0x135c3ac480b8c2a 0x185426087ce8eb3 0x185624284d70f42))) (q (q (w 0x25dc3da84a50ed1 0x10741a084b88f9f 0x107626b84850e26 0x8e4418c4ed0ce1) (w 0x1856238861490bb 0x4c004800f0b05 0x5bc26b896c8b07 0x155e2ab821891bf)) (q (w 0x126e258849b0f69 0xf8413084e50d09 0xf8624584b884c3 0x241e234846b0d4d) (w 0x1e3249ec1f7096d 0x40c1f4478d83ee 0x255e25f84bb0207 0x1c3424682af0a29))))) (q (q (q (q (w 0x12e24b3c4f30c62 0x1114190896d838a 0x10f4414832190c6 0x1e9c2fd498388de) (w 0xf6c4c185c112aa 0x121413083a30712 0x135c237824109e2 0xfac1c585790a8a)) (q (w 0x255437849858c5e 0x2614214883f11ca 0x135c278822104c2 0xe2c2bc854508de) (w 0x16e2378c62f07d6 0x1bc405085c11306 0x121426b84f10482 0x260c3c946f188de))) (q (q (w 0x11bc21e882909e2 0x20a615787c28f27 0xc8623783210a55 0x1e4c4af84e90de1) (w 0x135c1c484850c5e 0xe2431787931282 0x1fb2378c48509ae 0x25b422248e58fa2)) (q (w 0x714222495590c6 0x1bc4472498390c6 0x239627486428de3 0x2616278824107b5) (w 0x70a15cc2b10571 0x12f42ad498783d6 0x1e84260852b088a 0x12f62378485099e)))) (q (q (q (w 0x8400483570105 0x5c422382ef004a 0x12e439481c7040a 0x10c43a681bf095e) (w 0x103c1ff8413085e 0xaf41d189850482 0x11bc278848504c2 0xe2425e8503099e)) (q (w 0x18bc3c9895f0c5e 0xe2418784cf090a 0x121431787931282 0x10be26786f10712) (w 0x734015887b0839 0x218c22184451306 0x121426b8461087a 0x10bc1c4830f0fb2))) (q (q (w 0x1184413441d8de2 0x10744b288528863 0x986130842f0cba 0x141a20ec4f71275) (w 0x67a20dc4910836 0x140e14b842f8926 0x1076285841d0a19 0x1e5a14cc25d0531)) (q (w 0x61c0d044a5894a 0x24c1f383868343 0x24e106856d04d6 0x2022135c4cf11b5) (w 0x11c449f43e78776 0x110626f84408de3 0x20fa0a8c1511099 0x135c49c472989a2)))))) (q (q (q (q (q (w 0x1d9626f87648f27 0x106a3ecc46b109d 0xb34000441b89ae 0xb361db88568003) (w 0x1faa07ec28101f9 0x134419042818556 0x1fae11a82608643 0x257a404c7290cd5)) (q (w 0x235a3f5c8030fd6 0x8fc4af4827889e 0x1fae27687eb104e 0x209e09e804b01e5) (w 0x8b23dcc2af0f71 0x1b5c130483f898a 0xab43d2875084c3 0x259c49185c4855b))) (q (q (w 0x252c14984db0c62 0x9863f582610b8b 0x1d4609d81410b51 0x14623d2c0330649) (w 0x121423884b103ba 0x13cc3d08737093e 0x16362c685b88fd7 0xaea426c14b086d)) (q (w 0x1394130485784ba 0x10c40e6886284c3 0x6ec314487b887a 0x4c2f84629924e) (w 0x4c00482d491af 0x1242d24923801e 0x14ce29980ec9273 0x10f443684850641)))) (q (q (q (w 0x1dc401383988643 0x103c2c3486d85da 0x11942b2493b87fe 0x105433a493f887a) (w 0x7740e1494b8806 0x100c20a801492cb 0x260e0538696802b 0x25ae26c841912d5)) (q (w 0xcec0078013059d 0x1c924c4c2ed05d2 0x3243b6498b9302 0x20e03880828edb) (w 0x1cba4c6c4d70861 0x121417184711172 0xdf41cb48b989b2 0x58a4c7c4d90806))) (q (q (w 0x18c426c87ed0f9e 0x1f3e27586d082c7 0x13cc46787e71295 0x6fc3e184d90c62) (w 0x1f3c33889671302 0x58c318821109b2 0x12043d049678fa2 0x182c3c288fa9323)) (q (w 0x1e160db816d02d6 0xfac282882f0859 0x259e2728966905f 0x21ea4c9c21104ad) (w 0x253243dc48508c2 0x211a4cac0c5013a 0x58a4cbc7b50546 0x1064429416389ca))))) (q (q (q (q (w 0xa3430389969333 0xe9433b499b8512 0x12c42bf84710af6 0x121442381dd105e) (w 0x4ac21384ff11fe 0x17bc06584410baa 0x183c3268737093e 0x32c481867e8197)) (q (w 0x1e84326860f0e6e 0x23e43e140cb89e6 0x193414980cb0cc2 0x32e291896702c6) (w 0x9fc303891b0385 0x259c44e8289051a 0xac442a412b8196 0x246c20186330d06))) (q (q (w 0x183c27986df0df2 0x148c065812b0c9a 0x171432e40cb92ce 0x169402586a68257) (w 0x32c4b3812a82c7 0x4ae14689968197 0x5bc19d837d0999 0x13b43c2427f82da)) (q (w 0x10bc15142938746 0x1f0c14983a58256 0xa4e06582bd04a2 0x2532217c46f0535) (w 0x26542f84441818a 0x2400785b70276 0x100c00a86830026 0x26040df87c3119e)))) (q (q (q (w 0x1b7c13f842f04aa 0x5613684d909e6 0x26640df88570f85 0x18b200ac015047e) (w 0x3c157857b89da 0x100c3e180130012 0x540cf850b091a 0x1b7c27984d904fe)) (q (w 0x12340e384b4802b 0x32c3f3801484ff 0x1f9c32740158526 0x13640df88cf0806) (w 0x67c30386df09e6 0xabc15a848d12d6 0x192a0dfc60709e6 0x1f0c0df850b89da))) (q (q (w 0x560658293002a 0x6fe0da81b90575 0x1f0c15882b7041d 0xb5419d82d3099a) (w 0x13cc26c8009001e 0x214c20187e70026 0x1cca00ac0150dbe 0x155c079420f88f6)) (q (w 0xac613a809d0527 0x9d404e87271085 0x23a427a89888aaf 0xe54223457f883e) (w 0x11bc3d084f10436 0x13cc26c8853090a 0x1b2a00ac0cb002a 0x13c07840cb89ca))))))))) (q (q (q (q (q (q (q (q (w 0x100c3f383d08b6f 0x163c00a86df10a6 0x10763da841c802b 0x70a155c2ab10a9) (w 0x13dc3ad89271166 0x13de23984850982 0x15fa2c7c2a90a31 0x15fe46f841f09ee)) (q (w 0x163a2e2c3cb11ed 0x22c05c458f894e 0x18bc26088888df3 0x11bc242841f0e26) (w 0x1e1623788c88e67 0x1bea417c33b05a5 0x25cc33c484392d2 0x98400a861b0a46))) (q (q (w 0x21ec27586ae908f 0x199c27883db049a 0xe8c23784bd130a 0x1ab442386b509ae) (w 0x1c6a423c261002a 0x1bac0ff84f308e6 0x186c27f85230cf2 0x93c35a471b89ae)) (q (w 0x98400a86ad0e36 0x1ad423b884290af 0xe8c35688470e36 0x1ed238dc01504c2) (w 0x214c386893b0b1e 0x1c6c24284d70c36 0xa622c7c01504c2 0x9fc12e81dd0c66)))) (q (q (q (w 0xd9c24e8519096a 0x214c38684131276 0x13fc2c786eb09e6 0x135c13080150c36) (w 0x120430a427f8e36 0x98413f861b12ee 0x127c49e4413802a 0xc8427486ae8903)) (q (w 0x148c2a586b50fd6 0x9fc30d84130cf2 0xc8600a82610d5a 0x13b4333441390ae) (w 0x148c35a823f0a97 0x1ab419084130cf2 0xaba190c01504c2 0x127449d44138e8a))) (q (q (w 0x214c1b98471095e 0x5413084ff0dd6 0x215200ac32104fe 0xa24431427f8572) (w 0x107c38984c1051a 0x7dc0e14289890a 0xb8c1e7839683ef 0x116022809a8643)) (q (w 0x26e23c82e30649 0x8b2257c4790ac9 0xb522c7c4c9034a 0xbd418a461b81ba) (w 0x18ce05688bc862b 0xc8a375c37d0ead 0x2201ac32b006a 0xea2386c36506d6))))) (q (q (q (q (w 0x6ec0e1471b8776 0x13e427d81eb08aa 0x125c40c85130982 0x1d5e23081eb854e) (w 0x210e367866f0c56 0x1a0428f87d10db1 0x14523e8c6cf1086 0x1f4436a4843844e)) (q (w 0x210a367c6cf1006 0x134c10747d18986 0x220423d830a841f 0x20a2423c4bb06a6) (w 0x1c8c3a985e30a06 0x18ac02780f30a7e 0x148436c80a10282 0x178e1e0888a8a07))) (q (q (w 0x148436c85030d4a 0x140c31086b08a07 0x8ec322865b0d02 0x1b52281c23f046a) (w 0x19bc35e85030a12 0x148c4bc86808a13 0x140c36a850909e6 0x170c33786bd0c56)) (q (w 0x142627186d48a07 0x1fbc12d45c38476 0x18ae34084ef0a3e 0xef41d584bf10e5) (w 0x146442383a88cb7 0x38c11387d10a2a 0x18ac36a83bd0cb6 0x1422315c66f033a)))) (q (q (q (w 0x113c3158645047e 0xea22e1c66f0b86 0x1b1a315c37b0766 0x1b3c35e85030b86) (w 0x19bc12085088a07 0x1bea281c6cf0a06 0x12643db450988de 0x191625f83a88b87)) (q (w 0x3b2194c329059d 0x18cc1cb465b8142 0xfc0cb46338732 0x1092337c45708aa) (w 0x21dc185442587fe 0x4f409785948d03 0x1a9601f822c8b2b 0xa36246828d0a19))) (q (q (w 0x123632982610ca9 0x239a286c3530969 0x2448782cf0fd2 0x1ac61dd800f0026) (w 0x1af61d484c708b5 0x193a363c4c70751 0x1c7c28346cf86de 0x101437546fb8f8a)) (q (w 0xb8c23c84468dd7 0x128c18184548e3f 0x38c06d82ce8947 0x1b9613e86e48f6f) (w 0xfe479803f0fad 0x68a3e2c4630891 0x68e0f8804d0a9e 0xca22a7c08b01cd)))))) (q (q (q (q (q (w 0x5941e18323110a 0x5432a416585fa 0x112442c852a8653 0xcea3e8c46f09a2) (w 0x134444047ef8802 0xf6626883d89053 0x1c1ec829b05dd 0x11bc2248445068e)) (q (w 0x18c40b784d102d2 0x12144c6429b8b5e 0x1fbe20887ee87b3 0x5bc0b5800d0a99) (w 0x211e28f86348a9b 0x148c3114857802a 0x175c39a884690b3 0x125c008800d000e))) (q (q (w 0x215c14d46278c4e 0x3400380110bae 0xc461798310908f 0x1c00882f70ad1) (w 0xefc42c4569801a 0xb7c248844a90af 0x124626b816f02d2 0xbdc2b483810675)) (q (w 0x18d41d7849109ae 0x3541e185d70a3e 0x3400880070c26 0xc2c26182b28923) (w 0x215c00683af0756 0x1c31385d7089e 0x1ea22b4c011001a 0x189e0b7816909ae)))) (q (q (q (w 0x184c24880d50ad1 0x1246008800d000e 0x15a628f87c30c69 0xefc0a6840f0869) (w 0x147c29186350c46 0x184c0e081bd0576 0x3400380110bae 0x16bc14d88470922)) (q (w 0x1c14d85d70ad2 0xcea0dec011001a 0x18d431184250fce 0xa6c0de851f0a46) (w 0x3400380110bae 0x5a42388564837b 0xc2c1d841c182de 0x1464261849d0537))) (q (q (w 0xd3c18542bb8a2a 0x15a627186968923 0xa760b781690539 0xcea2d7c3fd0869) (w 0xab23d4c40907fa 0xefc068484781c2 0x215e270839681a3 0x115242cc1310cb5)) (q (w 0x130427c84fb0c52 0x18a6428849708da 0xe72431c0150db5 0x14c041487b815a) (w 0x20e050844080a7 0xac22e1c3030b85 0xb8c45e42b1826e 0x1d062378740910b))))) (q (q (q (q (w 0x1fda442c8850e5d 0x101400447f7809e 0x13844064889882e 0x22c0478110901b) (w 0x27413e8218811f 0x4261f281089117 0x1f12406c37f1019 0x239a3e2c4d1087a)) (q (w 0xb9443d48b385fa 0x21ee202839a85cb 0x2464c8d10b09 0x10c0278001867a) (w 0x3cc08783910132 0x150c2978577008a 0x2341684043813e 0x210c1d54045804e))) (q (q (w 0x11bc44084bb097e 0x123c4a8408d877a 0x121c23984b88133 0xcbc19b8420867b) (w 0x1fa417b80088723 0x210e04581668fd3 0x1cfa438c2e910e1 0x1e21ebc46f07ae)) (q (w 0x1884194407983ce 0x13c3bc41e78cbe 0x11bc223873105ae 0x8fc31b86530ca2) (w 0xca624685e30c96 0x1cc627883c504a9 0x205a468c19d08de 0x1de417780410006)))) (q (q (q (w 0x16c421e82d7068a 0x11dc129875b088e 0xa640e388d10c6e 0x42c2f186530e22) (w 0x13bc37383290442 0x197c0f3848d033e 0x181c095865f0f86 0x1cd2129c65f033e)) (q (w 0x1cec203864f094e 0x67c12985d10836 0x13cc30384ef0dce 0x7940e142538cbe) (w 0x1f0c39a825d0653 0x1ba40cf8253039a 0x952129c65f0c0e 0x2204046897708ee))) (q (q (w 0x94c32b83d70f86 0x79c24687110c0e 0xdc41f0408d8cbe 0x94e00180b883cf) (w 0x20a21f0c3670d9d 0xef4454441b88fa 0x12dc0ea8328891b 0x1962194c25d0972)) (q (w 0x25fc32e880309d6 0x1c143c444a78cba 0xdac40d45b18a7e 0x139c32545d188e2) (w 0x1962327c239094e 0x95a329c4a709c6 0x194c24b8519054e 0x129c0ce84ef0c9e))))))) (q (q (q (q (q (q (w 0x7d43da880a84af 0x193e04583aa83eb 0xf8c40880910999 0x13741bd864f0736) (w 0x121c4824091887a 0x242329c9890c9f 0x228c1854091800a 0x3841d8430b8f22)) (q (w 0x1e61ab80788cb3 0x4720bdc17b095d 0xc2208ec0e10292 0x21420a4c8f3007e) (w 0x11341d444af87c6 0x1b9e1a8834f0d9f 0x241235fc3b70d7d 0x1fa41d746e98912))) (q (q (w 0x16e02d8536875f 0x211a29bc4610b85 0xc1c1d64711828e 0xdfc0538552875b) (w 0x15c17d809a8eb7 0x195e29086568137 0x21e42e6808b05a1 0x2c12945cd8d7e)) (q (w 0x137417687de84a7 0x233c0f287348d7f 0x15c23bcc4f30a2a 0xdec1db883d0b9a) (w 0x1c6638c851a8b9b 0x16062c087050b15 0xbba2c5c1b30735 0x249a012c0250692)))) (q (q (q (w 0xd2625b851109f6 0x1ed612e81c712c9 0x1772029c36d00a5 0x149a1b6c5bd013a) (w 0x23ba05ec0bd0182 0x8a404a40c18602 0x1e5c0f2822c812b 0x1ecc18443018326)) (q (w 0x11641a985278026 0xe0c00584df087a 0x1f6400947b3870a 0x11141a382ef0fbf) (w 0x10f4049821b0892 0xdfc261800509be 0x115a002c3850706 0x10f400282250f66))) (q (q (w 0xd4c06d8526800b 0x2c22c8457045a 0x14266826509fa 0x24e26f843d040e) (w 0x112422283470fbd 0x254054821d0446 0x133413384fd0126 0x137c103843d000a)) (q (w 0x64c41281c2800b 0x1400884df087a 0x70c10e89128127 0x137c103808b0602) (w 0x25621e80050022 0x5f422281d5043d 0x254458819389be 0x10f400880050126))))) (q (q (q (q (w 0xe1c3d54005840e 0x122419b821f0386 0x1d9422283090446 0x24e26f80030302) (w 0xb4204ac5210d71 0x1e5c0b581950126 0x81c21e845708aa 0xb3a049c497000a)) (q (w 0x112401482230182 0x81c21e817d0326 0x1532014c00509be 0x137c41240c18382) (w 0x11243b882ce8327 0x654168818103ab 0x137c21e845708aa 0x125c04980c1000a))) (q (q (w 0x604168887c8127 0x137c21e800503aa 0x23ba060c44f1212 0x16244c34195860e) (w 0x60422482eb0012 0x137c103802905a2 0x10f40ca80c1000a 0x16049887f0606)) (q (w 0x1c0b4829d1105 0x30443f82fd000a 0x137c21e8093032a 0x2624221400588c2) (w 0x984360402989ba 0x22b41a640938d6a 0xe5c20282528183 0x1ba20c0c37d073a)))) (q (q (q (w 0x11720cac4dd05c6 0x1dec1ec41d5813a 0x182a111c485120a 0x89615382a309ce) (w 0x5a424284711199 0x137441c416f82de 0xff4204867484cb 0x1160b4804484cf)) (q (w 0x1e52180c4dd0641 0x13443a0430789f2 0xd1e1dd88b28643 0x13da142c8df0509) (w 0x1344399438591be 0xc5622f8314870f 0x472194c7b50651 0x51c156411d854a))) (q (q (w 0xab619d86b0854b 0x1fda0b2c16b02c9 0x137431943d988be 0x117604f852488b3) (w 0x13de2e480a10cbd 0x1bc227ec4891069 0x193a060c4870182 0x13e4428452585be)) (q (w 0x1536200884c8a4f 0x115a305c8190fa9 0x76e26082db03b6 0xab21acc36706b1) (w 0xd1c29b83e705be 0x36c14d42ad889e 0x139433d400b8016 0x1eec3d0429b8d0a)))))) (q (q (q (q (q (w 0x14a1a3c4d7090a 0x29c44b405380de 0xfec2c6874880df 0x253a085c5b90216) (w 0x194433b80a104ee 0x17cc06282350476 0x98435484e50d4e 0x13e442a858287cf)) (q (w 0x52c3e982b71002 0x11121f3c95307ce 0x1944445817108de 0x21542c1848f046a) (w 0x1ee425d84c109f2 0x113e30b87d3056e 0x1aa406281250215 0x254a085c0e904c2))) (q (q (w 0x14c408585f3089e 0x17642c687890af2 0x98435480e907ce 0x662085c4e50d4e) (w 0x20fc08381e3092e 0x146428a84f909f6 0x1b0a067c0cf056e 0x2432083c3bf09ca)) (q (w 0x3ac2ae43e786ce 0x113e340864481d7 0x1b0a20dc41b0c91 0x106e324841b0dae) (w 0x1b0c298c24112b5 0x21cc3614583891a 0x2322c6c4d109da 0x163430bc673046a)))) (q (q (q (w 0x1b0c27486d28c67 0x121c4aa464f877a 0x6741bb854d121a 0x118c26882110836) (w 0x1536319864f087a 0x1d1422b82290549 0x17fc2a683690932 0x4dc09785a70bce)) (q (w 0x160c2e48635027a 0x10f4231858d0ce6 0x1d8433942298c9e 0x1f140b88214854b) (w 0x1c8c382838d05ae 0xa9411480f30a7e 0x1aa4027858d0c9e 0x160c2e480a10836))) (q (q (w 0x22a41e486b70c66 0xff430642158e52 0x139436d422986fa 0x89220dc215071b) (w 0x7fc347869b0912 0x13b411d867288af 0x185a231c687071a 0x160e1c6854d89da)) (q (w 0x14cc27482f111e9 0x14ce24b888685e3 0x6622c6c4f90a29 0x23b4229c4530f4a) (w 0xdac24382df0a56 0x236424f858d121a 0x11ec15b88550a66 0x2ec06285ff0a67))))) (q (q (q (q (w 0x172427b814105e2 0x13b4339841b0d9a 0xe3423185830422 0xe3427686730482) (w 0xb841f5834c85e3 0x2ec4a381c90e92 0x14cc1b58099091e 0x13dc42a890d0282)) (q (w 0xadc3dc858d0b92 0xbc421385ff019e 0x106c366863508f6 0x8441c684ed0ce6) (w 0xe32067c4630b06 0xf6c39f41c98a62 0x106c1c483a30392 0xe3423780cf071a))) (q (q (w 0x33c4ae838c819f 0x16bc1f38554819f 0x93436d81071126 0xff437a4107829a) (w 0x2bc43841c986fa 0x77410242f18796 0x12d421f84b683bb 0x6fc1ce81dd071b)) (q (w 0x12740ad8519089a 0x92408383670796 0x13840578233048a 0x1b340e482f1121a) (w 0x1a1c29186da815f 0x1f32083c245049a 0x41c05741c9848a 0x41e230866e815f)))) (q (q (q (w 0x20820e4c1c90d99 0x19ca0eec3bf019a 0x1b0c06a824989ce 0xbc605786b7019e) (w 0x130c27188510da5 0x7241df82f10756 0x2bc35b80cf0d86 0x2bc12686da815f)) (q (w 0x72627586d2815f 0x13041f084130a25 0x181c0d384970a4e 0xbc616b8314834f) (w 0x7da18ac23f0a15 0x11a40d341f783fa 0x13bc25382551282 0x113a0d3c31507ae))) (q (q (w 0x123432a4315897e 0x19340468657034e 0x1592046c4ef094e 0x69e26388bd003e) (w 0x10c21cec4890e15 0x1b43ba43cb89ba 0xf9e181826287c3 0x104e0e182db0ad9)) (q (w 0x197428f85231181 0x940ec441b811a 0x8dc12b8636804b 0x1f5212bc41b0c9a) (w 0xc6220dc1ff08da 0x139c32e4047808e 0x23612b864b011a 0x25da12bc355115d)))))))) (q (q (q (q (q (q (q (w 0x1ed425a43198c3e 0x7bc24e83670a32 0x12143d083ff081e 0x109e279861f083e) (w 0x41a122c2450119 0x1aea083c497087a 0x19a43ab843f89c6 0x147c33d861f09ce)) (q (w 0x2642227c4270d86 0x1b0c18c84f30c3e 0x1ae4291851d0cf6 0x11ac3054319889e) (w 0x90c046444f86e6 0x10f423081928487 0x11a61d985ae88c7 0x232236c3f50d6d))) (q (q (w 0x34c1d64005800a 0x1b0c06786b6875b 0x91e123808c894f 0x1f941ba87d512bd) (w 0x13b431c88d50b32 0x28414185790a8a 0xb2c48884b88a17 0x144a165c20306ea)) (q (w 0x122426082a30956 0x1d7c16b84470892 0xb2c2d0813f0092 0x93c31f861f08f6) (w 0x1d54136817109a2 0x1c841f980a10426 0x93c23d83f30a16 0x67a165c0a10476)))) (q (q (q (w 0xe9409587690956 0xb2c25382610c3e 0x67c2a586aa833f 0x2294123820f0476) (w 0x200c27586a2833f 0x67c165c23b0cca 0xf0427685bc833f 0x16e411d85b310d6)) (q (w 0x67e128819f074b 0x12ae2df87290b71 0xf4c1e084ed0d71 0x42c34f450b9152) (w 0x1a7435088a9077a 0x1a82085c4ab0a16 0x9440cf810b0f0a 0x9440cf810b041e))) (q (q (w 0x12ae11d86648217 0x42c255823b1011 0xb1c30a410b833e 0x158431f419f82de) (w 0x23540a78598858f 0x15e43a485450eda 0x28427683f30506 0x16342c344ab8246)) (q (w 0xb0c11d84ab0abe 0x11ec10782c90ba2 0xb26394823b12c2 0x17da255c0a10ec5) (w 0x235406185a1029e 0x2841f984ab01da 0xb2433486ab0d72 0x13c41e084a7058e))))) (q (q (q (q (w 0x11ec091820f0e52 0xb2c0cf823b09a2 0x9441d2824f0216 0x40438e410b848e) (w 0xbec191410189f2 0x67e117808c829f 0xb1e1b1862b0845 0x1e6421d84110011)) (q (w 0xb1a164c1590f36 0xb1e197833705ee 0x1ee400481fb0ba1 0xeec16482c7060e) (w 0xb1e00383731176 0x262164c4e5087d 0x113c186409983f6 0x7c1978373064a))) (q (q (w 0x1bc41708003000e 0x16f2163c2c708e2 0x215400442cb89ca 0xb1e16382a7060e) (w 0x18f2170c4e50bb9 0x4c22782f789c6 0xc1c42a833b001e 0x1bc217dc2c7054e)) (q (w 0x8bc23880990306 0x8be16382fb046e 0x1a8a0a9c153086d 0x8bc15387db09c6) (w 0x2be05785c8845f 0xb1e1f983f70bb5 0x143a17dc0150d71 0x1294209426f84de)))) (q (q (q (w 0x85610a86cc86c7 0xe96120823b0b69 0x22084c1090221 0x232088c4110802) (w 0x934046424b8496 0x82c054821e849b 0x104e29085b48153 0x20ba21bc37d10f5)) (q (w 0xef433d443f8012 0x3c21f44a58cfa 0x129c1e086a8887f 0xf341db869e8a17) (w 0x1a741e086aa8a63 0xf3435445318a62 0x4c43e4450b8a16 0xc52299c3f30142))) (q (q (w 0xace25d86450566 0x33a18ac1370b25 0x23922a5c2610f12 0x8d404645559006) (w 0x72e0e58714846b 0x190a143c2870119 0x15864be880309d6 0x1df22aac5550c7d)) (q (w 0x12243fa456d85da 0x2ce05986be8af3 0x11d203cc0790101 0x138c32144758156) (w 0x139c31c82a70fb6 0x19a2c1c5610c8e 0x95c24880870036 0xf3c17184588037)))))) (q (q (q (q (q (w 0x2d605a808c88b3 0x1cb22aac48d0aa9 0x103c4bd458786de 0x18ea2c9c7e710a6) (w 0x166628f85838b06 0x191c2cc85930c91 0x148c2c145558aaa 0x144a2c1c5550c82)) (q (w 0xca22c9c49f1132 0x9ac301834108de 0x160c323848b0742 0xc00d426b8f86) (w 0x89c17781610762 0x111c1e283790f4e 0x11bc45484b90e62 0x1ed439b81c3039a))) (q (q (w 0xb341c0850504ba 0x1f0c0f288030bc6 0x180c3bc84070e6a 0x18fc3f3857d099e) (w 0x160c3238561002a 0x200c16684bd0aaa 0x160c32385e30fce 0x20ac13580150c7e)) (q (w 0x160c32385610c76 0xc2a00dc5550c82 0x82c04641e5866e 0x89e25d87ba8417) (w 0x163212ec4dd0ca5 0xa44046426b856e 0x87e10f808c8523 0x23205cc2110171)))) (q (q (q (w 0x2c404642cd89be 0x2de05b808c8163 0x23210ec21d0119 0x136c046438189aa) (w 0x1356270808c8743 0x232118c2310119 0x81c04642338466 0x826104808c840f)) (q (w 0x2320bcc1790119 0x84412d417d82fa 0x956108825484b7 0x9a20c1c2110305) (w 0x86c04642698422 0xa5614a808c8437 0x23226dc7a30119 0x1b8c04644df8e6e))) (q (q (w 0x1416416808c89c3 0x22f22aac2110c5d 0x1acc04645618422 0x160e10889208afb) (w 0x2322ccc2110e99 0x8442cd40fd81fa 0x169e3b2808c8b37 0xa622d7c7eb0119)) (q (w 0x8443e842998422 0x17fe10886f88bc7 0x232301c8570119 0x84427b4607901a) (w 0x30610880c089ef 0x6020c9c1930119 0x84412941818422 0x69e10881a684a7))))) (q (q (q (q (w 0x232057c0af0119 0x84444240a98152 0x236231808c8c17 0x1b02108c21108b1) (w 0xdc404444598632 0x1ad440186ae88c7 0x5ce0b982188c1b 0x1552025c04b03a9)) (q (w 0x2841b686ab0832 0xaf4275876a83ab 0x1aea1b6c8030d76 0x1dac2aac80309d6) (w 0x3c00488d68c2f 0x18ce0ac85e48c5f 0x260a31ac7e30d4d 0x100447846379096))) (q (q (w 0x18ee29086da8c73 0x210c370463f802a 0x180420483fd0026 0x24168871a8c83) (w 0x190430c800f0f52 0xdec30083fd0812 0x18060a5880087fb 0x87a320c4f90a21)) (q (w 0xd1c1a284c510c2 0x266c38987a10c2a 0x9840674347859a 0x190e11b866a819f) (w 0x10e40fb811102bd 0x123c1b784b50866 0x116c1d383030d06 0x146411581b90982)))) (q (q (q (w 0x149c31487b910a2 0x175c070860f092e 0x17920fbc0db01c6 0x424089422b85c2) (w 0x121c23884428213 0x1c34195411385be 0xdb436042e188e2 0x1da43da84b086db)) (q (w 0x9042758668874f 0x18a636088030d76 0xdb633d831906d9 0x5fc22581d70059) (w 0x75e00a8318805b 0x1672322c0150d81 0x18140e0805b079e 0x19261a084208b3b))) (q (q (w 0x10fa108c4710421 0xdf4325c34106ca 0x846108859d0c0a 0xc9c1a1834f087d) (w 0xb8c26e84790e12 0x16c1be84c7079e 0x8442ce86050382 0x16c325850480b7)) (q (w 0x16e302837d0b3a 0xb42108c465111d 0xd0e195832300aa 0xb5419380630bc5) (w 0x18140e082d10d2e 0x16c17282e309b6 0x119623884dd079e 0x11e623883cf0df9))))))) (q (q (q (q (q (q (w 0xbfc23c87ed0c51 0x119402a8211064e 0x119617183cf08e2 0x84419382ff0591) (w 0xf3c232847100aa 0x18c2cd405585c6 0xce416a83270842 0xd041b9805505a2)) (q (w 0xc0417284710686 0xf3c02d84db08ea 0xb8c26e81c10c0a 0x248c242802880ab) (w 0x12a4288405b8842 0x18c0d7871e80c7 0xf8c397801d00ca 0xdd41b2805b06fa))) (q (q (w 0xc9c191834106e6 0x846238805505c6 0xf8c397804504c9 0x1494210826586fa) (w 0xb961c8830d127e 0x84426e83a3002a 0x263c02d42ff8852 0x186423882e30aea)) (q (w 0x9c0ff81828603 0x11c437885d10132 0x17fc24487148687 0xd0c21088b70fea) (w 0x7040b383010f9a 0x10a4238805505c6 0xbea17fc2ff0632 0x137417243438816)))) (q (q (q (w 0xb9617f83430422 0x1f6400f801305a1 0xbfe0e0843d127e 0x12da1a1c3730691) (w 0x19403fc43900fe 0x231c02a81c10686 0xbfc171847106e6 0xb942e782290812)) (q (w 0x69c39742298422 0x176171805d003a 0x11c417285cf0452 0x1742ff86fe8453) (w 0x8a402a816708e2 0x59c04586fe85cb 0x111c254864085ff 0xbfc19c80270687))) (q (q (w 0xc04172832b0c92 0x704114816707fa 0xcaa114c47105c6 0x7401382e10686) (w 0xb960b3847105c6 0x15417285ff0755 0xc320b3c37b02ce 0x24aa172c32f0a4a)) (q (w 0xd4c1dc8183035a 0xc3418f805d0722 0x84423882e31286 0x99402d41ad82ce) (w 0x11c40d682f904ce 0x8a426e821105ca 0x8a4360801502ce 0xd2403241ad82ce))))) (q (q (q (q (w 0x1741c8835300fe 0x23f44a1830d063e 0xb8c0e081ad127e 0x59c108847100aa) (w 0x173c210407f841e 0x182c26380570226 0x94c0c0872f1172 0xb8c26e807f0006)) (q (w 0x2e203fc47100aa 0xe64263837f10da 0xb8c26e807f072e 0x3a03fc47100aa) (w 0xb4c0898057111a 0x1bc263837d0ac2 0x13740e083970eee 0x1be03f847105c6))) (q (q (w 0x158416983650135 0xb8c0e0837f087e 0xd940a7409b88e2 0x6bc03240b9801e) (w 0xc9c191856506ea 0x1cbc05382d105aa 0x2e402a81c10136 0x1fc0378417080a)) (q (w 0xb82032c2e308e2 0x1bc202806500ba 0x17623882e300fe 0x10fc05c85a70669) (w 0xb743978437098e 0x11c426e81c1016a 0x196171805d0c0e 0xc8c301837300b5)))) (q (q (q (w 0xb44198833505a6 0x17430384710382 0xd2032c06505c6 0x1382037c0b906d6) (w 0x19203fc5a7098e 0x17403f82e300de 0x1474339406588e2 0x1cbc10e844680df)) (q (w 0xdf4171805d08e2 0xd41f1806300ca 0x704238807f0672 0xb8c02e86030c0e) (w 0xb2201ac06506fa 0xc744798035076a 0x100c02d405d806a 0xdf421f405b8832))) (q (q (w 0x10142ef406386fe 0x16fc04b809d0aa6 0x139435c406580aa 0x29e064894c80ff) (w 0x2d633e82430c86 0x4942d180610bf1 0x9f405a8123026a 0xed435c80550b7e)) (q (w 0x11c40ff82430836 0xd41e3867d05c6 0x177c202810280c3 0x70c121806500c2) (w 0x19f40ff84b7093e 0x11c40e0851f09f2 0xed417d86cd00ba 0xb8c48b8035078e)))))) (q (q (q (q (q (w 0x19f40ff855e80c3 0xbec36684710a3e 0x19601a83c7076a 0x147c2af87af0cf9) (w 0x1b3423881c1093a 0xd41e383b505f6 0x2e60ff85d0816b 0x121c28f88950cf9)) (q (w 0x11c4030806507a2 0xed417d86cd00ba 0x5e2030c035078e 0x1594089817b0136) (w 0x137403084c706fa 0x146c335406188e2 0xb4192835309da 0x15840d38113087e))) (q (q (w 0x131c1bf837d0726 0xb8c26e81c10986 0xed435c805d08e2 0xb601a83c700c2) (w 0x122427689190cd5 0xbec366851f0382 0xd41e383b50d72 0x7c471832480cb)) (q (w 0x60a081c47105c6 0x11c4032810312ea 0x18428f867d00ba 0xf1c1da82fb0d9a) (w 0x138c3624065806a 0xf1c26e85250207 0xf1c0814125806a 0x12bc2a94135806a)))) (q (q (q (w 0x4d40ca8183004e 0x184032812507a2 0xb60168035078e 0x12240e082af0b19) (w 0x19ac23882e3088e 0xed401686b909da 0x8b2030c035078e 0xc619280330062)) (q (w 0x1841e8849d0a35 0x130424484ed0cd6 0xb43788565088e 0x1ae423882e30382) (w 0xb601a83c7076a 0x130427c811307a1 0xf601e86a48067 0x18c168820b0999))) (q (q (w 0x149401f88f30b4e 0x2d40198103087a 0xf1c23884dd0382 0x111a016c02d006a) (w 0x1c5a030c48902fa 0x13b418c406585c6 0x145a05ac035076a 0xdf404d4125893a)) (q (w 0x1c6413487668137 0x13e420283e50fea 0xed40eb4135855e 0x248a0a7c7cd006a) (w 0xabc09a8513093a 0x111c244806f0982 0x70437888fd0aca 0x2d4016847105c6))))) (q (q (q (q (w 0x5ee0e087b882cf 0x11c40bd848912d9 0x1ba0b3c16700ba 0xed40b38669002a) (w 0x59e01a80b5005a 0x59c016819f0f99 0x7043fa416780ca 0x186171847100c2)) (q (w 0x59c037c06500dd 0xb20b3c02d016a 0xb2037c0b500de 0x163448640b58a3a) (w 0xadc03280b510aa 0x41438c40b580de 0x186a082c4f907d2 0x1bc4060858f0116))) (q (q (w 0xb8c26e80b50226 0x1bc15b816700ba 0x159409280088117 0x41404580270de2) (w 0xe4c0b384710382 0x22e03782b7006a 0xb8c244896d088d 0x22c05ac05d08e2)) (q (w 0xc601e80308117 0x15c0f480390649 0x60c24f81f30316 0x132410685650386) (w 0x17423882e30062 0x1bc0e080b5055e 0xc94022822c8073 0xb8c0c181af034a)))) (q (q (q (w 0x2d4157805d08e2 0xe42a7806f0382 0x15401a83b50116 0x15e092830c808b) (w 0xc940d488130331 0x1304264822d00ae 0xe42a780450aca 0xed4238805505c6)) (q (w 0xabc045805d006a 0xe603781c1016a 0x742b280570649 0xb8c01c8003004e) (w 0x17401a83b508e2 0x1bc0e080b5055e 0x7421e8362803b 0x11c426e81c1016a))) (q (q (w 0x7601a839300de 0x7c19283530a35 0x130c031809b0912 0x154c2b284430226) (w 0x13740e0801d073e 0x59c02e847105c6 0x67c0a7401d80de 0x76016806f003a)) (q (w 0x18400fc5210dd9 0xf1c3658389061e 0x9e01a83cd003a 0x1b2c1c4830f003d) (w 0xd41e383cd003a 0xe629086ca805b 0x1b42022c19f0d09 0x15e0c281890fae)))))))))) (q (q (q (q (q (w 0x74360802710c5 0x9e01a83b5079a 0x122429087f50d09 0x11c417181c1088e) (w 0x19436d83c70d96 0x17601a83cd003a 0x110c26087951061 0x1b0417184dd0912)) (q (w 0xd41e6801d076a 0x274053406188e2 0x1794338813904fa 0x18e36d8405026a) (w 0x191c10189390525 0x9f404e80b90ba2 0x1b2c2f284210272 0x215433a406f8db6))) (q (q (w 0xa8c031806f082e 0xc3c37781c100c2 0x1b041e386cb0712 0x740328027076a) (w 0x1740b88035079a 0xc3c03286db003e 0x741e386cb0712 0x218a00fc035079a)) (q (w 0xf3400e86c1005a 0xa22016c035076a 0x8dc418406191d2 0xf3400e83b50d82) (w 0x2352031c02d006a 0xc41ba85a50ede 0xc63238993054e 0xa9c032c4eb0ce1)))) (q (q (q (w 0x1d6c018869680df 0x60c24484430992 0x18c2b08553012e 0xb8c238801f00aa) (w 0x9c0b8802d09ba 0xc3c37783c70d96 0xd41e6801d0712 0x29c11686708063)) (q (w 0x17fc09c827d0332 0x1bc01885e504a6 0x25c36884430992 0x154c0da81950912) (w 0xc3c37785610306 0x1b041e386cb0712 0xb403086db076a 0x13741718471003e))) (q (q (w 0xf34031802700aa 0x1fd200ec01d006a 0x704016801d02fe 0x5f410f401d80ba) (w 0x9e1db8508803f 0xc2a016c0a1104d 0xc64018337077a 0x122c39285930e75)) (q (w 0x1274367403586d6 0x200c48740558fd2 0xa344b8405d8cea 0x18631887e712c6) (w 0x18e29a85990b75 0x6a037c2430035 0x120c333408b8462 0xb1c23685e68137))))) (q (q (w 0x6740ea85bc816b 0x114a05cc4ef0c52 0x834422822d05ae 0x95439d81c30bba) (w 0xca438784810ed2 0x14c407683750176 0x150c2bb85a10d3e 0xa4c2ae8049009e)) (q (w 0x504401861f0432 0x13c42de84270d72 0x18a415e819d08de 0x22742f484cf09de) (w 0xc18172 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2656641904884941111300),(2,15503646772),(4,119860593524869),(5,69521167673662057521537171),(7,119860593524871),(9,119860593524883),(10,2072663),(13,1376296),(14,1745097),(15,9002857882568352759860),(18,584371778990724007074964283556),(19,139104932782293),(20,8707908162163903733966),(22,84627943648315083336130577),(24,1121520016971981000),(25,9261364526470401695840),(26,9335178513917307797661),(28,1117015861279785025),(30,896320791733747847),(31,1892487),(33,1062180362136924143384868921369),(34,1116993320955412532),(35,99135754491495030840303621),(37,10330505473189151449105),(40,178283314408939000453610389508),(41,61964864567030738534408327),(42,65894427130824865577771170),(43,1116958681976872999),(45,76473118388803323393851596),(46,981897982155620454),(48,1139547060267655288),(49,954848893110493205),(50,136351656640615),(52,2150158270771006118234128973406212),(53,5030552625516973389041000359534712),(55,12952436776),(60,591788537418144567137638875270),(63,123159664599136),(65,26297272793355832021737497),(66,1062977070912110768),(69,12281348136),(70,15503564852),(71,6936696433976968110220),(72,69823546729544850930417811),(73,1139547059529613432),(74,1008923972664475713),(76,1044947826982265005),(77,9298113876332685008950),(83,26296350433634148407255060),(84,9002970478055991173172),(87,138546787024920),(88,86321663090740),(89,990910129816969349),(90,1135023664799686749),(91,117107988668468),(92,76473745532991605471256597),(94,14647012049144898576388),(96,626472923406267238618409279524),(101,136354475016279),(103,8322211925),(104,1013428126947205273),(108,9150553421901131186296),(111,9150553435095270719608),(117,11400231966485950660616),(120,10330568530181138620424),(122,14905446628855839596585),(126,6420241645857945133108),(128,544759813907196506535418372228),(129,126458870571104),(131,127005808246952),(132,465521675725584822268471689356),(133,16711688264),(136,1013431426018943109),(137,134155586871497),(141,539799589239986660098893299854),(142,7932969247039175237786),(144,14362787961),(149,139101174472866),(153,711652310518341665),(162,136353804124215),(164,127007955992776),(168,123709823377553),(169,1013430876397641887),(173,123709554892945),(177,9150485859658302169097),(178,574474001627545014367587459225),(183,16980189347),(185,11363464594522804396052),(188,11342749748),(190,11611185204),(193,774711505958502453),(201,127558516842548),(203,819750800968704134),(204,1035923583082487942),(205,126456656355462),(207,12953509940),(208,89464348038147043567673352),(209,2109551357672841624852033526038545),(217,977398225181523992),(221,8781695134059420057773),(222,12886237208),(223,864796144030818462),(225,102266259734690),(228,138553901154359),(229,1044942877569163397),(237,75868876875959185482023074),(238,123709487784083),(242,1035948325315731656),(243,1139538262832316561),(245,1044962120096473250),(247,981902380337037398),(250,139101174374562),(251,571996308160163753333550669888),(259,12282388532),(260,12550823988),(266,138555176222816),(267,227799103071321209012989624332),(269,12684927028),(273,9335151506614537322696),(274,106115691282553),(275,138004548583588),(277,136353804419100),(279,1013416031312355400),(280,12282306612),(281,12282175540),(282,16711606324),(290,12953264180),(291,16711688244),(292,138550679928953),(293,16711491636),(294,16711360564),(297,702645114753835061),(298,864791195288797237),(299,126457260597391),(301,1116998271979683893),(302,1040451374985887949),(304,16979255381),(305,1013428126947401881),(308,1135012671898484789),(309,14698340511),(311,11363577191111498047513),(313,11363487112520941248532),(316,11363433064927097757716),(319,113810997526687),(320,106113745019037),(321,1531292599292960788),(322,139102113833117),(323,106115556941876),(328,103915459944500),(329,18135842811238431282331656),(330,139100905775156),(332,7084410015748688412725),(333,136353804714048),(334,134155989524643),(336,1076486768202145926),(338,1135044003617046582),(341,13893116063),(342,127008694264009),(343,105015642783906),(344,2398315440155648008200),(345,1103508367040241864),(348,105014904504479),(349,8486470657790193090694),(352,16980123837),(356,15436791929),(357,117657945710616),(358,2007092),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(365,138000387637410),(366,7969952819276588228756),(375,954875284611965060),(376,99139185689483229163495449),(379,1035908187637710969),(381,139103255052384),(386,972895730904801415),(387,14698422455),(388,963883583378350214),(390,1035945575865442438),(392,99135754595081671299113028),(393,12101951365465422479368),(394,702640711069343769),(396,14362288214),(400,136904365940932),(404,1044949475578585250),(406,14942340130748496445506),(408,923326993851793540),(409,1135030266232471708),(410,932334193106534532),(412,986377388634980484),(413,119860593524899),(414,114362968047785),(415,1099005867595538637),(419,9335007370531914924084),(428,1071980420265459854),(438,14362001472),(448,16712114228),(450,139105066934441),(451,139104932823208),(454,130855843963056),(455,1391662868097171476),(462,127557308883089),(464,16980549684),(466,136901479104536),(467,9335124487766290178210),(470,8523368657784918974599),(471,65894427130823216108683414),(485,129757875970212),(488,1008926177124515936),(490,123708548259973),(491,16711950489),(492,89464311009554755215458329),(496,7674624745370176069774),(499,8523409190181364228249),(510,123709488275657),(521,864774699728248856),(526,9335151500565344010402),(527,16980590812),(530,16980386011),(531,139103322161238),(535,16711852185),(536,134156258173092),(544,26296350424615404213313556),(547,129757942939812),(550,1949907),(551,1040455222471172258),(552,138005421293784),(555,1040437628137390201),(556,16644751446),(558,4612068841989846802454),(561,7563957791725995524232),(564,1013430327111753888),(582,16711950551),(584,1035942826683719814),(589,626468995062089370050976153762),(593,1044962122311327951),(594,9187455935386055524416),(595,138552828133500),(597,1265562078530674713),(601,118761685704851),(606,1139547609151111356),(618,16443416628),(623,1139514621251829812),(635,9297843628468399939605),(638,1044958822098403501),(641,7181353014),(644,16980582616),(645,1135044009858662472),(646,1062963875161890992),(647,1387155418501259289),(659,1892571),(660,262470492037476332793191841836),(661,1121526065158439108),(662,229254349103124),(663,3514653),(665,37782510914143669815861273),(667,15503909071),(669,3481873),(670,18740379517029239962648584),(673,3514649),(674,3547417),(675,3416349),(676,2793757),(677,1531271707766267924),(678,1135044003617234996),(680,3481897),(682,136903559659575),(683,3578961113414436593686),(684,27807507699133690547486740),(685,954875284611965093),(692,1116972980930379879),(693,3481929),(694,9002984003701568602245),(695,119688268305299409180672066),(696,1121517267924459668),(697,257506036793998641153001570312),(699,3514709),(700,15906381986),(701,819735405523927127),(702,6530877072654526980148),(703,139102986608809),(704,1589824000480419869),(705,8264825944947502260245),(707,139103322177741),(708,9003029041897000100018),(709,604181237950603191449312477208),(710,1794238),(713,137454792868015),(714,711647910324084761),(715,657604719426961424),(719,900799093062967305),(726,1139538264174731440),(727,139101711122484),(728,1265580220472336404),(731,84628017435291377369079833),(737,127558852731087),(738,8302025742199268319385),(742,1121517267924459682),(744,13758963888),(745,53803323994527478711566364),(747,864771401797632064),(753,9187496469986557329461),(756,2072637),(760,711649014467035166),(767,5756068781163868618805),(768,123708816744605),(772,106115489849489),(774,116556286443604),(776,1134987379439861884),(777,963850593599782998),(778,1139521219596877986),(779,136903559659584),(780,118211795869897),(782,118210990121095),(784,16711868629),(786,118211795820679),(787,16980148387),(788,117658012811350),(789,123709488275654),(790,819735405523927094),(791,981897982155931678),(793,9150598476589773553692),(794,693321382779867144933582512148),(795,5030582340612753309935096401281144),(796,123709756252305),(797,1135043453593067585),(798,1035908187637710950),(799,1116958684795822145),(800,1949915),(802,139104865665144),(812,968389381894627487),(813,10330559516384881221654),(817,1008886589873487968),(826,1117012568181407864),(833,981897982156210240),(836,981897982156251301),(838,130857454805197),(840,1139516271324741790),(841,123709823844559),(843,1116972980930379896),(862,8781690629361354981542),(867,124809067028678),(868,534855084335047932438880764036),(878,31133418915280303409061913),(879,16980287693),(882,1387177408263856153),(883,118761685917903),(885,120410818732189),(888,13758963876),(889,9335151500564068843677),(891,16980345045),(893,76473265944738765915865238),(896,16778797215),(897,16779108542),(898,3416405),(899,139103792021700),(904,64986515087325502857519249),(905,16980345020),(912,169880721203220),(913,3416373),(915,154485410668564),(916,16711950537),(917,977365239832690760),(922,2072814),(924,1139531116677685405),(925,1139514621251829917),(926,864791192402665526),(929,1139540462392541341),(930,130857454665901),(931,136904768676053),(933,1071984268556165296),(935,1873515038850056200),(936,702645111263600673),(937,1387155418836803613),(939,127006546518178),(940,139103792021668),(942,864776896871931929),(943,27808430103891370167140360),(945,154487558414356),(953,7379409246058533036055),(954,7674624745369370738828),(956,139104597278882),(959,130857454641328),(960,1337586683192967176),(961,89464347903039054343880729),(962,16711950549),(963,6715317487940734992405),(965,1531292598487195673),(966,7674633752569565028488),(967,127558852591782),(968,120411020517574),(969,139103388901540),(970,16778797239),(972,123709555335328),(974,127008694149296),(975,123709488275606),(976,16980590780),(979,16980041887),(980,1013431426489106595),(982,8301827554674377588872),(984,6494006103054195196039),(987,7932987261437885997188),(988,12282331298),(990,11364333881070241357844),(991,95669055668383),(992,1878047777884643353),(993,2072766),(995,10330559504839942021139),(996,27808430045344575414018068),(997,972895731106570441),(998,138551350992993),(999,136354877866039),(1001,16778715295),(1002,127558852673712),(1003,1892518),(1005,1892542),(1006,127008761372873),(1008,108312969494662),(1011,2072783),(1014,16644882519),(1015,1013431426018992285),(1016,118211795796118),(1017,9335169515514481582200),(1018,12953419938),(1020,1117012568382709880),(1021,123709487784081),(1022,120410953269398),(1023,16644751542),(1024,123708816752797),(1025,2040039),(1026,11544051871),(1027,1139534415213011140),(1031,972895730502393991),(1034,10330316306611035054088),(1036,127006546469026),(1038,972895731106373785),(1039,139102986404013),(1041,62870636653085369849487496),(1049,1531332181376016404),(1051,123709488177312),(1053,9003002018649834406021),(1054,9187469459386929922181),(1055,1130507972356915350),(1056,1013430876934217881),(1058,12544222866020157857817),(1060,123709823836361),(1061,8117540287063193264261),(1063,1044962122311262409),(1064,2048231),(1065,2072796),(1066,1695934),(1068,84628386424209449347653654),(1069,139102986444957),(1070,1116998820728602711),(1071,5608368697541545656344),(1073,136347764326487),(1074,3394583752918306299924),(1075,1040450275608510671),(1076,8560262140434176311432),(1079,1013430876397641885),(1082,1013428677374107793),(1083,118761685926023),(1088,1121530463204942039),(1092,995412629462950021),(1096,138003206561927),(1097,1013428677710028960),(1101,1013427028106674333),(1102,2072764),(1103,123709823844557),(1104,1035941177416278183),(1106,16711868617),(1107,9187469458837173674137),(1108,2040024),(1109,2072669),(1114,69521204589670402503540870),(1115,120411020517526),(1119,1099008066618687525),(1121,824256599485046934),(1122,15503909065),(1124,1589817402068475933),(1125,99135754491495030840434713),(1129,569520426900938313425690534038),(1130,10330613552982870097937),(1133,139104597156028),(1134,15503646879),(1136,16980082781),(1141,127007083511974),(1144,123709823361169),(1145,1892550),(1149,6752310066280509128768),(1152,1035923583082487951),(1154,134156258173124),(1155,128108607766600),(1156,1335398),(1157,127008761258182),(1158,1135026966690889852),(1162,127556503576740),(1165,1433759),(1166,1008911878036856928),(1167,6715299436706505596949),(1170,139101375635620),(1172,9335047910077265846336),(1174,123709823770784),(1175,9150287705672744869909),(1176,1044962122311000230),(1177,9150598491985956544632),(1178,9261337509270817980578),(1179,5030423864941480082096185101459478),(1186,9150233644881338966041),(1188,114363102265517),(1189,9335169515514951745656),(1190,2213847997219260776468),(1195,1103502869683200157),(1196,1265558228897800221),(1199,15436529751),(1201,9335169517714511872120),(1207,1121502420288323608),(1216,1139514621855809693),(1220,119861063303365),(1221,1139523417948831901),(1225,1116992774421545013),(1229,139101174472756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c1ca88650d55 0x12141c3844707d6 0x17a405c80c102e2 0x11bc0ce84cf09e2) (w 0xe542d783da8173 0x133c30f844709e2 0x13bc3148387090a 0x11bc05c819d084e)) (q (w 0x13c3c083d88183 0x2e430f85ae81db 0x49610d84bc820b 0x49420a87e700b5) (w 0x2e41c380c1020a 0x16e213819d08de 0x6a05cc1790035 0x7ba060c05b0afe))) (q (q (w 0x30420a84030fce 0xe1408981ee8183 0x1e8425e84c109ea 0x16c00d84cf04da) (w 0xb7c1ed41058182 0x13c43c9852b0d12 0x133c26084f5070a 0xcf209ac48508fa)) (q (w 0xd141a089250356 0x211400b8000829f 0x14bc2bb80f3021e 0x14fc06380bf061e) (w 0x14b42ab83db0aba 0x50412584f10a1e 0x18a42de86b9013e 0x7ba000c6ab09de)))) (q (q (q (w 0x42ee8285080e 0x4d420f83eb029e 0x109c2778629099e 0x6c11f866908fa) (w 0x185c08280c100b6 0x143c16b838e8003 0x27e050894c80b7 0x2fe06680d30d2d)) (q (w 0x1e342be882301f9 0x31e00e86b48183 0x19aa066c24b0035 0xf1445440fd8482) (w 0x4d623b801a820b 0x125c0a488190e95 0xf420a4c46111e6 0x190429b84610efe))) (q (q (w 0x53e3118819092e 0xaa41538457020d 0x41e40186cb0c46 0x11840a4884f0065) (w 0x130425d814f0c46 0xce24b81070a26 0x41e3ee82fd0d8d 0x13ac3ff88030d75)) (q (w 0x1c40cc414f8442 0xadc388811f036a 0x81c11682cb00e3 0x59e2e382b7037a) (w 0x8c40b380e10595 0x16443a882350b8e 0x48c0a182330266 0x147c2e34143857a))))) (q (q (q (q (w 0x1e9c0578167846a 0x1b40fe87b082f3 0x4a40b3885e82f7 0x4a60a181790b56) (w 0xa44036808f0211 0x13942fe408f8372 0x4a611981288213 0x47c11880751201)) (q (w 0xc542e585d3056e 0x4bc09182070442 0x146203ac129026e 0x50e0cc82b503c6) (w 0xd5c1aa844d0761 0xda427285f707c2 0x23c420084110c5e 0x8b411a82af0bfa))) (q (q (w 0x17ac2ca81230286 0x4bc103807511a6 0x1cc3ba41438252 0x1004208800f06d2) (w 0x17ac15788f100da 0x1452039c20711a6 0x8b40c8817b05b6 0x16542f5814300e6)) (q (w 0x4bc091820711a6 0x1ce11880750252 0x8c4038807f0d95 0x168c2fc88c3046a) (w 0x81c03985df0c46 0x4bc0a0813d0246 0x32a038c129026e 0x17e407086b9046a)))) (q (q (q (w 0x139411a806a80e7 0x1fbc060857d00ce 0x184c42a815106ee 0x19e11882b70b2e) (w 0x2154300858d0011 0x38406e80d700ce 0x504097807100e6 0x48c09480e9027a)) (q (w 0x8d40844067856e 0x2154088406b8bee 0x2c404782af11e2 0x1ac06d80e30be2) (w 0x1cc03385950bd6 0x4a40a0812f00e2 0x8d411540678246 0x1c403385cb01c2))) (q (q (w 0x19e094812f026e 0x4cc2fc812f0b7d 0x19e002806680d7 0x1c62fe812f0b8d) (w 0x1ce2f281370b8d 0x1c1a03ac24f0035 0x13b4309407f88e6 0x2c617b8696811f)) (q (w 0xb3c0b587d7091a 0x23e047862c8183 0xaf40a980e711f6 0xb3c0db816d02d6) (w 0xe32065c5c50182 0x215424e8439058a 0xb3c06583950f52 0xcec183808e8197)))))) (q (q (q (q (q (w 0x30416780cb06ce 0x147c308408f85d2 0x183c3c28697002a 0x30430982cf011e) (w 0xa7439482ee811f 0x1394318846f09a2 0xb3c0608613011e 0x42c290860e811f)) (q (w 0x15ea060c2ef061e 0x184c29085d70476 0x184404786630e8e 0xb543f0846f0eb2) (w 0x1d6414e86110182 0x1f8416a846f09a2 0x23e0478663059e 0x1a5c16784e31211))) (q (q (w 0x1844313808f811e 0x1fe03f85e28183 0xbda065c47f0035 0x35e30884f310a2) (w 0xb5406b807f0ce9 0xcc43088339011e 0x53a03fc0c1066a 0x5400040d789da)) (q (w 0x30600880c0802b 0x33a054c4d50151 0x5bc30a40dd8f16 0x14e0a3805281cf) (w 0x1de2084c32f04b9 0x135c1114111899e 0x2e1c1800a8247 0x6a094c45d019d)))) (q (q (q (w 0x7fc00d414383f2 0x53e239801a828f 0x6a0a9c4670035 0x8dc00d4167847e) (w 0x5b6100801a82d7 0x6a0b7c1f30035 0x63400d4179847a 0x6060c7801a82f7)) (q (w 0x6a0bbc1770035 0x6740cb401b8362 0x62e0ce81988313 0x8120c1c19d0305) (w 0x67412c418d833a 0x6460ce825a831f 0x9520cac19d1325 0x241417b4197833a))) (q (q (w 0x1214221846f0d2e 0x18441d082d5011e 0x67c2eb407f80fe 0x118423780b08333) (w 0xb3405c8448833b 0x1964273862c834b 0x69e2f882d305a2 0x175a0d4c8f30c79)) (q (w 0x6b603a81ab8a42 0xce424683d100fe 0x69c34b8331066a 0x60c12381aa835f) (w 0x11241e881d1035e 0x1a5c268848d0a56 0x1fc04782d5034e 0x67419a83390662))))) (q (q (q (q (w 0x6ae290807e834f 0xec41d483bf01c9 0x147c34b40e58f72 0x1fc0d586631102) (w 0x2c20d5c19d059a 0x6ac2eb88f3048e 0x7440c140b185a2 0x6ae268852b0892)) (q (w 0x2c416a808f0ad2 0x2c616881a9033a 0x1fc28e81ad0d2d 0x5dc48a41a98162) (w 0xb4c168808f01ca 0x2c40d38115033a 0x622058c1a90cc6 0x53c0d240e583be))) (q (q (w 0x67623781aa822b 0x15a20c8c2bd0321 0x67616a808f033a 0x6760ce89090161) (w 0x147c2eb82250a29 0x134434b81b700fe 0x2c40b484490976 0x67416a808f029e)) (q (w 0x6742728612833b 0x200c274863c834b 0x1a5c0ce8613034f 0x69c34b41a5834a) (w 0x11bc0b48448834f 0xe0416a808f0162 0x69c30981a50d2e 0x662058c4e7011f)))) (q (q (q (w 0x23c0d2807f0a3e 0x1eb203fc0b10c5a 0x6a058c16d02ae 0x118a00dc14302ee) (w 0x6240a9416982da 0x125c260845508b6 0xc6c1d5419990a2 0xb9c06c84470762)) (q (w 0x1f3c33840d9888e 0x13cc3d38851034f 0x5c10b41a98bfa 0x5bc0e140178032) (w 0x1cac1d740198286 0xcbc1d186310d4e 0x3a449b416f866e 0x6b61de86928357))) (q (q (w 0x6be24382e9088d 0x6c62d2816d0971 0x60a0dbc7ed0d81 0x112c1a681cf0046) (w 0x6f61b784870373 0x212a0e0c7730b71 0x101408041cf9112 0x40630c81cf0f22)) (q (w 0x21a20e7c83b0bfd 0x3f20e8c2df08e2 0x9c410940fd89da 0x8e4273866a83ab) (w 0x1b3448e80fd0d96 0xe8c07e86cb05f6 0x75e1a7850c81fb 0x164a019c0330205))))))) (q (q (q (q (q (q (w 0x236c28384df0682 0x78e1d084f30916 0x1b3427988510205 0x1a444ab87788207) (w 0x40a0f4c4070e72 0xce019867d0a3e 0x2144081c4e30cfd 0x4ae44e812b09e6)) (q (w 0x306003800d0181 0x4aa0f7c4eb0ccd 0xcc28e80c10a46 0x7ce27186d28257) (w 0x1d5a069c0d30755 0x14740f982490182 0xce019812b0f9a 0x12da095c5790971))) (q (q (w 0x48a0fcc49d0dce 0x121424d871301ce 0x1d62073c1f508c2 0x5ec49841ff8982) (w 0x4c03f417b82a6 0xffc100c009001e 0xcc3f38853081e 0x1d642d6855a840b)) (q (w 0x97c26080190886 0x13fc0608713083e 0x82e0a784d7090a 0x34435e81e100ed) (w 0xd641df815b060a 0x207c3dc40778606 0xae015818281a3 0x201c20586931311)))) (q (q (q (w 0x12e20adc3b3084a 0x8360a784890286 0x40c102851f03e5 0x7ce43b88b48207) (w 0x7741ea861d00fd 0x14dc346890c83bb 0x77c49a420f88c2 0x1f5c1078309069e)) (q (w 0x149c230803f11e6 0x125c28c88510182 0x147c08182050066 0x1d140ed8510840b) (w 0x8141b9846b0f3a 0x125c019851f0182 0x118434640c18206 0x125c2938683040b))) (q (q (w 0x83e08180330182 0x77c01b81f70331 0x1dc22d83590762 0x1464260820f0606) (w 0xcc14d8851089a 0x30408184ef092e 0x306272831880ef 0x125c3ea874503b5)) (q (w 0x5fc17582268207 0x3c0d2417f892a 0x2002004c0090026 0x138c336400f82b2) (w 0x13e4004401389ce 0x17ea004c8550a2a 0xd9c4a441db8186 0x1dfc1b3820083bf))))) (q (q (q (q (w 0x149c0a981470faa 0x1f6c00941f7892e 0xee01d83b0841f 0x125c226819908b6) (w 0x12d20ccc8510982 0xc0c100836f091e 0xaa40fd81210332 0x149c03b820f044a)) (q (w 0x48600984970066 0x666003800d0349 0x694071803d0761 0x13140cc87b902fe) (w 0x8043ca800b0986 0x2e18382a710aa 0x69603b81210592 0x12ec20482e90379))) (q (q (w 0x440cc41bd8982 0x4840d2819e8333 0x125c10241a580ee 0xc1c42a8201034a) (w 0x1dc0198121054e 0x11a444982008243 0xf2a0d2c3b30f32 0xb0c004420f8912)) (q (w 0x32c0cc87f50132 0x26623884fc8013 0x8bc1dd81070025 0x1dc0198121061e) (w 0x5dc22240138182 0x1ae2019c4d70926 0xa841d4407781fa 0x145428c84c31122)))) (q (q (q (w 0x32e2c382008183 0x80207ec36f0419 0x48642a81078b1a 0x44003800d00fd) (w 0x7a401a8200800f 0x342006c4f30fce 0x262c4c08201080e 0x15410040118fce)) (q (w 0xeec00384110802 0x30c42c40359092 0x26004883680ab 0x214a03bc0770b7d) (w 0x148433540d18246 0x128c1b782008247 0x149c42884c10206 0x19042e182008333))) (q (q (w 0x190410041e9892e 0x7a20f1c7e703c6 0x125c0a981e98efe 0x7840c54211828e) (w 0x13e443382008317 0xa4400f42178986 0x8242c4401f859a 0xde01b818a8413)) (q (w 0xfe3eb803f01c9 0x32e3f384250195 0x22740f1849f09bd 0x20040ef820081cb) (w 0x62e0fe81570c72 0x125c29382050401 0x2e005819e83bf 0xea0f1c4030401)))))) (q (q (q (q (q (w 0x53c0fc403b9142 0x127428884fb0032 0xecc1fe837b03e6 0x54c0cc4019800e) (w 0x6600c8199800e 0x2b40fcc4dd0ad9 0x2160a98084815b 0x1284102c33f0401)) (q (w 0x86625c84b10982 0x442084c1090ce9 0x86e1f58111800e 0x19d210ec8ab0c75) (w 0x1f2c080863705ba 0x1c1bd83b50c4a 0x2ac26e858a8203 0x5dc01284468157))) (q (q (w 0x26a012c1430912 0x1b4c0b3809b89d6 0x148409a87471006 0x42210fc8ab043a) (w 0xec41f41098a6e 0x215428a82bb0986 0x38640182b701c2 0x3600380110019)) (q (w 0x13043ac802b0a55 0xae2378485083e 0x17840dac6f3036a 0x133c013860d07ea) (w 0x148410f83eb0da6 0x9e003821d1006 0x87431081110d6d 0x6d2111c3eb0a42)))) (q (q (q (w 0x6d600383eb099e 0xcb429480f50341 0x9cc215831705e6 0x1c8c2a8856b04de) (w 0x13c079853f0a82 0x504278850b08be 0x13dc2e484d108de 0xfb40da86990db2)) (q (w 0x2d207ac10507e2 0x88c1c480f50222 0x87c290821d004e 0x2124018402787d6) (w 0x188424686ac8063 0x1c9c07940b5804e 0x13c0cb80e100d6 0xaf445483c10d42))) (q (q (w 0x16fc2c1821504ee 0x13ac0b3866a81eb 0x200c36280f50343 0x41401380b50436) (w 0x227c10040b5891a 0xc61de81ad0062 0x7cc1b7821710a1 0xfac07ac6930866)) (q (w 0x1ad41d983fd06f6 0x6b601380b50d96 0x52c49686010401 0x1b6c13b87c0836b) (w 0x1694016853f10a6 0x171c01a86a711e2 0x9c36583eb035a 0xefc42041ad816a))))) (q (q (q (q (w 0x9c36581ad03e7 0x18d20d6c0b507d6 0xecc1dd86b512b2 0x27403980270d96) (w 0x2d40d685e50b8e 0x10943498200842b 0xff407a42178b0e 0x1b6c1fd86b506f6)) (q (w 0x6b42f28215042e 0xfac05a80270d96 0xfec00c86b481eb 0x6b42f282170db6) (w 0xfac05a80270d96 0x82c36d421581ea 0xecc1dd86b507f6 0x6b42f280f5042a))) (q (q (w 0xfac05a80270d96 0x6b60e7839a81eb 0x7920bcc1790ce1 0xdcc1b782010a4e) (w 0xefc0e7c4330d26 0x9c05a86cb01ea 0xfcc343402787d6 0x86205ac6790cfa)) (q (w 0x1aba07ac41f090a 0x5ca10ac6d307e6 0x173405a417384f6 0x26a10bc00707d6) (w 0x188440182150476 0x26e013821b042e 0x1b1411d84eb0cd5 0x26c33e82159006)))) (q (q (q (w 0x216c342409b804e 0xec210bc02707d6 0xbb44c487b703ae 0x7d420f87bd09ea) (w 0x1c1bd83eb090a 0x13c079853f0e46 0x9c342801d0d4e 0x85c2f28139013a)) (q (w 0x65404d85c70d96 0x13d407a42178136 0x10740a3841f029e 0x9c34283eb000e) (w 0x3d604d821709b2 0xfd42f2828f11c1 0x1a1436580f50d6a 0xde207ac0270136))) (q (q (w 0x7640d7835100da 0x12240bb820d0962 0x1fd40a781470516 0xfdc2f280070202) (w 0x3d436d83f30d6a 0x9c34283eb0d96 0xf415d41478136 0x1e543ab87f1098a)) (q (w 0x2cc0ca82a701be 0x9c34280070202 0x1ad41fb85e5028e 0x1b2c07a86db07e6) (w 0x11a01ec09b07d6 0x94c364404785b2 0xdec41d839b035a 0x5ac032409b800e)))))))) (q (q (q (q (q (q (q (w 0x1a1401e81f70da2 0xfec31940b3804e 0xeec1b986b50876 0x18436d83eb07fa) (w 0xecc26e809a81eb 0xfec35a83b30d26 0x18436d83eb0bca 0xf4013868501ea)) (q (w 0x3fc08e81948137 0x7b405e857281ff 0xbcc2b78529030e 0x5cc0ea8047062e) (w 0x14fc2a087230ad6 0x3fc2fe812d0c6a 0xd6c1b385a50cea 0xfac007886f11e2))) (q (q (w 0x28402786950daa 0x1ad41fc83ef0b8e 0x1b6c04d8159034a 0x1a9c059845f00c2) (w 0xf4013868501ea 0x14dc0ef400f8da2 0x123401e800f008f 0x2fc1d5400f807a)) (q (w 0xfd435a81b31076 0x107c14784c30bca 0xfac1d184d70e26 0x3c36d868501d2) (w 0x2aa01ec6cb004e 0xfdc35a85e506f6 0xe8c365803d07e6 0xf600780e907d6)))) (q (q (q (w 0x5741df83eb0869 0xf40138685001e 0x294069819c807b 0x19e41bd8571107a) (w 0xf141f585d507ea 0xf412880270cfa 0x142405a409b801e 0xf141f5809b114e)) (q (w 0x9c007803d04a2 0x3c1f58030801f 0x5ac338400f807a 0x13ac10886d0804f) (w 0x4642164031804e 0x252c37b403d80fa 0x148436d807d8fce 0x6a2052c6850137))) (q (q (w 0x14840d586db0186 0x1a1400780a50d6a 0x95c37d40ab8b8e 0x5a404280870696) (w 0x58433a848b06e2 0x5b43d387e7116e 0x3cc2d280bb0082 0x1b6c29f804b0cb6)) (q (w 0x1ad41ef85210a5a 0x2740558671014a 0x1a140a0800f0bca 0x1a9c36585c70062) (w 0x1f9c3f988528097 0x1a14042c5210db6 0x12e018804b0d96 0x156202ac0550351))))) (q (q (q (q (w 0x21e04e8275022e 0x1ec1c58549021d 0x1f1c0288087085a 0x15433887a70bfa) (w 0x196c079802f002e 0x1ad42c0852d0a7e 0x27429086db00fa 0x50434a800f04ea)) (q (w 0x1b6a00bc30f0d0a 0x1794006c521001a 0x1b2c2e3804b002e 0x1a200bc0310d0a) (w 0x434087817501f6 0x1c8c13c85470526 0xbe04e80f30a7e 0x3c03e852d0d69))) (q (q (w 0x4e402780f30a7e 0x1b9436d4031813a 0x3cc29f87230062 0x27409c86a7009e) (w 0x1c238812a8063 0x16941ba82030097 0x14b4028c53f11aa 0x1a14018801d0d6a)) (q (w 0x2743658017001e 0x5c0c885c70bca 0x12b420b81b88063 0x12744c480290402) (w 0x1e5428c84c109f2 0x1fd42448195054e 0x1c26e8031002e 0x75c1d440298d0a)))) (q (q (q (w 0x1c4c3d087f30986 0x1c147848503ea 0xa9c3ab80c080ab 0xa042fe85330ce2) (w 0x1ad41ef80550db6 0x1b2c01886850052 0x1b2c04280070b8e 0x3c29640298062)) (q (w 0x1ad405080510142 0x1b2c2e38685003a 0x3200bc029002e 0xc40148017057a) (w 0x3ac109400d8d96 0x205200bc27d013a 0x8b2014c5a502c6 0x95c32c84cb006e))) (q (q (w 0xde00381c28063 0x1efa028c0070e75 0x1c3fa4055800e 0x1ee003881880d3) (w 0x16ba043c0070501 0x1c0f540a5800e 0x2ce00383288157 0xae2048c0070121)) (q (w 0x1c3bc40b5800e 0x2fe00387b8817b 0x2012069c007089d 0x1c1a340eb800e) (w 0x3ee00383a681eb 0x9fa07fc0070291 0x1c3ab4101800e 0x460038010821b)))))) (q (q (q (q (q (w 0x39a081c0070205 0x1c07240e7800e 0x3bc02080b0800f 0x17f401480c300da) (w 0x6439086b48053 0x1b6c007809d0dca 0x171c006868500c2 0x12ac014806880c3)) (q (w 0x69435a80a1010e 0x3c03085e502b2 0x9c00686850b8e 0x3434280090d0a) (w 0x4340054009832a 0x12a004c6850012 0x13ac33880bf03f6 0x241b982ad0da2))) (q (q (w 0x6c2004c685001a 0x258c29f8367005a 0x56c35a820b0f82 0x171c004800d090a) (w 0x32005c14f0d4e 0x2fc0d340198032 0x9a400c80250332 0xaf4006814f0016)) (q (w 0x2e00485e504ea 0x341d9840d039d 0x12dc24e89328033 0x16941bb88f102da) (w 0x284296853f005a 0x3c0a780190d6a 0x1a9c2e38009001a 0x1d8c31a400b8016)))) (q (q (q (w 0x56c00640298d6a 0x1e7c05d801680c3 0x27401480610db6 0x3400785e500e6) (w 0x1a9c005804f0012 0x62c2d240178b8e 0x1c409e891b00aa 0x6435a80a10052)) (q (w 0x34007800b002e 0x1f3a004c5c70012 0x2e004800d055a 0x26403f82e70395) (w 0x19c405f880f0966 0x241dd84710016 0x2440474009801a 0x46c018811e8017))) (q (q (w 0x12cc06a88b7029a 0x361318257077e 0xeb408480ad0015 0xdec1d180e90366) (w 0x125c03d81e88017 0x8e434281a708c2 0x32a00bc6850012 0x26c00b4019877e)) (q (w 0xd7418840298d96 0x243e781788063 0xd043fe867480ab 0x186040808904ae) (w 0xd84026803d057d 0x3e4030403d83e2 0x131c40e404d81ee 0x79410083450896))))) (q (q (q (q (w 0x13442984850fce 0x74c0e6803d0b4a 0x22742fe80bf038e 0x1f9c3d384d710a6) (w 0x1f3c33880d50276 0x14e42b185810012 0x1a9c00780550a5a 0x28c00b82750d96)) (q (w 0x18ec2f280290d6a 0x342014c0170d96 0x1b2c31d802900fa 0x66402a4029802e) (w 0xa2030c029009b 0x1b600480d50f3e 0x6600480190051 0x49c1a288bf0345))) (q (q (w 0x1694211829f0bfa 0x131c24480c1001a 0x2fc3fd81cf097e 0x22dc03680190756) (w 0x1f3c22f867101aa 0x179413a86a70da2 0x1840048029077e 0x360148047002e)) (q (w 0x24342823900c9 0x7340c640198da2 0x1bc444e85d100be 0x13cc245859303a2) (w 0x1fe433a863b057a 0x19c406a816f116e 0x1b4400c805509d6 0x2400683c3061e)))) (q (q (q (w 0x1fe40b240298d96 0x242c4758791098e 0xa423582fd008f 0xa6004800d0786) (w 0x3401481dd0011 0x1b2c00c8085001b 0x7cc3cc89328033 0x3400c8155077e)) (q (w 0x2400580198012 0x148406886da8017 0x5c36580190016 0x62200bc04d0017) (w 0xc141ac86bd03c2 0x24cc1f384990606 0x2c1df801703e6 0x2e00c800d0012))) (q (q (w 0x11ac17e83c3008d 0x2600480190016 0x4dc005c52d0e9d 0x59c330400d8142) (w 0x111c2bb8832802f 0x3ac28781770aba 0x12f424285ef04da 0x24a4330875d0f92)) (q (w 0x1f9c08880a102ce 0x1d42da86870cf2 0x111a00cc1350e8e 0x12240bb826d00b6) (w 0x3ac012c0a1004a 0x5c33c85330bde 0x1d1c00c80750b6a 0xacc2784017826a))))))) (q (q (q (q (q (q (w 0x4d400b8075094a 0x24401800f0746 0x6624685be802f 0x12f2014c6210011) (w 0x81425c40478582 0x7ec24484c109f2 0x11bc07582ab0e02 0x14cc2fd404d89a2)) (q (w 0x15633686af0da6 0xa0a02dc4eb0549 0x4c4079853f0e0a 0x13ac33385ed123e) (w 0x11c026805500b6 0x42c02788030476 0x8ec27585b2808f 0xa402388030b82))) (q (q (w 0x852014c009002e 0xa60048029091a 0x17bc05081310015 0xedc25280e10cf2) (w 0x13c1d188a9032e 0x5c01486770b6a 0x19ca00bc009001e 0x148435440298246)) (q (w 0x155c07581da808f 0x19b435785e1004a 0x131c01d819a804b 0x3ac3e180330036) (w 0x6fc14c401b8fce 0x3cc020801b0f86 0x940f7852d0a7e 0x3ec24f805100c6)))) (q (q (q (w 0xaf440184bd090a 0x59c09a86210282 0x9629086d28037 0x92019c5210d6d) (w 0x59c00d802909d6 0xba00dc4291006 0xb5c465803106be 0x159c2c28447007a)) (q (w 0x15140b8853b0ad6 0x3cc14985410a86 0x17d42ed804f08be 0x50434e86af0d16) (w 0x10c2ae87528053 0x14fc079804f0bb2 0x9b403180290a5a 0x200c25e84850022))) (q (q (w 0x38423786210282 0x6c0cb82210a06 0x2a014c3a3057a 0x11c02780330142) (w 0x6c31081410052 0x6e0078009002e 0x200c24681a10d89 0x384035800a8053)) (q (w 0x160c0148197009e 0xaf424686ad0d42 0x5c007801b0c42 0x13ac2e0400b8012) (w 0x6e0b385b31006 0x1e2014c5210b91 0x111c17780030042 0x71c0e681d303ce))))) (q (q (q (q (w 0x14e401e8591017e 0x58429688c90ac6 0x9b407d80630b52 0x16ec25e84850022) (w 0x11bc2dc86210852 0x65c07081330b56 0x6401482bd0036 0x2400780170016)) (q (w 0x240828009114a 0x2643186c08007 0x9dc4a6400b8006 0x3e00186c1018a) (w 0x512008c0030c89 0xc07f40178006 0x6e00187fe8033 0x6c27488dd0da1))) (q (q (w 0x6da010c0030d82 0x5c013402f8006 0x171c36886dd0d0a 0x1a9c36080210bfa) (w 0x6434240178006 0x6a00bc0170033 0xc3c01789070156 0xba00bc685002e)) (q (w 0x7ec03440198032 0x64069802e8037 0x5e34280170d96 0x4600b80110c75) (w 0x3f409040198d96 0x19c400c80bf056e 0x1b042f2809d014e 0x9dc2e3800300e6)))) (q (q (q (w 0x17f2010c0170016 0x274010800f801e 0x2c2e385e500e6 0x1bac0da4021802e) (w 0x32404f86b5081a 0x171c00186c10ce2 0x5c00582770032 0xadc3008120804f)) (q (w 0x6401080270063 0xee44d83dc8067 0xf61bb814b10ea 0xc019813d0b4a) (w 0x8400c80170b8e 0x111c1ad83128067 0x53c106848902ee 0x6ec3c7404185ea))) (q (q (w 0x54c0c084970a4e 0x2fc0a180410da2 0x15042b584ed0ce2 0x5c2e386a701e2) (w 0x10e2020c0030d82 0x58c1bb81570076 0x8401985fd0082 0x8600c85c70006)) (q (w 0x122436882f1044d 0x2fc46e87d30ad6 0x3cc0b886710a82 0x1cc04e82b1014e) (w 0x9dc00186c10bca 0x8402780170016 0x9a019c5c70d4e 0xcc018803d128a)))))) (q (q (q (q (q (w 0x6400b85c70006 0x1b4410786b4804f 0xac4274854b02e2 0x2fc382804f013a) (w 0x16dc29f84ed0ce2 0x171c2fe86a70042 0xc3608017004e 0x1c400785c68067)) (q (w 0x3e0058017004e 0x14540de84f90ce9 0x7c415f829f10aa 0x1ad420688f10b4a) (w 0xcc2f2800f0142 0x1c42db85430ace 0x1b0401080270bfa 0x642e380030d4e))) (q (q (w 0x2e00b800b04ee 0xc007c01d0125 0x37406340198016 0x1b04079853f0e0a) (w 0x171c04e800b0006 0x2fc1b9820c8043 0x16940fe8098804f 0x2fc01080270092)) (q (w 0xc36080a70ce2 0x27400b82750016 0x1b6c29086cb0b8e 0x5c2f280730032) (w 0xc00786da8033 0xc43ff400f8016 0x17f403884408043 0x171c00186c10042)))) (q (q (q (w 0x5c00782770032 0x31a007c0110d96 0x2c2e3800f0142 0x2e00186c110ba) (w 0x3e27c803f0e05 0x1b0431f800b0d09 0x1184081400b8006 0x1b2c017836710a2)) (q (w 0x2c36581df0016 0x944330400b805e 0x94433c40118b66 0x18a42de40178b76) (w 0x8600086c28033 0x9e00580030c2d 0xc00580210a42 0xbc3c286b8805f))) (q (q (w 0xbe001800b0d56 0xce00580030aa9 0xc01981670cd1 0x1ca434f40338016) (w 0x284393802c8077 0x108c1a28320805b 0x9ac01881510982 0x23c42ee403d8fa6)) (q (w 0x14fc29683eb07f6 0xf42fb812f01e6 0x13c0cb802d0b42 0xcc050800101d2) (w 0x9c04a8277057a 0x2c010802f0712 0x9c04a803b0006 0x600580030042))))) (q (q (q (q (w 0x4401816712bd 0x7fc20f40278016 0x2c401895e805b 0x12740f1402f8002) (w 0x1b7c2698735017a 0xbc11d867e8067 0xaa01dc00b1006 0x2c20c8743052e)) (q (w 0x13a401d402b890a 0x164192403b8002 0xb7c0fe830d0306 0x8042e880530de2) (w 0xc15b885504d6 0x11ec01780271006 0x9201fc3750016 0x215413582010dbe))) (q (q (w 0x200c01d802f056e 0xac01240418016 0x17ec06285570bc2 0xec01380010082) (w 0x200c357800b1006 0x9600084e90016 0x200c35787850d89 0x427480250016)) (q (w 0x361fd800c804b 0xc42fd812f0105 0x2c40186c50bc2 0x342908277005e) (w 0x13c0128001019e 0x427480270076 0x13042c9818c8057 0x1bc40898487038a)))) (q (q (q (w 0x9c268803f0ba2 0x8041b5803b057a 0x2c13582b710aa 0x1484253403f805e) (w 0xf42cf800c8083 0x2c35080310bb2 0xe24015802f004e 0x4067852104c2)) (q (w 0x1f4a006c0250076 0xd32018c3d308a2 0xccc0e281830046 0xfc2e886f105be) (w 0x11ec1b58031090e 0x9ac42a8201001a 0xe240178027056e 0x2c012800104c2))) (q (q (w 0x704097809e801b 0x33c13b80e90be6 0x1ac04185f88047 0x33c290827701d2) (w 0x9400680230e52 0xec00580010056 0xa4019800a8003 0xc2768018801b)) (q (w 0x16d44b780238002 0x5c21780010016 0x3200bc00b0002 0x5c005842f0002) (w 0x3400a8040801b 0x36001800b002e 0x4006878500ed 0x16ea00bc00b0006))))))))) (q (q (q (q (q (q (w 0x5c005800107ae 0xc000800d00ee 0x2c1d28010801b 0x33c29080230002) (w 0x3400180010032 0xc2748018801b 0x400588030b82 0x3403b800b07ae)) (q (w 0x600980030002 0x77c1b3810310a1 0x2e00080068007 0xdc006c0010411) (w 0x14dc0bd81151312 0x4166843d011a 0x5e000806e8023 0x6600986210db5))) (q (q (w 0x62011c0b703f1 0x4c00440198016 0x153401040098032 0x5400080190012) (w 0x171a004c0190012 0x401140158026 0x8e29080088033 0x1b2c011806f0d09)) (q (w 0x2a2012c0010026 0x18ac34b84910166 0x6bc008812110ee 0xdec00e80b9029e) (w 0x1b0401283b30032 0x1b2a008c0010026 0x13b4008401d8046 0x1b4400781088023)))) (q (q (q (w 0x1b04008822109d6 0x1fa007c4ed0026 0x1e7c00c80db01c6 0x19c4360801d0766) (w 0x19c40228013001e 0x13a4000800f0026 0x3c33880050da2 0x1884007c0010026)) (q (w 0x66454800e8023 0x641e480230d71 0xdb200cc011001e 0x4627680190022) (w 0x4400487850245 0x91c3304009801e 0x400780090022 0x2411a800e8013))) (q (q (w 0x148405740098002 0x1a12005c0010016 0x2c00985c7048a 0x1c36d400b8002) (w 0x1a14008c521001f 0x4200cc001002e 0x17f2008c0010026 0x4fc09885a50c12)) (q (w 0x145414f853c803b 0x1fe42d284f90092 0x30c00d804b06ea 0x7402b80870bfa) (w 0x30200dc001050e 0x30c29e829f0fb6 0xa1c00e80870bfa 0x51400086a7009e))))) (q (q (q (q (w 0x1a1402b801b07be 0x3a421480190022 0x4c33880090016 0x6626380d88023) (w 0x1484007c001001d 0x2e407686d08037 0x2407a80e702e2 0x324094401d8002)) (q (w 0x23143e740238d82 0x2435a81390046 0x2c33880110bca 0x16c431a40238026) (w 0x7436d8017004b 0x6c34280230d4e 0x442f2892f0272 0x2435a800b01d2))) (q (q (w 0x2ba005c0130ce2 0x41a008c001000e 0x44c0c980b50202 0x2a00bc001059a) (w 0x104a00dc001049a 0x44005801b048e 0x29435b40118002 0x8200dc0010012)) (q (w 0x2c00d80cf114a 0x7616b875e8037 0x440180070391 0x1d74027801c800f) (w 0x33422383eb0f0e 0x49401682951336 0x199433984bd090a 0x2400d80070cce)))) (q (q (q (w 0x2c237801101d2 0x13ac33f40078002 0x91a008c8030a42 0x44003401b8002) (w 0x6c39e800b0036 0x67a003c00b000e 0x4166400b8002 0x6e00082068023)) (q (w 0x8d200ec00102f9 0x411940218002 0x1600080048047 0x932013c0010119) (w 0x405c40298002 0xb600080668057 0x7a017c0010115 0x4c36540018002))) (q (q (w 0x13ac00386c51006 0x1b442308002803f 0x4c00f802909d6 0x170440180148007) (w 0x172001c4eb0006 0x10c401b8487001a 0x10f4013853702f6 0x4c01580110da2)) (q (w 0x3600f848d09d6 0x5c00e84890031 0x32008c47101d6 0x7c074848d031e) (w 0xe06b8003057a 0x1a1403480270f9d 0xc00f848d0026 0xc276836c801b)))))) (q (q (q (q (w 0x13a43344003801a 0x19c4401848d0cda 0x1c001866b0026 0x1ad2003c02f0007) (w 0xc00480130042 0x36009800e8013 0x57a007c0130072 0x11c41b98837073a)) (q (w 0xc05f8023006a 0x24bc01285e4802b 0xb40f885a50316 0x171c00480bf001a) (w 0xc009800f0046 0x44974017800e 0x6001801b012e 0x159c15f85010715))) (q (q (w 0x18d429f85430e0a 0x1c006802d002e 0x8c05f80010b8e 0x3600480130006) (w 0x8b2008c0110029 0x1e0c0bf818501be 0xa7c2a881210a2a 0x18d4006845f0a82)) (q (w 0x400886a7002e 0x3c01180bf0b8e 0xb415e80070036 0xc00286d10012) (w 0x8400140018026 0x1fb422c40018002 0x840008003000a 0x2c34240018006)))) (w 0x8400080030026 0x6 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h64 h92 h111 h114 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1227 120),Z2359,Z3981⟩,⟨Z400,Z1532,(R u101 (R u85 Z2742 85) 101),Z4073⟩,⟨Z651,Z1801,(R u64 Z3174 64),Z651⟩,⟨(R u114 Z929 114),(R u121 Z2102 121),Z3759,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z65 65),Z1341,Z2379,Z3999⟩,⟨Z475,Z1559,(R u120 Z2842 120),Z4105⟩,⟨(R Z776 u111 111),Z1855,(R u64 Z3280 64),(R Z776 u111 111)⟩,⟨(R Z1014 u28 28),Z2169,Z3908,(R Z1014 u28 28)⟩⟩,⟨⟨Z141,(R u92 Z1430 92),(R u114 Z2586 114),Z4025⟩,⟨Z517,(R u92 Z1633 92),(R u121 Z2939 121),Z4130⟩,⟨Z796,(R u101 Z1933 101),Z3436,Z796⟩,⟨(R u85 Z1069 85),Z2257,Z3933,(R u85 Z1069 85)⟩⟩,⟨⟨Z186,(R u85 Z1484 85),(R u120 (R u114 Z2674 114) 120),Z4050⟩,⟨Z557,Z1751,(R u121 Z2982 121),Z557⟩,⟨Z826,Z2029,Z3572,Z826⟩,⟨(R u85 Z1167 85),(R u101 Z2307 101),Z3954,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),Z2366,Z3985⟩,⟨Z405,Z1539,(R u120 (R u114 Z2792 114) 120),Z4080⟩,⟨(R Z670 u69 69),Z1813,(R Z3206 u128 128),(R Z670 u69 69)⟩,⟨Z945,Z2117,Z3861,Z945⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1375 92),Z2435,Z4006⟩,⟨Z495,(R u127 Z1588 127),(R u120 Z2888 120),Z4112⟩,⟨Z780,Z1869,Z3321,Z780⟩,⟨(R u92 Z1023 92),(R (R Z2217 u111 111) u123 123),Z3918,(R u92 Z1023 92)⟩⟩,⟨⟨Z158,(R u92 Z1434 92),(R u114 Z2591 114),Z4032⟩,⟨Z522,(R u92 Z1649 92),(R u121 Z2943 121),Z4136⟩,⟨Z806,(R u101 Z1938 101),Z3454,Z806⟩,⟨(R u85 Z1105 85),Z2261,Z3938,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1493 85),(R u120 Z2678 120),Z4055⟩,⟨Z565,(R u114 Z1755 114),(R u59 (R u57 Z3013 57) 59),Z565⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,Z3632,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1180,(R Z2325 u111 111),Z3961,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,Z2370,Z3990⟩,⟨(R u65 Z446 65),Z1543,(R u114 Z2796 114),Z4086⟩,⟨Z718,(R Z1839 u44 44),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z718⟩,⟨Z979,(R (R Z2143 u44 44) u58 58),Z3895,Z979⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1422 92),Z2474,Z4012⟩,⟨Z502,(R u127 Z1595 127),(R (R u120 Z2907 120) u128 128),Z4118⟩,⟨Z784,(R u101 Z1890 101),Z3339,Z784⟩,⟨Z1038,(R (R Z2222 u111 111) u123 123),Z3923,Z1038⟩⟩,⟨⟨Z164,(R u92 Z1439 92),Z2630,Z4038⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2974 114) 121),Z4151⟩,⟨Z812,(R u101 Z1987 101),Z3512,Z812⟩,⟨(R u85 Z1109 85),Z2265,Z3944,(R u85 Z1109 85)⟩⟩,⟨⟨Z331,Z1507,(R u120 (R u114 Z2685 114) 120),Z4062⟩,⟨(R (R Z590 u28 28) u44 44),Z1765,(R (R Z3099 u123 123) u128 128),(R (R Z590 u28 28) u44 44)⟩,⟨Z883,(R u120 Z2053 120),Z3668,Z883⟩,⟨Z1199,Z2340,Z3968,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1314 u28 28) u58 58),Z2374,Z3995⟩,⟨Z463,Z1547,(R u120 Z2838 120),Z4099⟩,⟨Z744,(R Z1844 u44 44),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z744⟩,⟨Z985,Z2165,Z3902,Z985⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1426 92),(R (R Z2486 u111 111) u128 128),Z4018⟩,⟨Z506,(R u127 Z1599 127),(R (R u120 Z2911 120) u128 128),Z4124⟩,⟨Z790,(R u101 Z1898 101),Z3393,Z790⟩,⟨(R u85 Z1062 85),Z2253,Z3928,(R u85 Z1062 85)⟩⟩,⟨⟨Z180,(R u92 Z1445 92),(R Z2644 u123 123),Z4043⟩,⟨Z551,Z1727,(R u121 Z2978 121),Z4158⟩,⟨Z819,(R Z2009 u111 111),Z3566,Z819⟩,⟨Z1128,Z2269,Z3949,Z1128⟩⟩,⟨⟨(R Z352 u69 69),Z1517,(R u114 Z2689 114),Z4068⟩,⟨(R u92 Z611 92),Z1797,(R u127 (R u121 Z3143 121) 127),(R u92 Z611 92)⟩,⟨(R u114 Z924 114),Z2059,Z3715,(R u114 Z924 114)⟩,⟨(R u120 Z1221 120),Z2346,Z3972,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1228 120),Z2361,Z3982⟩,⟨Z401,Z1533,(R u101 (R u85 Z2746 85) 101),Z4074⟩,⟨Z654,Z1808,Z3194,Z654⟩,⟨Z930,(R u121 Z2106 121),Z3763,Z930⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1362 u25 25) u28 28),Z2380,Z4000⟩,⟨Z478,(R u127 Z1583 127),(R u127 Z2849 127),Z4107⟩,⟨Z777,Z1865,(R u64 Z3283 64),Z777⟩,⟨(R Z1015 u28 28),Z2170,Z3909,(R Z1015 u28 28)⟩⟩,⟨⟨Z149,(R u92 Z1431 92),(R u114 Z2588 114),Z4027⟩,⟨Z518,(R u92 Z1638 92),(R u121 Z2940 121),Z4131⟩,⟨Z797,(R u101 Z1934 101),Z3437,Z797⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2258,Z3934,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z187,(R u85 Z1487 85),(R u114 Z2675 114),Z4052⟩,⟨Z558,(R u114 Z1752 114),(R u59 (R u57 Z3001 57) 59),Z558⟩,⟨Z830,Z2042,Z3615,Z830⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3955,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),Z2367,Z3986⟩,⟨(R u65 Z434 65),Z1540,(R u120 Z2793 120),Z4081⟩,⟨Z671,Z1814,(R Z3207 u128 128),Z671⟩,⟨Z967,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3866,Z967⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R u64 Z2449 64),Z4007⟩,⟨Z498,(R u127 Z1589 127),(R u120 Z2889 120),Z4114⟩,⟨Z781,Z1870,Z3322,Z781⟩,⟨(R u92 Z1026 92),(R (R Z2219 u111 111) u123 123),Z3919,(R u92 Z1026 92)⟩⟩,⟨⟨Z159,(R u92 Z1435 92),(R u114 Z2592 114),Z4034⟩,⟨Z531,(R Z1656 u128 128),(R u121 Z2944 121),Z4138⟩,⟨Z807,(R u101 Z1940 101),Z3456,Z807⟩,⟨(R u85 Z1106 85),Z2262,Z3940,(R u85 Z1106 85)⟩⟩,⟨⟨Z284,Z1496,(R u120 Z2679 120),Z4056⟩,⟨(R Z586 u28 28),(R u114 Z1757 114),(R u59 (R u57 Z3014 57) 59),(R Z586 u28 28)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2049 120),Z3656,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1187,Z2329,Z3962,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2371,Z3992⟩,⟨(R u65 Z450 65),Z1544,(R u114 Z2797 114),Z4090⟩,⟨Z723,(R Z1840 u44 44),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z723⟩,⟨Z980,Z2147,Z3896,Z980⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1423 92),(R (R Z2482 u111 111) u128 128),Z4013⟩,⟨Z503,Z1596,(R u120 Z2908 120),Z4119⟩,⟨Z787,(R u101 Z1891 101),Z3341,Z787⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2250,Z3924,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z174,(R u92 Z1440 92),Z2639,Z4039⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),(R u121 Z2975 121),Z4152⟩,⟨Z813,(R u101 Z1996 101),Z3514,Z813⟩,⟨(R u85 Z1110 85),Z2266,Z3945,(R u85 Z1110 85)⟩⟩,⟨⟨Z333,Z1511,(R u120 (R u114 Z2686 114) 120),Z4063⟩,⟨(R (R Z591 u28 28) u44 44),Z1771,(R u127 (R u121 Z3132 121) 127),(R (R Z591 u28 28) u44 44)⟩,⟨Z894,(R u120 Z2054 120),Z3708,Z894⟩,⟨(R u120 Z1215 120),Z2341,Z3969,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z1325 92),Z2375,Z3996⟩,⟨Z470,Z1549,(R u120 Z2839 120),Z4100⟩,⟨(R Z772 u111 111),Z1846,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z772 u111 111)⟩,⟨Z988,Z2166,Z3903,Z988⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1427 92),(R Z2487 u128 128),Z4019⟩,⟨Z512,Z1600,(R u121 Z2931 121),Z4126⟩,⟨Z793,(R u101 (R Z1904 u69 69) 101),Z3395,Z793⟩,⟨(R u85 Z1064 85),Z2254,Z3929,(R u85 Z1064 85)⟩⟩,⟨⟨Z182,(R u92 Z1446 92),(R Z2646 u123 123),Z4044⟩,⟨Z554,(R Z1735 u50 50),(R u121 Z2979 121),Z4165⟩,⟨Z821,Z2011,Z3568,Z821⟩,⟨(R u85 Z1156 85),Z2271,Z3950,(R u85 Z1156 85)⟩⟩,⟨⟨Z366,Z1518,(R u120 Z2690 120),Z4069⟩,⟨Z622,Z1798,(R u127 (R u121 Z3144 121) 127),Z622⟩,⟨(R u114 Z925 114),(R u121 Z2093 121),Z3716,(R u114 Z925 114)⟩,⟨(R u120 Z1223 120),Z2348,Z3974,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1229,Z2362,Z3983⟩,⟨Z403,Z1536,(R u120 (R u114 Z2790 114) 120),Z4076⟩,⟨Z660,Z1809,Z3204,Z660⟩,⟨Z936,(R u121 Z2109 121),Z3764,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1372 92),Z2381,Z4003⟩,⟨Z489,Z1585,(R u127 Z2850 127),Z4108⟩,⟨Z778,Z1867,Z3317,Z778⟩,⟨(R u92 Z1017 92),(R (R Z2192 u41 41) u44 44),Z3915,(R u92 Z1017 92)⟩⟩,⟨⟨Z155,(R u92 Z1432 92),(R u114 Z2589 114),Z4028⟩,⟨Z519,Z1640,(R u121 Z2941 121),Z4134⟩,⟨Z804,(R u101 Z1936 101),Z3439,Z804⟩,⟨(R u85 Z1103 85),Z2259,Z3935,(R u85 Z1103 85)⟩⟩,⟨⟨Z188,(R u85 Z1488 85),(R u114 Z2676 114),Z4053⟩,⟨Z559,Z1753,(R u59 (R u57 Z3002 57) 59),Z559⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2043 120),Z3616,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3958,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),Z2368,Z3987⟩,⟨(R u65 Z440 65),Z1541,(R u120 Z2794 120),Z4082⟩,⟨Z694,Z1817,(R Z3208 u128 128),Z694⟩,⟨Z969,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3875,Z969⟩⟩,⟨⟨Z87,(R Z1393 u123 123),(R Z2457 u44 44),Z4008⟩,⟨Z500,Z1591,(R u120 Z2891 120),Z4115⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z3331,Z782⟩,⟨Z1027,(R Z2220 u123 123),Z3920,Z1027⟩⟩,⟨⟨Z160,(R u92 Z1436 92),(R u114 Z2593 114),Z4035⟩,⟨Z542,(R u37 (R u1 Z1666 1) 37),(R (R u121 Z2945 121) u123 123),Z4139⟩,⟨Z810,Z1957,Z3508,Z810⟩,⟨(R u85 Z1107 85),Z2263,Z3941,(R u85 Z1107 85)⟩⟩,⟨⟨Z287,Z1500,(R u120 Z2680 120),Z4058⟩,⟨(R (R Z588 u28 28) u44 44),(R u114 Z1758 114),(R u59 (R u57 Z3015 57) 59),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2050,Z3661,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1188,Z2330,Z3965,Z1188⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2372,Z3993⟩,⟨Z455,Z1545,(R u114 Z2798 114),Z4097⟩,⟨Z724,(R Z1842 u44 44),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z724⟩,⟨Z982,Z2154,Z3897,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1424 92),(R (R Z2484 u111 111) u128 128),Z4014⟩,⟨Z504,(R u127 Z1597 127),(R (R u120 Z2909 120) u128 128),Z4121⟩,⟨Z788,(R u101 Z1894 101),Z3351,Z788⟩,⟨(R u85 Z1060 85),Z2251,Z3925,(R u85 Z1060 85)⟩⟩,⟨⟨Z176,(R u92 Z1441 92),(R Z2641 u123 123),Z4040⟩,⟨Z548,(R u101 (R u65 Z1704 65) 101),(R u121 Z2976 121),Z4156⟩,⟨Z816,(R u101 Z1997 101),Z3524,Z816⟩,⟨(R u85 Z1111 85),Z2267,Z3946,(R u85 Z1111 85)⟩⟩,⟨⟨Z334,Z1512,(R u114 Z2687 114),Z4066⟩,⟨(R u92 Z597 92),Z1773,(R u121 Z3137 121),(R u92 Z597 92)⟩,⟨Z897,(R u120 Z2056 120),Z3710,Z897⟩,⟨(R u120 Z1217 120),Z2342,Z3970,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1328 92),Z2377,Z3997⟩,⟨Z471,Z1552,(R u127 (R u120 Z2840 120) 127),Z4103⟩,⟨(R Z773 u111 111),Z1849,(R u64 Z3276 64),(R Z773 u111 111)⟩,⟨Z989,Z2167,Z3905,Z989⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1428 92),(R u121 (R u114 Z2516 114) 121),Z4021⟩,⟨Z513,Z1606,(R u121 Z2932 121),Z4127⟩,⟨Z794,(R u37 Z1912 37),Z3432,Z794⟩,⟨(R u85 Z1065 85),Z2255,Z3930,(R u85 Z1065 85)⟩⟩,⟨⟨Z183,(R u85 Z1475 85),Z2647,Z4047⟩,⟨Z555,Z1749,(R u121 (R u114 Z2980 114) 121),Z555⟩,⟨Z822,Z2016,Z3569,Z822⟩,⟨(R u85 Z1157 85),Z2273,Z3951,(R u85 Z1157 85)⟩⟩,⟨⟨Z378,Z1519,(R u120 Z2691 120),Z4070⟩,⟨Z647,Z1799,(R u121 Z3150 121),Z647⟩,⟨(R u114 Z927 114),(R u121 Z2096 121),Z3756,(R u114 Z927 114)⟩,⟨(R u120 Z1224 120),Z2356,Z3978,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),Z2365,Z3984⟩,⟨Z404,Z1538,(R u120 (R u114 Z2791 114) 120),Z4077⟩,⟨(R Z669 u69 69),Z1811,(R Z3205 u128 128),(R Z669 u69 69)⟩,⟨Z943,Z2112,Z3830,Z943⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1373 92),Z2389,Z4004⟩,⟨Z492,(R u127 Z1586 127),(R u127 Z2852 127),Z4111⟩,⟨Z779,Z1868,Z3318,Z779⟩,⟨(R u92 Z1020 92),Z2205,Z3916,(R u92 Z1020 92)⟩⟩,⟨⟨Z156,(R u92 Z1433 92),(R u114 Z2590 114),Z4031⟩,⟨Z520,(R u92 Z1644 92),(R u121 Z2942 121),Z4135⟩,⟨Z805,(R u101 Z1937 101),Z3452,Z805⟩,⟨(R u85 Z1104 85),Z2260,Z3937,(R u85 Z1104 85)⟩⟩,⟨⟨Z191,(R u85 Z1490 85),(R u114 Z2677 114),Z4054⟩,⟨Z560,(R u114 Z1754 114),(R u59 (R u57 Z3003 57) 59),Z560⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2045 120),Z3618,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),(R u101 Z2320 101),Z3959,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1282,Z2369,Z3988⟩,⟨(R u65 Z443 65),Z1542,(R u120 Z2795 120),Z4084⟩,⟨Z697,Z1818,(R Z3210 u128 128),Z697⟩,⟨Z971,(R (R Z2142 u41 41) u58 58),Z3881,Z971⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1421 92),Z2472,Z4011⟩,⟨Z501,(R u127 Z1592 127),(R (R u120 Z2906 120) u128 128),Z4117⟩,⟨Z783,(R u101 Z1889 101),Z3337,Z783⟩,⟨(R u92 Z1029 92),(R (R Z2221 u111 111) u123 123),Z3921,(R u92 Z1029 92)⟩⟩,⟨⟨Z161,(R u92 Z1438 92),Z2594,Z4037⟩,⟨Z544,(R u101 (R u65 Z1692 65) 101),(R u121 Z2973 121),Z4148⟩,⟨Z811,(R u101 Z1985 101),Z3510,Z811⟩,⟨(R u85 Z1108 85),Z2264,Z3942,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,Z1501,(R u120 (R u114 Z2684 114) 120),Z4059⟩,⟨(R (R Z589 u28 28) u44 44),Z1760,Z3052,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2051 120),Z3665,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1193,Z2335,Z3966,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1313 u25 25) u58 58),Z2373,Z3994⟩,⟨Z459,Z1546,(R u127 (R u120 Z2837 120) 127),Z4098⟩,⟨Z737,(R Z1843 u44 44),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z737⟩,⟨Z983,Z2164,Z3899,Z983⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1425 92),(R (R Z2485 u111 111) u128 128),Z4017⟩,⟨Z505,(R u127 Z1598 127),(R (R u120 Z2910 120) u128 128),Z4122⟩,⟨Z789,(R u101 Z1895 101),Z3372,Z789⟩,⟨(R u85 Z1061 85),Z2252,Z3927,(R u85 Z1061 85)⟩⟩,⟨⟨Z177,(R u92 Z1444 92),(R Z2642 u123 123),Z4041⟩,⟨Z550,Z1712,(R u121 (R u114 Z2977 114) 121),Z4157⟩,⟨Z818,(R u101 Z2000 101),Z3564,Z818⟩,⟨(R u85 Z1112 85),Z2268,Z3948,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z347 u69 69),Z1513,(R u114 Z2688 114),Z4067⟩,⟨(R u92 Z610 92),Z1796,(R u121 Z3138 121),(R u92 Z610 92)⟩,⟨(R u114 Z922 114),(R u120 Z2057 120),Z3713,(R u114 Z922 114)⟩,⟨(R u120 Z1218 120),Z2345,Z3971,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1339,Z2378,Z3998⟩,⟨Z472,Z1553,(R u127 (R u120 Z2841 120) 127),Z4104⟩,⟨(R Z775 u111 111),Z1851,(R u64 Z3277 64),(R Z775 u111 111)⟩,⟨(R Z1013 u28 28),Z2168,Z3906,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1429 92),(R u114 Z2579 114),Z4024⟩,⟨Z515,(R Z1627 u28 28),(R u121 Z2933 121),Z4128⟩,⟨Z795,(R u101 Z1932 101),Z3433,Z795⟩,⟨(R u85 Z1066 85),Z2256,Z3931,(R u85 Z1066 85)⟩⟩,⟨⟨Z185,(R u85 Z1482 85),Z2657,Z4048⟩,⟨Z556,(R u114 Z1750 114),(R u121 (R u114 Z2981 114) 121),Z556⟩,⟨Z824,Z2022,Z3570,Z824⟩,⟨(R u85 Z1166 85),Z2275,Z3952,(R u85 Z1166 85)⟩⟩,⟨⟨Z396,Z1530,(R u120 Z2692 120),Z4072⟩,⟨Z648,Z1800,Z3158,Z648⟩,⟨(R u114 Z928 114),(R u121 Z2100 121),Z3758,(R u114 Z928 114)⟩,⟨(R u120 Z1226 120),Z2358,Z3979,(R u120 Z1226 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
