import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 303139) (lf 876611) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 122609976598687)) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 8560262142083443769480) (lf 16712016103)) (node (node (lf 46732801122309) (lf 10940022812) (lf 46732801122309) (lf 46732801122309)) (lf 11363716799950764785700) (lf 15101206673) (lf 1007667)) (node (node (lf 1286173) (lf 12215189558) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 5973385289) (lf 16980590828))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 1859683)) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 6241787981) (lf 893035)) (node (node (lf 2080563207) (lf 10940039198) (lf 2080563207) (lf 2080563207)) (lf 11437512780695877238806) (lf 1744981) (lf 8389599349)) (node (node (lf 846764701413228684) (lf 12080144436) (lf 846764701413228684) (lf 846764701413228684)) (lf 4362592311) (lf 1117015867454570708) (lf 991297))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 127005875314855) (lf 126458870415456) (lf 127005875314855) (lf 127005875314855)) (lf 118210990497927) (lf 1062977070778040516)) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 7449747535) (lf 139104127590605)) (node (node (lf 118208171532423) (lf 1376291) (lf 118208171532423) (lf 118208171532423)) (lf 16711688361) (lf 52232641372183) (lf 974903)) (node (node (lf 8191075032088930599054) (lf 116560447045686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 864796144299327662) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 1140924421) (lf 3277139) (lf 1140924421) (lf 1140924421)) (node (lf 15637749897) (lf 16913358972) (lf 15637749897) (lf 15637749897)) (lf 99135754527523827993837576) (lf 131407143297191)) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (lf 12953460881) (lf 53331750395921) (lf 15906709681)) (node (node (lf 50029859676187) (lf 14362001443) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 9076770979996205891734) (lf 136905708339416)) (node (node (lf 4362346513) (lf 12885778496) (lf 4362346513) (lf 4362346513)) (lf 12953460897) (lf 6510338135) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (lf 117111747322053) (lf 6510338081)) (node (node (lf 95118293049477) (lf 3342691) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 647235) (lf 136904835915945)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (lf 11363716799950764670996) (lf 6107603027) (lf 111830139851395718072385586)) (node (node (lf 85835946946058649289785356) (lf 13423149128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557073053) (lf 8120901705) (lf 16980476092))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 14227955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47834058006599) (lf 8634112179769926238370)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (lf 91277957943850287122137102) (lf 7315497029) (lf 1941739)) (node (node (lf 5838659591) (lf 105563719991326) (lf 5838659591) (lf 5838659591)) (lf 12819292327) (lf 102762089264516544363790356) (lf 8389566549)) (node (node (lf 18144022454295) (lf 117659824472116) (lf 18144022454295) (lf 18144022454295)) (lf 4228341815) (lf 6376104027) (lf 8389402689))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (lf 127008023044231) (lf 1062977070777794724)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 16040730831) (lf 1957999)) (node (node (lf 963870386419851410) (lf 12214255651) (lf 963870386419851410) (lf 963870386419851410)) (lf 136352328220840) (lf 103367511405016791359471638) (lf 16712130791)) (node (node (lf 8191210140077751713934) (lf 126456051843126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 860289795624386718) (lf 53332555767885) (lf 3326217))) (node (node (node (lf 92918464454791) (lf 3473749) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 119310502125765) (lf 9076843046387410583718)) (node (node (lf 3556941843) (lf 109960827043856) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 14027448521) (lf 1071986469257216176)) (node (node (lf 87421711769747) (lf 15301640227) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 53332287348821) (lf 16980599003)) (node (node (lf 88521357631633) (lf 13422362691) (lf 88521357631633) (lf 88521357631633)) (lf 581699) (lf 6376087639) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 117111478853765) (lf 123710025179345)) (node (node (lf 918828892453732493) (lf 3506533) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 1679555) (lf 15638241449)) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (lf 12685058197) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 88521223397525) (lf 15302197348) (lf 88521223397525) (lf 88521223397525)) (lf 139100905971869) (lf 123709622509769) (lf 909375))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 56629748359175) (lf 57731139018789)) (node (node (lf 113811198828687) (lf 3473779) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 14027432133) (lf 1941613)) (node (node (lf 47830836371463) (lf 116558836432926) (lf 47830836371463) (lf 47830836371463)) (lf 12282405033) (lf 102762974726248130400518164) (lf 7852433461)) (node (node (lf 86441664369572614550798350) (lf 12080472116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228243487) (lf 6376087579) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 136354743648356) (lf 11879653543) (lf 11879653543)) (lf 8486466157489704943750) (lf 56631493189671)) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 13893165199) (lf 13503516619794991923246)) (node (node (lf 10330573015638220111880) (lf 548899) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 4228341787) (lf 122610110881991) (lf 16577781943)) (node (node (lf 2214846481) (lf 12885450816) (lf 2214846481) (lf 2214846481)) (lf 4362575905) (lf 68725718556749) (lf 3457297))) (node (node (node (lf 110510650499205) (lf 3408215) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 114912455598217) (lf 66527500755045)) (node (node (lf 3557007381) (lf 125353990062096) (lf 3557007381) (lf 3557007381)) (lf 12550856883) (lf 123709085556937) (lf 974965)) (node (node (lf 120407194820755) (lf 1925155) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 53332287348809) (lf 2072701)) (node (node (lf 123705863954577) (lf 14362001475) (lf 123705863954577) (lf 123705863954577)) (lf 1630403) (lf 6376054815) (lf 3490077)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 13422649416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907840311429) (lf 123709958062240)) (node (node (lf 25840603766799) (lf 3424615) (lf 25840603766799) (lf 25840603766799)) (lf 4228259887) (lf 1794243) (lf 16712016073)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 14698602707) (lf 1859795)) (node (node (lf 103914654638221) (lf 16644374648) (lf 103914654638221) (lf 103914654638221)) (lf 35738356244535) (lf 136904298930389) (lf 1024121))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 15772336214) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 118211393167559) (lf 107598678076771388835266596)) (node (node (lf 26939175837705) (lf 3375481) (lf 26939175837705) (lf 26939175837705)) (lf 16040583343) (lf 15906480269) (lf 15906676909)) (node (node (lf 100615985488019) (lf 126454441230366) (lf 100615985488019) (lf 100615985488019)) (lf 16711606441) (lf 117112082825364) (lf 8121147479)) (node (node (lf 88521357615247) (lf 105565330604086) (lf 88521357615247) (lf 88521357615247)) (lf 106115691372703) (lf 14967070875) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 138553901154406) (lf 11342749833) (lf 11342749833)) (lf 44535120437257) (lf 108203214782563847118569510)) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 1261056276323008520) (lf 13422362659) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 16845873339) (lf 135804653068439) (lf 8121147497)) (node (node (lf 2214830097) (lf 117660629778496) (lf 2214830097) (lf 2214830097)) (lf 12953575601) (lf 1826911) (lf 3277079))) (node (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (lf 3288702989) (lf 8560262142083443769540) (lf 15638257893)) (node (node (lf 5704687637) (lf 136349106503696) (lf 5704687637) (lf 5704687637)) (lf 1482805) (lf 14027432081) (lf 974931)) (node (node (lf 981871590655615122) (lf 16644333688) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 8120901719) (lf 8389500989)) (node (node (lf 123708011454621) (lf 15301640259) (lf 123708011454621) (lf 123708011454621)) (lf 46734412161093) (lf 123710025162959) (lf 3522847))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 319523) (lf 1925187) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 11275567132) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363716799950764785684) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 51129505521691) (lf 12886278208) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 8120901717) (lf 139105000063164))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 123159530176596) (lf 125905424130181) (lf 125905424130181)) (lf 8412670170696942895236) (lf 6913040483)) (node (node (lf 96216999387271) (lf 3244397) (lf 96216999387271) (lf 96216999387271)) (lf 7449468967) (lf 7315529805) (lf 909419)) (node (node (lf 3691241495) (lf 11275583518) (lf 3691241495) (lf 3691241495)) (lf 11437512784544503480342) (lf 51132995625029) (lf 8121131109)) (node (node (lf 846763051944411276) (lf 13087703092) (lf 846763051944411276) (lf 846763051944411276)) (lf 4362592303) (lf 1117012018962530504) (lf 794689))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 127004935774343) (lf 15033262176) (lf 127004935774343) (lf 127004935774343)) (lf 127007083520135) (lf 1062977070778040484)) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1369121227842879504) (lf 6375989319) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 1376419) (lf 118209782210711) (lf 118209782210711)) (lf 105565331554472) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864796144299327646) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 4899020805) (lf 3375445) (lf 4899020805) (lf 4899020805)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877768) (lf 9076870068535266394310)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 53331750363153) (lf 15906513073)) (node (node (lf 10404369013426501156891) (lf 14362632278) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845856923) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 6509830161) (lf 15772155968) (lf 6509830161) (lf 6509830161)) (lf 869299194305052832) (lf 53332690001951) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 125907840344261) (lf 6510321753)) (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 745551) (lf 128108608430249)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 12148170917) (lf 5704933395) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 14228455508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472877) (lf 123709622509781) (lf 1007711))) (node (node (node (lf 10000375941) (lf 3473719) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 15772319828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 56630151028807) (lf 1876069)) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 5167947789) (lf 1958123)) (node (node (lf 5838921751) (lf 10603749406) (lf 5838921751) (lf 5838921751)) (lf 12282290327) (lf 102762974726248130400632852) (lf 8389566517)) (node (node (lf 34636831121435) (lf 123157382692916) (lf 34636831121435) (lf 34636831121435)) (lf 34638307647519) (lf 8255152219) (lf 8120967233))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 126459138850916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 14027448463) (lf 7449927759)) (node (node (lf 963870385950048390) (lf 12215148598) (lf 963870385950048390) (lf 963870385950048390)) (lf 1531963) (lf 103367511432038939215052822) (lf 16712130775)) (node (node (lf 1318945) (lf 12214689846) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 68725987057749) (lf 3178765))) (node (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 119311039013063) (lf 9076870068535266164902)) (node (node (lf 5704425491) (lf 116557896908816) (lf 5704425491) (lf 5704425491)) (lf 3691405331) (lf 15101206735) (lf 130857723101360)) (node (node (lf 102815008792731) (lf 15302156388) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 48934106603593) (lf 16980598971)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 680003) (lf 52232909938719) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (lf 125907571875973) (lf 123710025179297)) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 1794253) (lf 136904835899593)) (node (node (lf 954862087519248530) (lf 117658213859356) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148056213) (lf 14430150867) (lf 2056419)) (node (node (lf 103914654638235) (lf 15436415078) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 136904298930391) (lf 778303))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 107598678076773038304280644)) (node (node (lf 927837190414786694) (lf 3506547) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 15906513101) (lf 13429788191944845393964)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 16711606453) (lf 118761551708356) (lf 2023543)) (node (node (lf 86441664369572614550765582) (lf 15772057652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691405495) (lf 8255135771) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 138553766936676) (lf 11342766217) (lf 11342766217)) (lf 1646665) (lf 108203214782563847118798918)) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 16040845519) (lf 16040911055)) (node (node (lf 1261056276323024916) (lf 1597475) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 8254873627) (lf 122610110881943) (lf 16577650871)) (node (node (lf 4362346527) (lf 13087801408) (lf 4362346527) (lf 4362346527)) (lf 11806208975238779502624) (lf 51132995575837) (lf 3391763))) (node (node (node (lf 110512261111941) (lf 3473751) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 5704491029) (lf 126453501706256) (lf 5704491029) (lf 5704491029)) (lf 12282388627) (lf 14027432137) (lf 958563)) (node (node (lf 120409073901723) (lf 1335403) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311925) (lf 6510288983) (lf 8389615725)) (node (node (lf 123708011454623) (lf 14362894422) (lf 123708011454623) (lf 123708011454623)) (lf 1728707) (lf 6375989279) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 15772221512) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182341) (lf 123709957996704)) (node (node (lf 43432789811215) (lf 3457383) (lf 43432789811215) (lf 43432789811215)) (lf 3288719375) (lf 1053962173398220994) (lf 16712016041)) (node (node (lf 2080563219) (lf 136349911810076) (lf 2080563219) (lf 2080563219)) (lf 11437260579116744491030) (lf 14430134419) (lf 1859763)) (node (node (lf 103914386137229) (lf 16912810108) (lf 103914386137229) (lf 103914386137229)) (lf 4362592315) (lf 136903762026697) (lf 1024097))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 107598678076773038304034852)) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (lf 16040452239) (lf 1062963875027648652) (lf 16980484301)) (node (node (lf 118208171532435) (lf 10604077086) (lf 118208171532435) (lf 118208171532435)) (lf 12953493673) (lf 118761551593620) (lf 8121147447)) (node (node (lf 105014166282395) (lf 12214362166) (lf 105014166282395) (lf 105014166282395)) (lf 106115691307167) (lf 14698569883) (lf 3326211))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 15637749925) (lf 16643981419) (lf 15637749925) (lf 15637749925)) (lf 57729259970569) (lf 131407277777095)) (node (node (lf 14161191059) (lf 10939924496) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 1712209) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (lf 12819325107) (lf 9076798002144061571270) (lf 8121032793)) (node (node (lf 4362346525) (lf 123158187999296) (lf 4362346525) (lf 4362346525)) (lf 12953559217) (lf 53332690034775) (lf 3375385))) (node (node (node (lf 15944059559941) (lf 3277149) (lf 15944059559941) (lf 15944059559941)) (lf 7315267629) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 29139004465157) (lf 138548129792016) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 15101206729) (lf 974899)) (node (node (lf 981886983952629915) (lf 16912449571) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 53332287332425) (lf 8389369917)) (node (node (lf 123708011454609) (lf 15302418532) (lf 123708011454609) (lf 123708011454609)) (lf 55530505183301) (lf 123710025162911) (lf 3211553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 417827) (lf 1597547) (lf 417827) (lf 417827)) (lf 55531042021381) (lf 1004422578034032798)) (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 630851) (lf 15638257833)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 11363716796102272647188) (lf 1728595) (lf 811059)) (node (node (lf 51131384569883) (lf 1376323) (lf 51131384569883) (lf 51131384569883)) (lf 106115557138589) (lf 6510288969) (lf 16980590780))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172895966150788) (lf 106993846205060452603936802)) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (lf 4228243471) (lf 5436448781) (lf 876643)) (node (node (lf 5838725143) (lf 98966650126366) (lf 5838725143) (lf 5838725143)) (lf 93696104730988573316399126) (lf 51132995510293) (lf 8121131093)) (node (node (lf 846764701413179532) (lf 109963242962996) (lf 846764701413179532) (lf 846764701413179532)) (lf 4362592287) (lf 1117015867454570696) (lf 8389599329))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 15772418144) (lf 127005875364007) (lf 127005875364007)) (lf 127008023109831) (lf 1044961022799544484)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 14027448519) (lf 139104127393965)) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (lf 136352328237236) (lf 103366625961301253300994070) (lf 7986798647)) (node (node (lf 8191210140627843104910) (lf 123157516910646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 864796144299262110) (lf 68725718605909) (lf 3383707))) (node (node (node (lf 4899086345) (lf 3391829) (lf 4899086345) (lf 4899086345)) (lf 483373) (lf 99135754527527676485861384) (lf 9076870068535266394278)) (node (node (lf 1220629) (lf 9664225296) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 12396644407632502292496) (lf 130857723298000)) (node (node (lf 10404369013426366930962) (lf 15033172003) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 9076798001593970114710) (lf 1024123)) (node (node (lf 6510092321) (lf 136352327729216) (lf 6510092321) (lf 6510092321)) (lf 1597507) (lf 6510338127) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 112713432342661) (lf 6510321697)) (node (node (lf 774704907479523460) (lf 3391845) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218149) (lf 12175328519692063703106) (lf 16712016101)) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (lf 12148170901) (lf 6107619411) (lf 2023651)) (node (node (lf 85837127663781805736280084) (lf 14362673238) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 119311441764553) (lf 1007679))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687899719) (lf 57731139264549)) (node (node (lf 96217938911367) (lf 3359091) (lf 96217938911367) (lf 96217938911367)) (lf 11879702671) (lf 7315628109) (lf 1925347)) (node (node (lf 47830836371475) (lf 13087522846) (lf 47830836371475) (lf 47830836371475)) (lf 9076653868811560468630) (lf 102762974708232082422267924) (lf 7852564565)) (node (node (lf 52231030448159) (lf 125356405981236) (lf 52231030448159) (lf 52231030448159)) (lf 4228309039) (lf 6241869851) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 15301697636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486430125394151096454) (lf 57731273482279)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 14966972615) (lf 7449927727)) (node (node (lf 963870386419851398) (lf 12885426211) (lf 963870386419851398) (lf 963870386419851398)) (lf 4228358203) (lf 103367511432038389123694614) (lf 16712130743)) (node (node (lf 2214846493) (lf 136351656640566) (lf 2214846493) (lf 2214846493)) (lf 35738356260897) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 110512261111943) (lf 3539285) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 119311039013061) (lf 9076870067985174806694)) (node (node (lf 46732801122323) (lf 117657408552976) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 123709085573265) (lf 130857454665904)) (node (node (lf 120407194837147) (lf 15435874339) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 66526426882133) (lf 16846119099)) (node (node (lf 123705863954589) (lf 14227767363) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 6376054863) (lf 3391773)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 125357748158536) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 123709958062288)) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 1695939) (lf 136904835899561)) (node (node (lf 954862087049461892) (lf 123155772080156) (lf 954862087049461892) (lf 954862087049461892)) (lf 846776247694688404) (lf 14698586323) (lf 2056403)) (node (node (lf 103914386186389) (lf 1376363) (lf 103914386186389) (lf 103914386186389)) (lf 7084401006900703232156) (lf 136903762043081) (lf 8255168575))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137479) (lf 126458199326806) (lf 56628540137479) (lf 56628540137479)) (lf 56630687883271) (lf 107598678076773038304280612)) (node (node (lf 927837191354310790) (lf 3539315) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 15906480325) (lf 16980484325)) (node (node (lf 47832446984199) (lf 123155906297886) (lf 47832446984199) (lf 47832446984199)) (lf 12953510057) (lf 118761551708308) (lf 991351)) (node (node (lf 86441664369572064459407374) (lf 136351522422836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115691405471) (lf 14967070931) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 15772467302) (lf 15637749927) (lf 15637749927)) (lf 40136939708425) (lf 108203214782563847118798886)) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 14966972559) (lf 16040911023)) (node (node (lf 1261056275651919880) (lf 1335363) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 12819341499) (lf 119311441649815) (lf 1117028512710705334)) (node (node (lf 6509830175) (lf 109964048269376) (lf 6509830175) (lf 6509830175)) (lf 12953575613) (lf 68725718556701) (lf 3490067))) (node (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (lf 1532067) (lf 119310502109321) (lf 66527500755017)) (node (node (lf 3556941829) (lf 9664552976) (lf 3556941829) (lf 3556941829)) (lf 12550824083) (lf 15101206733) (lf 958547)) (node (node (lf 120409073868947) (lf 1925283) (lf 120409073868947) (lf 120409073868947)) (lf 33538661785629) (lf 66526426882121) (lf 8389615677)) (node (node (lf 106113677893777) (lf 15033172035) (lf 106113677893777) (lf 106113677893777)) (lf 1859779) (lf 123710025195735) (lf 3408159)))) (node (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172896167502018) (lf 1013431976446263456)) (node (node (lf 9961593105863934074886) (lf 3506535) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 1679437) (lf 15638012073)) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (lf 11437512784544503578662) (lf 14698569875) (lf 1728691)) (node (node (lf 720662262378037388) (lf 100067638165556) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356211759) (lf 136904298930377) (lf 1024065))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 138552827412566) (lf 96218610196615) (lf 96218610196615)) (lf 113812943986823) (lf 130307497681093)) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8781505959783715618958) (lf 1695823) (lf 16980484269)) (node (node (lf 118209782145171) (lf 136350046027806) (lf 118209782145171) (lf 118209782145171)) (lf 16711688373) (lf 1761367) (lf 974951)) (node (node (lf 122606352326811) (lf 13087719478) (lf 122606352326811) (lf 122606352326811)) (lf 105015911309471) (lf 16846119067) (lf 3350935))) (node (node (node (lf 1140924423) (lf 3342667) (lf 1140924423) (lf 1140924423)) (node (lf 11879653513) (lf 16644923512) (lf 11879653513) (lf 11879653513)) (lf 99135754527527676485877828) (lf 128108608413863)) (node (node (lf 10403111059) (lf 11275468816) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 53331750412305) (lf 16040960209)) (node (node (lf 17044376608787) (lf 14227767331) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 8191327264458147414166) (lf 13872496543863466164312)) (node (node (lf 6509830173) (lf 125357211287616) (lf 6509830173) (lf 6509830173)) (lf 12953559201) (lf 6510338139) (lf 3408153))) (node (node (node (lf 24740957921293) (lf 3342685) (lf 24740957921293) (lf 24740957921293)) (lf 4094009381) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 86871887822876) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 123709085524113) (lf 1007715)) (node (node (lf 981886983818403986) (lf 16912769148) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 6510288981) (lf 68726792364093)) (node (node (lf 864779649745649808) (lf 15435874371) (lf 864779649745649808) (lf 864779649745649808)) (lf 55531042054213) (lf 123710025097375) (lf 3178789))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 745549) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025196665124454420) (lf 5839167571) (lf 679987)) (node (node (lf 51131384602653) (lf 1597608) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472885) (lf 8120967257) (lf 139105000063164))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (lf 1630279) (lf 15504023779)) (node (node (lf 96217938927759) (lf 3244399) (lf 96217938927759) (lf 96217938927759)) (lf 7449468943) (lf 6241755205) (lf 1007723)) (node (node (lf 3691175943) (lf 100066161770526) (lf 3691175943) (lf 3691175943)) (lf 12282388647) (lf 102762974726248130400632900) (lf 8121131061)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 1794139) (lf 8389599297))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 136354475212896) (lf 127005338427527) (lf 127005338427527)) (lf 118211393151111) (lf 1062975421309026468)) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 819742003734659206) (lf 12080930868) (lf 819742003734659206) (lf 819742003734659206)) (lf 136351657132200) (lf 103367511432038939215151126) (lf 7986667575)) (node (node (lf 8191210140627843072142) (lf 125356540198966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 864796144030826654) (lf 51133398294557) (lf 3178761))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 483375) (lf 114912455614661) (lf 8781695141208057757862)) (node (node (lf 1946329107) (lf 13087408144) (lf 1946329107) (lf 1946329107)) (lf 3959857203) (lf 123709085573321) (lf 130857723297968)) (node (node (lf 10404369013426501148690) (lf 15033720928) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 1777753) (lf 1007675)) (node (node (lf 87046201075363972919820304) (lf 138551351017536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 565315) (lf 6510338079) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 116561655005256) (lf 1859747) (lf 1859747)) (lf 125908377215173) (lf 106389051217826615441096736)) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 1695949) (lf 15638241481)) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685058213) (lf 5839151123) (lf 2023635)) (node (node (lf 85837127663781805736230924) (lf 15033761888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 136903762043093) (lf 909407))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 47833655336967) (lf 55531981545509)) (node (node (lf 113810124955783) (lf 3391859) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 7315496973) (lf 2056427)) (node (node (lf 47832446984211) (lf 109961766567966) (lf 47832446984211) (lf 47832446984211)) (lf 12953510069) (lf 102762974726246480931749908) (lf 7852564533)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309023) (lf 6376087635) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 11342766245) (lf 15772450916) (lf 11342766245) (lf 11342766245)) (lf 8486466154191170060422) (lf 57731273252903)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 16040714439) (lf 7449731119)) (node (node (lf 1261025489326342152) (lf 12886237248) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 4094124083) (lf 119311441748167) (lf 16577781975)) (node (node (lf 18144022470673) (lf 138550679928886) (lf 18144022470673) (lf 18144022470673)) (lf 4362592289) (lf 53332555702301) (lf 3293455))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 128107132035269) (lf 1908841)) (node (node (lf 1946329093) (lf 123154966773776) (lf 1946329093) (lf 1946329093)) (lf 12148170899) (lf 14027448465) (lf 129757943038128)) (node (node (lf 102815008776339) (lf 15436374118) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977645) (lf 5973401685) (lf 1135045110511911098)) (node (node (lf 106113677910161) (lf 14228676692) (lf 106113677910161) (lf 106113677910161)) (lf 1614019) (lf 52232641437727) (lf 3440925)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 126457259802696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 117111747289221) (lf 1013431976446263456)) (node (node (lf 17043571204103) (lf 3408231) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 1794255) (lf 128108474212521)) (node (node (lf 954862087519248516) (lf 125354795368476) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499191) (lf 14295916691) (lf 2056371)) (node (node (lf 103914654638229) (lf 1925288) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 123709622493385) (lf 14093861976347205419070))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 14362173526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 98531217785703672605851654) (lf 107598678058756990325784612)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 13758931085) (lf 15906676941)) (node (node (lf 84023517546408279781031942) (lf 125354929586206) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711688375) (lf 972894631594852500) (lf 8121147495)) (node (node (lf 88521357615255) (lf 138550545711156) (lf 88521357615255) (lf 88521357615255)) (lf 106115691372719) (lf 16846151899) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 11879653541) (lf 136354877866086) (lf 11879653541) (lf 11879653541)) (lf 57729259986953) (lf 108203214755541699262988326)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 16040714383) (lf 16040714415)) (node (node (lf 1261056276323024904) (lf 1597603) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 12685107355) (lf 122609976533143) (lf 2039929)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 105181121531399715726917660) (lf 3277077))) (node (node (node (lf 900799099506311300) (lf 3539287) (lf 900799099506311300) (lf 900799099506311300)) (lf 1053944579064430754) (lf 128106595131529) (lf 66527500738633)) (node (node (lf 5704425477) (lf 15771762704) (lf 5704425477) (lf 5704425477)) (lf 6863008549520194945170) (lf 123709085556881) (lf 958515)) (node (node (lf 837756402579759250) (lf 16643981347) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 5973401673) (lf 8389501021)) (node (node (lf 123705863938193) (lf 15033983072) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 123710025195679) (lf 3490079)))) (node (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 138551887888456) (lf 99517145063557) (lf 99517145063557)) (lf 7822338331541218279556) (lf 123709555343520)) (node (node (lf 9961593105864873598982) (lf 3539303) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228243495) (lf 5436448837) (lf 136904835670185)) (node (node (lf 5838659603) (lf 10603487262) (lf 5838659603) (lf 5838659603)) (lf 11437512784544503578646) (lf 8043744303020015894674) (lf 1126035161941164210)) (node (node (lf 846764701413228692) (lf 105565196386356) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738356211743) (lf 1008925627905638600) (lf 991329))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 127005338443943) (lf 125359358771296) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 130307497435301)) (node (node (lf 88520417992845) (lf 3473785) (lf 88520417992845) (lf 88520417992845)) (lf 1450033) (lf 5436465223) (lf 15906480301)) (node (node (lf 100615985488007) (lf 138549069316126) (lf 100615985488007) (lf 100615985488007)) (lf 16711590057) (lf 65427317907527) (lf 974935)) (node (node (lf 122606218076311) (lf 109963377180726) (lf 122606218076311) (lf 122606218076311)) (lf 105015642808479) (lf 1126021967331868826) (lf 3416479))) (node (node (node (lf 4899020807) (lf 3293521) (lf 4899020807) (lf 4899020807)) (node (lf 15637815465) (lf 16912449643) (lf 15637815465) (lf 15637815465)) (lf 99135164195684672269221896) (lf 127008828350631)) (node (node (lf 12013756563) (lf 98965710602256) (lf 12013756563) (lf 12013756563)) (lf 11879653521) (lf 53331750395977) (lf 15906709713)) (node (node (lf 32437673631771) (lf 14228414548) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 9076798002144061571222) (lf 16712130777)) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (lf 106115557105825) (lf 53332690001999) (lf 3473689))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 10469269532) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 14027399313) (lf 1007699)) (node (node (lf 981886983952621714) (lf 12080971828) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472891) (lf 66526426865737) (lf 114852565098911132447113276)) (node (node (lf 1335331) (lf 15436636262) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 122610245099679) (lf 3309861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c621685710a85 0x2232532c5070a8d 0x1be42a24a679192 0x1f1443785458a96) (w 0x29a60ab854b8fb6 0xc0a535c4b7011d 0xb943988a6d81f2 0x29c6468886e94df)) (q (w 0x23444124a73909a 0xc7c53bc7db14eb 0x3e453cc2e502a6 0x1ebc3fe821894f7) (w 0x2ca53ec0050f5a 0x1c6c3324a7f8576 0x15bc0a94a818e22 0x2940624a838256))) (q (q (w 0x1082052c49b0126 0x14cc29a86b50066 0x2a1628a87690f02 0x6460c880d702ed) (w 0x151c543ca710fb5 0x1942bb81571513 0x1bec38385469517 0x1e0438a8534951b)) (q (w 0x2a46172831e951f 0x15ac2954a938266 0x23444674a958a0e 0x2a5e12c8314919f) (w 0x15762ae870f0ac5 0x14da2b1c5f90872 0xc0a54cc10d0822 0x1bd41b88a9b81e2)))) (q (q (q (w 0x1ad44d64a9d8e0e 0x1ad45124a9f936e 0x1c2c3c04aa1945e 0x279c0f9893e9547) (w 0xeec13b4aa59492 0x188c3294aa7876a 0x27542cd89d69553 0x23243f64aab93ca)) (q (w 0x21bc46888628fdb 0x24f40f989e4955b 0x22f43f74aaf948e 0x232441b4ab1903a) (w 0x2ad627d86149567 0x150c55bcaad0a59 0x2ae628387250ada 0x22b63e288ad0e11))) (q (q (w 0x2aee3a486870ec1 0x21ca40ec8bd1039 0x206255ec89b1156 0x1c0c31b4abf94ea) (w 0x2b0e46488649583 0x260c4f2869513b9 0x275434b89dc958b 0x2ac41834ac79306)) (q (w 0x2acc40d4307831e 0xd4c0b34ab387a6 0x10fc2b043538b66 0x219e45e88668b67) (w 0x2b260c7852f0fde 0x14ca565c5fb0abd 0x11042ae4acd8812 0x2ae639c8ab8959f))))) (q (q (q (q (w 0x183a568c671147d 0x9da569c5b10b5a 0xa8418e4ad585a2 0x13ec30f42a1854a) (w 0x2b66172830495af 0xbfe18486f705fd 0x1fc2184c6b50f11 0x21fc42d47c18f82)) (q (w 0x1fc6134848d1022 0x14c256dc3870f09 0x1e12294c5290dea 0x2b760c4853186ce) (w 0x204e13487bd1025 0x2b7e40d88c91175 0x18da570c5130a69 0xe443c24ae38e0a))) (q (q (w 0x2b9e3b5827695cb 0x62574c8c91035 0x1e22504c9791412 0x220c4104aeb8d76) (w 0xc14577c86b15db 0x22ac4344af18a5a 0x18dc2968af3911e 0x9043a8866a95eb)) (q (w 0x21ae441886a95ef 0x1e22578c73115e1 0x2b0c45d4af98d62 0x2bf62fa8ace95f7) (w 0x16fa44ac8d11129 0x1f040c44aff8ed2 0x1c1c2964b019042 0x204640882689607)))) (q (q (q (w 0x1b6a582c16d0381 0x12d43724b07899e 0x2c2e16e86ec9613 0x2c3635e82d30ddd) (w 0x206c18f87bf104d 0x1cec3938ad905ca 0x24844968018961f 0x92c13882f6925b)) (q (w 0x2c461058341067a 0x1d82589c81d1195 0x159c32e8b158e92 0x2c661d0831c962f) (w 0x20bc2a687c310ed 0x2c7620786449637 0xc0a58fc76d0e3d 0x166c3b04b218e0e))) (q (q (w 0x20a645e88289647 0x22dc3d94b2591a6 0x2ca6002880d164f 0x2cae1c0838f04ed) (w 0x12340028b2710ad 0x2cb645b8856964f 0x2cbe39f85e10a85 0x190a598c16d0b7d)) (q (w 0xb9418e4b338d82 0x2cde04380c2966b 0x9da59cc7411669 0xf0259dc3830726) (w 0xf060e381c106ba 0x38a3ddc7bd0f75 0x1c0c31942ef85de 0x219444685270f7b)))))) (q (q (q (q (q (w 0xbc438f47bf8f7e 0x21d6441887490cb 0xc9c1a1488d905a 0xe8459c4b3d8616) (w 0x2cfe3b4871e9673 0x1cc42e680ff0a55 0x126c36282769683 0x1e243c287690ed6)) (q (w 0xff44ea4b439676 0xd044c04b4593ba 0x2d261a0898c968f 0xd9c1f14b4b93b2) (w 0x131435f849a969b 0x2d3e1f886ed0dce 0x2d4637682870dc9 0x15125a9c58f0ec1))) (q (q (w 0x1d1c5494b55911a 0x1b945a886c69527 0x2d6623586ec96af 0x2d6e15582510495) (w 0x15145aec88d0641 0x17844c0812b05ca 0x2d7e4bf84270e7e 0x1f8a429c88310a5)) (q (w 0xff429347e38f86 0x2d8e079890496c3 0x12465c8671195 0x5623d9c7b50f66) (w 0xaac1f147b58fba 0x136c37242b18562 0x1bb425986c696cb 0x146458f4b678dce)))) (q (q (q (w 0x26941fe89ac963f 0x271c1fe89be96d3 0x20be3e1882e96d7 0x6825b6c23f04ed) (w 0x3e456c4b6f82d6 0x1f0e3e1882296e3 0x9a2411c2db0195 0xd044bf4b299652)) (q (w 0x2036406826896e7 0x5625bac7050639 0x215c2464b778396 0x92c3b5886490af) (w 0x2d44155825104ee 0x266a5a8c20b0dda 0x16c0ac4b79867e 0x206c46487dc96f7))) (q (q (w 0xc3c14482289037 0x2df632080350f12 0x213a59ec24f1679 0x9ac1254b7f94ce) (w 0x82c19e83370456 0x2df4115c983049e 0x8aa5bec24f0416 0x24588422b849e)) (q (w 0xc9c1858b3d0452 0x1b0424d87690e3e 0x2df4354828d0456 0x16410583f10f46) (w 0x1d243b0854f049e 0x8ae222865f0cba 0xc2e39880f90609 0x29ea588c7411631))))) (q (q (q (q (w 0x2c663a08123075e 0x7240e180bf006d 0xbd41ad80190226 0x24a43b481730e3e) (w 0x2c6420e849b04ee 0x12cc28186bd0d6a 0x24245a886e703ba 0x15542a7825104a6)) (q (w 0x26e43b08b430aa2 0x82c30383f113c6 0x8ac3d1852100b2 0x10fc2228241047e) (w 0x1974330865f162e 0x1e8c4cf40bf8e92 0xd0419f80bf0457 0x94e4558850817f))) (q (q (w 0x3e45b1435b8fbe 0x214606f82f68aab 0x2c6259ec35b02b1 0x19446e4b5183aa) (w 0x2df6361864296c7 0x2e0632283f70a59 0x1b145a782850f11 0x1da43b5849b04ee)) (q (w 0xfc4193871f0d5e 0x198432e87490416 0xc9e12284450cbe 0xc9c2a7c54f0ec1) (w 0x16fa193c65d0e92 0x92c138833d10a2 0x2d3e3b480590416 0x24225c1c7a31305)))) (q (q (q (w 0x2e0a5c2c1e503ba 0x126c3b4871f169e 0xfc42a886e70d76 0x9cc22286610e92) (w 0x164105824b0556 0x197432f80bf064e 0x153c32e87490ec2 0x1f7205fc65d0e92)) (q (w 0xc9e29682739586 0x153e3d787ad0009 0x266a2a8c2411335 0x1e8c32fc9e70682) (w 0x15462a889ce8f5b 0x2fe3cd80bf0f59 0x15223d6ca711031 0x1d1c0958a83150e))) (q (q (w 0x7942a887af8a0e 0x26dc07c8b17084e 0x197c05f8a3d16f2 0x2d3e5ae85488aa3) (w 0x2de6295827302a5 0x2e1e10082050615 0x260a2a8c79b0aa1 0x82c5ad4b898482)) (q (w 0x2cbe2838b2e96b7 0xc6e19186fb0635 0xc8e4ec83371385 0x2d0c4cf8b411211) (w 0x278c4dc82450666 0x4944934b438416 0xac40e581eb02a6 0x3e45a08907071a))))))) (q (q (q (q (q (q (w 0xcf419b824b133a 0x1f6c4318b430682 0x141c597886f0f8a 0x2c5c10583f10646) (w 0xac2191c42700b2 0x260a597c38d03d6 0x2d6c3764b43867e 0x10ec3d18323062e)) (q (w 0x15443b0859f08d6 0x181c3a48521017e 0x2fe330865d00b2 0xc12191c59b0895) (w 0x18c0ac446b9036 0x2d64262844a8aa3 0x14f45acc3f10dda 0x1645c182510ec2))) (q (q (w 0x2d6e32e87490cc2 0x2d4c5c5c7a313ad 0x198402c825116b2 0x19743a48761017e) (w 0x262c2c7898c96b3 0x1d8405f8b5b16b2 0x26325acc65d0e92 0x262c3b0858f16be)) (q (w 0x2d641a0833d066e 0x2c5c32e82310e92 0x1e6c4cd40bf817e 0x2c5e20d86448cbb) (w 0xc825acc0f502b1 0x67a3e2c7c5104a 0x2bb4181482582d2 0x2d6e3788aed8fc2)))) (q (q (q (w 0x55a5afc0890349 0x106c29d435b86b6 0x2e3e2f0898c971b 0xc8a5c4cb891371) (w 0xc8e1f8876116a6 0x2d3a5c8c16d033d 0x144c2af4b4f8e8e 0xd8c1b0871e9727)) (q (w 0x2e5e15980b2972b 0x15225ccc1190a91 0xc963a38325111a 0x26a2446c59d131d) (w 0xc0a5cdc9a70ade 0x12d43214b9d957e 0x76c3d74b9f8c8a 0x222a5d0c56f01e6))) (q (q (w 0x4cc19248d191a2 0x12cc3734325875e 0xacc05a4ba38dda 0x111421d859e974b) (w 0x1ebe2b787ae974f 0x1bf632986fd0f2d 0x15dc21685f10a89 0x152438186529753)) (q (w 0x2eb605380c89757 0x1fc25d7c5d50a55 0x234a5d8c15f02c2 0x9b41e248bd917a) (w 0x189c3344bb384d6 0x11925dac7490cf6 0x17e42ad4bb7909e 0x14642fa855a9773))))) (q (q (q (q (w 0x4f428d85609777 0x184c2b04bbd8ea6 0x2ab42954bbf8aca 0xe2413b4bc194ca) (w 0x1cb4296437d86fa 0x2f164ee8b451787 0x11825e3cb7f08c1 0x189c3324a7394e6)) (q (w 0x2a5455685489793 0x141c3a1842d0ad6 0x2f2e278861e952b 0x2242465c8cb0efd) (w 0x2bcc3194bcd9106 0x226645e889895e7 0x187244dc8ab1135 0x17e430e48bd8bf6))) (q (q (w 0x17d430c4bcf89d6 0x2ec604c8bb097a3 0x57404b80991651 0x73c0d781b302be) (w 0x2663808796812f 0x223a0afcaef0a5d 0x109c334452f9156 0x29c445c488f8462)) (q (w 0x2f560b5836497a7 0x14aa5c9c58b1725 0x1ad43c14afb95f6 0x2f663cc8a2e97af) (w 0x152431b88d110dd 0x21be311842d07fa 0x1912468c0ad038d 0x12cc30f4bdb8052)))) (q (q (q (w 0x1a3c27d86ec97bb 0x2f8625c809297bf 0x15723ddc7bb0009 0x1d3c3344be38bea) (w 0x3225f2c6270cf2 0x13ac3764be78142 0x2fae311865497d3 0x20ea5f6c3590e3d)) (q (w 0xb40d2483b907a 0x10b4311865697df 0x1a0c2404bf18e86 0x2f343f04bf389f6) (w 0x2fd62bb8a1c979b 0x5260a6800f0291 0x14b20a6c56b14c9 0x102c3204bf788aa))) (q (q (w 0xdfc13b4bf98d6e 0x3fc5d74bfb8716 0x189c3314baf8e62 0x2f062838bc097fb) (w 0x1fe25ffc42d0a85 0x110c5f947f9907a 0x1234596884097e7 0x1c4c3234841880e)) (q (w 0xff45294b2d8f02 0xa2c1164c01943e 0x135c53f428b805a 0x29ae0178a6a94ff) (w 0x2e5a5d2c0511749 0x8241454b9780a2 0xbde10682f68517 0x1b6a3b7c6af0edd)))))) (q (q (q (q (q (w 0xfc422846db8d56 0x11361f8844c88a3 0x112a314c3f50c51 0xfbc20e444b87e2) (w 0x147e1f9851e883b 0x107a212c3ef0849 0xfbc210441f87de 0x108e1f784228843)) (q (w 0x92a2b1c5910ac5 0x82c126424b8416 0x113e1f8844e849b 0x8b2363c6a90d8d) (w 0x824114422d8412 0x8be104822e8453 0x2d4a583c6ab160d 0xd844284b538e96))) (q (q (w 0x1ace35086b286c3 0x8e211bc203046d 0xfac28842398406 0x101e1f384068a23) (w 0x85a21bc3e9086d 0x1a8c36842178402 0x189635286248d47 0x2b6210cc2010431)) (q (w 0x1cc45b846d18e4e 0x2b663398bf090a3 0x2ea22b8c7430ae1 0x12645424b71824a) (w 0x1bf639e86fc950b 0x21ba052c0130149 0x80453e486f8e86 0x1ee63dc800494fb)))) (q (q (q (w 0x123d8c7b10009 0x1f4c06940058f6e 0x34e3ea80d28f6f 0x9a23e9c80904d1) (w 0x203c13447d59016 0xaa640a82a884d3 0x1232404c8550919 0x216c246480b90b2)) (q (w 0x123642e848c901f 0x1892288c8610a21 0x22243124815910e 0x215645787088c4b) (w 0x1c2242cc8b50e11 0x22c4384485b9166 0x1ede46487b68e13 0x1f4242ac8c910a9))) (q (q (w 0x22ac15447d19156 0x1f8644187e08553 0x34a3fbc8830fed 0x20f43f940d39106) (w 0x1f4e46287d28fe7 0x1ec2404c8c51011 0x231c3ea47b1918e 0x200e45b88028fab)) (q (w 0x205241ec8b7108d 0x22a44214815916e 0x1645480049087 0x202a134c8a904d1) (w 0x21fc3e7480b9152 0x211e43f88488f9f 0x1ee2424c87f10bd 0x21fc40747b990fe))))) (q (q (q (q (w 0x1fa641987e8901f 0x1f22403c833100d 0x125400c47c99066 0xfce1f98018892b) (w 0x621f7c3ef0031 0x281400c483392a6 0xf961f2801890bb 0x621f8c3f10031)) (q (w 0x124400c43f587ea 0x126624c80188923 0x6242fc9870031 0x27ac00c486193f6) (w 0x220e4f7801890ff 0x62443c9d30031 0x27cc00c4889941a 0x22ae4de80189153))) (q (q (w 0x62457c9ff0031 0x268c00c48b193ee 0x22d647380189167 0x126a00cc90d0031) (w 0x255c24d4017802e 0x36006849a916f 0x22da009c0130935 0x83c314449b92ea)) (q (w 0xd8610683608c53 0x2172419c1ff1065 0x25541f2485d92e6 0xfd610783f487cb) (w 0x2052312c2070c49 0x250c42f4815840e 0x21864b5886090bf 0x220a43fc95b10fd)))) (q (q (q (w 0x253c443488392be 0x22264be8888910f 0x22aa454c9631151 0x25bc45748ab9296) (w 0x22c64b388b0915f 0x22d2459c9471165 0x240400c48b591b6 0x22de2498a848033)) (q (w 0x21ba052c0070149 0x10441f9486f8ce6 0x231629a853b0a2e 0x231e17482e71651) (w 0x13ec347840f0905 0x4c00b8a089193 0xc7a46dca5d001a 0x19a2473c39f0266))) (q (q (w 0x254e120890d8ea2 0xe524abc82f063d 0x1e04377876b05a6 0x25ce34886b50f12) (w 0x25d635b84f50dc9 0xc0a4c3c3af1525 0x1a7424049a395be 0x15d450749bd89f6)) (q (w 0x1c8c51249d38ada 0x10b44d749eb8e4a 0x10bc3d949ef934a 0x27ce2a385450a1e) (w 0x27de2f785eb101d 0x27ee49b8677125d 0x27fe4e38677137d 0x28165128677141d)))))))) (q (q (q (q (q (q (q (w 0x283639c856d14c9 0x2a16390872314a5 0x26b2594c4eb0c29 0x26b25d4c7230e4e) (w 0x287a5f8c9a50cee 0x2b22601ca530cee 0x3016396840500f6 0x26c0d78bb10365)) (q (w 0x2e74549409b8366 0x15f45164bb185ca 0x302614581a4980f 0x302e2858509164d) (w 0x1192606c0f30a51 0x9cc2944b3d967a 0x3cc608c159181f 0x2c0c1814c138b9a))) (q (q (w 0x2b9a60acae91586 0x2b9e3c48785050e 0xb5616a82cb04ed 0x158260bc11d0f65) (w 0x14645984c198e2a 0x1f6260dc7690bfe 0xc7a09bc137000a 0x307608e87d985d6)) (q (w 0x307e075811b02a5 0x14ac38386f9063d 0x1f743ed8ac314ea 0xc7a610c12302a6) (w 0x1dac3c24c238e0e 0x1f5e00287d6984b 0xf92613c4b70125 0x236a614c107021a)))) (q (q (q (w 0x1ee2615c6010bfe 0x5c4434c2d81ce 0x32a617c00d0026 0x1c40654c318106) (w 0x1ac5f340718106 0x81c31a896897cf 0x49c60b4c338402 0x30d6091831e982f)) (q (w 0x6ba567c141159d 0xe5c1f14c378ff2 0x30ee01784209873 0x282261ec58d0a69) (w 0x2822038c07117ce 0x149a5f3c13b0282 0x1aca61fc3eb07ce 0x128c450c8091142))) (q (q (w 0x228213dc6a104f6 0x111c00948a18d42 0x1d3c21f855a888f 0x1aac15a8b2a9883) (w 0x1f5c0814c438416 0x1f5e02386568207 0x1d7431a852f117d 0x311639187370c46)) (q (w 0x14ac29484031815 0x1143eb4c47987e 0x1f5e3f188c2808b 0x18ca624c75d02ae) (w 0x12b44504c4b8c46 0x30f62898c3c989b 0x1e12627c6bd154d 0x314e18a8c518e2e))))) (q (q (q (q (w 0x12b43194c55870e 0x316627f847c98af 0xfba62dc6b10f01 0x9141964c5d806a) (w 0x5c009886098bf 0x16342d94861801a 0x1cdc5f54c618a26 0x318e42988c097d7)) (q (w 0x3172632c1eb02fd 0x278c6174c5d8412 0x127c25187be985f 0x1a843528632893f) (w 0x1d7444d88be8947 0x1b4c22284d88f7f 0x22fe30080a909de 0xa4a633c01707e1))) (q (q (w 0x2f52042c0850d7a 0x313c3774bd58ed6 0x9143324c4f87c6 0x4c4544c698daa) (w 0x31ae51c8017001a 0x1c2636c0b50189 0x5142b0407183d2 0x1572637c7530882)) (q (w 0x236a638cbe71856 0x7bc1f14c738ed2 0x7bc6274c7585c2 0x3102627c2e109fe) (w 0x9da620c58d0a26 0x1dac3348663056a 0x1e243c286bd0e26 0x1a0c21f848098ef)))) (q (q (q (w 0x31ee364879698f3 0x2bac46d4c7d8e02 0x3206083853498ff 0x19aa641c76b0f05) (w 0x4c62e4c858daa 0x32260068420990f 0xc6a645c82f113d 0x215a53bc15714ee)) (q (w 0x314a2eec5e50bba 0x1c642b24c8d8722 0x144c2c78534991f 0x324e1c88aea9923) (w 0x32562ff8601185d 0x308264bc7e1029d 0xb3413b4c2181e6 0x1c643344c9985ae))) (q (q (w 0x299c3194c9b8aca 0x10e42208c66993b 0x1036206848298cf 0x11e2314c6ad0c51) (w 0x11e2356c4810052 0x29d418d4c9f884a 0x328e08385369943 0x329622081450ab9)) (q (w 0x632653c51b07e5 0x29c0634ca98fe6 0xc4429a4cab859e 0x161450e4cad8f0a) (w 0xe7c18f4caf8b0e 0x12d42104cb18246 0x32d610882629967 0xc7265bc42708bd)))))) (q (q (q (q (q (w 0x32e63a2839d0466 0x305c65dc2350641 0x32f6408880d0f72 0x130626084bf0ca5) (w 0xfa41f3845d13d1 0x101407b8528997f 0x32f63a28cbc9983 0x196e32d84cf0899)) (q (w 0x24a661c0dd02fd 0x9e06380c9004e 0x2ca063c4e70c39 0xade0e181c1056e) (w 0xf0e1e18271078d 0x150a1e3c4cd08a1 0x1ad43c04cc58bb2 0x33263cc899a998f))) (q (q (w 0x1bba665c3fd08c1 0x3442f4ccd8d6e 0x157c266844c999f 0x1d2c28d856119a3) (w 0x335637c852a99a7 0x333e00b8013199d 0x335e4c486751325 0x20fe2a7883f080d)) (q (w 0x336635c82250c85 0x199266dc79b131d 0x2d8266ec663017e 0x189c3214b618e5a) (w 0x19ec313864099bf 0x338e289856099c3 0x3032672c74314c9 0x10b42a24c0d87fa)))) (q (q (q (w 0x19ec3138cdc99cf 0x9fc4504ce98e92 0x47c09487ba9143 0x33ae42b848d13e6) (w 0x33b62a28abd0ca5 0x2f02677c5130a65 0xff457a4cf18e7e 0x33d6207853299e7)) (q (w 0x162c5704cf78b2e 0x29c444a8baa99f3 0x33ee27d86ee9757 0x3032579caf30a59) (w 0xff42944c0d8b02 0x185267fc57b19fb 0x1872680c5f909ce 0x14aa681c59109f6))) (q (q (w 0x15222d4c5a90b5e 0x19447245af8256 0x136c280845f11cb 0x55a682c3e707d2) (w 0x72c0fb88e591ca 0x342653a88b89a0f 0x51a685c6270e3d 0x10442994d0d834e)) (q (w 0xc7a687ca6f13da 0x206453a8d118742 0x5b448583711a1e 0xf9408c8d0d1256) (w 0x27f43a2855f01ba 0x16ec3a5855b087e 0x26ec17285b90b2a 0x324401985329a1b))))) (q (q (q (q (w 0x1f840a9858113da 0x27e439783031042 0x34344f4844d1a16 0x242c1b880f103b6) (w 0x16f424b814702da 0xbe41b089bb05ca 0x157c08c855b07ca 0x342e3a585bb0b72)) (q (w 0xdcc686c7851415 0x21b43e18a6f06ce 0x27b439880f90a5a 0xf9c1f585670b1e) (w 0x157c06e8d0a9a1f 0x16ec2de89bb1a1e 0x14d2685c74b0b72 0x2612687c5330066))) (q (q (w 0x34564e88d138682 0xcfc4c24d0b9a16 0x342c68cc9a11a2f 0x304e0ee8c129a17) (w 0x17342be8c0f02a5 0x274268dc0f303ba 0x1f8c0a94d1d8f46 0x172c3948c3e9a3f)) (q (w 0xd9c53789a0987f 0x242c0b6892a9a43 0x1d1c17280f111ce 0x348c19f89a09a47) (w 0x4ac0f28153130a 0x16bc43b87e3105e 0xfa41f589e90aee 0x3c40a94d238e8e)))) (q (q (q (w 0x268448581dd1a4b 0x27443c28387071a 0x1f8c09585bd1a46 0x27a42bb85af10ee) (w 0x348e3a383e907d6 0xb94395876510a9 0xfac2d7887107da 0x54a693c74707d2)) (q (w 0x349c68c4d2983ca 0x27a42bb8d231416 0x166429a4d2393e2 0x39407c89ed1a4f) (w 0x27b4398852c9a57 0x54c0e586190b32 0x27d468b89a11a56 0x21c43f18ac31a46))) (q (q (w 0x27a42bb85af10ee 0x16ec1f383eb07d2 0x27c409587470b72 0x34ae2ce86189a47) (w 0x16e4696c59d1569 0x34c607987ae9a5f 0x14a2699c59b1a1d 0xf9269ac0f30b9a)) (q (w 0x166c699853501ae 0x2b946904d338b76 0x34d4505890b0f0a 0x2b0c69989ed187e) (w 0x16bc43b88710f86 0x348c69789f50ae6 0x16f41f383eb07d2 0x261261fc9f10e8e))))))) (q (q (q (q (q (q (w 0x342c61f4d218d36 0x15bc2d74c3f9376 0x342e3a383eb07d2 0x2612691caef0605) (w 0x22e43ae4d2f8676 0x1e645034d3394e2 0x164430a4d37987e 0x14c45374d3989f6)) (q (w 0x14b44368d3b8f86 0xf9c1f5858301f2 0xcc0874d3d8e4e 0x16ec29a853301ae) (w 0x35062d789f09a7f 0x29c469f85670b16 0x242c07883031032 0x27b43c28367071a))) (q (q (w 0xfa469b8a0b1a7a 0xb9439d85bd07d6 0x26ec69789a10e4e 0x14ea69bcc3f140e) (w 0x242a69ec1090822 0xd9c1c6830301e2 0x24aa69fca0b0f0a 0x1e7c4fa4d438246)) (q (w 0x30fc5038d371a8b 0x1c8c33b86329a6f 0xf9c35886b513f2 0x140430d4d4787da) (w 0x352e3d089d09a93 0x281a6a6c4fb13d1 0x274461f8d4f8f42 0x10ec3314c3f9a6e)))) (q (q (q (w 0x354605881c69a6f 0x322261bcc3710ed 0x1e9c5054d538836 0x355e2fd86189aab) (w 0xfac1f48c370a99 0x5c00683e4986f 0x31a6adc4eb1ab3 0x3fc18140c78bf2)) (q (w 0x357e3a785609abb 0x1e226b0c28d0451 0x5a44854d63871a 0x16ce3a785b29acb) (w 0x356a6b3c38d0f09 0x18fc29c4d5b89ea 0x35ae69985ae9ad3 0x282a6a8c5fd1aa1))) (q (q (w 0x1dd46864d6d8f32 0x1f0c45683030ec6 0x160c296886d10c6 0xfac0ca810913da) (w 0x39439383ed07ce 0xd8c3cc8d0c832b 0x1cec0ca817d06ae 0x26ec06b89a105ca)) (q (w 0x34bc61f80d707ca 0x3740df8146832b 0x27f42c68c410b66 0x144c33b867113d2) (w 0x16ce1c68d6c837f 0x27a44f886771ad5 0x34362b385970b16 0x165c4458d4713d1))))) (q (q (q (q (w 0x1e7c29a88ad13ea 0x1e143c487150ec6 0xfac2d987991416 0x34322d9c73b07da) (w 0x343639d83eb07d2 0x1c5444987c31a7d 0x2a3c29a89e91a8e 0xb944aa8d0d118a)) (q (w 0x27e46a287710e4e 0x1d6c0df8d409a1b 0x22b429787730c66 0xc0c40c881f14e2) (w 0x3c46868a0b06f2 0xfac1f485b31216 0xb9439d83ed07ce 0x34bc4d087271376))) (q (q (w 0x327a0cac19513f2 0x164435d81bf8d5a 0x35142d9ccfb09f6 0x27a44fe82dd087e) (w 0x19bc33b86711416 0x1d743ba89f1130a 0x22b445d8a6f1a16 0x218c56187c314e2)) (q (w 0x160c07c852d10da 0xfac4fc819513da 0xb9439d83ed07ce 0x34bc4d087271376) (w 0x1a444ba8016832b 0x71c1a380b10576 0x37455385fb03e6 0xe2c5fd817d02f6)))) (q (q (q (w 0x282c1848357071a 0x1d5c50189550f32 0x6543cf89f51a5e 0x1e3418f4195987e) (w 0x21dc438882f10aa 0x27c42bc85af0256 0xfb41f583e9032a 0x1c9c4dd82e50e76)) (q (w 0xf920cacd2f1342 0x35323b9c0d70212 0x35544e8478d9a0a 0x255e4ab887692eb) (w 0x24aa0cac1951a95 0x1f0c1814c9f9aca 0x17f42598d529a0b 0x186430f88c50a76))) (q (q (w 0x5fc0be81ed0ee6 0x1c543c2878106ae 0x280c4aa85991a1e 0x178c61b477387ca) (w 0x1e8c4fa45e38266 0x22b23b9c7731a1b 0xfb41f587630e82 0x29bc1b387851a5f)) (q (w 0x14b443688630f86 0xf9c1f5857d01f2 0x26ec69fc73105ca 0x1dcc4f68d171342) (w 0x30fc0ca8a0713a2 0x17f4259800c9a83 0x159c6ab4d4d8c3e 0x21ac685852d13e2)))))) (q (q (q (q (q (w 0x29bc40c882114e2 0x1cc41f383eb01f2 0x5f40f683911342 0x354e1b3835702fe) (w 0xc526a6cd4d0c31 0x14b44d080e517de 0x2b0c18f86f705ca 0x342c43b8871105e)) (q (w 0x159c2c989f10256 0xe840bf81ed1a9a 0x1e243c2876b0e82 0x354c1f383eb1406) (w 0x5f41b1878497df 0x35044fa8d5317de 0x30fc4dd877313da 0x27441f28195140e))) (q (q (w 0x1dcc68b83608ee7 0x14b23b9c195140e 0x1cc407c8d2f10c6 0x2fbe17283e707d6) (w 0x344c3b94d178afa 0x18723b9c195140e 0x1f0c4494d4189da 0x354e54381529a9b)) (q (w 0x13342b04d558b5e 0x1d1c2a44d658abe 0x157a6b5c3eb07d2 0x327a6b7c74b0b1e) (w 0x178a0ebc1d703be 0x2e844f641df8e8e 0xc0a2f1c3e90b32 0x2e8264fc8ad1032)))) (q (q (q (w 0x14d44f64d7187d2 0x30da6b8c5e31ae2 0x24ac09985f103a6 0x56c6b8890b02d2) (w 0xe8406b874101c2 0x17e457580169ae3 0x35c44f885930abe 0x343406e80e11406)) (q (w 0x3c46a9854c9ae3 0x268409581dd0ae6 0x17841f583e9067a 0x2fbc4f64d538e82) (w 0x2fba6b9c5670b32 0x35cc29a89ed0ade 0xcf44d08d5313ea 0x2b2e2c98aca97df))) (q (q (w 0x345c6a9cc9113d9 0x27c43858acb13ea 0x384485817b17de 0x274419e89a101ba) (w 0x35c385876b1ae2 0x345e1728c3497df 0x209c42a87311aa5 0xb941f683eb1a2e)) (q (w 0x35d64178a929ae7 0x4cc2f8854d10ee 0x24ac1d78d7313e2 0xcf44d08bef02d2) (w 0x1d8c3a08d7113a2 0xfac1f487850e16 0x57c1814bef81ae 0xf9c1f5873101fe))))) (q (q (q (q (w 0x5ec5658d0c82bf 0x35ce2be8d349ae3 0x20826b8c74b1ae1 0x74c53781af0fee) (w 0x24ac4d0839f0246 0x27b46b881690722 0x56c2af85d91922 0xd9c06e80e101ae)) (q (w 0x26826b8c74b06ae 0x21b269fc3911a7e 0x3cc69a85cd1952 0x27b40eb8d3f1216) (w 0x159c2c9858f13ea 0xd9c0ad83e71ae2 0xe445d0890a83af 0x21dc3e18a6f1342))) (q (q (w 0x2e861b383e91a16 0x242c68685e30a69 0x27d22f1cba113da 0xe7c0e9859903be) (w 0x178c0b4892b0a6a 0x75c4f88ba113da 0x75e07080d702b6 0xfa40ee85731aa9)) (q (w 0x77e095874707d6 0x15bc3988c1510e1 0x27d469389ed1a16 0x77e07883e703be) (w 0x27d46a985cd02bd 0x77c4f8874b1596 0x242c0bd89a105ca 0x75c4e8838d070e)))) (q (q (q (w 0x3745f7836706ae 0x26ec3b980d701c2 0x57e0ca8a07187e 0x356a0bdc2bf04c5) (w 0x1e744e841d79406 0x1d820efc9850682 0x30da15fc7490d02 0x282a2f1c3af0be2)) (q (w 0x654503815f03be 0xfa4095854c82bf 0xebc68b419587d6 0x1dce0fc861a83bf) (w 0x2e862ad80570abd 0x164c1a08d1d13e9 0x2e825f7c74b0ec2 0x30fe3a585130b1e))) (q (q (w 0x1d82654c7f71059 0x2fbc4c24d0d8e96 0x5042b24bef9a42 0x1d2c2c987609a43) (w 0x34fe35a86429a6b 0x18626a9c41f0c89 0xe7c4e84d5583da 0x1d1c0e581f9186e)) (q (w 0x3e42964c378266 0x356e1f383eb0e62 0x342c4388ac31a32 0x159c2cc89ed1ae3) (w 0xc3c3214d7793ea 0x35ee25a87809af3 0x10826bec70b0842 0x4a6bfc6b50d76))))))))) (q (q (q (q (q (q (q (q (w 0x187c2dc84c709ea 0x1940ab4d818c32 0x72c0f888e49b07 0x16bc43b87e31b02) (w 0x280c1f4812b0aee 0x1812472c74707d6 0x186430f85b9098e 0x16e461b81789b03)) (q (w 0x30de495815b0bb2 0x94c61b878d0c29 0x36042bb85af10e6 0x3c1f583e911ca) (w 0x27c46bb89f50e8e 0x36040e585e291cb 0x35dc4fa874702b6 0x178e4f8892b0266))) (q (q (w 0x13ec30f81bd0c29 0x35dc47289e90bc6 0x57c5f789f113ea 0x344c68e41bd9376) (w 0xc0a0dec1bd0bc7 0xc0a472c2e50e56 0x16345664bef81ca 0x234413b4c378a26)) (q (w 0x23465018955154e 0x344e3b585bd02f9 0x281a68ec4e90905 0x353a6bbc1bd0f3e) (w 0x3c46824d4f837a 0x4642b38d6b10ee 0x16e40f981c70c32 0x5f40bb83bb015a)))) (q (q (q (w 0xd5c5fd82e50e4e 0x2b6c3c289a106ce 0x280c4aa8d4f13a2 0x27d40de8a071376) (w 0x3c689890b1aee 0x2adc68540ad82be 0x34161f383eb01e6 0x19bc2698b0b1309)) (q (w 0x16e439186330026 0xc24575861b13f2 0xfb41f38a030f1a 0xe343c486b103f2) (w 0x299c12987a113a2 0x15e42d7887110e6 0x57c1f583e9015a 0x26ec0de8a070e76))) (q (q (w 0x111a056cd7713ea 0x50430d85650966 0x1dac2de817f0bf6 0x1e14007870b0e2a) (w 0x280c0fc838d0f12 0x16e42fd8178888f 0x2c2e1ab878482f3 0x1e12685cd1302fa)) (q (w 0x5cc4688d4f8716 0x5da468c14103e6 0x342c4688b0b9616 0x111c00781791a26) (w 0x281c05689f11a96 0x35dc4fa815f037a 0x6bc654831e815b 0x5e65ee878882bf))))) (q (q (q (q (w 0x2b3a223c2e510a9 0xb9418148d18bf6 0x2b46b68a06959f 0xe140cf40ad837a) (w 0x26846a581bd83f2 0x2b0c2968d5b01ca 0x1c9468288711216 0x165c4f889ed0b5e)) (q (w 0xf9c1f583e90b22 0x159c4dd873b015a 0x7b46a18d06870b 0x26840de890a97bb) (w 0x14b46ad80e501e6 0x6f64f683e707d6 0x351c654c2dd0ddd 0x1e343ae866f130a))) (q (q (w 0x94c29788bb0f1b 0x34164f488691586 0x299c12988b90f19 0x16bc438887314e2) (w 0x34140de858b13e2 0x1cec05683eb07d2 0xe144f489bb0ace 0xe166b687a113a2)) (q (w 0x27e44d083870611 0x1c8439187271416 0xe163d089d1070a 0xf9c1f5832702a5) (w 0x7cc3d389d0864f 0x1e9c19d89d08f1b 0x88432186b51416 0x144c67b4d05930a)))) (q (q (q (w 0x15e44f689e913e2 0x75a683c5830b12 0x1e043b481d78026 0x13ac3cc8a0b0d6a) (w 0x342e501861f09ea 0x2f7429680f31215 0x230c45d87e31586 0xf9c1f586750eba)) (q (w 0x352a5eec7250e76 0x2b445d8ac3037a 0x25d20dec7250a42 0xc54485833b0722) (w 0x24aa4bac0e501e6 0xc9c4f881230bf6 0x261411089750f5e 0x2f744f484fb0c2a))) (q (q (w 0x27f438d83e90e4a 0x72c6838d050c4e 0xc9e4dd83851a16 0x24ac46181231a3d) (w 0x282c390878d0eba 0x39431e86750f02 0x33dc29a853313d2 0x342c0e5832713da)) (q (w 0x1c6431389fd1a0e 0x26ec39d8d050e26 0x1a444c24327870a 0x1a744c24327864e) (w 0x158c57e80128c7b 0x12c4de89848f1b 0x30a420484410f1a 0x27c428985350a66)))))) (q (q (q (q (q (w 0x160c2bc89e913da 0x1e361c28a030b12 0x25d61f583e90b5d 0x26f422089f11a66) (w 0x2fcc4fe8671130a 0x185257ec7230e76 0x352a5eec451099a 0x32d431c4bf385ba)) (q (w 0x33ec37686b10cc2 0x1a7427d83ed07ce 0x2bf44de8bf317ba 0x25d44388a670a7a) (w 0x2614391873b09f6 0x2f7639d875c95fb 0xb243e9834b04ed 0x85c37487fd05a6))) (q (q (w 0x1ac413f86c90546 0x18dc31986530cae 0x22ec45c8a67112a 0x19c44c2869d17ba) (w 0x2bf44f88c7913fa 0x2544501895507d2 0xfb41f380031402 0x13ec39182f90e76)) (q (w 0x280628b853492a3 0x2fcc3774afd9852 0xf9457e8425096a 0x11dc01484fb00da) (w 0xc9c4fc878d12a2 0x11de4c289bb070a 0x10fc4f8812b14d1 0x185433885d913fa)))) (q (q (q (w 0x2bf44f681bd0eba 0x16c036807307ca 0x261434e848308f2 0x13ec30f81cb08ee) (w 0xe144dd873b07d2 0x1e3419389f90e46 0x212403284e4837b 0x181c24284890ffe)) (q (w 0x32fc230827f042e 0x299c42986370c66 0x19dc5ee88bb1182 0x1c8c3c681bd13d2) (w 0xc1f4832713f2 0xbe44dd83ed07ce 0x6f60098d588007 0x75a10bc6b51905))) (q (q (w 0x6f20ebc4eb1406 0x15b43ae41bd9406 0x189c32243278e4a 0x11de2fa8afe87cb) (w 0x121633b8bd713f1 0x56421281cb1795 0x10fc02d807308f2 0x1f8c2d789f118f2)) (q (w 0xfac1f4852d10da 0x27b4393873b07ce 0x261433889fd0cde 0x27a427d8bd713f2) (w 0x22ec3ae8d2f090a 0x14b44318ac314e2 0x1cec1f383eb01f2 0x27b44d0872705ca))))) (q (q (q (q (w 0x12164dd83850006 0xfac244cd230a59 0xe346a544e587ce 0xd9c27280ff1216) (w 0x1c9c4dd82e5090a 0x12164f680031342 0x35b2272c4f50c3d 0x1eb41814485890a)) (q (w 0x27c41b380e512ea 0x1da423b87850a6a 0x2b428a87991416 0x26ec17283850e76) (w 0x121400189a10e4e 0x1b5c31e86ec8f1b 0x10840eb81bd059a 0x1e1435a84b517f6))) (q (q (w 0x18f650189550f02 0x6f430a84d30dd9 0x19bc3c484b503ae 0x22e4181875d06ce) (w 0x1dac6978c991032 0x343c29980e50c7a 0x1cec50189550a6a 0xc9231ec72705ca)) (q (w 0xf5c49582bd0462 0x187c30a85fd09aa 0x75c0de82cd0dae 0x1e144f886bb17f6) (w 0x18f438a85130f02 0x1e643d08a0b13a2 0xfac501895507d2 0x26841c2878d05ca)))) (q (q (q (w 0xc9624289bb0006 0x27a21ebcba107e1 0x185427384858b12 0x4cc58d89868c7b) (w 0x17e449589f10f1b 0xfa431e85d90bfa 0x18f64d0873b07d6 0x1212424c5790649)) (q (w 0x27c42fa81bd186e 0xc192863d1092 0x1e02242c9bb070a 0x242e29988498e2a) (w 0x2bfa4a8c4b10966 0x35b44a881bd0a2a 0x2b431e84850c2a 0x26ec1c28003064a))) (q (q (w 0x1d3c21f866a8007 0xc2c189ec870b 0x1a6c3b04003864a 0x255a242c74b064b) (w 0x65617281950256 0x6544f884850685 0xbe41e587410742 0x17644dd8003140e)) (q (w 0xc50386151a2a 0x6560018a071a32 0x22b231ec2e51a21 0x1e3449549558eca) (w 0x17641f583e90bee 0x1e363a3833f1342 0x26140018325140d 0x2b42df81d6864b))))))) (q (q (q (q (q (q (w 0xc94387870b032a 0x131c3c681bc815b 0xc943a589f1015a 0xc50389bb130a) (w 0x2b60ca84f5032a 0x26ec2c98d7113e1 0x2b42b3859913da 0xc02001c003140e)) (q (w 0x178c4fa40ad86e6 0x21c06541958006 0x5520dec4f9010f 0xe4418441d784e6) (w 0x281c0018d44864b 0x13243734003832a 0x103c23c41958dde 0x1e3636b86e68bc7))) (q (q (w 0x33ba495c44d0ab5 0x14642af4975881e 0x19146b086409377 0x13ec24149e98e32) (w 0x27f63a9832c93f3 0x2152501cc5b0c65 0x124c3014afd85f6 0x2c6e0b7836495ff)) (q (w 0x10925f9c12b1371 0x30a623c86ad096a 0xc82641c0f91505 0x5c4414cb5951a) (w 0x32fe5158013001a 0x15742af8449194d 0xb1456a4ca78e9e 0x1b5416486e695ab)))) (q (q (q (w 0x1142677c7891676 0x11e424184cf009a 0x199c3a7844a9a0b 0x1d3c6304d078cca) (w 0x21963a8886498c3 0x342e1d483ad0fe1 0x8a2688c5990ec1 0x19041448d13806a)) (q (w 0xc243c087130c86 0xe444844d158d6a 0x195c15182369a33 0x189c4a946578ca6) (w 0x1bdc378831e9a3f 0x3b408087ba8de3 0x11de28c847681db 0xc7a697c7270eb9))) (q (q (w 0x4ac3a38d33951a 0xbda6a1ca7114ea 0x3492186c0d9061a 0x231c1814d45839a) (w 0x347e33f8d1e918f 0x29c419080490a91 0x4d446188b9105e 0x352e19f89409a8f)) (q (w 0x1cac10082050159 0x54c3eb875c815b 0x21be283886e9ab3 0x10b456c8abd0a89) (w 0x35863cc89769ab7 0x25326b5c3fd0c6d 0x1e7c4b24d6d8f42 0x1f5e3eb81589ae3))))) (q (q (q (q (w 0x2f226bbc7a112ed 0x5c4194bc9848a 0x2502419c00d0026 0x36063d0894d0676) (w 0x352e6c08d4b12ed 0x2df26c0c12b0641 0x1bd42a34d85844a 0x362625a841e9b0f)) (q (w 0x362e10282031b01 0x341a642c23f1909 0x562683c667098a 0x133c2254d8d83b2) (w 0x2b44a24d8f8cca 0x103c29c40ad9a96 0x364e6c789529b23 0x25026cac3351281))) (q (q (w 0xd046b04d978682 0x7e430f4d999282 0x25326cdc4fb0b2e 0x2b657480ad1b32) (w 0x25dc6ccc3391281 0x36544a687a71b3b 0x367c6c089489b3f 0x2b441382050406)) (q (w 0x2afe55f8d8a815b 0x352c4a2820110a2 0x367e2ce87609b03 0x35b26cccd991291) (w 0x29d46c58949066a 0x2e1a6b6c9771282 0x352c4a28d6d1032 0x35b46c08d989adb)))) (q (q (q (w 0x39455f82fe9adb 0x1e1429a894906ce 0x3444385870f0e9a 0x352c4a282010b32) (w 0x2b44bd8d6d12ba 0x2afc3d18964957f 0x14e255fcd97129a 0xfdc3c38d818e2a)) (q (w 0x18dc07283670d62 0x299c18283011866 0x2b6444f88970f86 0x25644b4896d0e5e) (w 0x80c34f86950d12 0x25141038201040a 0x25ec6b6895d1a96 0x250455f866f015a))) (q (q (w 0xb1e1638bac8f0f 0xfdc358863912d1 0x2afe263861e8c73 0x187a6bbc7871aed) (w 0x366627d8d978b2e 0x29d46c58d951291 0x30ec29c4d8b9032 0xc2457581a50e2a)) (q (w 0x3c41b388ff0f0a 0x362c182830101ca 0x8140f98d8b9b32 0x1e1c4bb87270402) (w 0x35b44ae8d4b128a 0x362a6cac0ad12f6 0x25dc3938201040a 0x25746a589450f0e)))))) (q (q (q (q (q (w 0x2b6056897b1ada 0x23fc078846b1a89 0x247c09280ad03f2 0x1c9c10082051b2a) (w 0x25dc2bc8d4b128a 0x35dc4a68d710f0e 0x25da056c78712ee 0x1d445e4446b8f3e)) (q (w 0x1ce46ce89488f0f 0x2ce2056c0ad0e8e 0x2e1c4a4881914ea 0x352c4a282030672) (w 0x1a6c5a942039282 0x80c4ae8941123f 0x2532101c0ad12c2 0x80e4a082030682))) (q (q (w 0x11aa419c9711065 0x132436d446b8406 0x25da4a4c6e70dde 0x259259cc2030e6a) (w 0xd420f4bc988d6 0x1b5c25888329adb 0x8a416486e70dde 0x2cec3218641006a)) (q (w 0xc2438987690726 0x25c40ff86b5198e 0x14c41804d719a96 0x25dc3938201040a) (w 0x35de6a589450406 0x10fc6cc82dd0b65 0x19c44ac896d1282 0x1ac44b48c330cee)))) (q (q (q (w 0x25340fc8d631ae2 0x25843cf87a112ca 0x80c4bb8727015a 0x2592619cd4b128a) (w 0x1c5429a879f0b16 0x2e1c6bb80e512ba 0x30cc44987c3060a 0x2b44b08201040a)) (q (w 0x251410189770e4e 0x13d43774c339a96 0x1b5c13b4d718d76 0x13ac37786ed0d7a) (w 0x253464c8d711066 0x25dc4b881ff0f42 0x7fe3b4876b0406 0x14cc67b86390f01))) (q (q (w 0x16244ae89590a26 0x258410385670b06 0xc1440f852f015a 0x81410189770e4e) (w 0x11ac4b281ff0402 0x251461988ff01e2 0x16c5bb42079a96 0x164427d8c790c3e)) (q (w 0x19dc338895912da 0x2b44b08cc712d2 0x25940ff88210fc2 0x2ba445d8d2f08d6) (w 0x81c1008205060a 0x30cc47f80f10e6a 0x25dc6a589450e4e 0x33e44ae41ff8406))))) (q (q (q (q (w 0x8141828b8701ca 0x1c9c05689610402 0x352c4a2820312ee 0x13ac45b88328403) (w 0x14cc30a846f12a2 0x2b44b085130b16 0x8045e4420583fe 0x160c102895c840f)) (q (w 0x22ec235875d12ca 0x1c9c59c820715d2 0x352c4a2820312ee 0x2562102c1ff0cde) (w 0x160c2c4895d186e 0x20cc57488bb0eba 0x25842fc85f50402 0x80c4bb8727015a))) (q (q (w 0x19bc5e48d4b128a 0x2502056c20503fe 0x2b439b896d0d0a 0x2b60ff820312ee) (w 0x25ea0ffc38d15d5 0x80c6b040ad815a 0xfb440a40ad815a 0x80e1f686248403)) (q (w 0x2342102c5131add 0x16344ba42078b22 0x11ae2cb88c887db 0x3372237c67117d5) (w 0x1ce419346258e92 0x18e63a58aca864f 0x231240ac6851909 0x15f460948338b2e)))) (q (q (q (w 0x23263a388e6918b 0x334a468c6711889 0x1d1c2d748e7801e 0x23fe2c88d008b5f) (w 0x3052437c56b10dd 0x1cb424f49418e62 0x25163a18baa893f 0x30124a6c7471a8d)) (q (w 0x1d1c65a40fd81fa 0x25763428cee92b3 0x44e0898009022d 0x45e333870d0cd5) (w 0x21ba333c5171901 0x128424f466b8e5a 0x12863468d14893f 0x21be4cc806d1411))) (q (q (w 0x25862e085c90919 0x259605680ef1859 0x1e2462987151ad1 0x25a608583910f0a) (w 0x1b5c4b6c017190d 0x96c12b846d0dda 0xd425a822d0842 0xa3429a853904ee)) (q (w 0x1c543b587690412 0x2b9462987890d5e 0x14b212dc10b0722 0x250445d497195fa) (w 0x268c69749759a5e 0x85418249778e4e 0x20fe056883e92f7 0x268e35e82d90ddd)))))))) (q (q (q (q (q (q (q (w 0x69400481ed02fd 0x5fe145822d0346 0x1e22116c76915c9 0x29c44ac428b896a) (w 0x353431b495994ea 0x168a565c72f060a 0x2bf630c861b09f6 0x2a1e0a98a8714c9)) (q (w 0x195254ac12b1529 0xa6614e829916ea 0x195639c874314ad 0x188c59cc42d0ca5) (w 0x2dde095815496eb 0x1e22430ca4f10c1 0x18521c7c6bd071e 0x151a5c3c4fb0b2e))) (q (q (w 0x10cc5934bab823e 0x2b46728543023e 0x1d0c2168548964f 0x2b6464583209793) (w 0x2f4c1934beb8e8e 0x14e2602ca0d17a7 0x17844994c138842 0x1cec4e14c158bce)) (q (w 0x1d1c51d4c2d8e72 0x1862619cc2d139a 0x13d430d4abf957e 0x31e62c58532988b) (w 0x32063a7843f1775 0x321609285eb0a8d 0x1fc2425c84b086d 0x321e05685e90bda)))) (q (q (q (w 0x32536c2e714d9 0x14e2645c4f709da 0x74c0ab4cb58e32 0x2b404b4cd3824a) (w 0x153e056854e812f 0x1ec2002c0ad0009 0x2b460547b1815a 0x1eee05687ba9817)) (q (w 0x1ee23d9c0ad0f65 0x2b440847b9815a 0x26e056809a9023 0x2032409c0ad1025) (w 0x2b43e9480d815a 0x1f5605687d48fa7 0x27ca134c0ad04d1 0x2b462349f3815a))) (q (q (w 0x4de0568136988f 0x40a3f8c0ad0fe1 0x2b460b4103815a 0x32f60568cbc982f) (w 0x342a66ec0ad19d5 0x2b44634ceb815a 0x2b605680ec918f 0x3b63dc88050471)) (q (w 0x33be4e386711391 0x8da57bc68515ed 0x1992685c7b9100a 0x345631382410cfe) (w 0x1f1e033854f0f8d 0x2a1a679c62319e5 0x3cc6a3c7470256 0x3400988b09a97))))) (q (q (q (q (w 0x1b926a6ca45002e 0x12326b0c6bb09e6 0x4f42af4d698f76 0x1bba6b7c51b0ea6) (w 0x362e27d8d778d6a 0x23f26cac7170f01 0x26226cec1d103b2 0x28b26d0c98b0b02)) (q (w 0x25da6d1c5890b02 0x3c44884da58e6a 0x2db26d4c0f91b4f 0x36ae08b8b6d8416) (w 0x29925e3cbc70c65 0x11342ae4dad8ade 0xa1c1f14daf994e 0x4945434287851e))) (q (q (w 0x9c41ca4db183a6 0x11243344db384d6 0x215a121c74f0486 0x35726dac5df0bb6) (w 0x28826aec73106e2 0x274e4e98a110afe 0x14e26dbc3f91ad1 0x4ac18f4db9821a)) (q (w 0x151a6ddc2e50e8e 0x36f639f85f1024a 0x34526dfc2310cc9 0x1342254d158ea2) (w 0x215c41e84369b83 0x34862248d209b87 0x29844d983870f05 0x1aa435787210e4e)))) (q (q (q (w 0x371607c81549367 0x24aa6e3c7e302a9 0x24ae3a58c3f0a26 0x35126e4c7051671) (w 0xb744cb4dcb8fc2 0x373e0fd861e9b9b 0x15126e8c12b12b1 0x1eec4254dd38256)) (q (w 0x375610886429097 0x375e19087070b5d 0x1abe35486af0f01 0x37663218d130c81) (w 0xf0602b80530781 0x376e01980d707e1 0x37762e385d310ad 0x4ac611cc230b5d))) (q (q (w 0x22e453888c3105e 0x31e62898c789bbf 0x1f526f0c5131a1d 0x29126f1c80104fa) (w 0xbf42944de58f56 0x684015819e85fb 0x1e743578a609bcf 0x29866e686af93c6)) (q (w 0x26f26e6c691132d 0x1642264de98b2e 0x37b61a089969bd7 0x25026f7c21105fd) (w 0x11726f8c58101f2 0x11325bfc63316fe 0x37b43574df380a6 0x1b9c34289968d5f)))))) (q (q (q (q (q (w 0x37b653086a90d56 0x2914357879f14b9 0xff463c8a2a9beb 0x28ae2168a3907ee) (w 0x11945158dcd149d 0x1d74460885308c6 0x1b9c33789b30e6a 0x29742c48a5509b6)) (q (w 0x140447b80650d5e 0x1aac37584fb1436 0x8a24d9ca610d52 0x26cc6fa4a398062) (w 0x374a4d9c9e31bda 0x4740a949e38bc2 0x318e63184629b9b 0x374e07c83fd1281))) (q (q (w 0x185e2fd858b0c2d 0x286a6f6c5ed0919 0x161c2c48a4509f6 0x205a522c6af14ba) (w 0xb0c031805f0f62 0x119451584628587 0x136c28088f700ca 0x23044298de5148a)) (q (w 0x293c39b87230eba 0x1a445228a1b14aa 0x1bac337869d0d0a 0x1aac4d989970dce) (w 0x1abc52e8a610d52 0x1aae07c89748d53 0x1abe08f81290f75 0x1fc240bc3670f11)))) (q (q (q (w 0xfc6eb48f78b92 0x168a4bac12b0082 0x265e30d861909fa 0x20021a8c35102c5) (w 0x286e11c89b38faa 0xe6e1d1839b1021 0x1baa515c1091719 0x9ec3194a458a02)) (q (w 0x293e1fe8ac084f7 0x152252ac22f04c5 0x297635787bb086a 0x2bf457585fd199d) (w 0x1aa40f68391045a 0x2b060f0806694c3 0x202e405887b0bad 0x1abc2d4887d0bad))) (q (q (w 0x22e453885490a86 0x14ac29684a707ce 0x2e3645d8ac30a0e 0x11fc23e84fb0b41) (w 0x2bac2fe8c2e8b43 0xe1c68c4ccf95fa 0x21e426188089a33 0x129c2d485d7171a)) (q (w 0x2b0c283852b0a5a 0xcbc4c04b8d9176 0x37963d089831baf 0x7640e8835101a5) (w 0x1eec0338c1d05d6 0x25d424687e90f92 0x16a425383fd080a 0x14ac2968a8316ee))))) (q (q (q (q (w 0x141c2d784c30e4a 0x1ce40958dad0ada 0xd460fc8afc81a7 0x14f41a88b8f131d) (w 0x34c07989030bb2 0x20bc3f188bb1586 0x26144ca88c11186 0x22e4538812b1b5a)) (q (w 0x1d5c2908739064e 0x1fa63d089831bca 0x37960f581f91269 0x130c01184551081) (w 0x375a420c54902aa 0x16a44204df58256 0x14ac29684a71b5a 0x260c6fa88418a0e))) (q (q (w 0x15b439c87250f42 0x1f8c3f48995130a 0x29c445d8ac31186 0x260a3f4c3271172) (w 0x37d66fa8df78f42 0x266a6fcc22710bd 0x14843ab879914c2 0x14f42f88923131e)) (q (w 0x22e45388df51b5a 0x3cc4818739064e 0x37d46d68b8f0fd2 0x14f419388b914e2) (w 0x9a441847e98e72 0x61c17f437b86f6 0x20fc214848c9063 0xfa4094811f0d5e)))) (q (q (q (w 0xdbc10982fe94c3 0x1d5c3f483489beb 0xb8c5ea8c988693 0x188c1c688ad07c6) (w 0x171442589031336 0x261424585ab0b8e 0x1ce42a1852b1286 0x4a408f88b914e2)) (q (w 0x26041a483b903e6 0x301409289230256 0x3e429683fd080a 0x22ec561850712fe) (w 0x1c942b687e9064e 0x1a0c627484b8d52 0x84c408829517f6 0x61c46e82ff14da))) (q (q (w 0x250c4ca872503b2 0x1aa41fe898901f2 0x313e34185a097ab 0x175c5ea815900b6) (w 0x2c9c4c987991336 0x1f8c29e85211096 0xfdc4ca88c30f86 0x150c213852b094e)) (q (w 0x248c45c8a710e72 0x1ee44c78349024a 0xff44c48129023e 0x14b420286af10fa) (w 0x2b0c283897f01f2 0x1c942b683271176 0x26143ab87e9180a 0x21f635a8d629097))))))) (q (q (q (q (q (q (w 0x171c2e289031336 0x2644253899514c2 0x2b9c158832c94c3 0x1aa43c283e30e16) (w 0x2f543bd899a97ab 0xc2c17f82e306ce 0xee44258a61004a 0x2604491834903e6)) (q (w 0x150c08c812b024a 0x230c3e18739180a 0x14b44a188b914e2 0x1c944bf80f90a56) (w 0x22ec56185070ada 0x212e4c787e9064e 0x2e32530c0411581 0x764174862312aa))) (q (q (w 0x10403387bb086e 0x20f42a481551ab2 0x123442b87c90d5e 0x230c3f187390bda) (w 0x14ac25388b914e2 0x14b41fe84050b52 0x22ec561850701f2 0x19e392856d064e)) (q (w 0x1fa44bf8995130a 0x144196483d9096 0x264c0b4875110be 0x1c140c386571206) (w 0x2d6418582ff05c6 0x1abc00d8023004a 0x46407c8985100e 0x248c09589810252)))) (q (q (q (w 0x70c0e38ded024a 0x260449181f30772 0x46409581250a82 0x16a41a4883d1082) (w 0x1ce44c7884b0bb2 0x29c446187c30fc6 0x26544c288b9112a 0x3e4295852d094e)) (q (w 0x141c2b6872512fe 0x1fa419388bb1586 0x13ec23c40518f3e 0x1bba3f4c6830693) (w 0x35a2403c6b50d1e 0x19a241ec3ff0852 0x1a94456484b8492 0x31445ea49558d4e))) (q (q (w 0x1e843cc89e69583 0x13d400980b2971b 0x186c0e384eb0a02 0x10a420340b38d52) (w 0x21e443d88091086 0x26e2203c4a70bae 0x215a2ebc907071a 0x19222e2c5d10b8a)) (q (w 0xf8a404c6b50d1e 0xa9404f4843871a 0xa966f78b2c813f 0x21e635a830906ce) (w 0xfe61fc842f1079 0x190241ec7130c81 0x1e54456487b8e1a 0x314633c864097ab))))) (q (q (q (q (w 0x2f54097c12f0fb1 0x189c62842eb85d6 0x26b44d78a9f0fb3 0x9de354827697ab) (w 0x2a9a052c6a90149 0x1aa45b34aa78d52 0x2cee3548b3a96cf 0x2d5a1bec6a906f9)) (q (w 0x1aa45fd4b578d52 0x2cae3548b2a97f7 0x2b9a006c6a90019 0x1aa416a4ae78d52) (w 0x4e354801285ab 0x31da00bc6a9002d 0x1aa46444c518d52 0x32263548c9898ef))) (q (q (w 0x2b52633c6a918cd 0x1aa44ae4ad58d52 0x322e3548c8a92bb 0x36aa4b6c6a912d9) (w 0x1aa45b64c998d52 0x2db600688b28d53 0x22aa6d5c3ad190d 0x23826f7c00d002e)) (q (w 0x5c4444dfb9a92 0x5c00988ae9bfb 0xcc44dc48af801a 0x1a7436486ec9bff) (w 0x2bec6974e0189f6 0xb944a64afb81f2 0x2ab65568bc8929b 0x23f25ccc4271731)))) (q (q (q (w 0x23f66f2891503e6 0x2db600b801316d9 0x8746f2c6b90c85 0xd442aa4e038d22) (w 0x217a702c5211356 0x2672703c00d002e 0x11432b4e0981f2 0x383602085489c17)) (q (w 0xf92707c33100a1 0x4c6fe43e58cfe 0x194411c4dfd801a 0xda41b788108ca3) (w 0x384e07c89aa9c23 0x1a4470ac6b50c91 0x386621785489c2f 0x26b270dc6230c6d))) (q (q (w 0x4d470c4e1d81f2 0x387e34e8cfa9c33 0x16ba710c33b1371 0x2f4e2b6850717a6) (w 0x302711c22107c9 0xb4c13b40c1814e 0x1a741318e258592 0x34c09588409c4f)) (q (w 0x34e2b687390e4a 0x9da714c1251a89 0x7e44944e2b82d6 0x7cc4934e2d83da) (w 0x38c619a89e69c5f 0x1ce409281cd1ab1 0x194632888ac9c67 0xef61df83bd04ed)))))) (q (q (q (q (q (w 0x267a1dfce0f1c41 0xefe1df899d066a 0x277a57dc72515f5 0x2b1c3458405164e) (w 0x3012563c9d50a0e 0xabc5954b278256 0x13cc6b087830dde 0xa243c44e0f8d76)) (q (w 0x13ec34e86ec8513 0x38d619a89da9c43 0x37ba703c0131c0d 0xecc13b4e378026) (w 0x38e614f82388767 0x34a717ce2f1389 0x20bc3f18ac314e2 0x230c45d88b91182))) (q (q (w 0x13b40644e3b864e 0x86e10d8257011e 0xc843ca83ad0ca1 0x2a5c10d4651863e) (w 0x2bc32882e3062a 0x1234400849d0026 0x221c01c87bb0f62 0x86e19d83170006)) (q (w 0x2c418f8397038d 0xc54006827705c6 0x87c04580890296 0x5b40b4821b000e) (w 0x38b40d2819f02d6 0x3ac07b89091a32 0x279c49480e501e6 0x2f4c71d89db129e)))) (q (q (q (w 0x141c29e833b0256 0x17c42ec87390e4a 0xc45c85ed0bd2 0xc9c461882f062e) (w 0x267c7028e3a8113 0xefc18b80030112 0x1d5c29e85d90f32 0xefa044c79f00a2)) (q (w 0x2260448051164e 0xeca045c799136d 0x1e7c4ed414b876e 0x86e3cf89aa82d3) (w 0x26b454f86910dcd 0xc9e1ff8db6843f 0xece07580f70f75 0xefe29683fd1081))) (q (q (w 0x19462fb85fd16d9 0x34ba044c7a10111 0x14b454bcac31176 0x1ce4392850701f2) (w 0x45a5e9c0890ada 0x13ac30d4db78dba 0x82470b897c9c77 0x944188b589c7b)) (q (w 0x19c42086af0046 0x2242b687390e4a 0x129c24685250bc2 0x1f8c1f385ed0bd2) (w 0x22ec56188c30f86 0x1ce469788b914e2 0x129c40580890ada 0xf9c2f685e90bc2))))) (q (q (q (q (w 0x141c57d879917a6 0x19e044856d0e72 0x20f2418c79f1389 0x20f666386910d6a) (w 0x38fe3d08b8d178a 0x2cec6b882af1ac1 0x17f46678c2f1c83 0x1a744948afd0bee)) (q (w 0x24244ea81251c5a 0x333e29e89e7129e 0x1d40ac81d911c5 0x275456385a100b6) (w 0xfdc3ab853d0a42 0x15b42a1842707ce 0x11c19a85070e72 0x141c39c856d0a86))) (q (q (w 0xcd454b8e3e808f 0x15b439c850708a6 0x2a5e29283f70112 0x22e43f18a71008d) (w 0x333c69785c71186 0x15b439c87570a42 0xcd425385250112 0x19c3d08a97180a)) (q (w 0x38d2023cbd30f32 0x11e02387a10f3e 0x17dc2fe806d1bdd 0x1a7457e8d710b42) (w 0x26e45b581f305ba 0x14f429087a1107a 0x273c5e983f70eae 0x301409289270f32)))) (q (q (q (w 0x22e45388543084e 0x15b404480471a5e 0x20c403385070e72 0x15b40448afb008e) (w 0x862023c5070e72 0x11c028408984fa 0x14664483e2808f 0x11e0238067164d)) (q (w 0xcec033c7a113c1 0x86602389b1132a 0xb945ee89551171 0x17541bc88ca9063) (w 0xcd403348cb975e 0x265410c88311396 0x1c9439c856d008e 0x4e450440478a0e))) (q (q (w 0x363c3344067827e 0x246a10cc6890273 0x2af45e4483181e6 0x26bc4f787431552) (w 0x129c4054a9788a6 0x100c03f8ac8957b 0x8745be407f8ba6 0x2bee36a8664958f)) (q (w 0x16ba0ebc1d70a59 0x9cc5414b2790e2 0x23e2139c5070a5a 0x4ac0a94bd385b6) (w 0x1da42fe8c7e980b 0x18ff 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,515044718053547161499015979150),(34,108203214755541699262603271),(35,66527433515093),(40,7121298999747663904928),(51,9150409306713055330424),(56,5030552625516973389041000359534712),(63,19275854672725841474703588600423022609),(66,76471494859125663271723153),(67,62871706577752443885592712),(68,1315106070867517444),(69,138550545686580),(75,389300641935207681905832873525591345864708),(76,14093843957549575422003),(77,3189150858733424164177580376726053472253952017),(79,9961593115210722435078),(82,4422080338314117699579800034803847),(86,15089819494550180372486),(89,557140121105045931358617329814),(95,1121523314164293729),(96,53199193144132843315757192),(99,8302007728900203421856),(105,4783975407861244568796481999147163915483799572),(118,30830043577577798159613956),(126,2048751176628746425861783922286597),(129,207993875794555023565875363844),(137,116560313417877),(139,1071984270166769830),(151,11437512798288868728851),(155,212945636025492529259076435972),(156,609136625549358436973267959942),(164,117659959279767),(165,869299743725289634),(166,103367511432038389325045782),(175,2393557084698662332589892580884502),(180,123158188204096),(188,9335065929974206136480),(189,8560050449808729636913),(191,37887561961829607508515083702670434452),(200,837758051981418645),(202,129757943029936),(222,7563957791726800871560),(223,574473094970082798742581878982),(235,287228688618555570703380414472),(239,1396180759362314271),(255,139101979811997),(256,218259904036963),(257,224307217989731),(258,1121518367436087446),(259,1013428127148531847),(267,139103590383803),(268,5050929127632399317604550258770054),(269,123157382897716),(271,71937727887663422805671988),(276,810742502202318980),(277,105565196656692),(278,139102919237789),(279,1026919682631049348),(283,1324087980348203014),(284,1324114368627269638),(289,8560329705974398263431),(293,819750800968704134),(294,1035923583082487942),(297,3481929),(301,1139536064345972893),(308,1806001728584532012),(313,287228688692356057799315423252),(315,102266259734690),(317,3969701444668359264244805556172129060753260593),(323,1067459227310989472),(324,139104060022949),(325,139101979844796),(332,7261870196598804012843447135625254),(336,11437512780695877312527),(338,762647537465779509494903382036),(340,128452426897000134244352014),(344,869298093920936096),(347,549707643026093256057979797638),(351,16711999704),(353,180759194819677270513513791497),(355,62870599741582824055120008),(362,869296994543485073),(373,68627683121562325692598760503062749203),(375,7748447747163028619411),(379,837769598330101906),(382,841827035254919523731119710245),(383,1387141674136010772),(387,19275672069133640936976286897315938316),(388,16980418748),(389,1387155418031472676),(390,102266796662933),(397,1396149973036613654),(401,75264709114047156589224070),(402,139103590326429),(403,2150158272886700121074969509773318),(420,8560302678878136615108),(424,74961702850856957379092637),(425,1270082716897075218),(429,1481732658064179208),(432,100067639189659),(445,307041168638452088749129302044),(446,869298643609600157),(450,8781695141207319584934),(455,16980025517),(461,1819512527936544812),(473,1842018981268070406),(478,860288145685758111),(479,255945842735248666623579872223413935162993692173844500),(480,549705528586604144961552375943),(481,105565935550622),(483,1035950524204638342),(491,4990022473165680938140083596443780),(498,1040457421158686884),(502,125908511531209),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,2150158273491421285300415744196626),(515,1382790498649770401601173323471359296974061572),(518,70125667467949770584162437),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276696404100),(530,1026937276964839556),(539,12027736546106405347334),(547,1032478869355459468289500438581),(549,963883583378350214),(550,1035941177416278150),(551,1035945575462789254),(552,1035945575865442438),(565,1031448024021803144),(567,13208413752811003355174),(571,1139534415481462938),(578,136903694934185),(580,2352977417163207235222985291218964),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(591,126034354072504369630814285),(592,1139547610291798184),(593,13134604256868827963460),(608,108203214755541699263078479),(626,123709555318944),(648,14757800630218742456338),(655,981902380739747986),(660,12544200349672429617172),(663,3481957),(664,16980590653),(674,12617996333166656798742),(677,10367493556174091501590),(679,1751936540138848260),(680,10330573038178879569925),(682,98966516178965),(686,999917878962077846),(689,1013428127551529110),(696,103366958043230825345597513),(720,614088385079247602024996962440),(724,102762974739760578751537172),(727,12617969311018801217591),(729,5132024102819174754963721633185968),(738,119688268305299409180672066),(747,9334903781686459678748),(750,14610298741271156064322),(753,70126147119328882568274118),(779,8302003224201131196575),(786,9187550532977523703905),(788,15436906723),(796,9187491976835109216406),(798,11437512786193771044886),(808,8302039248048468779060),(810,136354877857879),(811,7261830582517546880698291272990726),(813,1076488417469587590),(814,16912810081),(815,138555176222784),(819,118761551470739),(821,31133566489239492302766102),(849,1648378493358686254),(852,1040433780048076967),(853,299617156656059788918845308981),(854,8560262142083443769477),(855,1842020080779714564),(857,1639378441399271468),(867,1135037413527748780),(872,11363739315200122454036),(877,131407076245678),(888,1396180210076278806),(894,945894392933638166542572634174),(900,128150638416193211930918962),(951,138555311210682),(953,1013431975909269661),(963,8781695141208258961583),(966,1062977069301235887),(982,2810165),(983,3210116313280386695188),(984,1769950938648330244),(985,1787965337157812228),(986,1873545825645395976),(987,126033542186047456325828627),(988,1823994134176776196),(989,1842008532686258180),(990,107598678076773038304157764),(991,13245307245357341409368),(992,3514653),(993,3547445),(994,15237542059880044871702),(995,21763099804354644795244548),(996,3350793),(999,3318031),(1000,3481873),(1001,1751958533056086060),(1002,1769972931565568044),(1003,1697905440177946632),(1004,129757876101316),(1008,3514649),(1009,3547417),(1012,8523409190730717511876),(1014,3416349),(1016,262470492037476332793191841836),(1017,3547421),(1019,3514655),(1020,3547423),(1025,3252519),(1027,1139536613766406320),(1028,1139536613296603300),(1029,2515281263158786803703400460992540),(1030,1783483730447679532),(1031,14942340130748496445506),(1032,1819512527466643500),(1033,1842030525603495980),(1034,1108012515215138985),(1035,16980475965),(1037,2531609),(1038,3449141),(1041,62871263824369476659413128),(1042,6936696435076882399379),(1044,3449143),(1047,3547447),(1048,1116978477548609557),(1049,8301994210401719582854),(1053,3547457),(1054,139103590449321),(1055,247610980104290664207699984388),(1056,31243389005767659499948718497836570223084373721108),(1057,9334921800490532733085),(1059,3318087),(1060,16980476115),(1061,74357498236005667501957255),(1064,1387155418165714980),(1065,3514697),(1066,126035018231867610875183154),(1067,14610298737421724516418),(1068,130568490055422470280331314),(1069,129359564235807841105625138),(1070,80273342496875),(1071,92368775725188),(1072,1026940575633997924),(1074,9224412492627606724791),(1075,3449173),(1077,3514709),(1079,9150490364358582894712),(1082,3514711),(1084,11364333886018043682836),(1085,1112518865903722692),(1086,139103590424733),(1087,900800198816596040),(1089,954843394345042004),(1091,864771401797632064),(1092,1134987379439861884),(1094,1121515617717125216),(1095,9076843046387409543207),(1098,3383655),(1100,3137895),(1101,3481959),(1104,37480722203628425615786021),(1108,963850593599782998),(1109,819735405523927094),(1110,124826092412252981700476978),(1111,1035947774888738918),(1112,1008886589873487968),(1113,810728206269186100),(1114,657604719426961424),(1115,1139531116745236680),(1118,8302007728900270194847),(1119,1040449725315408017),(1122,436895897662758920),(1123,419247152002633912475140212974032112369668),(1124,11437373174605322534943),(1125,2535603292888878097688151082835997),(1127,3383679),(1128,4464598511229095051300),(1133,1117012568181407864),(1138,11363757332347545362452),(1139,75264118746180302954217619),(1147,17614238568165740802326436309092384812),(1150,869283245211238428),(1151,123709488226505),(1157,1139540462594072772),(1158,8560329705973257527462),(1167,136903627808937),(1173,616563660990074482535658275016),(1174,711649014467035166),(1184,126033763704625420093005844),(1186,1022571721747150195846537592854),(1188,1062977070844739758),(1190,113944505517494023846535175),(1192,1139529467276435661),(1193,8560329705973257527465),(1194,15237542093418975084594),(1195,12654997893409333985302),(1196,124825059259460919339827222),(1198,9335115477814028288157),(1200,123314344747336099095494722),(1202,1823994134915096582),(1204,1139536614101786781),(1206,981897982156251301),(1208,4650168178185767948605416452004964240816775205),(1209,76473007636265341965115548),(1210,846844682976048207787150352391),(1211,299617156656059775173943246868),(1213,93091568209844249846513669),(1219,1396163716932083743),(1227,74961702850856957378822289),(1233,1139538263033618577),(1241,1328620168083259436),(1245,9076798003793396162710),(1246,8302007721203017785480),(1257,963886881912594521),(1265,12618009843965538910263),(1268,70126147096801536703266948),(1269,125358553636981),(1271,8486403092793753395252),(1273,65969876167093161339265914265216925700),(1275,122407650373614628820762655),(1276,8560302678878136598664),(1277,8412616104406569263134),(1278,7932955736241568268438),(1279,8412616117600708796470),(1280,118761551200403),(1281,881489781753175892616410841156),(1282,8412670170691841892436),(1284,1116972980930379896),(1286,12618117933655130808342),(1293,32040297616812779986280454),(1301,1031443076219117701),(1308,810742502202318997),(1314,1071986468787191953),(1319,881448370657337257603008897060),(1322,4706083583113257583045430704406660),(1326,67963718160773255231715762719082823684),(1328,79791760745503449591914500),(1330,103367511432038939215175702),(1331,3416421),(1332,28413003779752411122548744),(1333,108313439240333),(1334,11363716813695129968693),(1335,1387155418501275701),(1336,3383639),(1337,103669226351078687398985736),(1338,3383607),(1339,26598655675505854201905160),(1340,292180447927025258976732430356),(1341,292180448775607012665684394006),(1342,30225580658762184805892100),(1343,131401304367238),(1344,1071984270166614182),(1345,10330568541177865568276),(1346,138553766912117),(1347,292182262275129505533653073940),(1348,84931392682915844300881942),(1349,292182262238213492791027351569),(1350,12617996333166656643094),(1351,1139540462594072724),(1352,11437512784544503603222),(1353,11437373172956055117855),(1354,287233222348656069942127812628),(1355,313089687428491125451924044312071721353238),(1356,7969952822025367494789),(1357,11363716799950764785693),(1358,1387154319325175837),(1359,1067452076055625780),(1360,1067469668241670228),(1361,16980566252),(1362,9297884160865784561694),(1363,869299742987010207),(1364,108203214782563847118823494),(1365,8006751685094735937600),(1366,103064726547790922779271190),(1367,9150310206077084893214),(1368,2531613),(1369,11400380605617169367072),(1370,123709958062281),(1371,103669669072943054303297556),(1372,36573474423088291454156820),(1373,136904701575369),(1374,2515281263158786803703399991230492),(1375,123709555335328),(1376,626455997559808350312398586006),(1377,3416405),(1378,1049444274347475008),(1379,9335097462319832473769),(1380,19275672131039408277628379748389519372),(1381,257522057164172478927826354196),(1382,972894631594926281),(1383,11363716799950899027988),(1384,8412724170455587283040),(1385,106389051204313616998465563),(1386,869296994543542434),(1387,123709555286176),(1388,13208332683068834390054),(1389,139104999710901),(1390,703226416095702789425517985804),(1391,3088693),(1392,118761685950612),(1393,107598678058756988312379428),(1394,139104999612573),(1395,1139514071697440930),(1396,3416373),(1397,16980222140),(1398,10367592619970448998420),(1399,2793781),(1400,217903139613466041255649902612),(1401,19275996696640531701773557191911440404),(1402,19275915559573569796066474858350149652),(1403,1071983718196240553),(1404,16980082797),(1405,9076843046387410395302),(1406,9150598492536249680032),(1407,1008928925903593630),(1408,93391733318650081631698956),(1409,102762974708232081482604564),(1410,67103463383179566070808718),(1411,131407076188334),(1412,1071984268623323333),(1413,9335178488075764588690),(1414,1139538263033618601),(1415,36572293687334791498874900),(1416,1396151622304153638),(1417,3121461),(1418,136904768807128),(1419,8560320698775009263749),(1420,3247009793181334372383),(1421,75564874335441879278280851),(1422,8560320698775009566884),(1423,9076816018191838306482),(1424,11363716812595618291732),(1425,1121531562716471497),(1426,3137847),(1427,15348087433927814856759),(1428,123709958062287),(1429,1139514621721690274),(1430,1139540463466348708),(1431,9334921792243591536797),(1432,9224371956382669463709),(1433,9335097462319832735908),(1434,11437512784544503603238),(1435,62871706505693199774892168),(1436,886400735498763035597200875593),(1437,1139514621251829917),(1438,257518127491198470972730671112),(1439,9335160511064878760114),(1440,102762273731957281459183645),(1441,136902084042816),(1442,8412616123095850721344),(1443,136902151159862),(1444,136903560536150),(1445,136903559659584),(1446,869299193499615293),(1447,217903744076384856869003640854),(1448,3579064713799797219359),(1449,136904768676053),(1450,11474298200596664598550),(1451,9298230997419579539660),(1452,10330573027183763193861),(1453,10367606130769331109908),(1454,12654997889560707645462),(1455,6936754982421794029701),(1456,102762421323925919114084425),(1457,92368641007625),(1458,130857723297873),(1459,9298230997419579277484),(1460,8412616116498780954676),(1461,8412616117598292582454),(1462,981897982156111924),(1463,6936818032816711508108),(1464,1540287703248609311),(1465,136902151143476),(1466,886400735498763035597402202185),(1467,10330573045877004468232),(1468,287229897655069168270947041300),(1469,1261083218116083732),(1470,9335097462319832473764),(1471,19275996696640531701773554442528407620),(1472,56496895906931820138517070394107248660),(1473,12886278241),(1474,105563586043937),(1475,123709958037705),(1476,1040437078246555702),(1477,116561118240852),(1478,16913006713),(1479,117659019255903),(1480,8080520668986331078804),(1481,9076811516241478590614),(1482,1108009767241474203),(1483,113260906021007),(1484,103370500061300551664197714),(1485,963886880570155060),(1486,11474397264393022095380),(1487,1044961022799618212),(1488,9076798002144061571207),(1489,130857454641328),(1490,113260906135695),(1491,8523404687681584226503),(1492,125356406153333),(1493,103367511432038939215151123),(1494,62870636662092569238446216),(1495,102763306749625409194074141),(1496,287228385538451353318900097044),(1497,105565935476894),(1498,1121523316177813670),(1499,125732122559049518329397256),(1500,74357239914028594649227462),(1501,9076811514592278274246),(1502,972895730301067411),(1503,74357239909522245437104278),(1504,2393611563733162676467502080507924),(1505,102762421305909871135719444),(1506,6896583826352857004366684597256212),(1507,19275996696640531701773550594036367368),(1508,103366958002694580072947734),(1509,1013428677173125280),(1510,2924825),(1511,1013428677844263072),(1512,1013430327178879136),(1513,9150454352606141546512),(1514,7231934393003637768244),(1515,139105000005820),(1516,138552693170260),(1517,8560320698771720708229),(1518,13872496542763149099063),(1519,1071982620496699568),(1520,1067447680156934276),(1521,8302021240249378193558),(1522,1040457422433992870),(1523,9150553421901131186296),(1524,1071984269764190384),(1525,255046176679795867854066466838),(1526,9076816013242291151026),(1527,11363865449525263376434),(1528,8412616116501197168692),(1529,864791189852258327),(1530,1117002666804453463),(1531,6896306493930186499715520885063689),(1532,1044961022799618249),(1533,1139516821281816738),(1534,9076870068535266418886),(1535,846786653983331405525146026057),(1536,9298185943824139460677),(1537,9298185943824139755625),(1538,10330573045877004566548),(1539,1117009263874285657),(1540,68915708450501035595899028),(1541,262468981064678267941168398340),(1542,12544240884268099248157),(1543,10367484548974702526484),(1544,27808540860936797768810504),(1545,68916630976877348584063108),(1546,117658348167263),(1547,1787965339640979460),(1548,9261373529272213880982),(1549,1139531116677685405),(1550,1396180759832092691),(1551,10330573044775949426707),(1552,2352987321590326536416250669817885),(1553,6937351642939786918200585581158422),(1554,16980082875),(1555,887303695062114436),(1556,586853704731496090487578239174),(1557,9150589481488032718968),(1558,117659958976631),(1559,981897982156210240),(1560,62870636594536924620849285),(1561,136353804632183),(1562,11437512784544503578655),(1563,118211795853513),(1564,869298093987987519),(1565,1026932878649893005),(1566,118211795820692),(1567,1121518367436087431),(1568,1040453574143418569),(1569,1139542110049312935),(1570,123709957972128),(1571,462803294968600701273900144005811613515780),(1572,299617157098853705928763686920),(1573,107598678076773038438522948),(1574,37480722217145821701881900),(1575,614088082847792698367703285896),(1576,76473634933671680831619234),(1577,1139514071965794452),(1578,1139516820744863892),(1579,881448370657337264750505599044),(1580,8560194582591139094664),(1581,16980590701),(1582,108312969494662),(1583,74357461157846294518423702),(1584,1040449725718405270),(1585,113945095817806883876028424),(1586,65893578449967793822720146),(1587,65894390187793823386845316),(1588,9076843046387410460847),(1589,981902380337037398),(1590,4219251282054889266484086431613062),(1591,7969961829224622252167),(1592,614083549412826601206813065336),(1593,9335183041156771053688),(1594,869299194304913553),(1595,8412697195593711812805),(1596,123709488275652),(1597,14094388899703167893566),(1598,14094388897502533763123),(1599,626473529124181730163929899128),(1600,8523409192380991725769),(1601,10330568541177865740320),(1602,103367511418528140333039647),(1603,262472003526792244406432153644),(1604,106115355779234),(1605,1013429776952729733),(1606,1139510222534189204),(1607,9076820523440733208726),(1608,136903627808916),(1609,139101979713693),(1610,8228216242957416915008),(1611,1932061833804546056),(1612,71939646596761015184359593),(1613,609136625549340423124380074134),(1614,126034796825896133218549828),(1615,2474746160557239841457292339200020),(1616,1860020734655774742),(1617,7969952822025031950483),(1618,8191327264457543311495),(1619,69823657410009289765077124),(1620,1062977069368484009),(1621,7674633752569565028492),(1622,9335178519965427450037),(1623,136352864411737),(1624,11437512786193771020319),(1625,1067478469435760772),(1626,124808865546388),(1627,99139259408901681300668424),(1628,11437445232199360462895),(1629,93696104915636158038458375),(1630,421967749342159459622661963987299036446724),(1631,981901280825409620),(1632,12544240884268300673029),(1633,981886983952621719),(1634,103371385356380809277882438),(1635,16980590821),(1636,16912810105),(1637,812120101569158107083049582600),(1638,1044961021591658672),(1640,4990042280206309504225034221305990),(1641,10330573045877675646984),(1642,102763085514801162939441172),(1643,1035937876733272169),(1644,1044961022799421613),(1645,15033761917),(1646,3813588059840100953666047759917634908878028804),(1647,1062977070912282788),(1648,1121526065091354820),(1649,9076770979996407218326),(1650,103366958029716727928627222),(1651,103366958029716727928528918),(1652,1121527164602982497),(1653,262470492037476332793527459884),(1654,19608344260406572436277187413438677014),(1655,8486529194685113376822),(1656,287230502265566441726428758036),(1657,19275915564526236647572706930163220500),(1658,1031443076219551945),(1659,1031448024021876937),(1660,123709488275604),(1661,1062977070509400240),(1662,102762421323925919114010644),(1663,102762421346446116274118676),(1664,1013428677844263113),(1665,1013431976379097248),(1666,591805464962424588981524570308),(1667,589329584920792349826102902918),(1668,3088695),(1669,19949268479188366558019588),(1670,136904768684247),(1671,118761551708293),(1672,1121531562716569813),(1673,887308094182588581),(1674,1071983720276615337),(1675,11437512784544503603231),(1676,1139514621720789020),(1677,436895897662758934),(1678,8560262141533687939208),(1679,1040457421293019305),(1680,74357461301979076927676551),(1681,12581201908815595192340),(1682,10330573027183763365910),(1683,1121520016569286804),(1684,10330613578824077721620),(1685,1121520017173192864),(1686,136904298971337),(1687,13872496543862660726837),(1688,3210116313280386695197),(1689,6937351642940008283642415571984406),(1690,136904768757975),(1691,74357719601440902302261449),(1692,123709958054089),(1693,15976019915982854610997),(1694,972894630990553221),(1695,1139538264443338916),(1696,8302034751047723122833),(1697,15237433991633413062711),(1698,10330573027183696257046),(1699,28413003779760659003342868),(1700,123709957603473),(1701,28413003779760659003342877),(1702,1008926177124515936),(1703,139104999710893),(1704,68009715161149554038136982),(1705,574473397570472581674774593668),(1706,1013431976445862045),(1707,1013428677843878047),(1708,299617157098853705928763686932),(1709,255046176938117856474140295190),(1710,11363577191111095369757),(1711,8523368657784919343254),(1712,1139541563179376841),(1713,139104060186781),(1714,9076770979996205965462),(1715,139104999710877),(1716,262470492037476332790507159556),(1717,881448370657337264749968695332),(1718,954875284611965093),(1719,999917878961954963),(1720,1139538264174731440),(1721,1531277205324726301),(1722,15975272215088604815391),(1723,1139538264443191472),(1724,8707908163813707849909),(1725,139104999809221),(1726,9335165015762742583428),(1727,1139541011276013700),(1728,138003005079700),(1729,10330573038178879586321),(1730,9335097462319832539309),(1731,103367511535625029246705686),(1732,1067469673342738564),(1733,9335097462319765594288),(1734,10330573013988818427912),(1736,1031441426750709908),(1737,40878466961410820634091620507504132230),(1738,16980476083),(1739,1013427028107010208),(1740,123709353959584),(1741,1013427027637182621),(1742,86871887847441),(1743,1121531562716569801),(1744,116561655693401),(1745,136353669652553),(1746,36573843362459620236214292),(1747,954848888547090453),(1748,116558701961237),(1749,2150170652891482066180241787117612),(1750,12618104422856248696854),(1751,4503229787095005882048728666259588),(1752,292182262275129505535867740180),(1753,864795044384989340),(1754,119687567288493311217205314),(1755,8744801653059497803942),(1756,959382182505652357),(1757,1396163717401862197),(1758,1540279456911474719),(1759,9076870068535266394151),(1760,963883583378350217),(1761,2150187984958800258232302042628102),(1762,10330573044777358639112),(1763,1950107018639605768),(1764,886400735498763035596462563379),(1765,15827702761149142638614),(1766,10330573028283274919955),(1767,1013428677374386321),(1768,15237433991633413005350),(1769,126034243333491482144768053),(1770,1062977070778040357),(1771,106115020161078),(1772,71335183677961894102401192),(1773,7342691439533838475398),(1774,119687567270473414545522717),(1775,113945612326644795832778807),(1776,118761685950597),(1777,10884056418588134064165),(1778,1044961022799356068),(1779,846764701413228677),(1780,8301994210404135673992),(1781,1035941177416278183),(1782,123314344738327250707513410),(1784,15384967403578830848053),(1785,1035941177416278159),(1786,11363649248705133256724),(1787,12886278265),(1788,8449424029661579591814),(1789,8302034732352870465552),(1790,1135026966690889852),(1791,864790645599371318),(1792,1013420428889497711),(1793,125909249401001),(1794,5030587291767709577276801453293589),(1795,119860593524904),(1796,819754093932625941),(1797,7261830582517546880698291272990743),(1798,846786653429897554813570326535),(1799,76473782507609977058140322),(1800,14905446628856040955950),(1801,1008905279020638229),(1802,1139538264443093156),(1803,1139536612960837796),(1804,846786653429897554816993255431),(1805,107598678058758090038738980),(1806,1026919677798555669),(1807,1062973220607885481),(1808,1071980419862626473),(1809,1040457421158785193),(1810,102266461036706),(1811,60755385385630143480086664),(1812,10330573045876870340637),(1813,6420241645857945133211),(1814,1013398437381013534),(1815,7121262956101197283358),(1816,1135007722753720384),(1817,299616552193149982701286301716),(1819,981897982156128310),(1820,1324114369768120326),(1821,123709957988512),(1822,1031432078150099068),(1824,626467785877898249197602488477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf2667c5fd11b5 0x298c1c88ae518fe 0x100c4054c7f83da 0x37be2fe8e3a9b1f) (w 0x2de271ac6d70dd5 0x38fe48d883103b6 0x2ab62838aad16c1 0x2b0c3f088751081)) (q (w 0x190a5b0c827105a 0x9da721c6b50d22 0x4ac5e44e458d86 0x10b422e884d14e2) (w 0x3624321484d8a0e 0x3926599841e9c8f 0x2d92579c72d15e5 0x10b45ba845d0d92))) (q (q (w 0x392e413831e96cb 0x54c0aa8a610b5d 0x298609587e110ea 0x9ca726cdc710ed) (w 0x3622727c0f303b6 0x362632286430066 0x1eec530882d1839 0x1ca42e58b789ca3)) (q (w 0x3956003822e9ca7 0x26bc4f78a731791 0x1cb45014e57934a 0x24141c6899e9407) (w 0x236c36b8e209cb3 0x1da435d8e2504ee 0x25e43c287890ed6 0x396e34e84fb161a)))) (q (q (q (w 0x3944024882d0635 0x1f240ed8d3114c2 0x1014292848d1016 0x4ac2b785070806) (w 0x1f260f08a8a8a4b 0x97e130825f0191 0x1d1c70c842f14e5 0x186c28088de84c3)) (q (w 0x107a405c1cb03c2 0x190c2588a618446 0x1a543c087130c82 0x109c5da89ee94e7) (w 0x29c418d85af0462 0x4ac4368863105e 0x39463ce89e493df 0x21d444d88d50df9))) (q (q (w 0x17b4365854310e6 0xcc44e646fd8866 0x397e19f80471cbb 0x14923bbc7771939) (w 0x352c72785c70bda 0x148463f891b03b6 0xc5c00187470a7a 0x32761d0872d148e)) (q (w 0x148464e8c7f1c7d 0x4ac52385070a7a 0xe4472d4c9d8e5a 0x1e4c2924e6194c6) (w 0x1cb471f8e4f0b8e 0xc5c00187470a0e 0x352c69884c30256 0x393a6a5c91b03b6))))) (q (q (q (q (w 0x246c3968d4b07fa 0x11c19d8e509a97 0x17c454588f89c7f 0x2afc49e81cb03ee) (w 0x8b457588db18fe 0x168c50e8a630722 0x189c7214a8b8a7a 0x2944216822114ae)) (q (w 0x20c46a581db0f5e 0x141c2908a8b1236 0x4ac2b78a470e8e 0x393a545ca1d14c6) (w 0x385c53a83f70de2 0x2a0c52887db0442 0x246c4188d4b03b6 0x15bc52383a11cc2))) (q (q (w 0x2a2e5458a630256 0x397c19d89e51c7e 0xcec4f24d4b808e 0x38fc3d18d4a9c7f) (w 0x1ddc4384d4b808e 0x2de42f485248eef 0x14960ed8e4f1a8e 0x267a6a5c33f1a95)) (q (w 0x26d43ce8e3f8682 0x176430a4e5f808e 0x2ab43bb8bc89cc3 0x397c4db47778c46) (w 0xb7c46f4aad9a96 0x1b2403284db0dda 0x26bc54b8e57109a 0x11c4da869b0a0e)))) (q (q (q (w 0x4ac29e85211736 0x18845bf484d934a 0x1bb457d842709b6 0x389435486d5102a) (w 0x1d2434d83831676 0x9dc3548afa952f 0x395e389876b0d53 0x1ac435e8a970f0a)) (q (w 0x2414426874912ba 0x26b45b4872d1c9e 0xce44ce869b128e 0x14845cd8047136a) (w 0x237a426c9a50a7a 0x1e3c10f82df0f92 0x372418f421f8d92 0x21dc439882f1136))) (q (q (w 0x107a3e4c7471792 0x390c12b82231ae2 0x1f244d78bd50c4e 0x2694426862b043e) (w 0x1d1c34d87710a0e 0x4ac29e85211736 0x26d419c899d0742 0x3804676421f808e)) (q (w 0x30a42ec8e25084e 0x1e143c086150706 0x16743b0870b09f6 0x155429247c98d36) (w 0x1cb431187c9120a 0x1dc44a389a1135a 0x1bf422986070256 0x16743b08749135e)))))) (q (q (q (q (q (w 0x14845cd869b043e 0x26741d087470a7a 0x11c4da8aad0672 0x33ea292c5071a96) (w 0x149435a8e4304ae 0x87c2ce87610e1a 0x2ab402389b50d36 0x1e8c4d5421f9a96)) (q (w 0x26d471f8d4b043e 0x25c210fc0471a96 0x2f2433588711586 0xff42b587310a0e) (w 0xbec31b45258c46 0x2b0c53388550a5a 0x1046e142fb8e62 0x5546d685490bda))) (q (q (w 0x18de28387dd10e2 0x4a4335c05f02a9 0x36b452e8dec8dfb 0x236a31bc5070c6e) (w 0xc9a3e4c4e709e2 0x21ac420484d8bda 0x20644108a710fc2 0x25c60958a6f1083)) (q (w 0x8c41208ad914ad 0xbfc40d81529343 0x98401f8b4e94bb 0x37d43f84261885e) (w 0x2a5e1cc839d15d2 0x36ea556c2310641 0x18bc2964ad9905e 0x298a5eac8511737)))) (q (q (q (w 0x27940238c298f3a 0x1cc42444d4b808e 0x17f427288da8913 0x7cc6e4c6190bee) (w 0x38060e888f89bdb 0x7e430f8501150e 0x17c467885d51236 0x1cfc6f6893d024a)) (q (w 0x168c07c8731008e 0x37b6290853d08a6 0x37b472fc79b148d 0x29426f6c047043e) (w 0x1f0c561885517aa 0x236c43b88710d6e 0x17642fb85fd1b5a 0xb9407c87310a0e))) (q (q (w 0xcd44e68afd0256 0x7e439f853d0a42 0x1ac43b288cb1236 0x2732465c5070e62) (w 0x1e5c1d78bd5866a 0x17c46d6887511aa 0x1d94465893d024a 0x388467d86c90e7e)) (q (w 0x1bba465c69d05ba 0x232c72f4e6389e6 0x298c6f68a1d14c6 0x232e10f8d4b008e) (w 0x35d26a5c1f30c31 0x2f045bc886d035a 0x3e439885070a56 0x15bc46541ad824a))))) (q (q (q (q (w 0x35d63ce89d49197 0x36b26f6c3391195 0xdb41bb8dbb1b56 0x218c244882f14e2) (w 0x141c5e28b4510da 0x4ac17280f90e7e 0xf042138cc49b57 0x14f457d82190cd2)) (q (w 0x371a1e0c7490d36 0x5340f3887700ca 0x1f5464387fb150e 0x36ec1b68377075a) (w 0x18ac4208b6114de 0x1cc42e885d51b56 0x53622980f90e7e 0xc8431082310781))) (q (q (w 0x218c4178a71115a 0x2a5429589df10da 0x26e45f982e5029a 0x1cc428384530f3a) (w 0x1cfc00181a70c0e 0x87c46580f90eca 0x167456b414d9bda 0x5343ce81e793aa)) (q (w 0x21d46d6414d9196 0xebc54985f1105a 0x1e744dc89290256 0x5341e0cded0e7e) (w 0xff4420414d843e 0x1cc42838a6f0912 0x4ac172874701f2 0x1fee0e981528fab)))) (q (q (q (w 0x320c643c3391371 0x24245d7886d0fc6 0x87c28381ed0f3a 0xf040a681cb1196) (w 0x206c537414d843e 0x16c213847c8783 0x16bc28083f71802 0x18ac47d852d02aa)) (q (w 0x78456187e110ea 0x29ec413882d16c2 0x273c09583a11b76 0x1cc4283873f0672) (w 0x232c07c8a0b0d36 0x5360a689e7043e 0x25c2600c16d0339 0x2b624b8c0f90e62))) (q (q (w 0x14b4139886d079a 0x1cc428383fd0faa 0xe7c53d4cc581f2 0x1a6c5b2439f83a6) (w 0x394c3048bc096cb 0x1d1c2e580f90256 0x37b43ce89b913b6 0x53410f87310a0e)) (q (w 0x36ae19c89ce8c13 0x100c26185db152d 0x1ebc6a38a7b0fba 0x1d1c0958c8304e6) (w 0x282c3988ded139e 0x279c0f2821f01f2 0x2a5e0a686091492 0xdbc1b4839d11ed))))))) (q (q (q (q (q (q (w 0x29ec5bc84c30bb6 0x4ac3d78d4712e2 0x2a5c19c89cf0e8e 0x282c4f380f903ca) (w 0x141c0a686091492 0x536465821f0e62 0x8622edc8031b69 0x13ac36d42198e92)) (q (w 0x200e2ec8ce48c13 0x53646583410299 0x232e21a84331ad1 0x14aa0a6c56f0299) (w 0x2b0c6ae852d1b1e 0x101a47bc73115d2 0x14b42958549004a 0x2b0c43a8d5d060a))) (q (q (w 0xc7c413882d15d2 0x101e17287310a0e 0x5524abc95714c9 0x4a43ee88711c1a) (w 0xe8447b8e4a952f 0xb9428385ed0bd2 0x8d421a8b4e91ef 0x17a41d0840699cb)) (q (w 0x1c4c72144078e8e 0xb145734d8f998e 0x2cec712878c858b 0x38940ca4db58706) (w 0x1a4435a8db5042e 0x35de16e8d76832b 0x1a7446d8e4115d5 0x372457e85a30bee)))) (q (q (q (w 0x36d60f689791bde 0x291c0a6853d0a42 0x17c46d84dc7808e 0x17bc55e4db18e7e) (w 0x36c449e45eb8bd6 0x87c07c8dc70bdf 0xb041e94dc7808e 0x37d4536839b1026)) (q (w 0x1f743f08ae91072 0x76c1b880f90e62 0x56403086ae8583 0x123440782c102a6) (w 0x3e4398850700fe 0x17a42f681db06e2 0x23e40f889969b93 0x14f429085d91b92))) (q (q (w 0xcb26e4c91b140e 0xef46f6c7510482 0x1a746b08b0d0db6 0x1e246ca85a31b66) (w 0x236c27a86bb0c3e 0x25e457e8def0bee 0x1ed2706c53d0a42 0x3e41fe8df100ca)) (q (w 0x2d62720c1db06e2 0x203c35782c100c2 0x76c1b8807f091a 0x1fe283873101f2) (w 0x7243878b970659 0xe5417883570b7e 0xb061de87690f0a 0x36541648ded0db5))))) (q (q (q (q (w 0x1a7435d8d611ae2 0x236c2fb82c08d5f 0x1a7458683bd0d5e 0xf4a160c97909f6) (w 0x37d40c780b90736 0x1f8c3e187f302b2 0x3f443687b91076 0xdc407c87310a56)) (q (w 0x12f403f40b983b6 0x287405c85c70582 0x38340f888f91c82 0x2a1c08c811f0252) (w 0xbe4283873f1b92 0xf2c07c8a07029a 0x246c0ed821f148e 0x11c2f780471b8e))) (q (q (w 0x9da07ec21f01f2 0x1c6c17882c195f6 0x1abe3a883bd065a 0x11c4e687a301f9) (w 0x13ac27a896c81fb 0x363c4b9883d0ed2 0xf2c17c8d61998e 0x371c523814d14a2)) (q (w 0x1e8c023821f01fa 0x169c2618abc81fb 0x236c13987af16f2 0x23e427884e703c2) (w 0x35544cb861b0b46 0x141c29e85210bb2 0x6040958a070ee2 0x29ba6e3ca4703da)))) (q (q (q (w 0x255c1e688770f86 0x1d1c07c8d471b5a 0x320a1e6c12b05ca 0xb940ed8d5d1036) (w 0x3e43988dc69bdb 0x4ac3a3839f127a 0x371e6f6891b079a 0x2ba4409836f14dd)) (q (w 0x1f744b08399073a 0xdbe2ef8a7b16f2 0x371c1ccc1e51a52 0x3f43a3812b079a) (w 0x281c0a687310a0e 0x3f610f80f9008e 0x11c07e833513c9 0x177e3b48d66873b))) (q (q (w 0x33ac409c37514dd 0x1f7425384c315d2 0x9cc3d78a7b16f2 0x177c48d81d91906) (w 0x13c427388db0b4e 0x265c30d85a311f2 0x141c29e85210c32 0x4ac07c8a070e62)) (q (w 0x129e52381f30bb2 0x9ca2d3c3971699 0x7e42f589971c02 0x281c29e85210302) (w 0x20422f5c5d9148e 0xe9c1d58ae91026 0x174c53d87dd13ee 0x17ac48d81cd1a8a)))))) (q (q (q (q (q (w 0x1cc4253893d035a 0x4ac07c8a070ee2 0xdee13e837a835b 0x214414f8187069a) (w 0x20bc3e1832114de 0x36b45e0895710ee 0xb9409581ad1a8e 0x14f41ce89cd1866)) (q (w 0x3e40a687710e62 0x11c07e89e5043e 0x17340ee8b78830f 0xe5c5e983e2873b) (w 0x351c4ab81cb03c6 0xe7448d838d0bc2 0x273461982e50256 0x3f44f28187066a))) (q (q (w 0x11c283853d01f2 0x61e0a6821f0e62 0x4ac1cec8f7080d 0xeae2718462874f) (w 0x31420b2c1650369 0x101e40a81b59676 0x1e12253c0f9043d 0xce44e445eb8ed2)) (q (w 0x1940e58dfa9027 0x2daa47bc15502a6 0x2b0c29683f710f2 0x35224b0c73115d2) (w 0x27de470899783e2 0x1504193846100ca 0x213c54b88f7023e 0x271449389610fba)))) (q (q (q (w 0x61c28383390006 0x1764253873f029a 0x114c2f485ed0be2 0xce400148f7843e) (w 0x87c1d388f6969b 0x2d34253873f0ee2 0x314247bc14d030e 0x2f4e4a5848906ce)) (q (w 0x33742e981670319 0x21b43f98bd305ce 0x109c39883f90a5a 0x1f9c1b885430852) (w 0x76c0ac8063000a 0x299408f8a970fba 0x114c1e6896110e2 0x1e456442e78a0e))) (q (q (w 0x32c17385c708aa 0x23840f882df0a02 0x76c0ac805b00ca 0x20540da890706e2) (w 0x1f744388543084e 0x27144a5892712c2 0x1a6c40983390e92 0x114c5a687310a0e)) (q (w 0xce44b041b5879a 0x6d4216854310e2 0x114c47b83cd1b62 0x61c0a6821f0a0e) (w 0x3982173c4a70e7e 0x35c4212445589f6 0x11e412c825d1c86 0x96627d89bd0d5a))))) (q (q (q (q (w 0x1d244e28d9f137d 0x204e34d88130672 0x1bb222ac59d08a9 0xfdc2418d0504ba) (w 0x150c4388ac30a5a 0x1c3412c842708aa 0x1a6c27d859d0ec2 0x204c32589c5137e)) (q (w 0x1cc4283853d0a42 0xf3222ac3390e7e 0x87c1738455074e 0x2d34253873f0ee2) (w 0x5363d1814d030e 0x21c43b18a671405 0x1d0c2838bc90a4a 0x280a173c62307fa))) (q (q (w 0xbee53382fb0ec6 0x1ee444b88051c15 0x85417d811f0252 0x33cc1fe862305ce) (w 0x1d0c07c87310a0e 0x4943fd43a7885a 0x225c3588b64894f 0x14c41814525909e)) (q (w 0x1cc428383988ff7 0x3e418b80030e8e 0xbea1ccc12b079a 0x176a17dc62307fa) (w 0x11742b88e0b09be 0xbec4278871112e 0x176e1048e428ae3 0xff417d852515e5)))) (q (q (q (w 0xbee3a385070c46 0x17846a3860d1781 0x1d1c07c87310a4b 0x151c69d88769027) (w 0x149247bc7470a0e 0xd045f989b90e8e 0x149607c87310672 0x29d453882eb0c6d)) (q (w 0x20645748403080a 0x1cc42838a6f0912 0x17a4172874701f2 0xd9c1e08a8285d7) (w 0x176430c87850396 0x16743b0870b11ee 0x2e0231bc0f90d3e 0x214456187130422))) (q (q (w 0x2b1442088710f0a 0x141c17d8bc913ba 0xd9c3a380f90e62 0x2fcc31b89d50faa) (w 0x274429289db0eae 0x87c1a083391372 0xeb46f1823885f7 0x36ec19088510752)) (q (w 0x984436882f0f86 0x141c31583fd178a 0x1f54172874701f2 0x107a483c9d113aa) (w 0xf945998219000e 0x214419082110462 0x21045b086270433 0x277c344890713ba)))))))) (q (q (q (q (q (q (q (w 0x14f4290863705f6 0x14944ed80f90e62 0xb943a38bf313a2 0x87c1a083391372) (w 0x14965ae854685f7 0x1fea483c13519c9 0x131430d47fb8e62 0xd9c1844a03899a)) (q (w 0x18363068cf0958b 0x1cc42f0812b1a8e 0x18bc4c84b3381f2 0x1f0c56188510a5a) (w 0x21dc438887510b6 0xb9447b8a650ec6 0x3e439885070256 0x2d7616a83e28c5f))) (q (q (w 0x178439f860d150d 0x2602306c0f90e62 0x2d9619b8b3305f6 0x2d945c0c33d12fd) (w 0x84c4d94b6585f6 0x21441d483ad0472 0x20bc3e18dbb0642 0xff4296826110da)) (q (w 0x3e4398873f0a0e 0x2142130c2e50256 0x210431386b51baa 0x262413089911367) (w 0x263c4c0859d0256 0x1cc439f86810ec2 0x986001864b01f2 0x367a5e0ce4d14c9)))) (q (q (q (w 0xcdc1304bd38d0e 0x320e7268bc884c3 0x17642f88d4b1245 0x16743b086930c5e) (w 0xe5c5ae462f8e7e 0x72c6dd88dd0ed6 0xd9c5b080650f0a 0x1f541738c830f5e)) (q (w 0x4ac3178989085a 0x264c4a1898f1302 0x1cc439f85070006 0xc9a130c26101f2) (w 0xcdc130432787ce 0xac61588afa84c3 0xbec5b282611701 0x18be599898084c3))) (q (q (w 0x188c173853105d5 0x25c2175c12b11ee 0x26044c982eb0a62 0x1d24385873f05f6) (w 0x986130874d0006 0xbae2f883af12ad 0x98617d82611701 0x367a3eac3371301)) (q (w 0x9844c14b5d8d26 0xff4579426185f6 0x1d0c59c42fb949a 0x27841a0899495e7) (w 0x111a130c2611673 0x1b4c08b44478e62 0xcdc1a0862e96cb 0x18be1a0833d12fe))))) (q (q (q (q (w 0x260a5c0c5eb185d 0x2fcc3064cdd8c5e 0x18363178cdd0672 0x2b0c42886310a59) (w 0x299443b88710f86 0x3e439885070256 0x321e643898294cb 0x267a163c075058d)) (q (w 0x18bc3068cdd9686 0x55422b85ae8c1b 0x21b443187e314e2 0x26241fe852d0c5f) (w 0x263c4c0859d0256 0x3396396850701f2 0x26044c8812b1365 0x1cc407c8ce51326))) (q (q (w 0xd0419e876112fe 0x19bc30683370006 0x26224d9c73f04c2 0x3396339898f0b3a) (w 0x21c43b1864d088d 0x21045e487fb0642 0xb94095898916c2 0x26042ce873101f2)) (q (w 0x26cc672898f12fe 0xcf43b085070e7e 0x183419b80030682 0x5524d9c2610cde) (w 0x18bc5e24ce59036 0x267c4dc8bf301f2 0x18ac4c1833f0672 0x862317c9d50a0e)))) (q (q (q (w 0x14f42908b611082 0xb9407c87310c4e 0x267c4dc8bf30e8e 0x27444c1833f0672) (w 0x276c2ce862f13ba 0x984306866f0ec2 0x2b144b842199366 0xcfc19c899f1372)) (q (w 0x8644ef87431306 0x276c2ce862f13ba 0x18343b089b313a2 0x2a9a10cc2610cde) (w 0xd044c9460d8d7a 0x26ce10c862f8e92 0x34ac562c1f31245 0x2ccc2ec85f1131e))) (q (q (w 0x26044bf898914ca 0x1d34399833d0682 0x86413089b30ce6 0x19342238b269367) (w 0x36ec19087950c9e 0x3e417288f716c2 0x26044bf812b0e62 0x1c2c283833d0682)) (q (w 0x18bc3a680030e66 0x18be10c82611366 0x267c31b881313b5 0x19cc4ea8983067e) (w 0x4ac3a489df04c2 0x8643a6862f1372 0xb9442087fa84c3 0xcfc4cf873101f2)))))) (q (q (q (q (q (w 0x1ccc38582611306 0x18bc4dc812b0006 0x16ba10cc2190e9a 0x209c43883210c9e) (w 0x1d0c28382e5088e 0x2ce410c42618256 0x18be36986ec8433 0xa2a175c13305d5)) (q (w 0xd4689841f0716 0x1ad433c86410c86 0xb9417540358c4e 0x104c11386448c6f) (w 0x1e56145841e8c9b 0xcec4cc47fb844e 0x21065fd83e29027 0x18da162c2c507c5))) (q (q (w 0x1af467d48f78e72 0x26ce49b8a3f154e 0x102c4b684e90ddd 0x190c32087691912) (w 0x1bb427d898e92db 0x322436a879f0cde 0x85c389896c964f 0x1fea4b6c6b517ae)) (q (w 0xd43218641070e 0x335c4c886270d6a 0x1e5432040358cde 0x189c72186b50446) (w 0x104c11183e48f2b 0x250c4b6899087cb 0x25b449b44139312 0x362c4c747fb925e)))) (q (q (q (w 0x6b2599c9891322 0x6b639f8a5b0bc2 0x255c0e583970589 0x4ac17281ad1a8e) (w 0x3e44bc8335139a 0x266410c8b398e7e 0x204c4da4cf38432 0x33ce10c8cf31a27)) (q (w 0x27340d68a6512e1 0x296c0c38a07066a 0x26d439f8999030f 0x8646798367070e) (w 0x25b6347896c835b 0x61a403c4fb100d 0x8641c389b506ce 0x26fc4b689c6830f))) (q (q (w 0x25b451f4cf39296 0x2a9c0284d299426 0x1dac2dc836480a3 0x10ec1718c891c0e) (w 0x52c23e830b07c6 0x1af435d83f70c62 0x2b0c3c48afd0a5a 0x21c40e5805b0f86)) (q (w 0x28345438bc110ee 0x1c94283853d0a42 0x264c27d80f90cde 0x11c53289810ce2) (w 0x1aec70342e38e72 0x5cc3c48def1a77 0x32243b582f106ca 0x248c0f983b907c6))))) (q (q (q (q (w 0x29944c082e3024a 0x1ce44c48413131e 0x3882171c0470cde 0x18c44e2830b18fa) (w 0xf8c2968335072e 0x72c3e18ac311aa 0x2a1c43b887110ea 0x3e43928507141a)) (q (w 0x1ce40238a6505ba 0x13ec5868aa698fb 0x38bc4e2892707c6 0x49419a8d4b85ba) (w 0x11c532866f18fa 0xcd44ff4c7d8e72 0x1ce43158a6518fa 0x72c1f14c7d808e))) (q (q (w 0x33cc47b8d471366 0x11c337896d066a 0x285247bc2dd01f2 0x31f447b8a170f2a) (w 0x26ce023866f0a42 0x5c006801310fd 0x23dc1848a1490ff 0x11c17189b30ce2)) (q (w 0xf8c1ae819e85c7 0xd76072855503f2 0xf8c1cb809912ad 0x23541ae8d470396) (w 0x1b54506827710ea 0x19c44ce89af0256 0x26b458683350d92 0xb744b684fb1c42)))) (q (q (q (w 0xb8c4bf89a51356 0x11c33787390f3e 0x7e46048c8c8133 0x263c07280f31206) (w 0x10ec3b48d3a85c7 0xfdc6278adb0f12 0x2b0c5bb852d00b6 0x283443b88710fc6)) (q (w 0x141c29e85210256 0x264c1718dd70e4a 0x2624209896d0ce2 0x2643cf80470cde) (w 0x2f0204cc0990676 0x251c4a580f90256 0x98c19d833500b6 0x824105894305ba))) (q (q (w 0x11c33787390132 0xb8e33889928133 0x29ba1aec1cb1871 0x3812044c8510112) (w 0x18b442a441381f2 0x1e2c6dd8b0f104e 0xb9409587390f26 0x18b639280470a0e)) (q (w 0x26ac46ac1f315f9 0x17c4290862d124a 0x2642ec85e10826 0x7cc30d48f78a7a) (w 0x26244c7892309f6 0x17842f885d912af 0xcd46a589be9367 0x11c33788f71366))))))) (q (q (q (q (q (q (w 0x23de04c85e10be2 0x1fee69488d50ff5 0x17c42ec833b12ad 0x14843fd88f70bc2) (w 0x1764023866f0a7a 0x1fee04c85e10be2 0x26c246ac7fd0111 0xcd44a548f7888e)) (q (w 0x25aa4d9c62d12af 0x104c4d98b778bb6 0x17842ec853d128e 0x250c19d8413841e) (w 0x8640d680990ff6 0x262459389928133 0x1b5471047fb8ce2 0x26944d789ab1367))) (q (q (w 0x1ce4532879f164f 0x2722604c0470ce2 0x30e64ff89c51366 0xcd43388c090f3e) (w 0x2c9a604c0470c56 0x19c43158c390c5a 0xcd460485e1008e 0x155402387fb15aa)) (q (w 0x1e7c6448b328ff7 0x26aa593c0470cde 0x26944d68b33900e 0x1e7c43b87c314de) (w 0x271a604c12b141a 0x201c4e24c4f866a 0x1e7c63ec335137e 0x26b2604cc09189e)))) (q (q (q (w 0xc5c0018a4d12e2 0x29044038a16991b 0x25c4352826099e7 0xc5c00180470e72) (w 0x98459989a484c3 0x1ad437386d519e6 0x19bc39c878b191a 0x313a130c5e1008e)) (q (w 0x30242f0826118fa 0x2fec3fd8b2715aa 0xe1c1c6837f06ce 0x1ce4532895684c3) (w 0x251c2098b77008e 0xe1c130820f1286 0x1f8443580d284c3 0x208453a8a7112aa))) (q (q (w 0x141c1728a6f1032 0x262069c7250e72 0x26610c81ad04c2 0x1cfc10c81871671) (w 0x61e10c89b51332 0x2f0422d84571571 0x2152130c12b008e 0x36ec4138b610d4a)) (q (w 0xb9413087930f16 0x1c9439f850701f2 0xc09580470cee 0x1b545fd4261862e) (w 0x1fee3ca84138dce 0x2fc44d78a9f05ba 0x25563378771128e 0x271c4e486b50ff5))))) (q (q (q (q (w 0x19bc290833505ba 0x392471e47fb808e 0x2c104820f12d6 0x19d43fd49578ee2) (w 0x19dc337803512ae 0x9842908453008e 0x19dc33a803512aa 0x114c2908187008e)) (q (w 0x85c64441878132 0x148419d803484c3 0x6b4023867708a6 0x34a04cc099030e) (w 0x34e07c83170006 0x11c39c862d14c9 0x10ec5c0418781f2 0x19bc4a78aeb18a2))) (q (q (w 0x1d4410c89e5008e 0x11c33889df0132 0x2644f281871372 0x10ec5b241878432) (w 0x27540c3899e835b 0x201c4ed41878132 0x277410b8e250f3e 0x27544c1894f030e)) (q (w 0x61e04c821913ca 0x19d44ee879513bd 0x14840c384530cee 0x279402389830cde) (w 0xbfa0c3c0990432 0x21c43e189410c62 0x1abc494443b90ee 0x18b64a78119024a)))) (q (q (q (w 0xd5c35d85bf185d 0x1c4c38c82770f02 0x109c2ec8953102a 0x10ec3168549141a) (w 0x1e7c4ed84fb161a 0x26e45c48751035a 0x19c44ef80f901a6 0x19bc39c894f0a0e)) (q (w 0x27940238983133e 0x27540c383670432 0xb7c37741878132 0x18b608c81c8835b) (w 0x1e56712876b198d 0x253c3cf89db100e 0x277410c809913ca 0x2644c189d5030e))) (q (q (w 0x12c44ae8972830f 0x390c3208223083e 0x27744ef86b50c4e 0x253c22986770cea) (w 0x14840c389830cde 0x86404c89e5008e 0x1fee274862e830f 0x13cc4aac6bb0ddd)) (q (w 0x1dac71287fb185e 0x277c3c2894f0ed2 0x275433789830ce2 0x8644f280470cee) (w 0x38840b449578132 0x255c59586d50592 0x27544c18187129e 0x11c33889df0cee)))))) (q (q (q (q (q (w 0x5a604c821913ca 0x1bbc62184711c4d 0x19d416489d50dce 0x2f5c4ef8b2b0702) (w 0x385c32187130c4e 0x277435a89830442 0x11c337894f02d2 0x61c10c809913ca)) (q (w 0x1b4c24d82768133 0x1da43b586250daa 0x5a635d86bd0e26 0x1e240c3c6bd04ed) (w 0x1e14389876b18d2 0xe063418a1c8433 0xb3c5d644718d02 0x1abc09f844a92af))) (q (q (w 0x7b41228def022e 0x1b4c69b413f9676 0x25ce0ed891492e3 0xd0a506c7a30131) (w 0xf2c2ce87610e9a 0x263a532c6990132 0x26245328ab9941a 0x167c3b04a659332)) (q (w 0x109c5bf4b278e9a 0x9da599c4db0d62 0x1c4c3b58b3998d2 0xe4c36a813e96cb) (w 0x4a4426413f9676 0x1cfc28385490a86 0xa2c6b6439387f2 0x2f5c38986410c86)))) (q (q (q (w 0x15c21fcc68d0d6a 0x1d0c21682e70c46 0x2c9c33786811326 0x141c29e85210c0e) (w 0xff44c2899508a6 0xa743cb42e7862e 0x35241cd85d907a6 0x23743dc88c703e2)) (q (w 0x76c38082e9042a 0x240c24482ff1c82 0x14f410c813f06ce 0x26144a1899508a6) (w 0x37d443188cf1076 0x1cfc54b89230f86 0x26443687e3094e 0x1cc407c852d1586))) (q (q (w 0xe9a09fc50707fa 0x1a0409f429d8ce6 0xb9c4c7829d1326 0x4fe4c283170e9a) (w 0x26409f8cc51301 0x4fe4c2899512fe 0x299409f84a11321 0xa7633c8cde827f)) (q (w 0x2f4a09fc13f1331 0x17dc70342e78e92 0x7b46aa8bcb157e 0xe9e2fe86148737) (w 0x1dac722448989ce 0x20ee36087808ae3 0x21363c087131bb1 0x299630c8bcb0ca1))))) (q (q (q (q (w 0x2cec3c285710f11 0x2a5e3a18bfe8ae3 0x2df21aac3550729 0x3572144c6c30512) (w 0x16ec28f4b2785ca 0x21941b280e181c2 0xbc61345bb85e2 0x2df62c88c8096ef)) (q (w 0x2f725c0c58b1bc1 0x1d1c0974bad8e4e 0x185e0f68616825f 0x176a31ec7410c79) (w 0x1c9c56745db841e 0x2f063a88c68959f 0x302a4b8c68312e1 0x14346424bd387d6))) (q (q (w 0x25ee397897a97bb 0x20fa5bac74316e9 0x1cc4536483f87ce 0x24ae2c7892a94db) (w 0x278a5ffc74f1935 0x1d1c70c49e38ae6 0x5a634081689813 0x351a355c5830d55)) (q (w 0x1d1c6ef4c0b8ade 0x310e1f48dc2984f 0x2af2627c5811ba5 0xfa446543e787ce) (w 0xe7e091839e9197 0x18da175c74705d5 0x201c2d946378e7e 0x2af63a18cec8b67)))) (q (q (q (w 0xa62543c56f150d 0x1cb457a42998466 0x25d63a3897495eb 0x9ca634c0f11c65) (w 0x15dc64142738ade 0x14963a3852498fb 0x26a623c72d188d 0x1a14203409b839e)) (q (w 0x96e4b4825a839f 0xa62203c67316e9 0x15e463442998e8a 0x2dd639a8d2e92d3) (w 0x2f0a12cc69d04b1 0x17646054bc387fa 0x31a630f86150396 0x320635a8d7917ad))) (q (q (w 0x6fa641c5f70c29 0x34c47078c81084e 0x240c385870d03b6 0x167427d839b0ec2) (w 0xccc4c087a3131e 0x248c4a185210d32 0x4fc4c480991b62 0xfe4187829c8737)) (q (w 0xccc4c04c818d6a 0x8b46f78e06990b 0x393c0e589031926 0x2641fe872d04e6) (w 0x32346408990991b 0x2642908db11246 0x2ae655c8c8508a6 0x2f0c3c486b51321))))))))) (q (q (q (q (q (q (q (q (w 0x21c44818ac30722 0x141c3d785af03b6 0x264c2168099190a 0xe6e09f839b1572) (w 0x1e143c4876b030d 0x1bb255ccb3b030f 0x38da640c4e90dae 0x32163c28aeb0ed2)) (q (w 0xce44ce8a0d08a9 0x1a9442c44558736 0x36ec1ce882f0d4e 0x141c1728731079a) (w 0xc5c00183a10e7e 0x32821cec12b0f46 0x2a0c3d787db0c9e 0x87c4d78a650396))) (q (q (w 0x269449282e70b3a 0x36c41ce89ab1362 0xe843b8812b0f46 0xcfc1cd84550132) (w 0x1a9417d43cd8736 0x53217dc14d0d42 0x14bc2d784570946 0x75c431886914e2)) (q (w 0x141c1fe872d1786 0x1940ac41d78256 0x27dc350c1e108ab 0x167c30381b50bb2) (w 0x272449387490ec2 0x148419c8db1133a 0x19cc39f84530a7a 0x21b43f18099029a)))) (q (q (q (w 0x1bba0a6c5071786 0x6b20daca730592 0x1a8447081ad8a02 0x114c4b086b50fba) (w 0x26744e38a0d138a 0x53404c85070672 0x53419c89ca829b 0x19bc34a82fa829b)) (q (w 0x25746b042fb8a0e 0x1bc42964961928e 0x31f443b845b105e 0x27de09585071792) (w 0x26b43b88a9f12c1 0x26ac4f789f7135e 0x8ac4d8821f135a 0x5341ce81d70742))) (q (q (w 0x114c1e585070ee2 0xe6c1e6809905f6 0x5362b7839b067e 0x291c0ebc56f1419) (w 0x372452842fb829a 0x19c0ed8a8707ca 0x36d4357891b0232 0x148439f8db1127a)) (q (w 0x13ec58689790a7a 0x273412080fd0cde 0x15bc52d80991b8e 0x19e0a682fb0c0e) (w 0x23e405c85c700fd 0x4a42198e0d03e2 0x2a1c2a18119023e 0x281c2838dc90876))))) (q (q (q (q (w 0x371c4e680fd0796 0x195452b860714b6 0x36d448d837103b6 0x14f409f8db1127a) (w 0x26d42b780990a42 0x3584528407f829a 0x36c449e8db500fe 0x2641e5853d0a42)) (q (w 0x5342b7813f05f6 0x26d42b7813f00ce 0x1c5c1964067829a 0x17dc667407f8e16) (w 0x4a63d18a468173 0x464357439b8132 0x14044d181db150e 0x36d447c891b1b92))) (q (q (w 0x295c3f182410d42 0x14845e1867310da 0x19bc4bc85070a7a 0x296c2b7809901fa) (w 0x358207ec14d0e7e 0xbec07e8a511b6a 0x26d41e5853d0a42 0x28742b78099027e)) (q (w 0x371a033c14d00ce 0x2640a68a5b0732 0x19c2f740fd8ade 0x3f44e6856f0132) (w 0x4a2033c14d136a 0x31fa07ec099029a 0x5344cc41298ee2 0xbec198806685f7)))) (q (q (q (w 0x246a17dc14d139a 0x74c0ed893d0252 0x9dc3898d848253 0xabc595821717ae) (w 0x4a460542178dca 0x291c03385210a7a 0x53417d80990f46 0x296c3b88c9c8733)) (q (w 0x36c449e845300ce 0x53417d80990f46 0x1a3c35a8216873b 0x19c4bc84fb100e) (w 0x294404c87a3148e 0x9ca10bc14d073a 0x29c43788c1d0726 0x17a454187db14ea))) (q (q (w 0x14f41cc81290256 0x19c5038a5b0a42 0x26417d83a10e7e 0x3f40a68217143a) (w 0x3f60ed815280cf 0x19a094c7c50fb5 0x3cc48140678ade 0x75e0eb898e829b)) (q (w 0x314c3b5828d02fd 0x2b941c8822d0f12 0x75c03380e5029a 0x7b430d417f827e) (w 0x85e276861a83af 0x4fc03383250299 0x186a09fc56f02fe 0xb1a0bfc1ed0172)))))) (q (q (q (q (q (w 0x1e8c709427389fe 0x26ba146c09900ce 0x26c410f8673057e 0x1c21242c7827e) (w 0x133471084511a0a 0x96435d8e250c2a 0xbee337852109f6 0xe0c17d862b153d)) (q (w 0x1c2c38687850f02 0x14f4173859d0ec2 0x19bc4a385550ee2 0x19c07c89b1043e) (w 0x360a17dc28d027e 0x202c46f83258fc6 0x16bc308850110ee 0x205436a84270dda))) (q (q (w 0x26bc55c82c90ebe 0x141c70e82c70ce6 0x4ac04c89470aaa 0x87c33783391c12) (w 0x2694146813f1362 0xa3603380f905f6 0x14843b88a9f0369 0x15544a385710c56)) (q (w 0x87c33782fb051a 0x19c09f80f91362 0x6d609f833f0ade 0x3e4033421f8736) (w 0xa3635d895c80cf 0x19e0da80671369 0x1dc41988a8b1399 0x2640da8a5b027e)))) (q (q (q (w 0x15bc033821f0c0e 0x4fe171899080cf 0x19c2b687a10131 0x26633b899080cf) (w 0x12c420f41b59312 0x17dc30c421f88ce 0xb8e1e88152858f 0x26ba17dc1730b7d)) (q (w 0x29021c9c9ad0ce2 0x1eac4d5439995a2 0x2cac61282768737 0x25ac338896e873b) (w 0x19dc3388a16879b 0x285433a8a4a87a3 0x1c4c3c243d187a2 0x129c0928a8887cb))) (q (q (w 0x119e033898a8877 0x47c253ca8902a5 0x152c0a9411f8a1e 0xbfc10a88c68a97) (w 0x288a2f4c72f1bea 0x1e02173ca2d05ce 0x41450045ef8ed2 0xac61f282b08e2f)) (q (w 0x1bb23e2c7cf1009 0xc429d480b8daa 0x1862018c41b162e 0x2abc49e8bcb0172) (w 0xb341f14961948e 0x71a4b7c38d1572 0x2c724d1c5fd0152 0x14d233ec6270cfa))))) (q (q (q (q (w 0x5a43c249ad821e 0x1da456688da82d3 0x13ac63949b18e2a 0xb4c58687811ae2) (w 0x1d4410c86af051e 0x1abe19c89790482 0x27be12087511b25 0x1f224fbc02f1b01)) (q (w 0x1cc68784830a2a 0x88c58b47c98822 0x17dc57e4a018c4e 0xfd41f88952941b) (w 0xb7c280880a92a7 0x38442f4480b9572 0xdac1ba88108bd3 0x25ec2008ae294cb))) (q (q (w 0x12c42104a73842a 0x1aec4248acc950f 0x2a2628780ec9093 0x2092545c1051165) (w 0xeb45444825820a 0x29c46a189590a8e 0x4ac18b80030e8e 0xaf471581c49513)) (q (w 0x18f2263c4c9098e 0x2a7e09587db14ea 0x2b463a486871645 0x1b741318dc1022d) (w 0x1a1430d8e3b0dc6 0x3096716890895c7 0x38ec5718e550895 0x314e342861b1b6e)))) (q (q (q (w 0x14e25fac57917e9 0x31f638a876918ee 0x2a0263fc1f71a91 0xfba540cd950dbe) (w 0x105424d8013002e 0xfcc29c44158836 0x4c0068c77002e 0x10bc534441b8936)) (q (w 0x14545984c8d80be 0xb1264ec7691937 0x117c487895b071a 0xb1629c859707ee) (w 0x136c16283511221 0x22c2162c61b0c32 0x14e441285a50822 0x288c49a838d0a6a))) (q (q (w 0x72c2ec82c5122a 0x14140ab89e30a8a 0xe44a6803f0092 0xc033853d01da) (w 0x29c43f18579062e 0x261c46088531172 0xb94095873f0642 0x20bc6dd83ad072e)) (q (w 0x1244f140399186 0x4ac53889591512 0x1242a242c58bc2 0x29c409589591512) (w 0x1084003832286a3 0x1ad43768cb5098a 0x8fc1648afb0d76 0x1a043a4895d039e))))))) (q (q (q (q (q (q (w 0x2ae436a82bf0b36 0x1bb42628c7c8647 0xe34166878518a2 0xc8c1a184a103fe) (w 0x24544b38ab90daa 0x166c2cc86810e92 0x5a46b1445f857e 0x7846c14169871a)) (q (w 0x20b447587e1104b 0x275c1a1863d1016 0xac2405c95f062e 0x2ae4405838d03f2) (w 0x257c51182e7141e 0xeec4b742b19222 0x4c44f9480b9572 0x132400941318f66))) (q (q (w 0x13d4703494d8962 0x261e30f8abf116e 0x1e243b586bd00a1 0x108429940518f0a) (w 0x3286028893c98fb 0x14ca07dc0fb12f5 0x141429a4cc58a2a 0x2a72667c54701ca)) (q (w 0x38a421d87dd15d2 0x206c5674cdf81e2 0x333c0a94ced82a6 0x350c41687db10ea) (w 0xebc09981d51b76 0x1cfc2b9893d199f 0x361c1814cf38bc2 0x1f743ed8ae914e2)))) (q (q (q (w 0x4ac0ee80f102a6 0xe3448d8d0585ca 0x34a62f0873f06ce 0x1ec270809f0179) (w 0x32f43f887cf00c2 0x8d4219850d14ca 0x1f442a28547075a 0x29d45388d4312b2)) (q (w 0x47c0a987db0fbe 0x3414078837506d6 0x7ac0f7891b11f2 0x178452d8a070396) (w 0x14409581a705ca 0x33cc694807b92f2 0x27e52b873f0ae6 0x151c54686f50605))) (q (q (w 0x1f743ed8ae914e2 0x10ce19a8998817b 0x273205ec0bd02a5 0x27e04f84e18866) (w 0x1f3e19a8d051399 0xd9c1c6891b1332 0x1fc62f0873f0fa3 0x24f45ea85e1199d)) (q (w 0x286a667c9990e7e 0x350c4ac8001075a 0xdac0a987db058a 0x1f3c07881dd06ea) (w 0x4ac32585e114b6 0x142000c335139a 0x44cc47cf83d6 0x1fc466787cf1236))))) (q (q (q (q (w 0x1cfc2b98979013e 0x1fc607880bc813f 0x1e7c04f4ccf824a 0x1e7c3d189e4813f) (w 0x20b204fc09f19e7 0x4cc6dd8d299b96 0x4cc5aa8a929a63 0x1fc448d4a93875e)) (q (w 0x7540928367071a 0x320463947f1927a 0x246c0ff8ab90f0a 0xcd44e683af1a62) (w 0xb742d2869d0fe2 0x25e4303853d1332 0x1fc639f893d0bc2 0x452b807b17a9))) (q (q (w 0x1f443e7891b1332 0x1e7c4bc85e10fe2 0x604f85730e7e 0xb940998b551191) (w 0x60008cf280f7 0x356204fc46d0dd9 0x1c8c6ac446d81ca 0x20bc5388d328fa3)) (q (w 0x1ce43ae88c31172 0x169434e809e8fe3 0x287204fc5390a6a 0x292464c8f900ca) (w 0x204c67940a5809a 0x6000879f136a 0x14e4409c0091965 0x1baa186c30d05ee)))) (q (q (q (w 0x240a5aac6bd050a 0x1bec5ad4bd59a0a 0x14e205ec0bd02a6 0x3400983f3021e) (w 0x1b0420a849b002e 0x343c65985328df7 0x10b45494b5b8f02 0x3222639c9231312)) (q (w 0xe345ea4d339286 0x34de29e8c1506ce 0x34da698c3af1a61 0x34c44814d378e8e) (w 0x1a646404d3b9246 0x264c7038ab918e6 0x1dac3b48d331286 0x34ec0b481ff0f0a))) (q (q (w 0x1f5429e8c151a6e 0x305634c8b2282d3 0x25ec14f8cbd0589 0x2ba453a89591a86) (w 0x47c0a987dd0fb6 0x7741ba836b0256 0x240c4c88bd501e2 0x1d1c29e8b8f132a)) (q (w 0xb1618b800305ca 0x7ac1c6894300a1 0x12840b487d5058a 0x5a6000857312fe) (w 0x277a162c7a313b9 0x1e8c4dc47d58f46 0x5a60b48b82971f 0x1c2c387875f16b5)))))) (q (q (q (q (q (w 0xd6e1ad84628ebf 0x2af443b879115b1 0x188c339842d13c6 0x32f256cc12b0bc2) (w 0x29d46a1897b075a 0xdac3ee87db15d2 0x34140a9811f06ea 0x1d1c4848b8501e2)) (q (w 0x4ac4f085e105ca 0x8f40368262823f 0x9ac1648887045e 0x47c55c87171a1e) (w 0x2aac4ea87610e1e 0xb143d1894f15b2 0x2d3434d875700ce 0xce42b98341171e))) (q (q (w 0x305208fc00102d2 0x349243dc40f10f6 0x105256cc909170a 0x2d36663883d0ed2) (w 0x21dc3f18ad9032a 0x2754095842d13c6 0x1ad42ed887b0f46 0xd045c7869b023e)) (q (w 0x40b483390ae6 0x8bc0268262823f 0x9ac164823f07e2 0x2ae40e78109020a) (w 0x1da4663422f8646 0x338436984150647 0x25ea43dc6b519d2 0x1f743ed8a8915d2)))) (q (q (q (w 0x2e1456c80f1191a 0x8bc2f082e51212 0x1e8c4a789d517e6 0x1d24568887b058a) (w 0x2e3c34d811f0faa 0x5a419c85730682 0x5a41a0822b0002 0x2ab4334411f8002)) (q (w 0x18c0748d0a82d3 0x8ae6468a690a96 0x1e8c117c33d1685 0x32ca000c11f0002) (w 0x14cc68783dd1b32 0x1c2c38787810f0a 0x152e00b810e823f 0x231a3eac001131d))) (q (q (w 0xa5410986fd8dfa 0x1441b38bfb05fe 0x3c44918a7303e6 0x26544a1898512d2) (w 0xedc4b748c78cee 0x231c48181f91572 0x22ec3f187c314ce 0x262433b875d1186)) (q (w 0x26642b38597068e 0x36644c343b79286 0x19bc10c813e918f 0x49438a853508da) (w 0x7cc1ee89230f0a 0xedc08f88c70396 0x250c4c88ba90af2 0x152a10cc3471332))))) (q (q (q (q (w 0x22dc27a841b001a 0xf746cc861f157e 0x1cfc10c43b7871a 0x14ca10cc97f0faa) (w 0x734667454b8e2a 0x318c3ae49878be2 0x38ec26986ea93c7 0x28e429c4a8989d6)) (q (w 0x25a44904a398c8e 0x1b5c5fd8aad9202 0x13ac54486eb03e6 0x37bc5564a898e4e) (w 0x1c9c54483df1912 0x322471a4a8986fe 0x251a556c37f17f6 0x13ac55689791512))) (q (q (w 0x37643378a39082a 0xe2c38987150ed2 0x358c4c787890f02 0x37dc00082190d6a) (w 0x2a9c63a42199332 0x7340ec893511de 0xebc3f84a3992ce 0x7cc6f74a898be2)) (q (w 0x1bb43378a891246 0x4ac39184eb0dae 0x26041ce8c890af2 0xe3c4a189911c0e) (w 0x2b4656d87690ed6 0x142099c1331511 0x5c24d892d03e6 0x11b2544c013001a)))) (q (q (q (w 0x165c6cc85350396 0x17c40e684a688db 0x1aec1978ad0894f 0x1f5410c83870f12) (w 0xf2c5578ca095a3 0x2b444cc4ad992f2 0x2c42fe81c895a3 0x2b465688df68393)) (q (w 0xb3c03580a30189 0x2ddc56680b903fa 0x2662035c4fb0a66 0x1ac5c34ad195a2) (w 0x37da035c5971b32 0x8645688309070e 0x2fec0c342199332 0xad42088a54830f))) (q (q (w 0x27c2d2847508e6 0x27e13585350a72 0x10462bc8739130d 0xe646d282e51389) (w 0x2c415e823f0476 0x1b5c2088935154e 0xd9c35d80f11a9a 0x359c3c28781122a)) (q (w 0x14f404f87150a2a 0x259c0c3826b05ba 0x27e52385791356 0x764509827311dd) (w 0x25dc67686770396 0x3204509427385ca 0x35646a6866f0cee 0x1e1451c86bb0ed2)))))))) (q (q (q (q (q (q (w 0x24d413983670f12 0x1c8c39c812b1a62 0x259c0c3826b05ba 0xcd44e242738af2) (w 0x26ac51f827308e7 0x19bc57d839884e7 0x22c44e28133047a 0xf9419a89350e16)) (q (w 0x1f3c6b38109020a 0x3941398915071a 0x28fc3918579013e 0xcec4b38187148e) (w 0x9ce3c88dba813f 0x27e000809f0431 0x276a23ac4e90901 0x291c04f85a58f42))) (q (q (w 0x1e3413b409f8002 0x1c4c3b58ac71c4a 0x2fea4c3c6910d6a 0x16943c6c2dd0f1a) (w 0x1a445a6898717ae 0x259c523809f0d6a 0x101a04fc2190002 0x8fc08b47bf8f7e)) (q (w 0x112c38f87550d0a 0x24003862105ee 0x14e41fb84210c66 0x1ac41b3830301ca) (w 0x1da428a87810f0a 0x43a51cc2710926 0x3400b8a89071a 0x13d43754a898836)))) (q (q (q (w 0x388451c8a890d76 0x20cc1864a3985ba 0x1c7c17b800f01b2 0xbde3b485150f02) (w 0x2a241f9812b08d9 0x1ce4009800d002e 0x32f401c430d9752 0x36ec07480f10752)) (q (w 0x84c29c83f70946 0xc0c18080e5042a 0x1e243c083670e2a 0x1d5417b830d0d76) (w 0x299c51c86d50c52 0x230c45d882f0f86 0x14f409982e5175a 0x2ea40c3829504e2))) (q (q (w 0x360a01cc3170006 0x35c4328430d83b2 0x14046a480a704be 0x24144d2830d11be) (w 0x7cc1dd896f1b32 0x4cc46189250fc6 0x1ce416e812b0eba 0x3c4567425f830e)) (q (w 0x25bc028891706ce 0x24dc3e181f30776 0x4cc5d680391186 0x15e45d4818704be) (w 0x11b62eb8c848073 0xbfc1098a730df9 0x19446cc89be8ca3 0x249c717805106ce))))) (q (q (q (q (w 0x299c23680f112d2 0x230c45d87e30f86 0xf2c00189cb1a5e 0x15e40c382950e72) (w 0x2ea401c899d138e 0xf5415e4039866a 0x1da422580530f0a 0x21fc36a823f022e)) (q (w 0x14633782dd07a2 0x1b5449c8d311231 0x36646cd8e2103e6 0x14f433b867100a2) (w 0x14616e866f1ae2 0x7642fb8d4911e1 0x104467689370396 0x1e1448b836701e2))) (q (q (w 0x218409587691ace 0xb743378d7100a2 0x2fc44d9839280a3 0x33bc3258c3888db) (w 0xe43ad846d00a2 0x61c16e8001066a 0x86419d8219013e 0x24bc57989388073)) (q (w 0xaf42a380b10e06 0xe5c3c987910462 0x29c444a8dbb0642 0x230c45c812b105e) (w 0x97c0998bad05ca 0x1a143378e210e72 0x1b5c16e84eb0dda 0x38bc6f74051830e)))) (q (q (q (w 0x22e45388b71124e 0x26744df89c91a5e 0x45d4833500a2 0x1bb4342866f0e72) (w 0x1b5c710857909d6 0xe419d82dd030e 0x240201cc09f0432 0xd9c1c6897701e2)) (q (w 0x24841cb81f307c6 0x20bc09982e51b76 0x1ce42bc8d2f1186 0x366c28a89ac80a3) (w 0x35c44ad849b0b2e 0x252c028866f0cee 0x5416e8947066a 0x97e4b587230016))) (q (q (w 0x144337862f0799 0xcd412f894b09d6 0x25ac391833b128e 0x27c10c82dd0072) (w 0x1462f88a928073 0x23e441087e10619 0xaf407880a70606 0x202c1dd83671236)) (q (w 0x144557893d15b2 0xf2c5f5842d0462 0x4ac3978979030e 0x1c52a425f85ca) (w 0x8fc08b844b1b82 0x14f412f8a570d0a 0x61c1358a5105ba 0xf3650e89b512f2)))))) (q (q (w 0x176427a8aaf0c35 0x10b455e88db00a2 0x295c3aa82f70c46 0xf3436486d50c52) (w 0x9c452883cb143a 0x61c19a89cd0256 0xbde4da853d12f2 0x366c4b08d311235)) (q (w 0x26d41e582f70b2e 0x2ec217bc335139a 0xebc48d836701e2 0x2fd44b08d9b1cb6) (w 0x236c3cb0ace 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102515896407),(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,515044718053547161499015979150),(24,8560320698775210991749),(26,626461740326408911024217202788),(28,76473708702623681219600471),(34,108203214755541699262603271),(35,66527433515093),(40,3247018808627060711455),(51,16979255381),(53,337597496843625647664505463746030363271288),(56,5030552625516973389041000359534712),(61,232759326963731770060076130335),(63,1130507972356915350),(66,76471494859125663271723153),(67,62871706577752443885592712),(68,93098061459272188503171076),(69,138550545686580),(75,389300641935207681905832873525591345864708),(76,1026913082138239049),(77,389300641935232441916208542080267184160785),(79,1139547060200710231),(82,4422080338314966267830386014953607),(86,15089819494550180372486),(89,557140121105045931358617329814),(92,9150598493085333971064),(94,232759326963686727465188900884),(95,1121523314164293729),(96,53199193144132843315757192),(99,8302007728900203421856),(105,4464503925738563887157),(112,117661972979867),(118,30830043577577798159613956),(125,11363649242107862032389),(126,10330573033780631748628),(129,207993875794555023565875363844),(137,116560313417877),(139,1071984270166769830),(143,76473671809142132414521537),(148,10367601624420723245078),(151,1396163717401862163),(152,540425225560827177691266369660657659428868),(153,36574286156390378747912223),(155,212945636025492529259076435972),(156,609136625549358436973267959942),(159,1035953269896061033),(164,117659959279767),(165,869299743725289634),(166,92369446412309),(175,2393557084698662332589892580884502),(178,389329884951174371177438964367626783047694),(180,51512574883901990419266105915526758422),(188,9335065929974206136480),(189,8560050449808729636913),(191,74961702787801061480702072),(195,139101174349986),(200,837758051981418645),(202,9335083939422497161373),(214,1062977070509138065),(218,1026930677478531177),(222,7563957791726800871560),(223,574473094970082798742581878982),(228,68009715161149553970987158),(231,76473634929149937316020381),(235,1013431975908991133),(239,1396180759362314271),(243,9187491964187369340992),(255,139101979811997),(256,218259904036963),(257,224307217989731),(258,1121518367436087446),(259,1013428127148531847),(267,1013431975841890449),(268,1139547059462144087),(269,123157382897716),(271,954878033323925636),(276,810742502202318980),(277,1048254818180930701384899324910094802611339286),(278,139102919237789),(279,16711589952),(283,1324087980348203014),(284,1324114368627269638),(289,8560329705974398263431),(293,819750800968704134),(294,1035923583082487942),(297,3481929),(300,626465972489218372897861058729),(301,139102516584605),(303,189339732022725875265521845408952155502509654412812341),(304,9335083931727190958242),(308,1806001728584532012),(313,1396176913219117109),(315,102266259734690),(317,3969701444668359264244805556172129060753260593),(323,1067459227310989472),(324,1139538264443338925),(325,139101979844796),(326,9335092945522240274589),(332,108210298305266000844955695),(334,129757876101284),(336,11437512780695877312527),(338,762647537465779509494903382036),(340,128452426897000134244352014),(344,189339549268170702209580150866977755644559236721246230),(347,549707643026093256057979797638),(351,16711999704),(352,609136625549358421578226122914),(353,180759194819677270513513791497),(354,125357211287649),(355,1013430327178428575),(362,869296994543485073),(369,10330573033782779232276),(371,8523350635683787833428),(373,3247018816873397895199),(375,7748447747163028619411),(379,189339731911265711565258600408832881600183935726977111),(381,9224371956382669693087),(382,841827035254919523731119710245),(383,1387141674136010772),(387,19275672069133640936976286897315938316),(388,16980418748),(389,1387155418031472676),(390,10330573038178678259729),(397,1396149973036613654),(401,16980418779),(402,15975276724734002380817),(403,262470492295739760873408970758),(420,8560302678878136615108),(424,124825354434388248360312836),(425,1270082716897075218),(426,7084410015749225414812),(429,257518127491198472072242315272),(430,869298093987192865),(432,100067639189659),(439,115602621447010187928074380610698533034539405190680099193719275540),(445,307041168638452088749129244700),(446,869298643609600157),(448,1117020816195649608),(450,8781695141207319584934),(455,16980025517),(457,8486529193585601749044),(460,8486529217774857560160),(461,1008905280698196020),(462,1139510223205400738),(463,35666558688430239680733215),(467,1013428677374501023),(469,812120101421584147896101642248),(473,1842018981268070406),(475,626466576952128180761667281076),(478,860288145685758111),(479,255945842735248666623579872223413935162993692173844500),(480,1265558228562272309),(481,105565935550622),(483,1035950524204638342),(486,189339732022773519783118576608649734645335664639008823),(488,1035953272043544681),(491,4990022473165680938140083596443780),(498,16980402364),(499,307041169819187842248950194204),(502,125908511531209),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,9335174023512558469308),(515,13208364209366677250121),(518,70125667467949770584162437),(520,4464503911994198581277),(521,626468995062089370050976153762),(522,1031444175731146949),(525,68916815457829984342179988),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276696404100),(530,1026937276964839556),(537,136352395354232),(539,12027736546106405347334),(541,292182262275129503886600298516),(547,1032478869355378396349382189109),(549,963883583378350214),(550,1035941177416278150),(551,1035945575462789254),(552,1035945575865442438),(554,10330573038178879569937),(559,5132066193686761952109887608324124),(563,139102449369175),(565,1031448024021803144),(566,23112760238989045030521220858650760009917122666549),(567,13208413752811003355174),(568,128108607766600),(569,1008912430745255990),(570,8560262141533687955592),(571,1139534415481462938),(578,136903694934185),(580,1013428677307343007),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(591,126034354072504369630814285),(592,1139547610291798184),(593,13134604256868827963460),(595,292180448849484047757319782420),(608,108203214755541699263078479),(611,284510456374389121731173684360022534103182),(624,136352394838070),(626,123709555318944),(648,14757800630218742456338),(655,981902380739747986),(658,232759326963785807757710770198),(660,12544200349672429617172),(663,3481957),(664,16980590653),(674,12617996333166656798742),(677,138003206545604),(679,1751936540138848260),(680,10330573038178879569925),(682,98966516178965),(686,999917878962077846),(689,1013428127551529110),(696,1139536611484385437),(720,614088385079247602024996962440),(722,123158188204128),(723,869291495843684413),(724,102762974739760578751537172),(727,12617969311018801217591),(729,626467785877943291241995747504),(733,5071174397523272421231499501068471),(738,119688268305299409180672066),(747,9334903781686459678748),(749,139103590228131),(750,14610298741271156064322),(751,139102919336093),(753,70126147119328882568274118),(756,67132261031769992436841700808414363654),(757,16980336828),(759,16980476123),(772,1076486769879949486),(774,9335119960524411125919),(779,8302003224201131188381),(786,9187550532977523703905),(788,15436906723),(790,8191210140077751648279),(795,3247018816873397919775),(796,9187491976835109216406),(798,1396151622304178198),(806,8560320698774204096645),(810,136354877857879),(811,7261830582517546880698291272990726),(813,1076488417469587590),(814,16912810081),(815,138555176222784),(819,118761551470739),(821,10330573038178208481287),(830,1040457422299799716),(848,10330573038181094162449),(849,1648378493358686254),(852,609136625549358421578226147490),(853,36574359943365023043649589),(854,8560262142083443769477),(855,5132024103725868975535863119396984),(857,1639378441399271468),(867,1135037413527748780),(872,11363739315200122454036),(877,131407076245678),(888,1396180210076278806),(893,626469297182805273467113865372),(900,128150638416193211930918962),(907,118761551274131),(943,9335174033409236967624),(951,138555311210682),(953,1013431975909269661),(955,1393954483208468545276599381456186535232176150),(963,8781695141208258961583),(966,626468995061981283659919204514),(970,1139536611685769378),(982,2810165),(983,3210116313280386695188),(984,1769950938648330244),(985,1787965337157812228),(986,1873545825645395976),(987,126033542186047456325828627),(988,1823994134176776196),(989,1842008532686258180),(990,107598678076773038304157764),(991,20106967047815421886414427265742594121),(992,3514653),(993,3547445),(994,2416911),(995,21763099804354644795244548),(996,5030612053893889987726438007087224),(999,9334921799390081573021),(1000,299617156656118337360852336660),(1001,1751958533056086060),(1002,1139533865322610775),(1003,1697905440177946632),(1004,129757876101316),(1008,3514649),(1009,3547417),(1012,8523409190730717511876),(1014,3416349),(1016,2454458795566506023752210066104342),(1017,3547421),(1019,3514655),(1020,3547423),(1021,1044962121036144816),(1025,103371385288826814867349526),(1027,1139536614907257008),(1028,1139536613296603300),(1030,1783483730447679532),(1031,14942340130748496445506),(1032,1819512527466643500),(1033,1067478469435760787),(1034,1108012515215138985),(1035,16980475965),(1037,2531609),(1038,3449141),(1041,62871263824369476659413128),(1042,10330573038181094178833),(1044,3449143),(1047,3547447),(1048,1116978477548609557),(1049,8301994210401719582854),(1053,139105000005837),(1054,139103590449321),(1055,30225949719762040749342724),(1056,76471679389618445088997536),(1057,9334921800490532733085),(1059,3318087),(1060,1139529467276402889),(1061,74357498236005667501957255),(1062,76473265998789105920868520),(1064,1387155418165714980),(1065,3514697),(1066,126035018231867610875183154),(1067,14610298737421724516418),(1068,130568490055422470280331314),(1069,129359564235807841105625138),(1070,80273342496875),(1071,92368775725188),(1072,1026940575633997924),(1074,9224412492627606724791),(1075,3449173),(1077,3514709),(1079,9150490364358582894712),(1082,3514711),(1084,11364333886018043682836),(1085,9335174024613211054177),(1086,139103590424733),(1087,981897982156275784),(1089,954843394345042004),(1091,864771401797632064),(1092,1134987379439861884),(1094,1121515617717125216),(1095,9076843046387409543207),(1098,3383655),(1100,3137895),(1101,3481959),(1104,37480722203628425615786021),(1108,963850593599782998),(1109,819735405523927094),(1110,124826092412252981700476978),(1111,1035947774888738918),(1112,1008886589873487968),(1113,810728206269186100),(1114,657604719426961424),(1115,1139531116745236680),(1118,8302007728900270194847),(1119,1040449725315408017),(1122,436895897662758920),(1123,9335065929974742843552),(1124,1117002668415320073),(1125,262474421489161483201370275844),(1127,3383679),(1128,4464598511229095051300),(1130,117277168147375130702946308),(1133,1117012568181407864),(1138,11363757332347545362452),(1139,75264118746180302954217619),(1147,8458210500013480715471594657038391),(1150,869283245211238428),(1151,123709488226505),(1155,31133086873891925379137543),(1157,1139540462594072772),(1158,8560329705973257527462),(1167,136903627808937),(1173,75264118773201901591314632),(1174,711649014467035166),(1184,126033763704625420093005844),(1186,1022571721747150195846537592854),(1188,1062977070844739758),(1190,1076480171736342663),(1192,1139529467276435661),(1193,574474000446768720772995268740),(1194,1139538263033880752),(1195,7674633752569565028488),(1196,124825059259460919339827222),(1198,9335115477814028288157),(1202,1823994134915096582),(1204,36574286156389826710200349),(1206,9335083936125573103778),(1208,1108012517094449353),(1209,1008892084880941089),(1210,103374594954741094014853127),(1211,299617156656059775173943246868),(1213,11363649242107861958661),(1219,9335183030711477412002),(1227,123709957595281),(1232,7261716711681375559422779744510025),(1233,68009715161141307633746065),(1238,65289853518020263967604868),(1240,626473529124141192270933729400),(1241,8523409182482702393513),(1245,9076798003793396162710),(1246,8302007721203017785480),(1257,963886881912594521),(1265,2454463750953809558994823825375240),(1268,70126147096801536703266948),(1269,125358553636981),(1271,574474002033391393988452622470),(1273,65969876167093161339265914265216925700),(1275,1130520614391619717),(1276,8560302678878136598664),(1277,8412616104406569263134),(1278,7932955736241568268438),(1279,8412616117600708796470),(1280,8560329707623531487365),(1281,123708951290016),(1282,8412670170691841892436),(1284,1116972980930379896),(1286,74961702837346158496710815),(1293,32040297616812779986280454),(1301,1031443076219117701),(1314,1071986468787191953),(1319,881448370657337257603008897060),(1326,26598581879521260597329940),(1328,69218825511269061470003365),(1330,14905446626656480772125),(1331,3416421),(1332,28413003779752411122548744),(1333,108313439240333),(1334,1387155418501308469),(1335,1387155418501275701),(1336,3383639),(1337,7221300425026880611669835067326469),(1338,3383607),(1339,26598655675505854201905160),(1340,292180447927025258976732430356),(1341,292180448775607012665684394006),(1342,30225580658762184805892100),(1343,131401304367238),(1344,9335124485015967522982),(1345,10330568541177865568276),(1346,138553766912117),(1347,1026935627428962436),(1349,64381941429492603098791988),(1350,12617996333166656643094),(1351,1139540462594072724),(1352,11437512784544503603222),(1354,287233222348656069942127812628),(1355,103366958029716727928602697),(1356,7969952822025367494789),(1357,11363716799950764785693),(1358,1387154319325175837),(1359,1265559328409444405),(1360,1067469668241670228),(1361,16980566252),(1362,9297884160865784561694),(1363,869299742987010207),(1364,108203214782563847118823494),(1365,8006751685094735937600),(1366,76473265890690621108625570),(1367,9150310206077084893214),(1368,2531613),(1369,11400380605617169367072),(1370,123709958062281),(1371,103669669072943054303297556),(1372,139099899183261),(1373,136904701575369),(1374,2231322579063310946033274303594518),(1375,123709555335328),(1376,626455997559808350312398586006),(1377,3416405),(1378,1013416030306050078),(1379,9335097462319832473769),(1380,19275672131039408277628379748389519372),(1381,257522057164172478927826354196),(1382,972894631594926281),(1383,11363739317949035880468),(1385,106389051204313616998465563),(1386,869296994543542434),(1387,123709555286176),(1389,139104999710901),(1390,703226416095702789425517985804),(1391,3088693),(1392,118761685950612),(1393,39383065168886697228160227992690524320),(1394,139104999612573),(1395,1139514071697440930),(1396,3416373),(1397,16980222140),(1398,10367592619970448998420),(1399,2793781),(1400,217903139613466041255649902612),(1401,108202919607636519910301769),(1402,2109620692289638961272484285153300),(1403,1071983718196240553),(1404,16980082797),(1405,9076843046387410395302),(1406,9150598492536249680032),(1407,1008928925903593630),(1408,93391733318650081631698956),(1409,102762974708232081482604564),(1410,67103463383179566070808718),(1411,131407076188334),(1412,1071984268623323333),(1413,9335178488075764588690),(1414,1139538263033618601),(1415,36572293687334791498874900),(1416,1396151622304153638),(1417,3121461),(1418,136904768807128),(1419,8560320698775009263749),(1420,3247009793181334372383),(1421,75564874335441879278280851),(1422,8560320698775009566884),(1423,9076816018191838306482),(1424,11363716812595618291732),(1425,1121531562716471497),(1426,3137847),(1427,11363577191111229612061),(1428,123709958062287),(1429,1139514621721690274),(1430,1139540463466348708),(1431,9334921792243591536797),(1432,9224371956382669463709),(1433,39382618891470494255621747568169001028),(1434,11437512784544503603238),(1435,62871706505693199774892168),(1436,609136625549358421578964369570),(1437,1139514621251829917),(1438,257518127491198470972730671112),(1439,9335160511064878760114),(1440,102762273731957281459183645),(1442,8412616123095850721344),(1443,136902151159862),(1444,136903560536150),(1445,136903559659584),(1446,1139536614101991593),(1447,217903744076384856869003640854),(1448,3579064713799797219359),(1449,136904768676053),(1450,1139541561568633005),(1451,9298230997419579539660),(1452,10330573027183763193861),(1454,1121531562515243209),(1455,6936754982421794029701),(1456,423330872915607263595878121778022057164820),(1457,92368641007625),(1458,626473529050426283464194359458),(1459,9298230997419579277484),(1460,8412616116498780954676),(1461,8412616117598292582454),(1462,981897982156111924),(1463,6936818032816711508108),(1464,1540287703248609311),(1465,136902151143476),(1466,1693419987324829749),(1467,108313439338637),(1468,287229897655069168270947041300),(1469,1261083218116083732),(1470,1040455223679312073),(1471,19275996696640531701773554442528407620),(1472,123709488275589),(1473,12886278241),(1475,123709958037705),(1476,1040437078246555702),(1477,116561118240852),(1478,16913006713),(1479,105565330874422),(1480,8080520668986331078804),(1481,9076811516241478590614),(1482,1108009767241474203),(1483,113260906021007),(1484,103370500061300551664197714),(1485,6896306497859711949325325142630420),(1486,11474397264393022095380),(1487,1044961022799618212),(1488,9076798002144061571207),(1489,130857454641328),(1490,113260906135695),(1491,8523404687681584226503),(1492,125356406153333),(1493,103367511432038939215151123),(1494,13872496536165005320245),(1495,102763306749625409194074141),(1497,105565935476894),(1498,1121523316177813670),(1499,125732122559049518329397256),(1500,74357239914028594649227462),(1501,9076811514592278274246),(1502,972895730301067411),(1503,74357239909522245437104278),(1504,1044962122311065775),(1505,102762421305909871135760404),(1506,6896583826352857004366684597256212),(1507,19275996696640531701773550594036367368),(1508,103366958002694580072947734),(1509,1013428677173125280),(1510,2924825),(1511,1013428677844263072),(1512,1013430327178879136),(1513,32039670540121858879045636),(1516,138552693170260),(1517,8560320698771720708229),(1518,12618104421207048380447),(1519,1071982620496699568),(1520,1067447680156934276),(1521,8302021240249378193558),(1522,1040457422433992870),(1523,9150553421901131186296),(1524,1071984269764190384),(1526,9076816013242291151026),(1527,11363865449525263376434),(1528,8412616116501197168692),(1529,864791189852258327),(1530,136352864346199),(1531,6896306493930186499715520885063689),(1532,1044961022799618249),(1533,1139516821281816738),(1534,9076870068535266418886),(1535,70126220933327874010955926),(1536,8080394567646874599564),(1537,9298185943824139755625),(1538,10330573045877004566548),(1539,1117009263874285657),(1540,103366404595866019775832071),(1541,3468379745757912367124),(1542,12544240884268099248157),(1543,10367484548974702526484),(1544,27808540860936797768810504),(1545,68916630976877348584063108),(1546,136905708183753),(1547,1787965339640979460),(1548,9261373529272213880982),(1549,1139531116677685405),(1550,1396180759832092691),(1551,10330573044775949426707),(1552,2352987321590326536416250669817885),(1553,6937351642939786918200585581158422),(1554,8301899612812734611484),(1555,13909241396177664458807),(1556,138555109081153),(1557,9150589481488032718968),(1558,117659958976631),(1559,981897982156210240),(1560,62870636594536924620849285),(1561,136353804632183),(1562,11437512784544503578655),(1563,118211795853513),(1565,1026932878649893005),(1566,118211795820692),(1567,1121518367436087431),(1568,1040453574143418569),(1569,262474119257666047147497807878),(1570,123709957972128),(1571,56494340006368608151984496294695583748),(1572,299617157098853705928763686920),(1573,107598678076773038438522948),(1574,37480722217145821701881900),(1575,15385039467770274086965),(1576,76473634933671680831619234),(1577,2642952764820475761153209130616583843963256992),(1578,1139516820744863892),(1579,881448370657337264750505599044),(1580,8560194582591139094664),(1581,16980590701),(1582,108312969494662),(1583,74357461157846294518423702),(1584,1040449725718405270),(1586,65893578449967793822720146),(1587,65894390187793823386845316),(1588,68010047283559290557095956),(1589,981902380337037398),(1590,4219251282054889266484086431613062),(1591,7969961829224622252167),(1592,614083549412826601206813065336),(1594,869299194304913553),(1595,8412697195593711812805),(1596,123709488275652),(1597,14094388899703167893566),(1598,68916741670855888527229060),(1599,123709957578897),(1600,1044948926493753519),(1601,1013430327178821791),(1603,136902083084342),(1604,106115355779234),(1605,1013429776952729733),(1607,9076820523440733208726),(1608,136903627808916),(1609,139101979713693),(1610,8228216242957416915008),(1611,1932061833804546056),(1612,71939646596761015184359593),(1613,9224371956382870790301),(1614,9335052420825128099997),(1615,2474746160557239841457292339200020),(1617,7969952822025031950483),(1618,8191327264457543311495),(1619,69823657410009289765077124),(1620,1062977069368484009),(1621,7674633752569565028492),(1622,9335178519965427450037),(1623,136352864411737),(1624,11437512786193771020319),(1625,1067478469435760772),(1626,124808865546388),(1627,99139259408901681300668424),(1628,11437445232199360462895),(1629,93696104915636158038458375),(1630,421967749342159459622661963987299036446724),(1631,981901280825409620),(1632,12544240884268300673029),(1633,981886983952621719),(1634,120411020501188),(1635,16980590821),(1636,16912810105),(1637,812120101569158107083049582600),(1638,1044961021591658672),(1640,4990042280206309504225034221305990),(1641,10330573045877675646984),(1642,102763085514801162939441172),(1643,1035937876733272169),(1644,1044961022799421613),(1645,15033761917),(1646,136902083084340),(1647,292182262275129494539946156061),(1649,9076770979996407218326),(1650,1391660664845664264),(1651,103366958029716727928528918),(1653,262470492037476332793527459884),(1654,299608088088950564331288969236),(1656,287230502265566441726428758036),(1657,16644571233),(1658,1031443076219551945),(1659,1031448024021876937),(1660,123709488275604),(1661,1062977070509400240),(1662,102762421323925919114010644),(1663,102762421346446116274118676),(1664,1013428677844263113),(1665,1013431976379097248),(1667,589329584920792349826102902918),(1668,3088695),(1670,136904768684247),(1671,118761551708293),(1672,1121531562716569813),(1673,136352394838068),(1674,1071983720276615337),(1675,11437512784544503603231),(1676,1139514621720789020),(1677,436895897662758934),(1678,8560262141533687939208),(1679,1040457421293019305),(1680,74357461301979076927676551),(1681,12581201908815595192340),(1682,10330573027183763365910),(1683,1121520016569286804),(1684,11474271159753688457238),(1685,1121520017173192864),(1686,136904298971337),(1687,13872496543862660726837),(1688,3247018800380589105181),(1690,136904768757975),(1692,123709958054089),(1694,972894630990553221),(1695,1139538264443338916),(1696,8302034751047723122833),(1697,15237433991633413062711),(1698,10330573027183696257046),(1700,123709957603473),(1702,1008926177124515936),(1703,139104999710893),(1704,68009715161149554038136982),(1705,574473397570472581674774593668),(1706,1013431976445862045),(1707,1013428677843878047),(1708,299617157098853705928763686932),(1709,255046176938117856474140295190),(1710,11363577191111095369757),(1711,8523368657784919343254),(1713,139104060186781),(1714,9076770979996205965462),(1715,139104999710877),(1716,262470492037476332790507159556),(1717,881448370657337264749968695332),(1718,954875284611965093),(1719,999917878961954963),(1720,1139538264174731440),(1721,1531277205324726301),(1722,109964048703560),(1723,9335097462318624678057),(1724,8707908163813707849909),(1725,139104999809221),(1726,9335165015762742583428),(1727,1139541011276013700),(1728,138003005079700),(1729,10330573038178879586321),(1730,9335097462319832539309),(1732,70126147164364328548991125),(1734,10330573013988818427912),(1735,139103590228132),(1736,1031441426750709908),(1738,16980476083),(1739,1013427028107010208),(1740,123709353959584),(1741,1013427027637182621),(1742,86871887847441),(1744,116561655693401),(1745,136353669652553),(1746,36573843362459620236214292),(1747,954848888547090453),(1748,116558701961237),(1749,1135044006637436982),(1750,12618104422856248696854),(1751,4503229787095005882048728666259588),(1753,864795044384989340),(1756,959382182505652357),(1757,1396163717401862197),(1758,1540279456911474719),(1759,9076870068535266394151),(1762,10330573044777358639112),(1766,10330573028283274919955),(1767,1013428677374386321),(1768,15237433991633413005350),(1772,71335183677961894102401192),(1773,7342691439533838475398),(1774,119687567270473414545522717),(1778,1044961022799356068),(1779,846764701413228677),(1780,8301994210404135673992),(1781,1035941177416278183),(1782,3210116310531607797789),(1783,123708950970527),(1784,15384967403578830848053),(1785,1035941177416278159),(1788,8449424029661579591814),(1790,1135026966690889852),(1791,864790645599371318),(1793,125909249401001),(1795,119860593524904),(1796,819754093932625941),(1797,7261830582517546880698291272990743),(1801,1008905279020638229),(1802,1139538264443093156),(1805,107598678058758090038738980),(1807,1062973220607885481),(1808,1071980419862626473),(1809,1040457421158785193),(1810,102266461036706),(1811,60755385385630143480086664),(1815,7121262956101197283358),(1816,1135007722753720384),(1819,981897982156128310),(1820,1324114369768120326),(1821,123709957988512),(1823,1121495274603675700),(1827,574473397570472579475550011524),(1832,136352327770232),(1835,626473529050426283463456137378),(1836,9334903780586948034588),(1837,76473708689106284932571256),(1838,1116992224732577846),(1839,136354475253880),(1841,1062977069167222960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e41e686dd0c35 0x34c4557893d1b32 0x1da46b387811236 0xbdc3378d7111b6) (w 0x273416e83cb08da 0x29444da872f066a 0x1a1412f8a5685ef 0x38843768a1d17ea)) (q (w 0x273417b84eb0dae 0x294416e8335136a 0xe419d8979030e 0xe604f82190002) (w 0x22dc54786bb0835 0xbde27a861484bf 0xd9c07281250179 0x240838c12879b))) (q (q (w 0x3b4190441b82ee 0xfdc31987050c46 0x3bc07389750a72 0x4ac6ac815701ca) (w 0x299c46187e3105e 0x1d7445c8a711176 0x2422073c7230e72 0x24a407885f7193a)) (q (w 0x230c3e18133159e 0x2052077c7391a5e 0x109c55c846d8ea2 0x18be2a2890913be) (w 0x24a4092841116e2 0x15d44a785d90bee 0x19463b4878506ce 0x314c4948b7113bd)))) (q (q (q (w 0xe5411d816d0326 0x19442df835704ee 0x1af41b380ef1372 0x1da428a87810f0a) (w 0x29c4391894f0a7a 0x267c2ba8d2f1172 0x1ce44ee89d50cee 0x1b2420389de81df)) (q (w 0x38946b886eb0d0a 0x1aec27a87810ed6 0x22e444a80ef185e 0x27542ba86771a5e) (w 0x267c4ee894f0e72 0x14d41e6892881df 0x1da428a8c830f0a 0xf344248c2e879b))) (q (q (w 0x2e1c0e585d90af2 0x3bc2cb84fb1b32 0x4cc6ff40ef933e 0x27744ea86770e46) (w 0x7646a488e2879b 0x39c6ff46518396 0xf3449485f70ca2 0x1da428a87810d62)) (q (w 0xa5412d890913a2 0x19dc1c7894f073a 0x277a073c9dd13aa 0x1bac34286c90f7e) (w 0x30bc35d84f51ae2 0x27542bc867701ce 0xb244ee87230e72 0x3bc1c7894f073a))))) (q (q (q (q (w 0x1da428a8cac81cf 0x165c34e8d71185e 0xe3c1ce82c901ce 0x39e3d0894f01de) (w 0x29626c80a5089d 0x7f2077c44f09b1 0xb7c57383cd9676 0x31f2328ce210592)) (q (w 0x2bdc4ef46fd9a1e 0x24a40998b711372 0x29c42fe84d3099a 0x1ce42ba8d2f1172) (w 0x49431789b88eab 0x17c40998b7112d2 0x34bc45c8a71129e 0x238a099c7390aea))) (q (q (w 0x30940f880f108aa 0x38ec0e581331252 0x34bc46187e30eaa 0x15d43918739133e) (w 0x4ce4ee89d50cee 0x10c0b0815d1ad1 0x6cc0d7840107f6 0x1fe453387910c66)) (q (w 0x21dc4388d5b157a 0x17c45b88125039a 0x1d720b0c42d0c46 0xe5c1de89b9184e) (w 0x1364227823d057a 0x58449485fd0162 0x1ac434289df085a 0xb2436b86eb0dda)))) (q (q (q (w 0x96c1c7839d1212 0x27542ba86770266 0x13ac25e87390a7a 0x1c8c4e889e1129e) (w 0x4ce07387a113ba 0x2e1c24484d30ca1 0x253c09985971b32 0x672073c0e70f42)) (q (w 0x2f407285391876 0x16e448d85310c26 0x124c3b48515116e 0x18140e9812519be) (w 0x14f45fa873f127a 0x1fc4e640bd8bb2 0xad455e81190256 0x1b6c311842d0572))) (q (q (w 0x1b24337868514ae 0x1dac71286eb0dde 0x2e435d84f50f02 0x29444bc85d9017a) (w 0x273203fcbf5143a 0x10b46a18a5708da 0x334c53487db084e 0x2ae463f88f900ca)) (q (w 0xe940928cdf1236 0x2f64bc81d30be2 0x1e141ab86bd0729 0x1da428a85bf0f02) (w 0x2d5434286da8267 0x36cc3b58277161a 0x1aec27a87890f02 0x4ce4bc813311b6)))))) (q (q (q (q (q (w 0x32740f68c4511b5 0x1fc05e893d0266 0x1cfc50e89e5136a 0x25940a8407f97ea) (w 0x8dc47c880500ca 0x2540218cb1004e 0x1fe40b081b30dee 0x21dc365882f0fc6)) (q (w 0x10b45b88d5b157a 0x19bc3428a570c46 0x246c0ed8a5b140e 0x2af2013c125074a) (w 0x188c3398133885a 0x1bb436486d514ae 0x184c30886b1004e 0x124c3b488b70f02))) (q (q (w 0x294449e8605024a 0x2fd439f8a1d13ca 0xb2414a825b0a7a 0x1fc1c78979073a) (w 0x86404f803901ce 0x4ac72e41518bb2 0x295c311842d157a 0x1bac33786850d92)) (q (w 0x2e435d84f51ae2 0x287452885d902a2 0x25e41ce82c917ea 0xe4073807f071e) (w 0x16fa0a8c219013e 0x236c3b485150836 0x295c3118132833b 0x1bac33786850d92)))) (q (q (q (w 0x67435d84f51ae2 0x294449e85f1024a 0x9c412d8bf5143a 0xe3c4bc839d0592) (w 0x2734095835a8267 0x140447c833100ca 0xe8453b419d89b6 0x8c411d89cd0256)) (q (w 0x6ec47c82bd00ca 0x295a0d7c1f10372 0x8f6213842d1932 0x8c452b830f15c5) (w 0xe840ce8a770ce6 0x1944e6823d0256 0x352436f88f90662 0x287429e81af0c36))) (q (q (w 0xe74164827117ea 0x227a0cec38f12f2 0x2bcc47c812b064a 0x7c44e686230ce6) (w 0x1b5430d833114ae 0x1e140ce86c90dba 0x1da428a85bf0f02 0x25e41ce8bf5143a)) (q (w 0x96c48d81db071e 0x12ec6dc808c833b 0x2274429846107ee 0x188c2168af300ca) (w 0x1b240f88a5711f2 0x186c33786850e2a 0x13d46b887810dd6 0x4cc0ce88db0d76))))) (q (q (q (q (w 0xe3c1ce82c902a2 0x28745fa807f04b6 0x39c4f28a5112f2 0x1fe01c8219013e) (w 0x3c16f807518d9 0x13ec6d9810f03fa 0x1ac504408d832e 0x24c046839d020e)) (q (w 0x2e428a8535032e 0x2c343c086bb11b6 0x1a745c389b10f92 0x165c27d8d991cb6) (w 0xe4073897900fe 0x8aa035c219013e 0x295c2168d5b00f6 0xa5416486ed0d0a))) (q (q (w 0x74c66f891b1572 0x134c49e8bf5024a 0x294450385d90bfa 0x26d450e84eb13ca) (w 0x2aa203dc9790e7e 0x19cc2168a970f1e 0x1abc5cc811680ff 0x1fc52b86850da6)) (q (w 0xc0c17289cd1342 0x2ba45388895153a 0x3c435087dd0fb6 0x7c448d88f906e2) (w 0x159c05e893d03da 0x1cfc03d8e3b0c2a 0x279452889b50e5e 0x39c50e806b09d6)))) (q (q (q (w 0x1ee10c809f0072 0x10c04e87c50cad 0x226c05b8cb10366 0x21cc0fe882f0ff2) (w 0x9c6ad86f710ee 0xe94092816116e2 0x281c2ec85fd127a 0x13ac25e848f14b6)) (q (w 0x19bc4f2891b03b6 0x295c21686230caa 0x2ac05240278d0a 0x2512021c497091e) (w 0x55c53487db0f1e 0x7241de89cd0256 0x6bc26c844f00ae 0x23e40fe80650162))) (q (q (w 0x10b40138e3b0086 0x19bc34286b114ae 0x76c5fa86ed0dd6 0x246c14a82c90dae) (w 0x1ec12d838f073a 0x29444bc853d143a 0xe410c80e713ca 0x9e04f806b09d6)) (q (w 0x388416482df0799 0x396c5c3848909a6 0x1ac01385971b32 0x86401c80e712f2) (w 0x261c5a64027813e 0x9c01cc5db198e 0x35408740278432 0x1ae5ce8dba8087))))))) (q (q (q (q (q (q (w 0x1ee07280f108bd 0x9c03fc341131d 0x31940d1409d8002 0x101c3c78544813f) (w 0x21d4415889b085a 0xb8c18140a5905a 0x1f840528a4100f6 0x36ec413882d15d2)) (q (w 0x9c4d5872f05ca 0x40958577062e 0x276c51f833f0742 0x284c013809d0faa) (w 0xce44c7407b8002 0x9c03d809d938a 0x2a7c0a9407b8002 0x26ac09581db01e2))) (q (q (w 0x1fc4ed40ab867e 0xcf41a084a0816f 0x1c4c6bc40bd93b6 0x1ad466383090942) (w 0x15dc05540e78d1a 0x2d344e28195122a 0x9c05e87d50672 0x1ec0008a1312ce)) (q (w 0x14d41b38bee80f7 0x209c57480ab8f0a 0x4ac39782e50c7a 0x27144d5870b0e1e) (w 0x1a7c19c833f1646 0x28fc03f89db0faa 0x4013807b0b36 0x2f61a089da8003)))) (q (q (q (w 0x2c8c38686b50c81 0x1ec000840f0d26 0x1c5437e4001804e 0x1ee3c487850d76) (w 0x16644c18133876e 0x152a0a8c0270002 0x4343c487851966 0x8bc0a841618622)) (q (w 0x31446e4151804e 0xa401784d500ca 0xfdc6598615178e 0x14ec27586b10dc2) (w 0x6564c4825f151e 0x17642fe843b1245 0x1bf470386150a0a 0x15dc45b86bb0dbe))) (q (q (w 0x1b6c375419d9312 0xe542478951050a 0x1c543b58db30dfa 0x6743c48781032e) (w 0x15dc216819501ca 0x1d0c1e588c71312 0xafc3af87610c46 0xafc4c9872f0b32)) (q (w 0x40a8897f0b32 0x13ac1d34195804e 0x6be26a80c4833b 0x2ddc30a81fd0052) (w 0x2afc0ce86e11966 0x97c547853b09d6 0x65412d8161071e 0x1d7c3b081510796))))) (q (q (q (q (w 0x264401380010b32 0x16643af87610d36 0x3442014c0270002 0x5463468cc70e16) (w 0x58620a86fb1215 0x4c0cac49b07e5 0x1c5c51587151076 0x58620a81610a66)) (q (w 0x9c00081510051 0x1c2c663875e8053 0x4014866f1a22 0x47c1a14029804e) (w 0x1c2c387874d195a 0x40148c150b32 0x1d40d7411f804e 0x13ec0fe808d05be))) (q (q (w 0x17dc00b408d832e 0x43c049808d0912 0xa3c6cc8b87032e 0x1e046938acd1a1e) (w 0x3444385870f0f0a 0x47c34f833f0682 0xa401380010b32 0x33dc3878b5c811b)) (q (w 0x9c0008029011a 0xd04013c4670003 0x19c511879f145a 0x45118b8b0002) (w 0x17f430e402980ce 0x1e444a2408d89d6 0x22e4095842d184e 0xd4407a8a728127)))) (q (q (q (w 0x1f0c5338dbb0f26 0x22ec45c8093105e 0xcec4d38bad1186 0x19c00087a113ae) (w 0xcec4d340938cee 0x1e8419a89d6823f 0x19c00080931382 0x14f44e989eb004e)) (q (w 0x19c5168a0f144a 0xe3c1ce40938002 0x275c052863c82a3 0xce44e08a250682) (w 0x18f2052c00100ce 0x275c1b880f1173a 0x289c3a483410562 0x2704172812b014a))) (q (q (w 0x1d5c303869b0672 0x4512872f05f2 0x269a052c57700ce 0x19c00080a5067e) (w 0x283c0148093004e 0x32fa049c0670002 0x35c437784eb0bde 0x29635a869105ba)) (q (w 0x9c014809300ce 0x1e844eb419d8002 0x4033819d035f 0xc041088d8e833b) (w 0x93c5da41c98dea 0x289c213829d0433 0xd9c0e48bc90a92 0x20b41fc8ae910ea)))))) (q (q (q (q (q (w 0x275c31e8aa1104e 0x1d1c2bb812b0682 0xce44d389c105ca 0x9c0ce8a2d067e) (w 0x1dc450780930c56 0x2042049c00100ce 0x8cc3dc819d8752 0x220c4e080cd1b76)) (q (w 0x16840368073066a 0x2aa41fb8427086a 0x299c44a863308de 0x22e41098215105e) (w 0x34bc46888c31176 0x1d5c51489ed0a7a 0x1ac434e89eb0e72 0x289433886230af2))) (q (q (w 0x1b2434e8cfb023e 0x1e844eb82dd1c42 0x40498029004e 0x1b540c340cd80ce) (w 0xb7471080cd144e 0x44af87a113ae 0x9c014809300ce 0x1b402c817a819b)) (q (w 0xc0422883d30422 0x187c1b384cd0396 0x2ba441a87850c2a 0x13ec12c882714ea) (w 0xb941d0872f1b76 0x1c2c4e089a713ae 0x1d8419c833f0682 0xb9c34f859d0c52)))) (q (q (q (w 0x14f451280cd145a 0x181c049800100ce 0x962066c0270052 0x2d742ce8b070e1a) (w 0xb243d08a2d05ce 0x1ad440389d70dca 0x1a5c30384fb014a 0x24c0148027019a)) (q (w 0x1f3a000c0670002 0x1a0c3fd4027871a 0xe2c1c38dd88053 0x1ad466383090e26) (w 0x29616782768127 0x150a066c1dd1809 0x396208fc3e907d6 0x4b4098417b9a32))) (q (q (w 0x2994181412d93e6 0x109c2a081688263 0x7260958d2482d3 0x11f2115c8471009) (w 0x1902117c697081e 0x151211ec4b30962 0x93e53889590c9e 0x97e4d786751349)) (q (w 0x2122142cac51305 0xb411442b18b2e 0x8a6095863c805b 0xad6241804d08f1) (w 0x3562167c5791809 0x143c5d542e381e2 0x251418c865885cf 0x25942a84301912a))))) (q (q (q (q (w 0xc6640088050f62 0xc964b285510f71 0xd6e13a827102a1 0x156a1cec11913f9) (w 0x1d721d3c5130b16 0xf743c443b78fae 0xfa61fe84a2879b 0x18621f5c6d317f9)) (q (w 0x2c8429543fb83f2 0x15f407c81528803 0x106e2578080880f 0x157c2b086010899) (w 0x198c02c824a886b 0x2c4c3bf424b8cca 0x1cac07f85d50606 0x1d040ef443b86f2))) (q (q (w 0x21ac43a83be83bf 0xefe2b585070fc2 0x1ca407f8d23175d 0xd5c0c98176889f) (w 0x1e1422ac1b701ba 0x119e27d88b688bf 0x1ac45bf446d945a 0x1cb41fe86730c46)) (q (w 0x109c528878114ae 0x15746d18cc70e9e 0x2ad40db8a1d1376 0x14840338a3b08ee) (w 0x185426d876908da 0x2f34350446d8c32 0x1cb41fe86731896 0x28d4519858101e6)))) (q (q (q (w 0x27644898a1111da 0xafc66386df1a1a 0x11be3b487810d62 0x1b7c68688b71441) (w 0x1da43c084fb08de 0x1854236800108df 0x18640f881f303da 0x1ccc21389e288db)) (q (w 0x11dc0db89bb0aba 0x1946d189eb140a 0x283c66388eb1442 0x1d5c26d8769116e) (w 0x18640f8846d0002 0x120e30a84fb0c2a 0x3cc0328677076d 0x244c50889d31466))) (q (q (w 0x4413b44898e4a 0x1d3c6f5844d057a 0x128624b89bb0aba 0x128439a848911d9) (w 0x2ad466386e30dba 0x5cc0db81bb0372 0x72c0f6846d0002 0x18640f884670906)) (q (w 0x1e043c2828f0c2a 0x331c24441b78ed2 0x11dc476873509f6 0x11b40008769036e) (w 0x119c24181cb03da 0x6de30a861903e2 0x35620dcc27502ed 0x64c3c241bb8246)))))))) (q (q (q (q (q (q (q (w 0x1574007844c88cf 0x1e141ab845502ee 0x11b63d089d882ef 0x19dc07c8735076d) (w 0x284451989a900ca 0x11da241c72511da 0x119e3b4861908ce 0x119c4e980670905)) (q (w 0x18640e581fd15ca 0x331c55a8521036e 0x120e30a85010ed2 0x1b7c36e832b0cc9) (w 0x11540a383e50f12 0x1d3c4dd8ba101ba 0x125c28c847702ee 0x7e40db86150ed2))) (q (q (w 0xff459e44558c32 0x28cc50880650cee 0x7e42aa845511da 0x331c280848315b6) (w 0x136c30c81cb0ed2 0x2ad42c180670c2a 0x1d3c22f89ba88ab 0x18643b4849702ee)) (q (w 0x5de2338477036e 0x16fc36f870f0ec1 0x64e30a86190326 0x1e1428083dd08dd) (w 0x1e143c081930ed2 0x18643b481771476 0x64e22a80670c2a 0x64a22ac3dd0f09)))) (q (q (q (w 0x28820c9c61509f6 0x44ec445f8002 0x16fc1ab819088cf 0x117c3b485150a6a) (w 0x18643b481770f0a 0x185427d8193036e 0x1e141c681ae82ef 0x331c50241918ed2)) (q (w 0x6be3d084668327 0x1da40c8858b1ace 0xcd44c6419182ee 0x19dc6638a32836f) (w 0xb940db89c288bf 0xe5439a845f12ee 0x16fc1b38357051e 0x3c43c287811422))) (q (q (w 0x244c4d485970a2a 0x5dc2b387691442 0x6ba0dbc0010322 0x6be3b481b715b6) (w 0x19447581fb1a91 0x3c43938735076e 0x1e844eb8adb134e 0x23aa0c9c193141e)) (q (w 0x72c0ec861b0a02 0x16442c589110326 0x159c3b48191035e 0x7641db419382ee) (w 0x834107871e835f 0x7840e988d8836f 0x24a40e888e283c3 0x540dc41e183c2))))) (q (q (q (q (w 0x8363b48b0a8373 0xd5e0a58c5f04ed 0x37c2b2844d1a9e 0x83400780dd02ea) (w 0x125c0f981f90372 0x14643b4875308ee 0xe562fa81770b22 0x1af422fc38b0f11)) (q (w 0x1594226835708df 0x3c06e817501be 0x14643a98497041a 0x17d423b81770b22) (w 0x29c16a884081bb 0x29fc54089fc81bf 0x14c22680df172e 0xee40a181c70aca))) (q (q (w 0x14643a9849702e6 0x37c6b380dc81bf 0x5dc2c884770ed2 0x1da40db85f50c36) (w 0x3761ca85190ea6 0x283a06fc0011319 0x129a0bac8eb00ca 0x258a106c73f024a)) (q (w 0xcd406f43578002 0x10e42ad40dd81ba 0x162c5c089ac81bf 0x2afc24d43958a26) (w 0xe541c681f90516 0x258c4af858b18f2 0x2ef41f743b9802a 0x4cc61b8c6f18ce)))) (q (q (q (w 0x144c2c58c791702 0x38ea241c98d01ba 0x120c4c544898bf2 0x374000832f0772) (w 0x2cb41c5802c8907 0x102c36084bb0f12 0x35bc1eb402d89e2 0x2e040b085f9074e)) (q (w 0x26343a985130b16 0xee4241898b01ba 0xcd400080dd065e 0x160c6d18a1c874f) (w 0xff462543b98a42 0x120e033898c87af 0x37a250c335074e 0x1e2206fc5f90b22))) (q (q (w 0x1ab41f944a787be 0x10e406f8ca51ade 0x17e43a9859109ce 0x12ce19b8432895f) (w 0x1e2429686b10f79 0xd9c26acac314ce 0xff43ae86ab1176 0x25fc4c489910e6a)) (q (w 0x1554298c1b50e4a 0xcbc25983a70b06 0x160c2984541866a 0xcd419784b3074e) (w 0x122407c8b6c8a63 0x14c407281a50972 0x15041c68d6303f2 0x12841d380dd065e)))))) (q (q (q (q (q (w 0x67c0a18cc28a63 0x340a581151582 0x148406e849b002e 0x7e41d3832f0942) (w 0x1dac6b186c30d82 0x23a08ac38d0f0a 0x330c0d0819f0056 0x13b426285650286)) (q (w 0x1dac08a85f90c36 0x1e1436086c30e2a 0x3741c68d6303f2 0xa92015c4a10ea6) (w 0x1aac46183f70f86 0xe2c426866f0eba 0x1ad4392878906ce 0x12cc39a85550b06))) (q (q (w 0xcd4298832f0056 0xcd4197897f074e 0x45647f8e068057 0xcd406e832f005a) (w 0x1552016c02b0942 0x188c705414b865e 0x67e213843f1326 0x2efc23d87151af5)) (q (w 0x22543dc8805033e 0x17403081190236 0xedc6ac88b900b6 0xa1446e87350eba) (w 0x45427889851322 0x7ec0fc802d0296 0x37418b83cb0396 0x16443928753066a)))) (q (q (q (w 0xe9c2c184a10056 0x1644063402d8966 0xb45e58e0700bb 0xac2c8833501ba) (w 0x129c6b8402d8942 0x381c5e580c78d76 0x3743378943095e 0x12840158591066a)) (q (w 0x120c4c5402b805a 0x31ac0338cbe805b 0x4566848b3481bb 0x5c24d83ef18f1) (w 0x13dc6458cbf0026 0x67e2fc8d408297 0x340a0d0c5f502ed 0x77c49685fb03e6))) (q (q (w 0x381a152c02b1156 0x17ec0a3438b8676 0xa941c588b2874f 0xd22152c5910342) (w 0x29d445c875d0cde 0x1d042c18725054a 0x6842998cbf1156 0x1582152c02b0b22)) (q (w 0x236c3a5855b074e 0xac1f78495054a 0xa962c881a118ce 0x4a1a4c5831ab1) (w 0x684152838b9a02 0x7cc0a342a58b22 0x4424d805d0ac6 0xa941c583f2874f))))) (q (q (q (q (w 0x16440d0802b074e 0x11ec1ee828a854b 0x16445e584f10096 0x1c2c60c438b8882) (w 0x160c1db43a78f02 0x164435d83a688f7 0x26a1c5c38b0882 0x1fdc1858a6f04fa)) (q (w 0x77c413882d15d2 0xebc62a88b305ca 0x22d400c82090246 0x22ac42e8883125a) (w 0x1764088838b0922 0x18540f981fb03f2 0x127461b8bcb09e2 0x16440158003054a))) (q (q (w 0x26e2c1875c8033 0x68400b800d0031 0x1c0a340198b22 0xa9647f80188223) (w 0x41c5c79b14c5 0x56401185288943 0x2b0c44287e301ee 0x7c0a944a79102)) (q (w 0x161c603401f82ae 0x50c12889fc895f 0xf462343bd877a 0x12ce660815302b2) (w 0x198a262c1fb0191 0x14c63a486270cf6 0x15063b5837f1635 0x395a2a1c4150a65)))) (q (q (q (w 0x8c5e9454b8d0a 0x564294852b007a 0x42c67c455182a6 0xfc41f9855a8217) (w 0x18462bf8cca8b43 0x18764e180671381 0x1912317c5f70325 0x1e6c511464f8cf6)) (q (w 0x195e3ce89d68ca3 0x2f22035c2e500d5 0x1f6c5748a71153a 0x15dc07880fd0fba) (w 0x82c10786688cb3 0x258c3a7843f0d3f 0x1b8600089a88d5f 0x108237bc6b50539))) (q (q (w 0x4409c46fb882a 0x221a09cc20f0416 0x10ac22e47338f42 0x1ad4323445d8982) (w 0x14aa260c20f0412 0x1a3c58e46478a16 0x28223aac20f0412 0x8245cf478f8f3e)) (q (w 0x44be47bf841e 0x6dc24b876e8f8b 0x144c13a874b1256 0x1eb63d685ae8f93) (w 0x9d43e485f50edd 0x6de3a58513036e 0x112a13ac1f31179 0x2be4319476f9406))))))) (q (q (q (q (q (q (w 0x1f3e1b387030f93 0x3ae07580f70f71 0x2e8207bc5f91741 0x1ca453147d58bea) (w 0x453147d780ce 0x1fee2808dce8ff3 0x2ba46ae80ff1605 0x10c45e948059586)) (q (w 0xff42328461093e 0x3a607487b0893f 0xc0978dbb0205 0x1eb45374103862e) (w 0x113a097c56f0a0e 0x293c293444f86f2 0x149e3968ac314ce 0x19021f5c44507d5))) (q (q (w 0x4a40ab47ad8d6e 0x332405c05f046a 0x134c2ae40cd8ae6 0x11145dc482b899e) (w 0x162469748358e9e 0x210628b8ca29077 0x310a423cd070dd9 0x1f3c29648498986)) (q (w 0x1cc45618a671be2 0x1bdc53087d88f9f 0x21762fa89ba909b 0x1fa2327c6270c9d) (w 0x1c2c2df47e9887e 0x2b8442e85f501ae 0x1a6468640d78a26 0x17ec6d748738b2a)))) (q (q (q (w 0x10c06b810e9137 0x14642c585351a1e 0x227635f8e6281af 0x227e35b86910ddd) (w 0x322f1c6930bc5 0x151221ccc670872 0x4ac5388dd1111e 0x13dc2768b6c8d27)) (q (w 0x22d627c8954911f 0x168245ec7a31c7d 0x231e65381410276 0x14d2468c007021d) (w 0x32cc6b148d98086 0x163c28985331a1e 0x22f645e897e91d7 0x240627584f516d9))) (q (q (w 0x26ac242c5930909 0x26dc370897f117a 0x24940e888de917b 0x186430f85fb111e) (w 0x25fa485c1a10396 0x1b8404549198d36 0x1d4c0a18b929243 0x10c62188460925b)) (q (w 0x33c24a2cd0116d9 0x25562f087290ad2 0xf8a4accb731369 0x1b545b3496186fa) (w 0x1dba4b2c37d0712 0x189c298866500b2 0x14c63a48b5d0cf6 0x9823b7c4f31999))))) (q (q (q (q (w 0x2db2130c2cd17f6 0x20d43f48b7d0812 0xfb41c949698a26 0x14d24b4c58b12d2) (w 0x150c42e896b81aa 0x25fc1218a011166 0x2fc43a78627106a 0x144c2c5896904be)) (q (w 0x16dc38f48b38cde 0x36606a80d90abe 0x1f621f5c74f07d5 0x26aa2dbc4150d6e) (w 0x1eca459c79f1166 0x267a4b4c06300be 0x156a4b7c9590f3a 0x156e3a5858f0a26))) (q (q (w 0x25b2022c0451975 0x1e844da497597f6 0x86a4d0c771117a 0x26844cf82dd0b66) (w 0x10fc4bf88b30cde 0x22f44da83930dc2 0xc8c5b643938ee2 0x9844ba876f1902)) (q (w 0x26861c9866f128e 0xe4c1cdc8070735 0x267c3b888bd136a 0x16440d048079342) (w 0x25fa4d0c6e11356 0x251c1c987958f2a 0x251c3ca4393900e 0x22f44da839b0f2b)))) (q (q (q (w 0x17bc5b6439b8ee2 0x267c4ba876f1902 0x1ad434787950736 0x2f2c5b6439b928e) (w 0x16440d081f91a02 0x6ec49245ef8dc2 0x269c13a85830aaa 0x2ea41c98c3709e2)) (q (w 0x1cec2c8890b0736 0x26d4370802b133a 0xe4e2f78771117a 0x26d21cdc48f15fd) (w 0x1e844cf45ef8f3e 0x26d44d583930f2b 0x26844a28771117a 0xe4e37089ab0b22))) (q (q (w 0xe4c3b888bd0bdd 0xfae33c83ea8727 0x30c2370c9010c29 0x19fc121406f80de) (w 0x11246af42438c4e 0x1b421e822e900f 0x145c0828538845f 0xb84522490b881e)) (q (w 0x26dc3cc896e928b 0x25d64d2896f8726 0x2d4a1c9c3930115 0x42454549199232) (w 0x81406a83f09343 0x17ba102c55b187e 0x9f431d45ef9232 0x26a610d89b48c77)))))) (q (q (q (q (q (w 0x1f840ac49ad9232 0x7ec41149d38b12 0x25fc3ca806511be 0x24940e689d300b6) (w 0x12dc087800f1136 0x3944a380330962 0x31e42298181091e 0x26b45708919136a)) (q (w 0x24641c989b48963 0x12c4460875c9047 0x22cc41189a50b12 0x123c2a18ba90e6a) (w 0x24644da84930a26 0x12d46b187948963 0x24644da89ad18f2 0x26d404584b1120a))) (q (q (w 0x223c59b44b19232 0x35640e581d111be 0x5040278589124a 0x22cc4d089750096) (w 0xe5408c849301ca 0x1cd428985431752 0x124c2478919136a 0x86c57084b101aa)) (q (w 0x2342027c919136a 0x376c2df421b801e 0x17e45b644b18a66 0x26ac37088238bea) (w 0x60406b804f0bde 0x26da06bc5ef1356 0x14843cc86e10322 0x26ac41180d7120a)))) (q (q (q (w 0x24644da804f0bde 0x35e0f18d82809f 0xb2c16a837d16dd 0x163c2c589a88303) (w 0x814648404f809e 0x646289858f1a1e 0x3fc102cb211681 0x220456188850f86)) (q (w 0x189c33f8ac68597 0xbc25b841e85ab 0x3a607a80e88bdf 0x237a370c0f11225) (w 0x17dc6fe488f861a 0x46c09087b29137 0x4863818aca8237 0x110e3a884431095))) (q (q (w 0xcb2177c32b05dd 0x1d4412287870572 0x5c5fc844a8657 0x189c48684cf1167) (w 0x234628e851b001e 0x107c48cc971002d 0xc3c3228643096a 0x2431387510b76)) (q (w 0x147428d85170e2a 0xca44688664861f 0xc3e3138751061e 0xcb4267813d1165) (w 0x1db4007890d0cca 0xbb4187871f06be 0x2462194c7510c4e 0x36243228643096a))))) (q (q (q (q (w 0xca417781070626 0xc3c38f8b950eda 0xbbe17686270ea2 0x189c1228cd904ed) (w 0x3792187c2ef002a 0x35419582770626 0x189c177801505da 0x190c14783148627)) (q (w 0xc4c160828f844a 0x1d4400a82ef061e 0x2fb2160c2ed0c4e 0x125c18a82770a3e) (w 0x190c2258d890d72 0xbbe00382270c9a 0x1e12187cb8d14c5 0x15c1958b2b16ca))) (q (q (w 0xbb43a88249121a 0x22a2189c6271b0a 0xb04189888300ce 0xca610486f68627) (w 0x28f228dc79d1305 0x1e6c4ed451d8f32 0x1dc45c645bb8f3a 0x25f237bc32f1cbe)) (q (w 0x112c48648b38652 0x2cac12287870db2 0x89c3268d89062a 0xbb43138313000e) (w 0xcbc37b88b3061e 0x92417783f0861f 0x199433187870416 0xb0417686270ea2)))) (q (q (q (w 0x362422183ee85df 0x89414786450066 0x89616082ed0c4e 0x107c32086dd0c29) (w 0x1c7c28f85b50926 0xcb42d1830f06be 0x92448680570666 0xbb431387510886)) (q (w 0x217a147c2ef0582 0xb04147831392a6 0x1852147c22504ee 0x1b7438f800d0b6a) (w 0xc3c2d183590da6 0x36241998419062a 0x89c32686450c86 0x189c3a88277051e))) (q (q (w 0xa3e11282ef05da 0x15c1f8864d0895 0x91436c832b121a 0xb041768627051e) (w 0x1e644bc428f85de 0xa3e14788b30666 0x4a09cc7550271 0x1c7c28a84150f5a)) (q (w 0x112c02b832d06be 0x336413b82ed0cc2 0xa3c09c86271782 0xfba02bc6d30ea2) (w 0x217a177c645162e 0x92417782271a3e 0x189c16080570cd2 0x15e3a8828f0272))))))))) (q (q (q (q (q (q (q (q (w 0x9241f8822705dd 0xb0431386650cc6 0x9263a8828f0272 0x15c221864d0625) (w 0x1d4414781390492 0x37e202bc2c10c4e 0x189c16082ef0442 0x2c198885e8273)) (q (w 0x212a09cc2c10272 0x32124c7510892 0xa3e1f784190da6 0x2c7c1478df90c89) (w 0x1a7c122822504ee 0x1d443348d1f0cc6 0x92409c82c105da 0x2ce2122c62700ae))) (q (q (w 0x191420c800d163e 0x1d4411283f1044e 0x92409c82c105da 0x15c12284450c4e) (w 0x8243df8d52844b 0x91421f82250016 0x189c02b82490272 0x146459f40578cf2)) (q (w 0x15e42c48a108273 0x113a112cbf51476 0x19c51d42458a0e 0x8ac71c4249945a) (w 0x3c46c6422b886e 0xb06362845e851f 0x82435a868f0c85 0x1240814209841e)))) (q (q (q (w 0x309c167831b003e 0x230c3f1882f0256 0xc7c71c8320803f 0x83e39287d68207) (w 0x106a167c67f1401 0x17ec49642838506 0xbbe0f889a285db 0xfa2187c5971599)) (q (w 0xed42a043138e5a 0xc6e28c87d4862b 0x1dba195c5990a65 0x166c2f1432f8d1e) (w 0xed62c887e88667 0x18421f4c5db130d 0x1cb41eb441b8cee 0x52e276814a87af))) (q (q (w 0x35aa04dc7250135 0x1c2c2a544438e5a 0x117e3a788c6889f 0x8aa06bc58501ad) (w 0x160c6e2422b8092 0x150635a884c8a3f 0x602293c3fd0a4d 0x47c096418183ea)) (q (w 0x4b639382e2823f 0x11ea171c7450601 0x1c941a443018e4a 0x1163a280448693) (w 0x131a23dc69f18a1 0x49c40544c78996 0x5a629f81688997 0x1f3a29fc56f16c1))))) (q (q (q (q (w 0xab405a454b81f2 0x296205ac0cb0186 0x294a061ca1f0cea 0x2722156ca590ce2) (w 0x272a2dac9bf0cea 0x176e35386a511ee 0x273a2f1c0f9136d 0xcd45c646118f32)) (q (w 0x1a7e03386108c8b 0x181c5528a0d127d 0x181c47e861a8d4f 0x1994155824a8d8b) (w 0x17dc0eb424b8dd2 0x2e3419d899a83af 0x19c3cc8637136e 0x1e8435342ab8ada))) (q (q (w 0xaac3ab85210a7a 0x1a7e34f879900ce 0x1e84374c0671c61 0x19c3cc86f79336) (w 0x19c37b469f8d3e 0x134c552861a8def 0xcbc71082ab1bfa 0x181c5c687a105ba)) (q (w 0x273c4cd869f09f6 0xaae3cc80670dee 0xaac03387990559 0x9ac36d42ad808e) (w 0x169c18f469f8d8e 0x4ac17280d30a7e 0x1dbe5848b568def 0x7e419a83c9050d)))) (q (q (q (w 0x1812136c26d03ae 0x25943b983e3154e 0x1bbc35f849303f2 0xf8c1b380d2850f) (w 0x2a9419d8aa7136e 0x2474079820d127e 0x14f430386bf050e 0x1bbc4be856d0a0e)) (q (w 0xb7401484fb0cde 0x1ba44e782ad171a 0x11c155899b0f42 0x1a9a143c0670f32) (w 0x9b448e80f3041a 0x1b541438dfd0d8e 0xb743778e210052 0x1e645c687a11336))) (q (q (w 0x1d5c03385210a7a 0x11c337856d0a0e 0x83615682ab09f6 0x112c00980531609) (w 0x388c1108e4684db 0x19c32242878c4e 0x36ea155c0670c22 0x1bda156c53f0b4e)) (q (w 0x2e3455282dd0bc6 0x18dc3cc8a5f0f42 0x83c03387390c0e 0xa1c315856d0eae) (w 0x1484023866f000e 0x83415583170006 0x34c07c82ac8557 0xaac04540d38256)))))) (q (q (q (q (q (w 0x19bc0338521050e 0x3324003820d008e 0x1e64601428780ce 0x11c03382870557) (w 0xaac0234287841a 0x34a155c20d00ce 0x2a943ab820f0e72 0xcec16e89b70c6e)) (q (w 0x27bc4e787a1171a 0x1e6452f8a0b1336 0xa1c155862b0c4e 0x15b4033853d0c0e) (w 0x34e10680470cde 0x34c061c7990185 0x11e0238067041a 0x2892069c2dd0369))) (q (q (w 0xeca106ca3300ce 0x83e0ac8157024e 0x17c3dd83b31b99 0x2762107c20f00c6) (w 0xa1e4f289d7008e 0xaae39583791535 0xab61a7834d063d 0x89c110821f0495)) (q (w 0xa74313874f0cc6 0x34d210fc6790fb2 0x21242a342278d1a 0x92e09587470b5e) (w 0x52a14ec4f7115d 0xd360fb861f17a2 0x7dc0338bd11469 0xa76276829c869f)))) (q (q (q (w 0xd3e0fb834f0c3e 0x164c1d9c7a114ad 0xd3e0338a35069e 0xd3c1e4c1ff13bd) (w 0x22bc2fc861a869f 0x28d40fb829d069e 0x17d463f429d80ce 0xa760338a35053a)) (q (w 0xa74513858b0699 0xd360008a34853b 0x1a6c4c9429d853a 0xd342c9874b0ec2) (w 0x13b63d089de869f 0xd3c52b817903f2 0x5e41c684ec82f3 0x2ca20bcc34f14ae))) (q (q (w 0x5e445784ed8bf2 0x26ba0bcc34d0342 0x1c943938a270216 0x15b61a78a57069a) (w 0x16be27a8e3b115d 0x1f72302c34d1836 0xf4435083fd0a96 0x26bc66380f91496)) (q (w 0x285c2d78769045a 0x16442c58a270c36 0x295c0bc8567069a 0x8b614e88f3069e) (w 0x48c624830907a1 0xac1c689c90e76 0x24e40e8822d13be 0x285c032861b0c0a))))) (q (q (q (q (w 0x5e42b3834d0b22 0x23cc1a78a570ada 0xd3c1d94179853a 0xf22116c1f913be) (w 0x17e42fa88af0f42 0xd3c52b822d02f2 0x380c13b4179869a 0x2d32116c71b05e2)) (q (w 0x1ad465486e70992 0x335c16e83d10cde 0xd36000899a853b 0x77c51e85fb127d) (w 0x134c34f434f8452 0xccc12e8b571c3e 0x13ec2cc82bf1bd2 0x1a6c688870f061e))) (q (q (w 0x1bfc63d876e8667 0x1342a689f908d6 0x13ec1998427078e 0x235c41688750bb2) (w 0x166415f853d105e 0x15dc67343b38d36 0xafc52c83b3143e 0x36b451783a10b32)) (q (w 0x21d42ec87410256 0x2e34531899b105a 0xd3e4db834f0796 0x20821d9c6991a69) (w 0x25a421843c9992e 0x142c22e885717a6 0x10c62c086f90a12 0x13262838ab71791)))) (q (q (q (w 0x34aa2a6c34113cd 0x3e45e1456d869e 0x1816242899a8b5f 0x24fa322c06511f5) (w 0x19645b8891d1aaa 0x1a7c5c38a1e8d3f 0xd3c114882d10ea 0x28bc2cc8b1514b2)) (q (w 0xcfc4db834113ce 0x273c3028a3d0256 0xd3e4cd869b0672 0xe7c49f81ed0ad9) (w 0x37b448e87470ade 0x26dc3028a3d069e 0x273c1a089e7067e 0x8a22b6c99b0672))) (q (q (w 0x15b450f83bf105a 0x1d1c1a785e30e62 0x273c3028a3d0256 0xcfc19c89e7136e) (w 0x282c52f899b0682 0x15b619e88bc869f 0x18161a7804714c5 0x1a7e4e783351335)) (q (w 0x298c302879f1491 0x1afe15d80c48d4f 0x4ac541836f1815 0x1cc42b485070e8e) (w 0x297c6d581e501f2 0x1a9c3028a491416 0x266c353854d1336 0xdbc19f88bc86df))))))) (q (q (q (q (q (q (w 0x1d722a6c6a71336 0x29c446085470dea 0x45c02982bc8ad3 0xc9a029c679048e) (w 0x14a429585090a16 0xc9e710898c848f 0x119c0c38c890dae 0x258c3cf87a11462)) (q (w 0x2f4a302c7850ed6 0xff42948bc3095a 0xa4425c86c6895b 0x29d45388c228973) (w 0x1e7445e46a78e8e 0x1ba63ab8959133e 0x1032052c2d90149 0x117424f42d980e6))) (q (q (w 0x3841b0871e881b 0x26d419a879481c3 0x26a21b0c97f0dd2 0xa445f0449f8dd2) (w 0x1ba43ca89b48523 0xd2409189248deb 0x186c2aa81cb03e6 0x127c37a873b0ee6)) (q (w 0xd844ce86e9136a 0x251444789048def 0x1e5c35d81ff0d92 0x30d43cc8701136e) (w 0x208c49283af0246 0x233c37b85d90bf6 0x230c45c882f0fc6 0x1cec02789a70136)))) (q (q (q (w 0xd844ce86f5093e 0x248437489b50b12 0x248237bc6e9136a 0x127c37489b50bea) (w 0x1c940c989b68df3 0x127c37489b50e42 0x1da46638b688e03 0x127c37489b50326)) (q (w 0x230442984650116 0x19437c87010eba 0x136c280890111be 0x1cec4d285890dee) (w 0x267437489b5093e 0x1ba44da839306c2 0xd8627a889e8327 0xe4e37489211369))) (q (q (w 0xe4c02785410115 0x2fc44bf82dd06c2 0x26d424f86f504be 0x13e4b781930dd2) (w 0x3122045c1270cd5 0x37ca0c9c06503a2 0x126c21c425f89a2 0x127e3388a348727)) (q (w 0x892335caad0f05 0x161c51887571b32 0x2eb22c3c5831442 0xc8c6354115822a) (w 0x1ad434883610f1a 0xd864b1837f1912 0x19dc51a89b31421 0x2fec1b08a330ce2))))) (q (q (q (q (w 0x26344b1837f1912 0x2b3c57488bb0eba 0x1c9c1b3838d0dc2 0x359a1b0c02b1386) (w 0x198451a46e19b02 0x1bb4212847d04c6 0x16c33786710b46 0x1d743fd850100de)) (q (w 0x84448988ed0a3e 0x7340e887e11172 0x2c644168a75161e 0x2a9c49981df0246) (w 0x1e2451986bd0d76 0x1c9c3ab89630612 0xf8c1cb802b1386 0xd8416e8a2101f2))) (q (q (w 0x34240ef406f931a 0xeec33b8933175a 0x36640c38a331422 0xb741f1806f0072) (w 0x270c4b18361131a 0xcec4c6406f8056 0x28c451e806f009e 0x1e843cf879913b2)) (q (w 0x127a037c5870e6a 0x1c2c519898d0d52 0xc241f2838f06b6 0x19bc4b1838715b6) (w 0xd2458c804f06c3 0x244c0e5858301e6 0x24cc0918c2d03f2 0xac4e1806f03e6)))) (q (q (q (w 0x13c69481de871f 0x7e4489875b06c2 0x1bc0f989330246 0x25a1b0c02b1386) (w 0x53c2ec827d00c2 0x1f843fb8b87159e 0x209c416822515d2 0x3c40ef8b0f025a)) (q (w 0x127e1d781230eae 0x161e3ab86050449 0x161c0c983271421 0x1aec63587230dae) (w 0xc243c487691466 0x127c027838715b6 0x244c0e589f1146e 0x30b40fd88ed03f2))) (q (q (w 0x1bc0f989330246 0x61c166802b1386 0xd841c78a2112c6 0x3942b3853480df) (w 0x1f0c45d8acf0eba 0x28c2193c89314ce 0x3082037c06f0f3e 0xd8639085830baa)) (q (w 0x147219dc33b009d 0x2acc181438f80de 0x3fc24fc2e506e2 0x11b61c7846c81ff) (w 0x1d7228ec387009d 0x1f8453a88c10de2 0x4a2c3c73b0fb6 0x2f4207bc31b01ee)))))) (q (q (q (q (q (w 0x60406045a38b16 0x4ac29f40c186fa 0xdf20c0c7311b76 0x4508437d8776) (w 0xbcc09e832c8a7f 0x19fc3a8824312a6 0x18163138e028487 0x2192330c5b7185d)) (q (w 0x9dc33085150eda 0x18163028627129e 0xce40008b8d13c9 0x181415c824313b2) (w 0x253c1678d15099e 0x199c68788868487 0x28f42a68a2e8573 0x181619e804e859f))) (q (q (w 0x3e42e5812b12a9 0xd043cd834c8d53 0x1ba64398341131a 0x252237ac3411311) (w 0xf6455383bb0d72 0xf6e1ed896487b3 0x1ba61a086e91311 0x1bde4c58b531319)) (q (w 0x22341a08ad7131d 0x1ba637486f50682 0x120a304c6090dcd 0x1c2c3c2448390e6) (w 0x120c4c58c1507ba 0x1be61d7806a8907 0x1ac421dc7650875 0x263c0fc8cfb1206)))) (q (q (q (w 0x262c34c83e10cba 0x120c4c082e51336 0xf8619b86e90dea 0x197648181f919b5) (w 0x3344c7470186f2 0x20841d787e1050a 0x197407882ab00d6 0x1c044c0898d05ca)) (q (w 0x2d4c19b899b0e56 0x1ba41e5848307c2 0x18141a086f50d32 0x120e2fb8b3087c3) (w 0x1b3411982990551 0xdea14cc3ad0542 0xc8418f82ad053e 0xaa621e84788543))) (q (q (w 0xab619a802b1991 0x10f602785551b4d 0xb3a32ec2d71139 0x217421c46cd8f32) (w 0x1d4c2c8813d177a 0x126c2fa8d38827b 0x1aba374c51301be 0xb8426246af8d06)) (q (w 0x1ad413086ee898b 0x204c04f46f58cf2 0x1c542de83630a72 0x1e7c4c7409f8346) (w 0x1be000806e86c7 0x14e619a82ad06c5 0x28ca2dec0011461 0x10f452e47018002))))) (q (q (q (q (w 0x113c663443d85f2 0xda453642d585aa 0x1c6e05f856486d3 0x68238fc593131d) (w 0x106400647218b26 0x1d461a78a488833 0x38245b585810a59 0x26fc4e3804f0e5e)) (q (w 0x13c3978b6b0f7a 0x13dc30f475b938e 0x56426a87dc89ef 0x102470344d58e5a) (w 0x244403389128f0f 0x1e563ce87508f1b 0x260c3d6c79d069d 0x2743a48d11005a))) (q (q (w 0x34d419c83370d02 0x1eb23ddc681013a 0x2d1c69a89b90c3a 0x1d2404e86811a22) (w 0x2d1c5c7461d8f76 0x1ef619c87bb8c3a 0x1ef44c187a30c39 0x287a30ec7bb066e)) (q (w 0x111408b453f8a7e 0xcfc02747bb8da6 0x1efe11f8afa8f7b 0x1f3e289858f0a65) (w 0x1512020c0410495 0x120209ac135085e 0x92e23f8117129a 0x80405685c5048d)))) (q (q (q (w 0xc56184470406 0x2bea056c729062e 0x11ec55c83e5017e 0x2fe3408749071a) (w 0x8064c483fd1315 0x80e27884e7185d 0x92a0cac00d0329 0x13da02ac04b00aa)) (q (w 0x14bc384424b83ee 0x19c4ec442f8c66 0xcfc28d447b93ae 0x164c4ec44e7809e) (w 0x1c7c4c644f193b6 0xcfc27387510002 0x13c19e82bf009e 0x13de3cd89e689cf))) (q (q (w 0xcfc3028b8309cd 0x4c0ca44e7809e 0xb3c2ca8a1e8b8b 0x18142cd8a1e8c0b) (w 0x14fc2ce8a308c0b 0x189229fc0010ee2 0x1e8c4ea4625991e 0x164c2ca8a1307c2)) (q (w 0x24cc1cb862c8e13 0xb940ef8b350642 0x1e8c4ec462d8e82 0x438fc98d0682) (w 0x14fe384853f0fab 0xa5c3ee83190471 0xc0ed849f100a 0x9b211cc0f9062e)))))))) (q (q (q (q (q (q (w 0x1aec40a8c6b0bee 0x7b44ae8ab91bde 0x46409382390f1a 0xe8431e8b11183a) (w 0xb41fe834109e2 0x1f5451885991442 0x1d2432581df1266 0x14fc229856705ca)) (q (w 0x4519872f12c6 0x9b630e874109ce 0xf943c687bf1571 0x2f0c1b384f1153a) (w 0x3e462786890682 0x28c42cc8a21005a 0x258c29f85670e92 0x2ba427380011466))) (q (q (w 0x9b4413871f1586 0xc8c06e426d8002 0x184c29884d3052f 0x9b429f84530b3e) (w 0xa5e14b826c8633 0x13442678dbf0c59 0x8c426b862c893f 0x29d424f8bb50cc6)) (q (w 0x1e141b38a6f1032 0x187418b874901c2 0x4510867b0c4e 0x24ca070c4e705f2) (w 0x72c1a18b1903e6 0x1b643328531047e 0xa5c070876b04ee 0x159c30e83170632)))) (q (q (q (w 0x189c1448a2112c6 0x14fc229859f0cf6 0x139c17c800104da 0xb546ec40e18e92) (w 0x258c14480e10d82 0xbe4000867b0c4e 0x28c2070c26d09ce 0x9b4070859910f6)) (q (w 0x2d444eb40e18002 0xb54073426d9252 0xd045c542898652 0x164c51180010dee) (w 0xa5e34080e10b1e 0x31d216ac3411315 0x29bc1b387890c1a 0x23144368b630f86))) (q (q (w 0xff467f89231286 0x2c644c885cd01f2 0x2fc481431983ba 0x159c30e83191286) (w 0x139c14b82890a7e 0x164c1a0898f0682 0x2e9c0e740bf81c2 0xa346a641cf92ce)) (q (w 0x73e4b38c1b039e 0x47409382391621 0x76c4028a7b104e 0xe7c49a81cf122a) (w 0xb9432589db0742 0x73e39887410ace 0x84428c871b04c5 0x22d41828c95185e))))) (q (q (q (q (w 0x238c3e188bf05be 0x16c032886d0f46 0x346c4628d730232 0x1a0439880f905ca) (w 0xc5c1a183fd039e 0x163c14b80bf05f2 0x139c29f80e10b26 0x189211cc7490c3a)) (q (w 0x32546178ba70da6 0x1a042c785930e92 0x20b43f080d68633 0x46411888e30642) (w 0x30bc18c87bb117e 0x253c4848c1b051a 0x1a04070853f05ca 0xbe430e83170686))) (q (q (w 0x1e8c136823909ce 0x159c3a483fd039e 0x3842c785930a7e 0x2fc1a182970e82) (w 0x139c17c861d062e 0x35c1628a3e81af 0xa240708593017e 0x2d6440d897a817f)) (q (w 0x48457840d780c6 0x552090c21501c3 0x35a0e7c82d0fc2 0x2fc15f40d781ea) (w 0x7ec0a5861e817f 0x8e60f98d568297 0x55414f803f1435 0x21dc41787e31522)))) (q (q (q (w 0x15245a7837706da 0x3e4283856f025e 0x290c51187470256 0x1a4a01fc2e51462) (w 0x29bc40c8a7502d2 0x5a62b782e5025e 0x9b64c5812f1319 0x3a442a877500d5)) (q (w 0x188418f8845104e 0x130c334822b086e 0x192c2a48547084e 0xb9418b80030e92) (w 0x181439585670d0e 0x139c22980bf1576 0x187409587470462 0x84c1b68a1a8457))) (q (q (w 0x2004074830511ca 0x1f0c6dd8103053e 0x192c1158877105e 0x1cac17283170006) (w 0x114c05f8abb0c0a 0x1874095874709ce 0x192c3cd803e81d3 0x18142ca859b0b3a)) (q (w 0x139c22980bf1576 0x176c514403f8c3a 0x12411580e910e2 0x187418b8747007e) (w 0x2aec2cd84e705f2 0x1ea41f089d881d3 0x18142ca859d1462 0x40e22980bf1576)))))) (q (q (q (q (w 0x176c0aa85d10081 0xc5c07c852b0b52 0x4ac3a3872b05f2 0x178451140419586) (w 0x20b43f088750082 0x3a41908525104e 0x40c3a3812b007e 0x187427382e50c96)) (q (w 0x18142cd859d0ace 0xfe22980bf1576 0xfc08185070ca1 0x2aec302859b0b3a) (w 0x194201fc453017e 0x2aec302859b0b3a 0x2f2020c453017e 0x28fc313816906e6))) (q (q (w 0x1d2402086a9131e 0x18142ce86870c3a 0x139c22980bf1576 0x195a01fc103007e) (w 0x275a020c98b0682 0xd042dd40bd85aa 0x1e8c4f340e9931e 0x40e4cd8341017e)) (q (w 0x381a0b4c79b017e 0x7e45e884e5157e 0xa262c982be8457 0x1f74350407f80fe) (w 0x2fc2dd8750852f 0x1fe0b4807f0512 0x1e744ec42899692 0x2fc03f8a3d0512)))) (w 0xff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,76472860093845647872565441),(15,7646768028665764955181763879239708),(19,1139516819469754525),(20,127007486189744),(21,139103321989303),(22,139102583947432),(24,8560320698775210991749),(26,626461740326408911024217202788),(28,139103590588585),(31,16711999689),(32,136903425761364),(33,810733704968315012),(34,886458763716739102561779728391),(35,123703179010133),(39,1474612),(40,3247018808627060711455),(41,71939609694261269792940167),(42,574474001738252496559116836999),(43,127008962437301),(46,1013428127551529120),(51,16979255381),(53,35062058781549237465686036),(55,139102583791737),(56,5030552625516973389041000359534712),(61,9335079440773625217212),(63,16711999574),(66,76471494859125663271723153),(67,62871706577752443885592712),(68,93098061459272188503171076),(69,10330573038180423073799),(70,1013428677307007135),(73,1139538264443068584),(75,389300641935207681905832873525591345864708),(76,1026913082138239049),(77,1693419988264484949),(78,136904230830134),(79,341682879392914157992691580511898200866956),(82,102266460979345),(85,6247608631150426571731195434278962),(86,2556296109414357666440009195067486707859969687751137599494),(89,557140121105045931358617329814),(90,515045321926098099812703469702),(91,136904230830144),(92,9150598493085333971064),(94,136903425425472),(95,16980582631),(96,3914973043807021634220462145896584),(97,1135033563357323369),(99,9335097460119400095905),(102,10330613578273650876436),(105,8412616123651780976745),(107,30528623901018272754302981),(108,609134811717862121814629720211),(110,9335034403677772824780),(111,9076811512392852299977),(112,2109620689267213655194331299217428),(115,139104932896936),(116,136904231067744),(117,1824004582758588422),(118,30830043577577798159613956),(119,4827783005190447967763901656973446),(123,74357239914028594649202823),(125,11363649242107862032389),(126,10330573033780631748628),(127,2352969983477604496554597858672669),(129,1135044010798186593),(133,1013428127954018461),(136,819742003734659205),(137,116560313417877),(138,299617156656059776273589116966),(139,1071984270166769830),(141,1787965338030366724),(143,8052963399303364421297108674666500),(144,2109620689267213655194331299086341),(148,10367601624420723245078),(150,299617156656059771324243091478),(151,3210116313280722427957),(152,8194856086002234362810171000070164),(153,626466576952128180762137075892),(154,103366625961301252696891399),(155,212945636025492529259076435972),(156,9335160511064878801074),(158,68010010372119423368839315),(159,1035953269896061033),(164,117659959279767),(165,68010121106634758406938708),(166,92369446412309),(168,139100369043618),(175,2393557084698662332589892580884502),(176,76473007681314534593249460),(178,389329884951174371177438964367626783047694),(180,16711999585),(186,954873081829687305),(187,1139534415682822360),(188,1139537164662710374),(189,1139514613868953628),(191,74961702787801061480702072),(192,19608263120859801332292529906728214548),(195,139101174349986),(200,1121518367436087458),(201,2454463750953809558990972715712529),(202,8043730788922128744582),(206,14905446627756126617644),(207,8302007728900203085969),(208,1139534415481471191),(214,1062977070509138065),(215,2454463750953809558966782721662984),(218,1026930677478531177),(219,623997043918618371249631985827),(220,89620802142363),(221,2454463750953809558981077178245140),(222,7563957791726800871560),(223,574473094970082798742581878982),(228,84628054391824422818545693),(231,1400667864100405256),(235,1013430326641549469),(239,170427993727007),(240,105563720646689),(243,9187491964187369340992),(255,139101979811997),(256,954873083440439365),(257,8302016732800520552512),(258,56498437090248258125246050279507599380),(259,1013428127148531847),(260,139103590490275),(262,1139536064413335652),(263,1012719580189823891987524673568),(267,1013431975841890449),(268,9187519006128649609381),(269,98966516703367),(271,589330793846625478553500041397),(274,136353804779609),(275,136904567431383),(276,1396163717603188789),(277,8302007728899263627421),(278,8449433042908752453794),(279,69218862422775455957721223),(283,1324087980348203014),(284,1013428677844148383),(286,1044961022799651021),(289,4685803659364171135509803912446016),(290,37782178881774034973245469),(291,56494542842844045061542538519756570630),(292,1139547059529613432),(293,1013428677172764817),(294,1035923583082487942),(295,1022570210552941657016003649558),(297,3481929),(300,626465972489218372897861058729),(301,139102516584605),(303,126457260597391),(304,1139536612759576738),(308,1806001728584532012),(310,64685353525513138028863541),(313,1396176913219117109),(314,8302007728900270465183),(315,102266259734690),(317,3969701444668359264244805556172129060753260593),(321,1207024624592855044),(322,1013402285940146206),(323,9150598488138068787264),(325,139101979844796),(326,9335092945522240274589),(327,10330573027183561941000),(328,130302598029444),(331,15348087426230092202001),(332,8620910540316193182620555850170415),(334,76473044552275886439604329),(336,421970740409485156754903997205410333556758),(338,9335065929424383320257),(340,70125667467950870096281735),(341,1387177408264028189),(342,123708011634809),(344,1139534415078727881),(346,8560262142083443753095),(347,549707643026093256057979797638),(348,65289853518026862714994752),(352,139101979812013),(353,180759194819677270513513791497),(355,1013430327178428575),(357,874020730163312012124980944925),(359,138552828133500),(362,136903426318420),(364,70125667467949770584432773),(369,8376907544552654404374835960995895),(371,12618104422856315822099),(373,3247018816873397895199),(374,1013428127954034847),(375,8301967182756440096913),(379,123709958062285),(381,9224371956382669693087),(382,841827035254919523731119710245),(383,1387141674136010772),(384,36574359943365020627402760),(387,19275672069133640936976286897315938316),(388,16980418748),(389,1387155418031472676),(390,10330573038178678259729),(391,1013427028241260745),(393,13134563722822712729673),(394,9334921798841399500947),(397,9076811514592278274183),(401,16980418779),(402,8215069162499987888064353257275398),(403,59321119985118839493989824950562119733),(404,139103724937379),(405,1121520016569286852),(407,125907840344240),(409,623997043734141922212964778153),(413,12953395252),(420,36574359943365020627419156),(422,11275305047),(423,138555177050236),(424,124825354434388248360312836),(425,1270082716897075218),(426,7084410015749225414812),(427,16980295843),(429,16980074677),(430,869298093987192865),(432,309521582963614157203554164765),(433,15033761913),(436,1387155418836852789),(439,1134975281657454645),(445,307041168638452088749129244700),(446,7121303503895436451997),(448,1117020816195649608),(450,8781695141207319584934),(453,138555109081185),(455,117660697174102),(457,8043748803320638677191),(458,8302003224199252115602),(460,8486529217774857560160),(461,123160269267102),(462,7932955736241568268311),(463,35666558688430239680733215),(467,9335115469570778382486),(469,812120101421584147896101642248),(473,136904298913993),(474,1040455223410761924),(475,299617157098853705928763670536),(476,136352864346197),(478,532369531816799009435353890975),(479,71282244885533473440121005763304013844),(480,1265558228562272309),(481,105565935550622),(483,1035950524204638342),(484,1391629878520086536),(486,139104060186785),(488,1035953272043544681),(491,107598382910852910686052425),(492,70126184071352828885745823),(493,623991906020791995925701869725),(496,16711688264),(498,16980402364),(499,307041169819187842248950194204),(500,1139548709803647145),(501,127008962699471),(502,125908511531209),(503,887298196832829572),(504,896305396087570564),(505,950348591616016516),(506,124804368744580),(508,9335174023512558469308),(509,1013431976446140573),(512,6896781871368011104488712401494036),(515,10330613577174005055510),(518,20942606168314005704460260651860771315353106496140143480602628),(520,4464503911994198581277),(521,626468995062089370050976153762),(522,1031444175731146949),(524,1031444175261311109),(525,99136381775375726545518600),(526,1026937276964864197),(527,954875284611965060),(528,1026932878649892996),(529,1026937276696404100),(530,1026937276964839556),(535,20273120547287931907608586984765292594),(536,32704756601788517444756623521200286780203114971140),(537,136352395354232),(538,4990042280206309504225031536951430),(540,8043748802220925706402),(541,4612172453919945277469),(542,524933728010863409185039843350),(545,107598235323386772274618404),(547,1032478869355378396349382189109),(549,963883583378350214),(550,1035941177416278150),(551,9335183031808640229538),(552,1035945575865442438),(554,139104999710881),(558,59489605733910268203474826212166672452),(559,69823657410009289765150852),(563,139102583783488),(565,1031448024021803144),(566,14362288214),(567,16980123821),(568,128108607766600),(569,1008912430745255990),(570,8560262141533687955592),(571,1139534415481462938),(573,1139528367697559616),(577,9224385467181551575197),(578,136904298913961),(580,123709488226464),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(592,136347495702615),(593,13134604256868827963460),(595,13023815695588877664261),(598,462802131894104388263474821567616265535492),(599,136353669718105),(600,41542878105493658759592678039093420166),(601,56497869158021764166173666021795430420),(604,138554371768461),(608,139103590449315),(610,8301971688004395319432),(611,34730280319139297086324912641604313245),(612,2353014556271264705351282738774036),(613,292184982358160571563046600711),(618,42040648717225507789936767257037406216),(624,136352394838070),(626,123709555318944),(627,16711999540),(630,123709555400911),(632,9187455935386055524416),(635,138551350796352),(648,14757800630218742456338),(653,12886278269),(654,139101174472756),(655,10330721663565061865480),(659,1032473428561973812063675949092),(660,12544200349672429617172),(663,3481957),(668,12953510009),(672,76473081517828225705246889),(673,8449590689239293116622),(674,12617996333166656798742),(677,8458391233818422917851851967201333),(678,138546787311701),(679,1751936540138848260),(680,462830544345350767486204230092772622991380),(682,98966516178965),(685,1121518367436087494),(686,999917878962077846),(689,1013428127551529110),(692,8681893885409724608926462415396886),(694,136902150684724),(696,1139536611484385437),(707,84931503408416281153953814),(720,609133602681357510002217107588),(721,1013430327111753888),(722,123158188204128),(723,869291495843684413),(727,102762421305909871135760437),(729,626467785877943291241995747504),(730,8486403093895547002934),(731,8523427206229543993549),(733,15033958525),(734,139103255052384),(738,981900731069595794),(747,9334903781686459678748),(750,14610298741271156064322),(751,139102919336093),(753,1135006070466060309),(756,67132261031769992436841700808414363654),(757,16980336828),(759,116561655931021),(772,71335183682464945920147630),(776,138550679904310),(779,8302003224201131188381),(782,16711999542),(788,15436906723),(791,9335065931620386021460),(795,3247018816873397919775),(796,9187491976835109216406),(797,881448370804924729786653712429),(802,1134986279256662025),(803,102762974726248130400124947),(806,8560320698774204096645),(807,1121523316177797284),(810,136354877857879),(811,116561118470228),(812,31133049917344037193621526),(813,1076488417469587590),(814,1044947826982265005),(815,138555176222784),(816,69823915673432424395046976),(819,118761551470739),(821,76473782525626025237815458),(830,1040457422299799716),(847,138551418126390),(848,10330573038181094162449),(849,1648378493358686254),(851,124824837894019089818902550),(852,4612122915425703354421),(853,36574359943365023043649589),(854,8560262142083443769477),(855,127007083225174),(857,1639378441399271468),(863,72240992360238507778736264),(866,8302034746648736022556),(867,1135037413527748780),(870,138552828133497),(872,11363739315200122454036),(877,131407076245678),(880,9335011875782755852436),(884,74357239909523895107526819),(888,1396180210076278806),(890,9335092958718997307554),(892,35062058772539289297477652),(893,65894316409826377138217092),(894,8412688192243150454984),(896,139103523487844),(907,118761551274131),(912,1139547610023682263),(921,864771401797632121),(936,138555176222816),(938,125908377215139),(941,59157542396255108832703243204459929654),(943,9335174033409236967624),(951,9298230997419579539653),(953,1013431975909269661),(955,1393954483208468545276599381456186535232176150),(963,8043739796121182576808),(967,1116972980930379873),(970,138555175993409),(982,138555177050177),(983,3210116313280386695188),(984,1769950938648330244),(985,1787965337157812228),(986,1873545825645395976),(987,126033542186047456325828627),(988,1823994134176776196),(989,1044962121573064870),(990,16711491636),(991,9076843046387410395305),(992,3514653),(993,3547445),(994,10939760727),(995,21763099804354644795244548),(996,881489779465779627476426440772),(999,136903627808964),(1000,299617156656118337360852336660),(1001,1751958533056086060),(1004,129757876101316),(1008,3514649),(1009,3547417),(1014,3416349),(1016,2454458795566506023752210066104342),(1017,3547421),(1019,3514655),(1020,136347764326487),(1025,103371385288826814867349526),(1027,8523368657784918950023),(1028,1139536613296603300),(1030,1783483730447679532),(1031,14942340130748496445506),(1032,1819512527466643500),(1034,1108012515215138985),(1035,16980475965),(1037,2531609),(1038,3449141),(1042,10330573038181094178833),(1044,3449143),(1045,1076479072627450006),(1047,3547447),(1048,1116978477548609557),(1049,8301994210401719582854),(1050,8523409190731657134287),(1053,13872496543862660603957),(1054,139103590449321),(1055,30225949719762040749342724),(1056,972894630655205523),(1057,9334921800490532733085),(1059,589329584920792344876689965190),(1064,1387155418165714980),(1065,3514697),(1066,126035018231867610875183154),(1067,14610298737421724516418),(1068,130568490055422470280331314),(1069,129359564235807841105625138),(1070,9076811514592278274198),(1072,1026940575633997924),(1075,3449173),(1077,3514709),(1079,9150490364358582894712),(1081,16711868617),(1082,3514711),(1084,11364333886018043682836),(1086,139103590424733),(1087,981897982156275784),(1089,954843394345042004),(1091,864771401797632064),(1092,1134987379439861884),(1098,3383655),(1100,3137895),(1101,76170628674970787597508732),(1103,1031438677635891369),(1104,37480722203628425615786021),(1108,963850593599782998),(1109,819735405523927094),(1110,124826092412252981700476978),(1111,1035947774888738918),(1112,1008886589873487968),(1114,1139538262832316561),(1115,1139531116745236680),(1122,436895897662758920),(1124,1117002668415320073),(1125,262474421489161483201370275844),(1127,3383679),(1130,117277168147375130702946308),(1132,65289853518020263967645828),(1133,1117012568181407864),(1138,11363757332347545362452),(1139,75264118746180302954217619),(1141,626472923923357118407934222493),(1150,869283245211238428),(1151,123709488226505),(1155,31133086873891925379137543),(1157,1031441426146369683),(1167,136903627808937),(1173,75264118773201901591314632),(1184,126033763704625420093005844),(1192,1139529467276435661),(1195,7674633752569565028488),(1200,58337681351883070110957725),(1204,1787969188669833225),(1205,972894631594483859),(1206,9335083936125573103778),(1209,1008892084880941089),(1211,299617156656059775173943246868),(1213,11363649242107861958661),(1227,123709957595281),(1240,626473529124141192270933729400),(1245,9076798003793396162710),(1246,8302007721203017785480),(1268,70126147096801536703266948),(1275,1130520614391619717),(1276,8560302678878136598664),(1277,8412616104406569263134),(1278,7932955736241568268438),(1279,8412616117600708796470),(1282,8412670170691841892436),(1284,1116972980930379896),(1293,32040297616812779986280454),(1301,1031443076219117701),(1330,14905446626656480772125),(1331,3416421),(1333,108313439240333),(1335,1387155418501275701),(1336,3383639),(1338,3383607),(1340,292180447927025258976732430356),(1341,292180448775607012665684394006),(1342,30225580658762184805892100),(1346,138553766912117),(1347,1026935627428962436),(1350,12617996333166656643094),(1352,11437512784544503603222),(1354,287233222348656069942127812628),(1356,7969952822025367494789),(1360,1067469668241670228),(1361,16980566252),(1362,9297884160865784561694),(1363,869299742987010207),(1364,108203214782563847118823494),(1365,8006751685094735937600),(1367,9150310206077084893214),(1368,2531613),(1372,139099899183261),(1374,2231322579063310946033274303594518),(1375,123709555335328),(1377,3416405),(1380,19275672131039408277628379748389519372),(1381,257522057164172478927826354196),(1383,11363739317949035880468),(1385,106389051204313616998465563),(1386,869296994543542434),(1387,123709555286176),(1389,139104999710901),(1390,703226416095702789425517985804),(1391,3088693),(1394,139104999612573),(1396,3416373),(1397,16980222140),(1398,10367592619970448998420),(1399,2793781),(1402,2109620692289638961272484285153300),(1404,16980082797),(1405,9076843046387410395302),(1406,9150598492536249680032),(1408,93391733318650081631698956),(1409,102762974708232081482604564),(1411,131407076188334),(1414,1139538263033618601),(1415,36572293687334791498874900),(1419,8560320698775009263749),(1420,3247009793181334372383),(1422,8560320698775009566884),(1425,1121531562716471497),(1426,3137847),(1427,11363577191111229612061),(1429,1139514621721690274),(1431,9334921792243591536797),(1433,39382618891470494255621747568169001028),(1434,11437512784544503603238),(1437,1139514621251829917),(1440,102762273731957281459183645),(1442,8412616123095850721344),(1443,136902151159862),(1444,136903560536150),(1445,136903559659584),(1447,217903744076384856869003640854),(1448,3579064713799797219359),(1449,136904768676053),(1451,9298230997419579539660),(1455,6936754982421794029701),(1457,92368641007625),(1464,1540287703248609311),(1466,1693419987324829749),(1468,287229897655069168270947041300),(1469,1261083218116083732),(1472,123709488275589),(1473,12886278241),(1475,123709958037705),(1476,1040437078246555702),(1478,16913006713),(1480,8080520668986331078804),(1481,9076811516241478590614),(1483,113260906021007),(1485,6896306497859711949325325142630420),(1488,9076798002144061571207),(1489,130857454641328),(1490,113260906135695),(1494,13872496536165005320245),(1497,105565935476894),(1499,125732122559049518329397256),(1501,9076811514592278274246),(1502,972895730301067411),(1505,102762421305909871135760404),(1506,6896583826352857004366684597256212),(1508,103366958002694580072947734),(1509,1013428677173125280),(1510,2924825),(1511,1013428677844263072),(1512,1013430327178879136),(1513,32039670540121858879045636),(1516,138552693170260),(1517,8560320698771720708229),(1518,12618104421207048380447),(1519,1071982620496699568),(1521,8302021240249378193558),(1522,1040457422433992870),(1523,9150553421901131186296),(1524,1071984269764190384),(1529,864791189852258327),(1530,136352864346199),(1531,6896306493930186499715520885063689),(1533,1139516821281816738),(1535,70126220933327874010955926),(1536,8080394567646874599564),(1537,9298185943824139755625),(1540,103366404595866019775832071),(1541,3468379745757912367124),(1542,12544240884268099248157),(1543,10367484548974702526484),(1544,27808540860936797768810504),(1546,136905708183753),(1547,1787965339640979460),(1549,1139531116677685405),(1550,1396180759832092691),(1551,10330573044775949426707),(1554,8301899612812734611484),(1556,138555109081153),(1557,9150589481488032718968),(1559,981897982156210240),(1561,136353804632183),(1563,118211795853513),(1566,118211795820692),(1568,1040453574143418569),(1570,123709957972128),(1571,56494340006368608151984496294695583748),(1573,107598678076773038438522948),(1574,37480722217145821701881900),(1575,15385039467770274086965),(1579,881448370657337264750505599044),(1580,8560194582591139094664),(1581,16980590701),(1582,108312969494662),(1584,1040449725718405270),(1588,68010047283559290557095956),(1589,981902380337037398),(1591,7969961829224622252167),(1592,614083549412826601206813065336),(1594,869299194304913553),(1595,8412697195593711812805),(1596,123709488275652),(1597,14094388899703167893566),(1599,123709957578897),(1600,1044948926493753519),(1603,136902083084342),(1604,106115355779234),(1608,136903627808916),(1609,139101979713693),(1610,8228216242957416915008),(1613,9224371956382870790301),(1614,9335052420825128099997),(1615,2474746160557239841457292339200020),(1621,7674633752569565028492),(1623,136352864411737),(1624,11437512786193771020319),(1625,1067478469435760772),(1626,124808865546388),(1627,99139259408901681300668424),(1628,11437445232199360462895),(1630,421967749342159459622661963987299036446724),(1631,981901280825409620),(1632,12544240884268300673029),(1634,120411020501188),(1635,16980590821),(1636,16912810105),(1638,1044961021591658672),(1640,4990042280206309504225034221305990),(1642,102763085514801162939441172),(1643,1035937876733272169),(1646,136902083084340),(1649,9076770979996407218326),(1650,1391660664845664264),(1651,103366958029716727928528918),(1653,262470492037476332793527459884),(1654,299608088088950564331288969236),(1657,16644571233),(1658,1031443076219551945),(1659,1031448024021876937),(1660,123709488275604),(1661,1062977070509400240),(1662,102762421323925919114010644),(1663,102762421346446116274118676),(1668,3088695),(1670,136904768684247),(1671,118761551708293),(1672,1121531562716569813),(1673,136352394838068),(1675,11437512784544503603231),(1677,436895897662758934),(1678,8560262141533687939208),(1680,74357461301979076927676551),(1683,1121520016569286804),(1686,136904298971337),(1687,13872496543862660726837),(1688,3247018800380589105181),(1690,136904768757975),(1692,123709958054089),(1694,972894630990553221),(1695,1139538264443338916),(1697,15237433991633413062711),(1698,10330573027183696257046),(1700,123709957603473),(1702,1008926177124515936),(1704,68009715161149554038136982),(1708,299617157098853705928763686932),(1710,11363577191111095369757),(1713,139104060186781),(1714,9076770979996205965462),(1715,139104999710877),(1718,954875284611965093),(1719,999917878961954963),(1720,1139538264174731440),(1721,1531277205324726301),(1722,109964048703560),(1723,9335097462318624678057),(1726,9335165015762742583428),(1727,1139541011276013700),(1728,138003005079700),(1736,1031441426750709908),(1738,16980476083),(1739,1013427028107010208),(1740,123709353959584),(1741,1013427027637182621),(1742,86871887847441),(1744,116561655693401),(1745,136353669652553),(1746,36573843362459620236214292),(1748,116558701961237),(1750,12618104422856248696854),(1751,4503229787095005882048728666259588),(1753,864795044384989340),(1757,1396163717401862197),(1758,1540279456911474719),(1774,119687567270473414545522717),(1779,846764701413228677),(1780,8301994210404135673992),(1783,123708950970527),(1784,15384967403578830848053),(1790,1135026966690889852),(1793,125909249401001),(1795,119860593524904),(1801,1008905279020638229),(1802,1139538264443093156),(1805,107598678058758090038738980),(1808,1071980419862626473),(1810,102266461036706),(1811,60755385385630143480086664),(1815,7121262956101197283358),(1819,981897982156128310),(1821,123709957988512),(1832,136352327770232),(1839,136354475253880),(1841,1062977069167222960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa260a9881b11c9 0xafe0788ce50555 0x1d42162c1cd0511 0x1522081c0bf0206) (w 0x21c4435815517ee 0x216442a885b0fc6 0x344451480f90a0e 0x1d243528a430d02)) (q (w 0x1874095874705ca 0x15dc27381030e56 0x864327431980fe 0x17bc25c80a10896) (w 0x1bbc06580c90da6 0x5d416f85010dda 0x14f401f80bf1316 0x16c3a48d1100fe))) (q (q (w 0xeb41bb8a1a8143 0x36ec1908a6f0752 0x2841df882d1042 0x5540a9805f0396) (w 0xb9418b80030c96 0x1cac30e812b0e8e 0xc6403f857709ce 0x286081876502d2)) (q (w 0x139c05080f90081 0x1063a48d110206 0x36b460485ed0159 0x2f407c85071786) (w 0x2b0c53a8a710452 0x344402087dd0fb6 0x4ac3a384e70c96 0x5a418c85770c3a)))) (q (q (q (w 0x1fc3a481030eca 0x1a04081816901d2 0x2861f08d748083 0x106081803f0082) (w 0x24bc507856f05d5 0x20b41148928815b 0xc07c83bf05d6 0x4ac3a382e5062e)) (q (w 0x2f639586570aee 0x1d94303831905aa 0x3444172803f015a 0x1fc08180410e92) (w 0x248a05fc61d09ce 0x2f405f82eb0682 0x344405685770632 0xfc17287490c0e))) (q (q (w 0x1d94273861d00fe 0x3a201fc0410206 0x1a0401f81030f36 0x1ac1e78288807f) (w 0x1cc407c812b06e6 0x1062b780670a9a 0x7f471085fd0db5 0xf1c6f4807504ba)) (q (w 0x36640cb821b1b66 0x109203fc5350f0a 0x1e0466389f90d76 0x1334228800700da) (w 0x1c34387807f04b2 0xfc68687610e16 0x1fe2ce833f0d36 0x1e744dc812f13b1))))) (q (q (q (q (w 0x389c1b283670cae 0x13c03f834f0c7e 0x1c443858d35067e 0x1a6c4fc80110ec2) (w 0x1b44de8059084e 0xf842ce83390786 0x1bbc12b864280b3 0x4c2fb85b900b2)) (q (w 0x1d8438684fb084a 0x167403689f9000e 0xabc58340598d36 0x102c25a876f0dde) (w 0x1b44fc89bd00b2 0x13ec2ce869b007e 0x1eb202cc3e100fe 0x275a056c3e100fe))) (q (q (w 0x2b44dc89d91816 0x16e40a480e301ca 0x9bc1f780170bee 0x388467d86db096a) (w 0x26f423c86ad04ba 0x176401f8059078e 0x34d419c84fb07c2 0x1a6c3b087110e1e)) (q (w 0x9745ef40598b3a 0x133426981bf137a 0x187a056c4fb091e 0x2b427d80590396) (w 0x33ea02cc69b0b3a 0x2b6157826b0d8e 0x1bb43b7825d13f1 0x2b436d40bd89f6)))) (q (q (q (w 0xc3c036846b017a 0xccc38783c7099a 0x1fc02c8b2316a6 0xf8434d803f0b3a) (w 0x1d4401c875e80b3 0x1a6c3038d110f3a 0x1fe1f0805913aa 0x13c0208d0d1421)) (q (w 0x1a6c19c833f137e 0x1fc50783e113aa 0x19c3d640ad80b2 0x283c05685931422) (w 0xf8402c89d500fe 0x19c050834e80b3 0x166450785931422 0x13c02089d480ff))) (q (q (w 0xce419f8341137e 0x12145084041941e 0xd046ba40418082 0x2544275887e8143) (w 0x2843a881770c2a 0x10403f80590c0e 0x10402c8d2c8083 0x1fe3a58bba80b3)) (q (w 0x67c5e8824b1c0d 0x17d470340a18b26 0x1da42588534815b 0x23745b183aa817b) (w 0x14642ff82fa817f 0x20843e988d48197 0xefc119820107fe 0xdb41bb8b4f0992)))))) (q (q (q (q (q (w 0x141c1b7872901f2 0x26144c5802d04da 0xb943a28453132a 0x38e4c6842d0256) (w 0x22b414c87671019 0x21a460b882f112a 0x84c10a886d10c6 0x19cc1008af51786)) (q (w 0x1cf44ca89850c46 0x3e417284531b42 0x2f0a074c98b0e62 0x2b0c44a8253081a) (w 0x188c3ee87db0fbe 0x137c5e941038ce6 0x52623084650856 0xf5c2e585c90d65))) (q (q (w 0x213c5618a6719fe 0x49c60b88a30292 0x2614081815501d2 0x84c6d0873d132a) (w 0x188c1728acb042a 0x262c07c84530402 0x1e244cd40e98ce6 0xf5c1b386b10efa)) (q (w 0x2b0c5338c4f0a52 0x2992081c0f90ce6 0xb9453783250532 0xcf45a3804f023a) (w 0x1f8c3e18895066e 0x21b44318869105e 0x23146068d1b00be 0x26144c582010b9a)))) (q (q (q (w 0x19cc39e8453132a 0xf842c2803f1326 0x236421a414983ba 0x14d41cd821b1a1e) (w 0x1d2c01f8e071256 0x44c6858f0a26 0x109c63a80be82d3 0x1804181855b06ce)) (q (w 0x1f7c0a38ae904a6 0x2400383970fba 0x46446c8a7902a6 0xb9407881691aca) (w 0x16140ee89810e5e 0xcdc19e856d116e 0x23ac289858f1206 0x114c000898d0e96))) (q (q (w 0x18ac4cd898f0e7a 0xf8401f89930ce6 0x31d40428aa6817f 0x2d8c491821105c2) (w 0x3a45a880f901c2 0xcf45a3804f05ca 0x264c3398943066e 0x15ec2298201007e)) (q (w 0x240c1c683e11316 0x266c4c780bf0292 0x2140738990810b 0x2164c7879b1336) (w 0x114c2cc80e70265 0x248a05fc33d07c2 0x40c41381df0472 0x164c113899107fa))))) (q (q (q (q (w 0x262c0168da101cf 0x114c01f8993017e 0xcdc4c0808507c2 0x38a016c33d009e) (w 0x264c290858101ce 0x260404283e1007e 0x38e19e804f066e 0xb1c272808d1c0d)) (q (w 0x2361e58923050a 0x39e5e784e51c0d 0x2dc4481822b1319 0x20b457488750556) (w 0x166404681df104e 0xb44cd80e31316 0xcf44c0804f05ca 0xf8401f8993066e))) (q (q (w 0x1ffc044402d810a 0x85456540858f72 0xb84043408d880a 0x3d40aa408783ea) (w 0x1cec0dd40e380c6 0x1cec091819281d3 0x26343cc834c8207 0x187a099c02d1332)) (q (w 0x4cc27d81498b22 0x17d43c383b482d3 0x144c67b8b87027e 0x6840638e06827f) (w 0x4fc4c583611336 0x9d449183af0cde 0x260409984fb0b22 0x72c0168999055a)))) (q (q (q (w 0x31e0b481f91206 0x266439a814d0691 0xac4664413f805a 0x48c063813f1316) (w 0xb44cc82ad1302 0x13ec2c882751246 0x5a40e581f90266 0x5d40568b8682eb)) (q (w 0x48c063813f1316 0x26040b481cb03f2 0x248c0168999055a 0x4cc27d859104ea) (w 0xe12056c13311fe 0xe2404740c78d06 0x124c0f58b911802 0x1c0c5cd830a811f))) (q (q (w 0x2b0c46187c30e0a 0x6d2099c0f91176 0x154209fccd707d6 0x42c027416981f2) (w 0x2860fb80a08217 0x239a0bac02d0a35 0xc440cb839511b2 0x381c61b828b09ca)) (q (w 0x349c39081910bf2 0x5d44cd8c791702 0xfc4a1898b0a26 0x226455441778b26) (w 0x29437586c90f2e 0x1dac25d819903fa 0x1e2430f84230ec6 0x13d400383a50f02))))))) (q (q (q (q (q (q (w 0x109c22689230d76 0x158431c8e070bb2 0x260c4a18d650abe 0x1d843378721005a) (w 0x264c39e874b0b26 0x6661138991007e 0x21a42978c5b07ad 0x14846d0814d1786)) (q (w 0x1c544c4803f1326 0x37c414b419f8a0a 0x13c46e836701f2 0x260c57280a10f0a) (w 0xff42908da1005a 0x67c4c482271322 0x164c3b0866f0e2a 0x67e11389910e96))) (q (q (w 0x1f6c37588cf18f5 0x5340fe80fd014a 0x248c1d289431206 0x37c43ee40a59306) (w 0x324c46e804f104a 0x17642fd80a50142 0x18543b1876b06ce 0x1aec27a87810f12)) (q (w 0x1cf46d0802d1306 0x26441fe803f1326 0x66408c8989044e 0x1c840738521033e) (w 0x13b470340a18b26 0x5dc39085930142 0x5d44cd40a18766 0x1e744cd40a18142)))) (q (q (q (w 0xb44c1898d0002 0x1e844cc40a18142 0x10543ec40a58142 0x335c09f80350d6a) (w 0xc342c386770132 0x240c46e8123075e 0x7e40fd82850b12 0x2b44c080e71312)) (q (w 0x1e644cd802b0342 0x2844cc80a51306 0x25dc3378d70814b 0xdfc0278c8905ca) (w 0x5343c48367070e 0x26044a181ff0d76 0x72c10740ad8056 0x174c2e38e3b091a))) (q (q (w 0x240c0a6808b048e 0x1dcc25e8995130a 0x230c45d87e31586 0x17e409f84eb0eba) (w 0xac4c087251312 0x4fe53387c881cf 0x8044bb88bb06ce 0xb9407c8d2f0266)) (q (w 0x331c02789910132 0x39c703876915b6 0x260c0158981015a 0x26242b387350f42) (w 0x162c4c587250b22 0x26340508999014a 0x26643cc899b0002 0x2861b180998142))))) (q (q (q (q (w 0x2644c7802d1705 0x43a016c0a11332 0x41c027409985f2 0x296188804e8143) (w 0x13a056c10d009d 0x88402740e78662 0x43617c8346820f 0x13a087c2f90689)) (q (w 0x2cac027414d8722 0x5de333804e82eb 0x13a0ccca99009d 0x2b6c027419f95ca) (w 0x6ee17c89e8836b 0x44a0dfc25b009d 0xbe46d9411385f2 0x7ee17c8e1283eb))) (q (q (w 0x13a100c2f90aa9 0xbe41aa42198c9a 0x58617c81608443 0x13a115c35b009d) (w 0xbe4021415182a2 0x96617c83948087 0x236212dc841009d 0xbe42f1426b85f2)) (q (w 0x86e17c821a84db 0x13a02bc057009d 0xae4027421f843e 0x9d617c875a809f) (w 0xa162028b0312f5 0x8429687070615 0x11b451d42978046 0x28b401f8a268573)))) (q (q (q (w 0xbae032828e85ab 0x1d820e7c1cf0641 0x19c51a42f98ebe 0x7e448d42fb85aa) (w 0x162c28985428617 0xec04b87c68623 0xc0c0a781b306ea 0x2ba43f087f701f6)) (q (w 0x57c413882d02ba 0x34f40828490812f 0xcdc156843282bb 0x5461b813c8633) (w 0x13f40fe8618827b 0x34f400685f50c2a 0x1d4c06f859105da 0xc6661b83190a26))) (q (q (w 0xc6463c86e907dd 0x16442898c6f0ea6 0xc3a09ecc37027a 0x343c02143198a26) (w 0x542588016864b 0x10c04c85630aba 0x144c2c8870b1a1e 0xe4c2b043318632)) (q (w 0x37c07b814710ba 0x17d42df40df8b22 0xfbc2b181b90936 0x3de06f870b028e) (w 0x16442b18be30025 0x15645c341b98882 0x14cc07b81b98372 0x144c2c880df1a1e)))))) (q (q (q (q (q (w 0x26ea07bc319027a 0x158c00b85f50662 0x1644007817701aa 0x17ec5c3400f8632) (w 0x6e2007c00f01ee 0x366c39940d58632 0x34f43a580d51412 0x35600781050b22)) (q (w 0x35406f84fb0c2d 0x4f4289800f020a 0x144c2c885350632 0x3560f68c44801f) (w 0xc8206fc06f05a9 0x35fc63c40f785ca 0x41600787891702 0x24fc51e82ed139d))) (q (q (w 0x119a09eca2f1492 0xac4eb892905da 0x2afc14586fa8373 0x2e040f98bfb0342) (w 0x26e42c58c79001e 0x27044e189271296 0x61c4ed41b98372 0x4f609e81b912ce)) (q (w 0x273c4f383350699 0x153209ec13d0002 0x1a7c4f341b980ce 0x263c015898085db) (w 0x2fec16e83e28633 0x11cc015894b1c5e 0xef218cc2ed0632 0xbc61698e2505e2)))) (q (q (q (w 0x70c13b81730165 0x253c23d85fb0286 0x9543048b0c8167 0x1af44dc89fd1712) (w 0xbc405986bd1b2a 0x26e423d8143129e 0x24a429082ed13b6 0x277c2a089dc8167)) (q (w 0x19d433b82f11ae2 0x238c03283010cde 0x72c0f681f10402 0x253c39a80e70166) (w 0x1484176847b13b6 0x260c4ea89291372 0x93412a82d88167 0x65421f871d13fa))) (q (q (w 0x15742af83f30406 0x81c2b18d6f1376 0x1d4c0a180b30b22 0x26e423d89db0bf6) (w 0xbb418c894f1252 0xec41d6813d0a42 0x2ce1cb82950746 0x10f43ee86311281)) (q (w 0x1c940e68d451ab2 0x25ac2d0413d8b06 0x144c5d08b93129e 0x50e5c0874f0b16) (w 0x1e64110878913cd 0xcb405a8bb303ee 0x16c03282f311c6 0x2a1c25b846107e2))))) (q (q (q (q (w 0x31e41fb84171966 0x19dc69788c110a6 0x260c120824313ba 0x158440389b9084e) (w 0x1d3c4a781190246 0x24a400789d50b12 0x20d42fa8c2f0bf6 0x279439a85130b16)) (q (w 0x92c48440b5807e 0x230c47187e31a8a 0x27542c48d2f0326 0x1cd42fd8929001e) (w 0x162c41a85f5185e 0xfc4f287270a26 0x19844ee40b5816a 0x64e01f89e50cee))) (q (q (w 0x3c4ea85f5016a 0x2d6289858b106a 0x277407281cd0fa1 0x105429a89090232) (w 0x13c299810b100e 0x24a439a8193016a 0x162c41a85fb0bea 0x3c4ea85890a26)) (q (w 0x13e0a1803f13ca 0x1e641af8cc713cd 0x155c116832d078a 0x253c3138be50f7e) (w 0x17ec01f89e50e9e 0x2d65c489b90d0a 0x78416f8d711719 0x50e342803f13ca)))) (q (q (q (w 0xd9c110839d0279 0x1aec3c489091b2a 0x27745c68b0d051a 0x1a1439a894f016a) (w 0x2e244dc80f909ea 0x17d461781431632 0x160c2fd89290bf2 0xfc4f2804f13ae)) (q (w 0x35c41648150816b 0x2d43cc894f13ce 0x30bc01f89e50d0a 0x2d64c185f90bea) (w 0x100209ecaed02a5 0x50e3988ae91586 0x64e0d481ab063d 0x102c35b868f0c81))) (q (q (w 0x1a5c0838648832b 0xdcc3c48a3c8353 0x2f4c2d741ab86ce 0x80e5a48a3a83c3) (w 0x262103c9d908da 0x14ec38c85170062 0xc6347840f0a66 0x6540368d1d0025)) (q (w 0x1c6428a81bb07e6 0x1d542998a2b0e2e 0xc6018868f081e 0x6ec1f984e9045d) (w 0x103c3aa85170b8a 0x13a415441958d1e 0xfcc29941bb8026 0x103c018825b0eaa)))))))) (q (q (q (q (q (q (q (w 0x6ec27982b4845b 0x86438c81988377 0x103c0dd822c8333 0xc634780310332) (w 0x6663cf87991491 0xc6018851519e9 0x6ee28b85150b89 0x1e7c2c685bd0331)) (q (w 0xa2210cc0310b2e 0x14540ca422d8256 0x8be35a8198832b 0x864018859b1a25) (w 0x9363d48aaa8487 0x291c29084530486 0xc42cd82190b2e 0x1484229824c8487))) (q (q (w 0x165c2cd8219148e 0x6a44cc424d8062 0x103c1218a630d6a 0x6a6018859b0432) (w 0x8b2121c0011475 0x96e0ee837901e2 0x86451d824d0ff1 0x936018858d0b36)) (q (w 0x302049c83d0125 0xf8c47c893d0336 0x7541cb891b00b6 0x3340aa81cb03c6) (w 0x20843f0822d00d6 0x4ac072872b05fe 0x36ec1ae81528183 0x20644108a750fc2)))) (q (q (q (w 0xb94060830506ce 0x1cac19a89cd0256 0xcbc0ca8d9101ca 0x165c52385670eaa) (w 0x298c108858d1476 0x166c10c868f0126 0x88c20781a90062 0x8644cc824d05ba)) (q (w 0x1c2060c0310b36 0x246c27f82e11216 0x7540ee88f9127a 0x166c10c8a4703c6) (w 0x2662038c0310b2e 0x336018859b0432 0x8c40944195866a 0x424437826302a6))) (q (q (w 0x8b41bc891b1216 0x6544e6812b05ca 0x6a42b3824d05ba 0x163451d867d0caa) (w 0x166c10c880914c6 0x2c7465a80e50062 0x334207868f0182 0x79403889e48183)) (q (w 0x165c10c8a470182 0x1a82018c0310b36 0xc6c226407181f2 0x1fe3a5859300fe) (w 0x1fa060c79d0371 0xa1203fc03f092e 0xa0431d40cd8202 0x2b0c17e85268203))))) (q (q (q (q (w 0x4a60a687888213 0x1b420cac77d0a51 0xa820cdcbad15be 0x25dc46181cd105e) (w 0x48c5d6819b01d2 0x19c1c741a985ca 0x33ec1ef828a83c7 0x86634183b50d76)) (q (w 0xa92004c0090221 0xf3402e41118d76 0xf345e5405d8222 0x1644088805d0032) (w 0x164037824280bb 0x176016845300ba 0x44655f83dd0611 0x44437e871508a9))) (q (q (w 0x44655f848f00ba 0x4442cc858b0485 0x446088858b00de 0x8b650e8ce71475) (w 0x23e2126c3410059 0x2c640e581d1042e 0x1ad41f4866a8503 0x38ea142c10d09d6)) (q (w 0x17e41e58607155e 0x5f2144c1110492 0x2c46a881c50276 0xf8c421837f17f6) (w 0xb74058c5f9092e 0x17e4140828882fb 0x1741248a2d0772 0x220a140c24d0222)))) (q (q (q (w 0x5bc0488113006e 0x2b5412e80af02d6 0x70c17782d104ae 0x7cc24780b1038e) (w 0x61a01bc95f0bfa 0x46401b80918776 0x123c315841d12be 0x5f201bc11100ba)) (q (w 0x257c01b8a91072e 0x20ec461882f0222 0x7cc140873b0cee 0x444498828100de) (w 0x230c41781df005a 0xa0439d86771076 0x1bbc348810c806f 0x1dc455084eb04c2))) (q (q (w 0x85a037ca2512be 0x131a057c5fd03e6 0xeec597810d15aa 0x15c430d86c304e2) (w 0xdc03740b19ac6 0xa043ab8111062e 0x2c20f84c0806f 0x1d5c18b828480df)) (q (w 0x174247811100de 0x13ac6bb406f8502 0x18cc04584ac8227 0x8543f18ac314ce) (w 0x66c46188bb0266 0x24dc4fd83fd0136 0x1624393873b1276 0x315c0f0416b81f2)))))) (q (q (q (q (q (w 0x4cc10a81090946 0x22ec5338ac307fa 0x5ac0f984888213 0x78c02e84bd00de) (w 0x2fa2037c281006e 0x19bc1e880d30da6 0x19dc01a811302d7 0xa04088805d0cde)) (q (w 0x23d40e58216806b 0xd40d4810301d2 0x78c07c85f900de 0xf2c3b88589006e) (w 0xd614087270e76 0x148c1f385ab088d 0x4cc10a8c470c66 0x2c409386b1142a))) (q (q (w 0xc5c48782a11ac6 0x256c3ab84bd0c0e 0xb944bb81e30bf2 0x2b0c461882f0336) (w 0x7cc04d88bb14ce 0x28642c181a9125e 0x3e414087270e76 0x1dc41e58111141e)) (q (w 0x23a201bc05d006a 0x6a449781d9015e 0x1c9c39d8a190b06 0x283c3b883cb01f2) (w 0xd402e82810222 0x3774623406f806e 0xa5c08e8c1714fa 0x1bc1db812d007a)))) (q (q (q (w 0x9f43e18ac3006e 0x25dc0cd88c31176 0xb9418b80030136 0x2864393873b097a) (w 0x283c07c82810b06 0xde088805d006a 0x5ac4ad87570509 0xc5c1408035006e)) (q (w 0x2e94262403580ba 0xb416d82630a02 0x1f84108851f00b6 0x7444168b0f11d2) (w 0x19bc58c81df075e 0xd4497812301f2 0x19bc69a403780ba 0xea403e880c80df))) (q (q (w 0x29d43e08b3515ba 0x305c40c882101da 0x2b3c00d8127023a 0xd9c22483f119da) (w 0xf8c338874f102a 0x28541e8829503b2 0x9dc48788e9154e 0x265c237815b198e)) (q (w 0x1da40b881731836 0xb746b8887f08ee 0xdc0f985fb021a 0x28440378a1d0e76) (w 0xc5c001806701f2 0x256c50c866f006a 0x34c6b8401b80ba 0x6842a1887f006f))))) (q (q (q (q (w 0x450885130b16 0x10405f40af8cde 0x6a020c0af143a 0x28440378a1d0b06) (w 0x1740208a0f00ce 0x1f84175401b806a 0x245c6a4882111e2 0xd9c1c683dd159e)) (q (w 0x19dc43087690f0a 0x6c01682dd1ae2 0x21842fa80350cde 0x19dc01a805d0a82) (w 0xb416e8d7101f2 0x10600d857f0cde 0x1041e88323115d 0xd402e82dd1ae2))) (q (q (w 0x6c01686750cde 0x289c6b885408083 0x17402082dd140a 0x6c01686750cde) (w 0x1040f180de8083 0x1c02020c01b0cea 0xdc63b406f8072 0x31e42c581a102c2)) (q (w 0x19dc016804100de 0x6c337803500ba 0x295c227802c806f 0x32cc16086730f02) (w 0x25e40b088db14a2 0x2e042c58b530342 0x22ba020c66f18f2 0xa3a037c8db007e)))) (q (q (q (w 0x35243ee88f91192 0xe341ee8c4f1236 0x1da42b3878506ce 0x1bc2fa807f0342) (w 0xdc020867305aa 0x35c402e80350036 0x2942037c66f05ba 0x1bc016407f9a6a)) (q (w 0x1be01b866f00fe 0x1da46b88419083d 0x25e43c082610126 0x19bc03782270d6a) (w 0xd400d80370082 0xd04121401b80ba 0x6e01680370036 0x236a01bc0010405))) (q (q (w 0x7fc63f80418bea 0x7340e8891b11f2 0x368c51680351632 0x1be01b805d143a) (w 0xd9c48d83c105d5 0x265c1f1884311f2 0x11bc4bc85fb154e 0x17450e8da3145a)) (q (w 0xb74086407f806e 0x1bc49e8aaf00fe 0x1be1e58607062e 0x35c4375865b074d) (w 0x86c02189510d76 0x14d41c682cd11b6 0x162c08281870342 0x25e40378b810a26))))))) (q (q (q (q (q (q (w 0x1be01b803500ba 0x1bc03fc4850059 0x1d5c6d14037806e 0x1bc2c18a0e80df) (w 0xd9c6d48ace80df 0x1f0c35d81ff0f12 0x174037875d1186 0xdc00d87270e76)) (q (w 0x18bc0ef89308127 0x4cc31940af997e 0x299c497893707fa 0xc4c52640b19176) (w 0x1ac405881a91432 0xf2c3b887890612 0x3e445d8a6700ba 0x230c3e18a6f06ce))) (q (q (w 0x6c393873b0eba 0x1dc13140b1806e 0x2a9c00580110416 0x1b7c37183e3021a) (w 0x11bc3c4861b1a92 0x84405881f30bf6 0xc5c537885106ce 0x230c3e1875700ba)) (q (w 0x6c393873b0eba 0x24c05781e3006e 0x1bc3ae88c3105e 0x1cec00d803500ba) (w 0x26200dc0370e4e 0x14d4272838d002e 0x144c2c581050b46 0xe3c08283dd1702)))) (q (q (q (w 0xd401b801b0002 0xd619d802c8037 0x415c401b8036 0x174c21840378f7a) (w 0x5646068bc300c6 0x1f8c44a885310d6 0x19cc449888b1122 0x17607983fd0c46)) (q (w 0x166403bc69b05f1 0x114c23d89e50127 0x40498a3a815f 0x17dc635409388a6) (w 0x7c44cb88b51bde 0x1c41a588ed1c4a 0x1f7465c8c1d197a 0xc5c001854b104e))) (q (q (w 0x188c0468963146e 0x84c3a2839f1266 0x19cc17283fd01c2 0x451083a101f2) (w 0x92401f82fb0d36 0x6c0578093041a 0x11740844037806e 0x22ec1fe8c4f10a2)) (q (w 0x11446088530f86 0xb9431188c3105e 0xda022c8b9112a 0x28ea01bc00108da) (w 0x28842b3845300ee 0x423680370b02 0x29e203bc02d006f 0x1d040ea8123075e))))) (q (q (q (q (w 0x24e5fd8788811b 0xb2057c21d0059 0xb2058c6271c06 0x39c01640bf8d22) (w 0x37e120802c81a7 0x153a073c67307ad 0x1e0a081c11d024e 0x1ad434686430e26)) (q (w 0x1a6403b8a108213 0x6b4476410d8d1a 0x29bc41087e100e2 0x28843de85810356) (w 0x16401b86b50072 0x6c08689d9005a 0xe619c802c806f 0xb201bc0371386))) (q (q (w 0x1e8c51840598f7a 0x4f201bcb4b006e 0x63a086c73101f2 0xdc15c411180f2) (w 0x4b6342802c8227 0xb20b0c69d0059 0x41c016416b8d2a 0x5be11f802c820f)) (q (w 0x227a0b8c7a51161 0xb20b9c02d05ba 0x17fc6a6417d866a 0x2f421c41a98c02) (w 0x2f62208513186e 0x1e120d5c2d70525 0xb2436d41ad9362 0x25ca0e1c6e50dde)))) (q (q (q (w 0x74c49e41e183ca 0x78e0ed891a83a7 0x20ea0f2c5eb0c05 0x1bb2101cd171a12) (w 0x17e424d420b8a02 0x6dc211420d8bea 0x70a0dbc03f044e 0x12d427d869d091e)) (q (w 0x14f4357800f084a 0x34e20e1c02d07de 0xfbc0e1840b041a 0x8363cc8a088387) (w 0xfd469f8889044e 0x6c455421598ba 0x2fc10a42178056 0x1dc40db820c842b))) (q (q (w 0x2920dbc1c307de 0x33e4272819704b2 0x162c0db897d00f6 0x70c10a84230842) (w 0x98c016407b87de 0xb41a0820c814b 0x253a0dbc2171112 0x1f141f781b70f3a)) (q (w 0x1ee1f7807b1152 0x1a6413786db0dc9 0x108c27983ef007e 0x1e3c21284b5091e) (w 0x22c20dbc07b1162 0x85603d81c38f3e 0x6dc10ec91f0059 0xfbc454821512f2)))))) (q (q (q (q (q (w 0x8fe34d802c836f 0x1e9444442419a1a 0x6dc03d88b10002 0x95e3d1894e836f) (w 0xb403d88b10682 0x6de1f781b712f2 0x1ea412cc24d110d 0x222403d88b104bb)) (q (w 0x31740db868d1a7e 0x854504407b87ea 0x95c458407b80f6 0xb43998979090a) (w 0x1e3a0dbc88906ae 0x6dc10b88b10682 0x70a0dbc02d1112 0x22a210ac889042e))) (q (q (w 0x236c03d87cf0002 0x124424a8499042a 0x282210ac889036e 0x444442578f56) (w 0x22c410e825684c7 0x1ec10a888718f2 0x34e210ac2631152 0x85c39942578bf6)) (q (w 0x85e444879f1162 0xb424287a31161 0x126406e821711b6 0x6dc24a84911112) (w 0x85c46d8259042a 0x6dc24a84910932 0x856000803681bb 0xc520dbc015036d)))) (q (q (q (w 0x1e7c250421785ea 0x32e3b680ca84b3 0x25b20d4c5fb0351 0x1cec54842098412) (w 0x9be19486f484c7 0x21a138c48f0b6d 0x1cec07b408789f2 0x14e36a805281ef)) (q (w 0x16ca140c57d16a1 0x36c06c4285801e 0x36e39882ca81b3 0x452144c56b0991) (w 0x1cc406641158e76 0x52e0d0814a819b 0x1c2099c6f30265 0x1d1426540718b02))) (q (q (w 0x83e2c0820e8517 0x60200fc579003d 0x1cf414c418181f2 0xa5e39d8326851b) (w 0x1dda04fc09f0349 0x1ca433985070ad6 0xb214cc3fd0372 0xb7401642a185a6)) (q (w 0xaa633f802c854b 0xb215ac68b0059 0xb2401642b985be 0x946128802c8583) (w 0xb203ac0750059 0x1b4016406980d2 0x95612a802c80db 0xb211dc23b0059))))) (q (q (q (q (w 0x1cc01642238446 0x1ce2c0854a805b 0x3720b4c73102d1 0x97406e42c98f32) (w 0x58403a8c5884bb 0xb363d38a088597 0x313a168c2c91411 0x3e41fe80e7032a)) (q (w 0x22c20caca671586 0x282411f825d1a6a 0xcac106425d8592 0x7e42728abf0376) (w 0x1d82106c0dd00f6 0x14dc169c70f047e 0x83404c82d100f6 0x1ec169832a841b))) (q (q (w 0x3741068887059a 0x1ec2cc82d080f7 0x28220e1c1c300f7 0x1ea444381c3049a) (w 0x1ee03d88b101ba 0x3e439583a100d5 0x220c1b9825d1152 0x22aa0e1c0dd00f6)) (q (w 0x93444381c30072 0x37402381708387 0x1ec441825d1152 0x11c0e18a08808f) (w 0xb245048059008f 0x3762fe889a80f7 0x30020b8c1cb0c35 0x394241808f13ee)))) (q (q (q (w 0x1941868155123a 0x14040dd8dfd11f6 0x29240b884eb09ea 0x16245ec893f13ce) (w 0x1e4c2c341718396 0x6e42ec85f102e2 0x4ac3a88a630af2 0x1f842b441bb947a)) (q (w 0x5c20e1c7390fb6 0x28f40dc8a4901ba 0x38c07640dd927e 0xc12024c049085a) (w 0x3d607a81550042 0x3d43dc8a5f0339 0x34bc46187c30e4e 0x282c51e85790e72))) (q (q (w 0x294c0188a1e82e3 0x28f450582130092 0x5c43f84049859e 0xb9c3938a8d0092) (w 0x34bc45c8a710a8a 0x28f42bc81c30e72 0x282c3d88801046e 0x29c454680f505ce)) (q (w 0x230c3e187271172 0x15e40e187391a5e 0x12a431a4049947a 0x287c0188a531c36) (w 0x28f452f842d1196 0x22ec53380ed059e 0x151c28687030a8a 0x2a3407a82e71416))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c39388b914e2 0x70c39c8d2f1186 0x1260248a3d0af2 0x3b606f812d0149) (w 0x1ee20b8c17d1719 0x157a075c0eb0c8e 0x20fa0cec56508d2 0x122c5698c4708b2)) (q (w 0xf400287e702ce 0x137404041c3819e 0x70c2ee82650c1e 0x35cc5a084ab17a6) (w 0x29bc3e5882110d6 0xf409b854f0f66 0x36c0a187dd02b2 0x29ba06dc0cf01f2))) (q (q (w 0x36c09b818f1562 0x50c3ee8159007a 0x2b2201ec0cf01f2 0x8c00e83070e0e) (w 0x81200ec7310042 0x6343f78867103a 0x1f740ac801d007a 0x7607c87310286)) (q (w 0xa8c25985e50f2d 0x219c40e8b350112 0x1fac3f78a75119e 0x295a010c3ad01f2) (w 0x8cc60680a50702 0x2cd453e82a50462 0xeb41ba88671052 0xdc44f287b914ca)))) (q (q (q (w 0x1b3c3cb40238422 0x35cc25581690bba 0x2940968a56807b 0x2cd415282310466) (w 0x234c01e886d105e 0x56402d82110046 0x29941d687b301f2 0x8e1b889e50f72)) (q (w 0x2084467886b0079 0x8c18240cf9032 0x1ee453283ad019e 0x8e39880f90f66) (w 0x20bc56188d70079 0x9344ef403d904e 0x8cc01180cf807e 0x1d041b8803d166a))) (q (q (w 0x20341d6879f05ca 0x1e5a011c36b06ea 0x20bc4678b350546 0x16c40b4886d10c6) (w 0x62c0b3848b090e 0x1d0407c80210046 0xdd440683ad0fca 0x2ec307402186d6)) (q (w 0x8e3e685dd0102 0x8c252878b0c1d 0x2b0c3f988810316 0x1bfc1a9852b10da) (w 0x3e439881590042 0x1e5a010c7e506ea 0x100c37f82a30bba 0x35cc5a08b3514fa))))) (q (q (q (q (w 0x2b0c53a88cf060a 0x843ee87db15d2 0x40c40687fd075a 0x49c3a082e5182e) (w 0xdac07c8731023a 0x21cc4ea402186ea 0x3302011c3e113b2 0xf617280fb15de)) (q (w 0x48c0ee80210039 0xa8416082768043 0x2ee1b988e48103 0xc7a020c5f90081) (w 0x236a06dc6f119aa 0x1bbc53186bb08ee 0x2fc37740fb8f3a 0x4ac2704103854a))) (q (q (w 0x4de27a8172824f 0x277a0b4c2b30cd9 0x5bc0c3404f809e 0x276c36480c7818e) (w 0x1cd43d087970332 0x1b74049417392ce 0x1e844ed80c70daa 0x584356409392ce)) (q (w 0x2ef40a280c780f6 0x3c438b8914828b 0x23bc51181d1029e 0x1b403a851f028e) (w 0x1f840b0848100b6 0x46449a81df105a 0x5040634147938a 0x31e0a281470276)))) (q (q (q (w 0x338a09dc17d1389 0x88c58b414199a2 0x291a0a2c2a90c4e 0x276a05bc583016e) (w 0x10c61e4147806a 0x5cc3b28a490bbe 0xebc0ef882f11ae 0xf8452389c50012)) (q (w 0x176463089db08a6 0x353429c89351882 0x31c27984e90352 0x159c630843f1882) (w 0xf8452380b71446 0x31e0a389db08a6 0x114c1f08539148d 0x312c5e6814e82e7))) (q (q (w 0x1ac407881d90232 0x1bb437789151056 0x1d445888ef0e2e 0x1ab41fb805b00da) (w 0x10e427484790902 0x1cbc2b389671a9a 0x30dc1528161147e 0x31c52080310732)) (q (w 0x276c22983e1148e 0x1d605b8a23028e 0x1ac41b382971895 0x1da41fb87810f0a) (w 0x6640a7c72f198a 0xe640b989c500ea 0x28fc52380c71482 0x276c2b3803107c2)))))) (q (q (q (q (q (w 0x288c2898453028e 0x9345234075816e 0x1d45188579016f 0x162405b407593b6) (w 0x1d64ed80751426 0x259c6a6843908e9 0x1e844398a46816f 0x85452440c780ea)) (q (w 0x15e452380750f3a 0x902063c0c71462 0x291c2bb8a310ace 0x31e0638a130b12) (w 0x338a0a0c5130281 0x291a025c04b009a 0x1d42b387a10482 0xd9c108810880eb))) (q (q (w 0x2ec18183051492 0x40cc40bb85ca 0x2c640e689148213 0x6a42dc89350346) (w 0x32c0044147818e 0xcc01a8147033a 0x14645118425005e 0x6a40f24009938a)) (q (w 0x1af413b80091882 0x6646a68bfb0a72 0xe643a780290daa 0x276c084846d045e) (w 0x1bbc25a86ed12ce 0x276c15287a10cde 0x29ec01a40098f42 0x24d41d7812303a2)))) (q (q (q (w 0x1b4511807b042e 0x11f4477858d005a 0x10fc13b82cb08f2 0x1af44e283990daa) (w 0x6642de85390d6a 0x243ac80c712ce 0x276c15286ef0dda 0x1e0a004c66f0f42)) (q (w 0xce36e86d517f6 0x24e0cc80930b79 0x1da40498cc70731 0x13a42798d4d0332) (w 0x1da401940098012 0xfac11e86e71a9a 0x6642de826f0d6a 0xa945208a3f0c4e))) (q (q (w 0x2450986750cee 0x1e844ed866f12ce 0x2cc11881148013 0x305c02d880d014a) (w 0x3564180836b02c2 0xff40e588fd1426 0x334152863307c6 0x1af451f8aa70266)) (q (w 0x290c4fa86b10d6a 0x1c9c39d877112ce 0x24d445d8a671586 0xd9c07c882f03be) (w 0x21441088a6f04fa 0x31c5ba88c30f86 0x29bc1b38789006a 0x31c5ba88c30f86))))) (q (q (q (q (w 0x53c05b4033806a 0x584620858d1482 0xbac1478a1300b6 0x2a9c0d48c7511de) (w 0x1ad435e86bb147e 0x3c456783670f12 0x288c2898027122a 0x1f0c0ef89350066)) (q (w 0x2dd4461882f0fc6 0x240638967006a 0x16940cc813b0b7a 0x2c00881b68013) (w 0x386c22e88a08067 0xc22049c62301ce 0x98433c86b50826 0x4b40b78afa8167))) (q (q (w 0x32e0b08e62816f 0x336375812d0db5 0x1ea004c79f0011 0x360068013002e) (w 0x190469f8d711ad9 0x331c1ac87130102 0x1ad43b880330612 0x2ccc3764013817e)) (q (w 0xb0408b86210dce 0x4b40b786d5016e 0x1b9416086da802f 0x1aec084c1610196) (w 0x277c01589c88277 0x27020a3c7370e76 0x53e4eb801b0056 0x1aaa0b9c0130011)))) (q (q (q (w 0xc2443c836707ee 0x404626418b81f2 0x39c294850908ba 0x2d145e28623189e) (w 0x2254429818b13ba 0x23043e18ac314ce 0x34bc46188bb1172 0x2744392877101f2)) (q (w 0x30ba080c9d50cea 0x2a8c6ca849d0272 0x2294358827f0d66 0x299c10780e70886) (w 0x1d7446188bb0fc6 0x274439287711372 0x11b406986230cea 0x243d0814f0002))) (q (q (w 0x7340bd8aea8273 0x17ec2fa8929185e 0x2409c81cb0c36 0x4e63d0800108da) (w 0x1ac44278a6701cd 0x1da4032878108ca 0x13d42808c2f11c6 0x1e840a7813909b6)) (q (w 0x1baa09cc6750012 0x22ec04d417b8102 0x5ec35880e714ce 0x2d1409c84eb0dae) (w 0x8ac0b9862913ba 0x277c33a810102a2 0x53c3b8803313aa 0x1bc39a80090f42))))))) (q (q (q (q (q (q (w 0x1ac440b8c4e8203 0x299c0c58275138e 0x230c45d87c31586 0xd409cc9bf1a5e) (w 0x40400d802b0b6a 0x243d0814f00de 0x4cc09f41018e6a 0x1aac69783671176)) (q (w 0x4c4ee8b450cee 0x27542bf87350e4a 0x4ce3d08009029e 0x15e35a8057043d) (w 0x27745a28677002d 0x4cc0a886d500ae 0x1dc401989d50afe 0x243d0814f0e4a))) (q (q (w 0x423681010e9e 0x11140b484d8802f 0x2bac71b85f909d6 0x147438987690daa) (w 0x27fc09c81b502a2 0xac059806f0e6a 0x1dc401980170036 0x1d3c00487a1029e)) (q (w 0x5e000846d0202 0x1aec08480b51a71 0x23fc0d087a1185e 0x13ec000846d0b22) (w 0x4ea02bc009002e 0x187c02b80190432 0x4236859111fe 0x5e004801709f6)))) (q (q (q (w 0x7f403d804b0189 0xaec0fa82af02ee 0x65c3b5817b0db6 0x12dc55187810bf6) (w 0x32cc54382f709ca 0x41427684150dfa 0x33e428987710066 0x68463c8b81001e)) (q (w 0x423680170b16 0x1e8402740198012 0x11b400b80190c96 0x6ba00cc0090002) (w 0x41428e85d70e4e 0x33e4072829d028e 0x238403285890796 0x26fc2c585210296))) (q (q (w 0x6c0158017001e 0x24000846d0032 0x1c8c6ce83b68067 0x27fc4e3823903fe) (w 0x20d420a8e370e6a 0x23842c480650066 0x6c015814b137e 0x31e407281a10032)) (q (w 0x144c67c858b001e 0x423680170a42 0xa8437740178012 0x118a00cc0bf0d72) (w 0xce26d85010c8a 0x2a92027c0171719 0xd9c1f181cb01d2 0x1cdc13682e512ee))))) (q (q (q (q (w 0x181c52c8a2f139e 0x13c1e580170012 0x11404d40578e4e 0x28bc4e78a530e6e) (w 0x80a022ca8514b2 0x29644e7893f0e6e 0x2d601a804e8137 0x122074c17d009d)) (q (w 0xa7c45c8a71026a 0x20bc09580f71b76 0x1262ba8bad1186 0x258207bc1f91889) (w 0x44023410183f2 0x15a023c0150016 0x5c06140578f32 0x30c03780568187))) (q (q (w 0x1be00b86cc80af 0x287a084c01717b1 0x15a099c0170f32 0xf6202bc04f054a) (w 0x1e64022809b017e 0x11c061804f002e 0xe5c09981090afe 0x31d447d404580ae)) (q (w 0x3694175893f06ce 0x24740ef82e501e2 0x4cc0278017139e 0x1d7446187e3105e) (w 0x1e6439a80c30e4e 0x2964216803280af 0x1dcc2c5846d0f32 0x2304429805707f6)))) (q (q (q (w 0x13c00b80090eba 0x1c9c06187350266 0x13940064135808a 0x162c2fc85f50273) (w 0x1e6402489ce8277 0x7e42ec813b08da 0x242c48057026a 0x1140618133002e)) (q (w 0x162c11c4057809e 0x5c3cc809a826b 0x184204dc0c30266 0x26c09a846d1b76) (w 0x162469788c3105e 0x4cc02780170012 0xe5c02280c30e6a 0x26e00b8610808b))) (q (q (w 0x3a405a804500ad 0x2f3c2d18138808b 0x17f400640578b16 0x6452940b5858e) (w 0x16c21380330836 0x8c408c80a517fe 0x45413185fb154e 0xf8c0ef8397127e)) (q (w 0xd9c108882f10a6 0x25dc0cd88c31182 0x16240238009175a 0x9b403787350266) (w 0x11409680170212 0x66172804f054a 0xbac49f899711f5 0x208453a87e103be)))))) (q (q (q (q (q (w 0xd9c48e8a6f1032 0x13c00483e30202 0x5c0998589008e 0x247428087728067) (w 0x2c640e881cd11f6 0x17bc1ea82928187 0x2a9c05786b90c92 0x17d401980c3127e)) (q (w 0x189c1f5800d016e 0x2400c8c03026e 0x5c0998589008e 0x4b4037874f0212) (w 0x1a7c02782a5008a 0x273a00cc04f002e 0x72c5528b1902e2 0xf2c00486070032))) (q (q (w 0x4240998589009e 0x161c0e44019802e 0x2eb43c981bb003e 0xf2c00486070092) (w 0x5c0998589009e 0x11b409580190a42 0x1b540b78116803f 0x14448e84270202)) (q (w 0x162402380090822 0x11409680170266 0x211a019c04f054a 0x4b436a816f00a6) (w 0x1f8406e40498c4e 0x3c45678ced1042 0xcc0248101123a 0xf2c30383e306ce)))) (q (q (q (w 0x4cc2c48047008a 0x4dc236812b054a 0x6402b801f1806 0xce0278009002e) (w 0x744364820b11f5 0x115c37f81570f2e 0x4ac02885f11b7a 0x235c41688750fc2)) (q (w 0x2a9a029cdbb105e 0xe5c029893f0162 0x11b400f8c030066 0x1624023800900ae) (w 0x6400b87350266 0x13c1528045025a 0xebc0788a788033 0x7e4552891d0246))) (q (q (w 0x2430380190396 0x4cc2c4804f0796 0x13c34f80170e6a 0x1240804019802e) (w 0x1e6400c401f854a 0x1ba00cc04f006a 0x2427d81491b2e 0x2c6449f40338032)) (q (w 0x72c08485830f32 0xab404d803303e6 0x1160278009002e 0x1e6449f8d311239) (w 0x26c007846d0af2 0x7e40f98019055a 0x5c02780090066 0x260278035008a))))) (q (q (q (q (w 0x1ea00bc0a90019 0x2e00a800b0022 0xb0a008c3fd00e5 0x574021401580ca) (w 0x11fc02a802d0a6a 0x1634289843f18c2 0x333200cc00b0812 0x306c006402d817e)) (q (w 0x6f400b80c88067 0x13bc006401783d2 0x5e15c81bd002e 0x2bc0d585ef0c91) (w 0x7a400b40458d72 0x11e2028120802f 0xfdc10880bf1c29 0x313c4a082ff14a2))) (q (q (w 0x24a024cae901f2 0x207c42788970a5e 0xff439883031282 0x1b5c11e800c809f) (w 0x14e37786e70e26 0x343c61580bd18e1 0x36202ac58d186e 0x30dc1f6800d0c52)) (q (w 0x86c04c81411aca 0x2e8a021c5130086 0x8ec12a82510db6 0x343c021406f93fa) (w 0xfc289858f1922 0x5e452040438e96 0x2d4c69a8a228133 0x5ac3b0409b847e)))) (q (q (q (w 0x26a054c58f0e96 0x206c038409b8f46 0x22d41b388ef14de 0x443ee40af95d6) (w 0x23bc51f80710ce6 0x1bb437384ef0d6a 0x306c057800d0dae 0xe44e2839f126a)) (q (w 0x1d455c823f0582 0x26439e88731426 0x26603f800b007e 0x262057c745073d) (w 0x1e8c3ca809b0f46 0x10c03f8a228133 0x26e0b381888087 0x25a413282790fca))) (q (q (w 0x1f0465c8159002a 0x3fc08e8a750fc2 0xe8409e88191042 0x271417280af14de) (w 0x1cc44398a130072 0xfc52089f500ea 0x24540f085c706e2 0x1e8c021807f0402)) (q (w 0x65c02b40158132 0x28b4021ccf9020a 0x30a400a87a3148e 0x38ec0064075802a) (w 0x2662fd81ed01aa 0x287400887dd00e1 0xb4065866f14a2 0xe0c47c80811ae2)))))))) (q (q (q (q (q (w 0x2bac35d84f50496 0x2c0d084ed11b6 0x6f40e98b7a8023 0x7dc15c85fb0082) (w 0x3e403888f918fe 0x1d3c05b8ab8805b 0xd9c33983e514ae 0xb43ee804900e6)) (q (w 0x28740098a5107fa 0x148400885670b22 0x2f6c05240738016 0x1cc52340af8446) (w 0x30a400a80750f46 0x13d40204073802a 0x88203ac61f0c32 0x37c19640b19766))) (q (q (w 0x1d4087855300de 0x1aec6ca8aa30bf2 0x17ec0208aeb0162 0xae40668d7080df) (w 0x2bac0fa806f03fa 0x10461484f50d76 0x1be1e585f90bf6 0xbdc0d084ed0019)) (q (w 0x1cc0378c2900eb 0x2c600a87a3148e 0x3142f480791601 0xdc40d880950536) (w 0x1cf402e809280f3 0x3ec337812d14ae 0x17cc1e9807902b6 0x1fd441b8731074a)))) (q (q (q (w 0x16c1fe8897109e 0x1c447c82b90a02 0x12f402f8c1f0f72 0x564031811b10ae) (w 0x298c02487dd01fa 0x296c50380f106e2 0x1c447c8997127a 0x12400987dd14a2)) (q (w 0x171c2e985d514c6 0x162c2c88a2d143a 0x78c1b880b10ace 0x291c039806f1236) (w 0x14d200ac0150f46 0x172c4f34049864a 0x19cc027405d93b6 0xd9c389823d13ba))) (q (q (w 0x1aec57587810dde 0xb941408929192a 0x8fc16080391372 0x3e439e89091572) (w 0x277c2e085c90b9a 0xfc4ed89d713a2 0x2c29e87710046 0x163c2b38015049a)) (q (w 0x1744eb405f8482 0x163c02f805d849a 0x14a02fc0150482 0x22a029ccc70d6a) (w 0x10bc4498bd30fc6 0x3435884bd01ce 0xdec57587890ece 0x11c02780e106ce))))) (q (q (w 0x2d144ee86730c46 0xa044948c1b00a6 0xb0401c89b905ca 0x242455c8295047e) (w 0x173439880f90e7a 0x27444ef85c10b92 0xfc4ed89d713c2 0x2c29e87710046)) (q (w 0x17c0c88015049a 0x2c12085950ace 0x5402f819100ba 0xeec1f1404f8016) (w 0x5d83d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,1805979735667294212),(4,121),(5,163),(6,14631420108),(7,123709488275657),(8,42041865961417977700335433692731678773),(9,1139536614907347144),(10,968339896823980085),(11,981872140478455944),(12,574474001738247999557029404725),(13,139103321989175),(14,9683530058697894847678460798417438608104819499031),(15,571997517454954283734043738269),(16,1182071540368395367148249609159298238002683908),(17,136894969610304),(19,1139516819469754525),(20,127007486189744),(21,139103321989303),(22,381157461583394933964324172064174002151477),(24,15369674953),(25,9335020888480306946205),(26,1581108),(27,139104932773974),(28,2039991),(30,250091696476507745181975683077),(31,2040039),(32,9150598493086072537208),(33,1139534415213011101),(34,70126147101307336226472109),(35,257522056795314158647300489221),(36,7969952822022347350069),(37,9076770979996406718599),(39,9187487473229441507381),(40,3247018808627060711455),(41,9335097462319295627439),(42,5132063712970980229003156489756792),(43,123709488275616),(44,2039860),(46,7121289985950601175197),(51,16979255381),(52,9731907719),(53,35062058781549237465686036),(54,13490004103),(55,614086269791118155805348077621),(56,10330559527382212321297),(58,1139534415682797783),(59,9335079445721493610551),(61,9798992004),(63,16711950551),(64,12483698850),(66,6247229771624680451386450615779332),(67,923344037020311688),(68,93098061459272188503171076),(69,10330573038180423073799),(70,3579064697306988404756),(71,66195809783272061550067844),(72,1139516821415936159),(75,127943905626919233609600886658443953069989723008269059461967167508),(76,1013429777355497629),(77,386607625934602947442883108186377607593996),(78,136904230830134),(79,41709335863392841551842233948937814156),(80,117107988783156),(82,1044931881714614408),(84,136904567349461),(85,6247608631150426571731195434278962),(86,117107988668468),(87,8560320698772526252165),(89,1139537714687254690),(90,8302039254647149166751),(91,135255434215599),(92,9150598493085333971064),(93,51180328724754812491411726226608791572),(95,1908965),(96,5839167553),(99,15033172057),(103,16710942784),(105,1499188),(106,1013431975707664541),(107,30528623901018272754302981),(109,56498477595643623349010462080541835284),(113,10330573038180288872453),(115,13134568225872584286281),(117,8215217723767883946382877681303556),(118,1040432131049029768),(119,4827783005190447967763901656973446),(122,762655693287208244388328292357),(123,1013431975707943069),(126,10330573033780631748628),(128,68009198652316040866054301),(129,129757741711553),(130,1139534415213011132),(131,15369281588),(133,1013428127953821748),(134,26599504248259490523381782),(136,85838935588831610712334356),(137,16980295766),(139,1071984270166769830),(143,8052963399303364421297108674666500),(147,1116998818513739799),(148,139104059891764),(150,1908967),(151,3210116313280722427957),(152,8194856086002234362810171000070164),(155,125909182554305),(158,287228687696087752733775544340),(161,126033911292098154500366356),(162,127008962683013),(164,1013428127618637984),(166,139100905775156),(168,139099899183156),(175,2393557084698662332589892580884502),(176,1908937),(178,389329884951174371177438964367626783047694),(183,15503581351),(186,1139514621251829812),(190,1581239),(191,74961702787801061480702072),(192,2393586806745581217320865467129909),(195,139101174349986),(201,93696104699460626004828187),(202,1032479775496354297558327697461),(207,139104999415860),(208,1139534415481471191),(214,626472621249171345934132936824),(220,8322211925),(223,139102516387892),(231,292180447668748315699653541896),(235,1013430326641549469),(239,170427993727007),(241,1116978477548445729),(243,9187491964187369340992),(253,1008859098793811989),(255,139101979811997),(259,14362001472),(260,1139536613296578748),(266,16980582614),(269,85771907293237),(270,16711868629),(274,136353804779609),(275,136904567431383),(276,1396163717603188789),(277,16980074548),(278,6937198167393267421107041015103510),(287,2040041),(288,16711876823),(289,139104865665144),(290,37782178881774034973245469),(291,56494542842844045061542538519756570630),(292,1139547059529613432),(294,2040001),(295,1022570210552941657016003649558),(297,3481929),(299,123709488177311),(300,16643792983),(301,37782510927672061018415133),(303,126457260597391),(308,1806001728584532012),(309,65289853518007069492412469),(312,1040457422635442381),(313,1396176913219117109),(317,3969701444668359264244805556172129060753260593),(320,436895896790540319),(321,1207024624592855044),(322,76473118393303623680966832),(323,9150598488138068787264),(324,287233222164179615408371974164),(325,31133086810826686853283847),(326,1052357243690878499665100554287),(327,10330573027183561941000),(328,130302598029444),(332,3800484190580992712726),(338,1581233),(341,1387177408264028189),(344,1139534415078727881),(346,15638257865),(347,549707643026093256057979797638),(348,1450129),(351,37782178728632404578320392),(352,1450159),(354,2535519096039289704697158955089940),(357,110514207752337),(359,138552828133500),(369,8376907544552654404374835960995895),(371,12618104422856315822099),(373,10330573038180288929809),(383,1387141674136010772),(389,9150598476589773553692),(391,1013427028241260745),(392,8449622215536330580174),(424,124825354434388248360312836),(436,1387155418836852789),(446,7121303503895436451997),(453,138555109081185),(463,35666558688430239680733215),(476,136352864346197),(479,71282244885533473440121005763304013844),(484,1391629878520086536),(492,70126184071352828885745823),(493,623991906020791995925701869725),(498,16980402364),(508,9335174023512558469308),(515,10330613577174005055510),(528,1026932878649892996),(540,8043748802220925706402),(541,4612172453919945277469),(547,1032478869355378396349382189109),(559,69823657410009289765150852),(567,16980123821),(568,128108607766600),(577,9224385467181551575197),(592,136347495702615),(595,13023815695588877664261),(599,136353669718105),(604,138554371768461),(618,42040648717225507789936767257037406216),(624,136352394838070),(626,123709555318944),(630,123709555400911),(632,9187455935386055524416),(635,138551350796352),(648,14757800630218742456338),(660,12544200349672429617172),(663,3481957),(674,12617996333166656798742),(723,869291495843684413),(733,15033958525),(795,3247018816873397919775),(812,31133049917344037193621526),(814,1044947826982265005),(815,138555176222784),(849,1648378493358686254),(851,124824837894019089818902550),(852,4612122915425703354421),(863,72240992360238507778736264),(866,8302034746648736022556),(880,9335011875782755852436),(892,35062058772539289297477652),(894,8412688192243150454984),(936,138555176222816),(953,1013431975909269661),(970,138555175993409),(983,3210116313280386695188),(985,1787965337157812228),(986,1873545825645395976),(987,126033542186047456325828627),(988,1823994134176776196),(989,1044962121573064870),(992,3514653),(993,3547445),(1008,3514649),(1009,3547417),(1014,3416349),(1017,3547421),(1019,3514655),(1020,136347764326487),(1025,103371385288826814867349526),(1031,14942340130748496445506),(1032,1819512527466643500),(1042,10330573038181094178833),(1047,3547447),(1048,1116978477548609557),(1049,8301994210401719582854),(1064,1387155418165714980),(1066,126035018231867610875183154),(1077,3514709),(1081,16711868617),(1082,3514711),(1086,139103590424733),(1098,3383655),(1114,1139538262832316561),(1115,1139531116745236680),(1122,436895897662758920),(1124,1117002668415320073),(1133,1117012568181407864),(1138,11363757332347545362452),(1155,31133086873891925379137543),(1184,126033763704625420093005844),(1195,7674633752569565028488),(1204,1787969188669833225),(1227,123709957595281),(1331,3416421),(1333,108313439240333),(1335,1387155418501275701),(1336,3383639),(1338,3383607),(1340,292180447927025258976732430356),(1354,287233222348656069942127812628),(1361,16980566252),(1363,869299742987010207),(1367,9150310206077084893214),(1372,139099899183261),(1374,2231322579063310946033274303594518),(1377,3416405),(1381,257522057164172478927826354196),(1387,123709555286176),(1396,3416373),(1397,16980222140),(1404,16980082797),(1406,9150598492536249680032),(1420,3247009793181334372383),(1426,3137847),(1427,11363577191111229612061),(1437,1139514621251829917),(1444,136903560536150),(1447,217903744076384856869003640854),(1451,9298230997419579539660),(1455,6936754982421794029701),(1464,1540287703248609311),(1468,287229897655069168270947041300),(1472,123709488275589),(1475,123709958037705),(1483,113260906021007),(1489,130857454641328),(1499,125732122559049518329397256),(1505,102762421305909871135760404),(1508,103366958002694580072947734),(1510,2924825),(1518,12618104421207048380447),(1523,9150553421901131186296),(1529,864791189852258327),(1530,136352864346199),(1533,1139516821281816738),(1535,70126220933327874010955926),(1536,8080394567646874599564),(1542,12544240884268099248157),(1543,10367484548974702526484),(1544,27808540860936797768810504),(1546,136905708183753),(1549,1139531116677685405),(1550,1396180759832092691),(1554,8301899612812734611484),(1556,138555109081153),(1557,9150589481488032718968),(1561,136353804632183),(1566,118211795820692),(1568,1040453574143418569),(1573,107598678076773038438522948),(1588,68010047283559290557095956),(1594,869299194304913553),(1596,123709488275652),(1599,123709957578897),(1600,1044948926493753519),(1603,136902083084342),(1613,9224371956382870790301),(1614,9335052420825128099997),(1615,2474746160557239841457292339200020),(1621,7674633752569565028492),(1623,136352864411737),(1624,11437512786193771020319),(1625,1067478469435760772),(1627,99139259408901681300668424),(1630,421967749342159459622661963987299036446724),(1635,16980590821),(1646,136902083084340),(1653,262470492037476332793527459884),(1657,16644571233),(1660,123709488275604),(1661,1062977070509400240),(1662,102762421323925919114010644),(1663,102762421346446116274118676),(1671,118761551708293),(1672,1121531562716569813),(1677,436895897662758934),(1680,74357461301979076927676551),(1690,136904768757975),(1695,1139538264443338916),(1697,15237433991633413062711),(1710,11363577191111095369757),(1713,139104060186781),(1715,139104999710877),(1720,1139538264174731440),(1726,9335165015762742583428),(1728,138003005079700),(1740,123709353959584),(1741,1013427027637182621),(1745,136353669652553),(1751,4503229787095005882048728666259588),(1757,1396163717401862197),(1779,846764701413228677),(1832,136352327770232),(1839,136354475253880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2675390 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1202fc87d13c9 0x6cc0ab85110076 0x16b430580d101ea 0x215457487e10fee) (w 0x188c413882d02be 0x7540ef8123075e 0x2dc49e8a570bce 0x14845038187004e)) (q (w 0x1d8c385838d07ca 0x1d04172872f1ace 0x29440be89cd0016 0x544f2853d00be) (w 0x1da40294005948e 0x61c1528cc7017e 0x544f2803b8016 0x2c289805480bf))) (q (q (w 0x2ba40c2830280ab 0x48c1d7882702be 0x3c4172874103be 0x203c574813080e7) (w 0x236c14784bd0fba 0x1da435d88f91192 0x296c3c2878918ea 0x61c14a80f1140e)) (q (w 0x1e6005846f154e 0x255c0e384f91855 0x16c0f78093814e 0x1f84175815911f2) (w 0xc0c09e88210232 0x2874657807906ce 0x3c40ee8055154e 0x1e6005818708de)))) (q (q (q (w 0x1e449e85e700e5 0x170c2e789e505ca 0x291c270801503ba 0x294439780051236) (w 0x5402789e500be 0xe3402e8186800b 0xa04270405d8016 0x246c152805d127a)) (q (w 0x291c0028a2d0b9a 0xe2c00a804f13ca 0x2a9a002c04f148e 0x7ac1ed83e316be) (w 0x1d3c690404f8016 0x16c04388c880bb 0x6c01589cc80bf 0x17d42fc83108057))) (q (q (w 0x70412f856480f3 0x1464241816d0e16 0x12410d8dae810f 0x2c2898d0f0a6a) (w 0x1754516858b09da 0x140158a631236 0x2ba024c01513ca 0x7143898be7172e)) (q (w 0x5b4241808707b2 0x236c28c81f9054a 0x21e00580bf01ee 0x7c1be8045154d) (w 0x2fc0fc8057010e 0x74458c401f8016 0x19cc0ca8bb6808b 0x379c5f3408787fa))))) (q (q (q (q (w 0x4b402e83db056e 0x7c528808714ae 0x2734022893d02da 0x368c46d851902fa) (w 0x13ac47c88c9145a 0x1dcc63f805709b6 0x298c02481f901ee 0x544f280050056)) (q (w 0x1382022c00b08a6 0x7342ec872b00e6 0x298c48d85fb127a 0x279400280450056) (w 0x1dec4a04049802a 0x77c07c83fd104e 0x15c4e68a2d1b46 0x294402481f902fa))) (q (q (w 0x17ec020893d026e 0x27940158a63008a 0xc2a022c005002a 0x13ec516861f0baa) (w 0xac531800f0b22 0x1240228a1c8093 0x1fc002801513ca 0x840a94005800a)) (q (w 0x77444284a70fc6 0x214200ac57d01e2 0x2ba453a8cbd004a 0x62012c50b06ea) (w 0x310415a8c2b0bfe 0x2fec0888caa8033 0x23e463a81ef06ce 0x221430784db09c6)))) (q (q (q (w 0x1f743f187930fda 0x24f40ee815314f2 0x11600580f1011a 0x29d444a828d0261) (w 0x1f743ed87df15d2 0x24c5fd404985ca 0x23e402d8c7503de 0x1ee402482eb02b2)) (q (w 0x140228119023a 0x24f43a28a0714b6 0x77414580f1011a 0x242024c00b05ca) (w 0x19cc024405d8016 0x1cbc1728a1d01ae 0x24f402e803b14a2 0x246c0ee80f1011a))) (q (q (w 0x3c4046893d00aa 0x18c46240499236 0xe5c022407387fe 0x14f4039802114f2) (w 0x7745038a5b000a 0xeb4012404581e2 0x2de43ee87db0752 0x346c0a98a79027a)) (q (w 0x1d1417280f103ba 0x82452840258e62 0x740108367007a 0x28b40228a1d004a) (w 0x1429e808d0092 0x3c40ee8a0714b6 0x961c587451236 0x77c2f383af012d)))))) (q (q (q (q (q (w 0x1cbc17280f103ba 0x296c02a893d0246 0x1160188a51140e 0x32bc2c284af0716) (w 0x138448d8745004a 0x140a012ca4714ae 0x2e8c37682bd014e 0x4b40b786d50f76)) (q (w 0x2c152805d030e 0x33ac26e88f88093 0xdd428482cb0c1e 0x2de41fb84030f26) (w 0x8468d8a79021a 0x1cc400a8a51007a 0x6451684af0166 0xb943a08049087e))) (q (q (w 0x1429e817d139a 0x291c0ee8a0714b6 0x2c012891b01e2 0x161402284ae802b) (w 0x27343a0808d195e 0x291c00a893d02fa 0x291c1c5891b01e2 0x660058027002b)) (q (w 0x27c210808314d5 0xec370846f187a 0x3e45168d671ac6 0x860ff838d01ca) (w 0x5840d68c811571 0x2c2b38caf095e 0x64046893c804b 0x541c680250042)))) (q (q (q (w 0x562708a47054a 0x33cc00a8e5f14c5 0x1f742034015948e 0x77407c8143003a) (w 0x3c41e488e48033 0x29d406d401d86f2 0x863ee87db1586 0x2cea012c00b154d)) (q (w 0x2c0ba403b8016 0x1160058832807b 0x2ae2024c00b0871 0x2c01340558016) (w 0x1760058150804f 0xf6a039c00b08bd 0x2c08040838016 0x2e0058080810f))) (q (q (w 0x294447c85010205 0x28b46d18c0d05d6 0x1dfc55786b100ae 0x181c002876503be) (w 0x206453a83790e56 0x2334410886b0fc2 0x298c17282ab0f86 0x20600a89e50056)) (q (w 0x17ec2758501003d 0xada00fc5fb0ee6 0x236c0268c7f02da 0x4643dd80a517fe) (w 0xc7418f812d0462 0xf8c073839714ae 0x21441b387790422 0x20bc3e1852f14de))))) (q (q (q (q (w 0xff4294886d10d2 0x17ec06a801f14a2 0xa940158a63000a 0x28b407c8da305ca) (w 0x20448d81f900ae 0x1d0400a89e5143a 0x1ffc1fe8088803f 0x2b0c04580eb0a52)) (q (w 0x209c01080e315d2 0x24f40ef8123075e 0x1cac5038005003e 0x368c172802b14c6) (w 0x7e402b8a2d01f2 0x279450e80811236 0x7e4f284e1002a 0x298c4e682e50875))) (q (q (w 0x1ac40078a2d0056 0x33ec0a481f91236 0x7c27d82a502c2 0x27940be801513ca) (w 0x9ac037855e803f 0x28b4289858b1702 0x1d2010c01f002a 0x4c026c58b00f2)) (q (w 0x1e7400f4013802a 0x7c0098c2880df 0x2e046be8c788027 0x8600a8a2d0042) (w 0x295c14186731895 0x8444b480ed0f9a 0x63c15c89cd05d2 0x1945938d5d05fe)))) (q (q (q (w 0x14bc02d88c900c6 0x21a460887c30fe6 0xee460683fd10da 0xdc40788a1d140e) (w 0x1bc531405b8e5e 0x4c528805b0042 0x7c002891b03c6 0xff4607802c8043)) (q (w 0x10c5168da301f2 0x30a400f8015000a 0x7c010801314a2 0x1241424013943a) (w 0x862c881a11ae2 0x8415c825703f9 0xf2c27d81610c3e 0x540098591003e))) (q (q (w 0x7a016c01f1852 0x3c51685910022 0x30a401680150026 0xda465e400f803e) (w 0xb9441787c3183a 0x288c0fd8cfc8023 0x50c3da4013818e 0x5607c837103b6)) (q (w 0xec60d82c100a5 0xd9c49480191212 0x163c4eb83f90502 0x274411f853d0482) (w 0x9344ea858513c2 0x934643824d09ee 0x66113824d13b6 0x29bc073836715f1))))))) (q (q (q (q (q (q (w 0x21b443487c30a5e 0x163c4eb80f919fe 0x934120802313ba 0x64067865f0a7a) (w 0x6600780050f36 0x3c00c824d190d 0x93427882408033 0x6600780190a7a)) (q (w 0x5445a80331229 0x194c3ce845b0ea2 0xae425e86cb0856 0x14ac47782470e06) (w 0x21ac038808b0a52 0x206441088950fc2 0x1a341cf80bb126a 0x290439e8a43018e))) (q (q (w 0x274398803f044e 0x1e8c5098a2303f6 0x4200ac2270152 0x20bc44a828d0426) (w 0x218c43480471596 0x7ec17283a110da 0x188c33983fd0e7a 0x290c51189c50026)) (q (w 0x28fc5098a4113ea 0x9042b385930072 0x1e8c10e8015007e 0x21cc00c800f000a) (w 0x128451d4005801e 0x1fe451d400f800a 0x3c41624011800a 0x560be89e48027)))) (q (q (q (w 0x141214019939a 0x1a9c2d388e4803f 0x5543ee87db15d2 0x123c275817e8047) (w 0x1e4c12782e2805b 0xaac03588190f22 0xb9439580f106f2 0x17c05c8c7e8067)) (q (w 0x9cc55e403b9192 0x21dc3118673105e 0x176409b822d14a2 0x8940d386c502fe) (w 0x287412c8a47085a 0x10e48d80051476 0x3604280802f011d 0x2e446d8c011936))) (q (q (w 0x8c072804309ea 0xcc48d802d0076 0x28742168225054a 0x1451d8259148e) (w 0x279412c8aaf09c2 0x295c00f8a63034e 0xd4200fc0051476 0x1ac40c80630f26)) (q (w 0x1cac1bc82ab057e 0xe5c043402f85ca 0x45c53a86d51b76 0x55421382310fb6) (w 0x246c01d8023039e 0x2874152812d005e 0x4531864b044a 0xb940028c331476))))) (q (q (q (q (w 0x5140274023939a 0x236a017c12d054a 0xb407b8c7f011e 0x1bbc25c81a4805b) (w 0x17dc13884f50106 0x246c017802d0172 0x28ec00080e501e2 0x8c09682a5000a)) (q (w 0x3c5238aaf02fa 0x7e0d389e5003e 0x36ec53782a50b4d 0x1aa44168821155e) (w 0x281c4e68c33077e 0x3e439889e514b6 0x5f40028a3b0372 0x69c4f2801f145a))) (q (q (w 0x28ec4f28127143a 0x96c3fc401f800a 0x1451d8573139a 0x246c013838a8047) (w 0x200a011c9e50046 0x29bc40c8afd14e2 0xa9409583e306ce 0x28ec6cc8a2d0ade)) (q (w 0x1d942234027800a 0x6046dd8623104e 0x28b42838027072e 0x28ec52d8a071b32) (w 0x298c0028c33139a 0x8c5238aaf0056 0x7c0d389e514ae 0x21c32e80248047)))) (q (q (q (w 0x1bb401486d511b6 0x91448d81d7054a 0x13ec6cc8a2d0ade 0x298c0078a47155e) (w 0xb94011800108e2 0x27940028a3b139a 0x5400f8453034e 0x4e1bc80128003)) (q (w 0x10b400080511279 0x138450e80051476 0x59200ac9e514ae 0x229c3518267054e) (w 0xb9c3cb811f0fca 0x21d446b80e317ba 0x20b441787db0fee 0xebc0ef84291a86))) (q (q (w 0x1d9409280510026 0x192c39f84e10be2 0x24f40028a3b002a 0x291c0158a630002) (w 0x5650e89e5001e 0x246c6cd86371459 0x449e81250026 0xac53180051476)) (q (w 0x544f2800f148e 0x1be427040138032 0x3c43958001127a 0x28b46cd891b06f2) (w 0x28ec0098bf50ade 0x291c0158a63000a 0x42000c9e5001e 0x922000c0010f3a)))))) (q (q (q (q (q (w 0x16b40b1400f970e 0x1ee428787b70306 0x4613488110fce 0x276400080051691) (w 0x8543a84013800a 0x5600286070002 0x28f200cc24d0001 0x8544f3401f806e)) (q (w 0x8e0028001049a 0x4c000879d003d 0x139405a4013800a 0x1410a89ce803f) (w 0x642dd40258002 0x7c30c40278046 0xcc00fc929184a 0xa62bb842d00a2))) (q (q (w 0x32f43f2807d0135 0x76400e80610f66 0x206453a837901e2 0xb9415588210f82) (w 0x238c0f88ad6803b 0x29d41908235003a 0xea41d6850d0a1e 0x1ac64f88191252)) (q (w 0x3c41bc82ab0df2 0x1d0c4f089d10e56 0x1e5a00ec2e50eca 0x17c41d781df164a) (w 0x188c364801d003e 0xc418789dd16ae 0x1d9401489d509f6 0x1c3c3a68bf31372)))) (q (q (q (w 0x277c2cc8d110e86 0x1dc4013801913ae 0x8fc009803f0046 0x8cc008401d8002) (w 0x21c41ff836d06ee 0xa2409787af169e 0x1cc42168a951792 0x241c09580f90372)) (q (w 0x79c28382e50ade 0xfc4ef89d1184a 0xb9412289e10002 0x4c2b781b91372) (w 0x64c3db80848023 0x21c4416882107fe 0xefc14c82890f5e 0x3e4398842d1792))) (q (q (w 0x15bc483812b0e86 0x31a200fc50705ca 0x7c4ea859d09f6 0x4c07c89b90022) (w 0x401f89df13a2 0x9c00e801913c2 0x3ba008c0010072 0x29c03486d709de)) (q (w 0x327402a8017001a 0x17643a882b9116a 0x1e7448a893511de 0x19645b888250a8a) (w 0x8fc0028453085a 0xfc52087e10256 0x20b443a87a3018e 0x400880130452))))) (q (q (q (q (w 0x1cbc0558794800b 0x305451f870b0e1e 0x14509859b0062 0x209c57487a31446) (w 0xb9400880010452 0x1c4c69f40058026 0x140124017998e 0x4400289c50f52)) (q (w 0x663ce8010800b 0xe400c80150009 0x30400940018002 0x32000c0010022) (w 0x24000400589f2 0x3660d80988003 0xd2008c58b00e9 0x406940138002))) (q (q (w 0x240548a62802b 0xd40548cf28033 0x134523401d8002 0x6400480a9003a) (w 0x41c05f80168033 0x6412140178002 0x16200cc00914c6 0x6600c801d8002)) (q (w 0x7e08b84db196d 0x2400c80131ca1 0x8e00989e48033 0x6600080590031) (w 0x402c801319e5 0x9e00080a0804b 0x532014c0010159 0x401e402d8002)))) (q (q (q (w 0xc600081be805f 0x67a019c00119b9 0x411540358002 0xee000805c8073) (w 0x4a201ec0010215 0x7452340018002 0x28ba012c0250012 0x298a01fc019002e)) (q (w 0x9411380170012 0x19c01f40178f3a 0x1e7400c82cf0226 0x240114017802e) (w 0xfe0128227002e 0x4c00c801d050d 0x5e0128017007e 0x1200cc75114c5))) (q (q (w 0x1ea002c0c509de 0x2a013c0270052 0x2942005c0210072 0x8600b8009003a) (w 0x1ca014c0270089 0x162c28985fb1a1e 0x2e0b0800a8073 0x28c551804b0009)) (q (w 0x12dc01381fd0582 0x1bf445b802f1966 0x2e0463c8cf900ae 0x144c2c5803d020a) (w 0x2092002c0170016 0x295c47c80e7179a 0x1ac402080b718fe 0x2bac02a83e50e16)))))))) (q (q (q (q (w 0x287401680350002 0x181c00c801d0016 0x2f0c3838cb08003 0x1f743ed8ac314ea) (w 0x448d883101fa 0x48c0028a2d1b46 0x2c50e801b034e 0x63038019003a)) (q (w 0x2c00e89971191 0x12fc13d40058bf6 0x2f0c23284610e06 0x299c129883907a6) (w 0x1f841b385c71586 0x135460887dd0fbe 0x1cb41fe800502b2 0x78c5168da301e6))) (q (q (w 0x17ec00680111236 0x2c50e8001127a 0xc3038019003a 0x1d0401083a1062e) (w 0x2792001c0250012 0x6400d80030066 0xe01286070012 0x74008c0151399)) (q (w 0x28ea001c0090006 0x2c00c401b806e 0x7c376400b8c0e 0xec16086d502de) (w 0xff40ac87df04a6 0x28b46d181e31062 0x24f401c800d000a 0x2874339800114ae)))) (q (q (q (w 0xac4f287410016 0x19bc69a86070032 0x19bc69a8011004a 0x181c00c801b0006) (w 0x1e740048021004a 0x1fc00480230003 0x41034003804a 0xa4435f40018006)) (q (w 0x1c03680b903fa 0x3c6cc8cfb0dda 0x13ec0b082b10052 0xec0188a1d0582) (w 0x2734009824900ee 0x27946148017002a 0x429e80250026 0x1d0012))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h63 h64 h92 h110 h120 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4091,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1728,Z2426⟩,⟨⟨(R Z270 u5 5),Z3759,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),Z1869,(R u120 Z2678 120)⟩,⟨⟨Z479,Z3942,Z479,Z479⟩,(R Z1310 u28 28),(R u120 Z2057 120),(R u57 Z2925 57)⟩,⟨⟨Z671,(R Z4018 u20 20),Z671,Z671⟩,Z1533,(R u12 Z2238 12),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z4114,Z924,Z924⟩,Z1761,Z2488⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,(R u21 Z1141 21),(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z517 12),Z3962,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1365 u28 28),Z2117,(R u57 Z2947 57)⟩,⟨⟨(R Z721 u110 110),Z4036,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u63 Z1560 63),(R Z2272 u76 76),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z971,Z4134,Z971,Z971⟩,Z1800,(R Z2588 u122 122)⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,Z1190,(R u37 Z1961 37),Z2796⟩,⟨⟨Z556,(R Z3981 u20 20),Z556,Z556⟩,(R u92 Z1438 92),Z2188,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z772,Z4054,Z772,Z772⟩,(R Z1601 u127 127),Z2330,Z3337⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3703,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u92 Z1035 92),Z4159,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1842,Z2639⟩,⟨⟨(R u65 Z450 65),Z3902,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1228 120),Z2026,(R u120 Z2898 120)⟩,⟨⟨Z622,Z3997,Z622,Z622⟩,(R u85 Z1490 85),Z2220,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z794 12),Z4073,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u92 Z1649 92),(R u63 Z2388 63),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4098,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1749,(R u64 Z2445 64)⟩,⟨⟨Z290,Z3774,Z290,Z290⟩,(R u85 Z1107 85),(R u37 Z1878 37),Z2682⟩,⟨⟨Z503,Z3946,Z503,Z503⟩,(R Z1314 u28 28),(R u57 Z2070 57),(R u57 Z2929 57)⟩,⟨⟨Z692,(R Z4022 u20 20),Z692,Z692⟩,Z1540,(R u12 Z2243 12),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,Z4118,Z930,Z930⟩,Z1770,Z2537⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,Z1154,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z521 12),Z3966,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 Z1372 92),Z2139,(R u57 Z2952 57)⟩,⟨⟨Z725,Z4040,Z725,Z725⟩,(R u63 Z1566 63),(R u37 Z2278 37),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,Z4139,Z982,Z982⟩,Z1811,(R Z2593 u122 122)⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,(R u120 Z1215 120),(R u101 Z1987 101),Z2806⟩,⟨⟨(R Z561 u76 76),Z3985,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u92 (R Z1446 u76 76) 92),Z2194,(R u121 Z3027 121)⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,(R Z1605 u127 127),Z2340,Z3359⟩⟩,⟨⟨⟨Z173,Z3712,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z1846,Z2644⟩,⟨⟨(R u12 Z462 12),Z3906,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1245 57),(R u120 Z2043 120),(R u120 Z2908 120)⟩,⟨⟨Z645,Z4001,Z645,Z645⟩,Z1501,Z2224,(R u121 Z3137 121)⟩,⟨⟨Z805,Z4079,Z805,Z805⟩,(R u37 (R u1 Z1672 1) 37),(R u63 Z2394 63),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4104,Z883,Z883⟩,Z1753,Z2466⟩,⟨⟨(R Z297 u69 69),Z3782,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1890 101),(R u120 Z2686 120)⟩,⟨⟨(R Z507 u76 76),Z3950,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u92 Z1326 92),Z2086,(R u121 Z2938 121)⟩,⟨⟨Z698,(R Z4026 u20 20),Z698,Z698⟩,Z1545,Z2254,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4124,Z936,Z936⟩,Z1775,Z2557⟩,⟨⟨Z346,Z3839,Z346,Z346⟩,(R u85 Z1166 85),(R u101 Z1932 101),Z2753⟩,⟨⟨Z530,Z3970,Z530,Z530⟩,(R u92 Z1422 92),Z2143,(R u57 Z2956 57)⟩,⟨⟨Z748,Z4044,Z748,Z748⟩,(R u63 Z1573 63),(R u37 Z2291 37),Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1020 92),Z4145,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1817,Z2610⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1219,(R u101 Z1997 101),(R Z2829 u56 56)⟩,⟨⟨(R u12 Z587 12),Z3989,(R u12 Z587 12),(R u12 Z587 12)⟩,(R u21 Z1461 21),Z2201,(R u121 Z3040 121)⟩,⟨⟨(R u12 Z782 12),Z4065,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u64 Z1622 64),Z2346,Z3395⟩⟩,⟨⟨⟨Z180,Z3718,Z180,Z180⟩,(R u85 Z1066 85),Z1857,Z2649⟩,⟨⟨(R u12 Z471 12),Z3910,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1274 121),Z2048,(R u57 Z2914 57)⟩,⟨⟨Z657,Z4006,Z657,Z657⟩,Z1512,Z2228,Z3158⟩,⟨⟨Z812,Z4083,Z812,Z812⟩,(R u101 (R u65 Z1698 65) 101),(R u63 Z2401 63),Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z906 u20 20),Z4108,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1757,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z308,Z3787,Z308,Z308⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u120 Z2690 120)⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,Z1358,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z711,(R Z4031 u20 20),Z711,Z711⟩,Z1554,Z2261,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨(R Z959 u20 20),Z4128,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1796,Z2566⟩,⟨⟨Z365,Z3858,Z365,Z365⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u120 Z2792 120)⟩,⟨⟨Z550,Z3974,Z550,Z550⟩,(R u92 Z1429 92),(R (R Z2168 u110 110) u122 122),(R u57 Z3002 57)⟩,⟨⟨Z752,Z4050,Z752,Z752⟩,Z1585,(R u101 Z2317 101),Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1029 92),Z4152,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1831,Z2619⟩,⟨⟨(R u65 Z440 65),Z3897,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1224 120),Z2009,Z2851⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z3993,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,(R u85 Z1482 85),Z2215,(R u64 Z3057 64)⟩,⟨⟨(R u12 Z788 12),Z4069,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u92 Z1637 92),Z2382,Z3427⟩⟩,⟨⟨⟨Z247,Z3742,Z247,Z247⟩,(R u21 Z1079 21),Z1865,(R u120 Z2674 120)⟩,⟨⟨(R u12 Z475 12),Z3915,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1288,(R u120 Z2053 120),(R u57 Z2921 57)⟩,⟨⟨(R Z666 u69 69),Z4012,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1519,(R u12 Z2233 12),(R u64 Z3173 64)⟩,⟨⟨Z819,Z4087,Z819,Z819⟩,Z1723,Z2413,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4092,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1729,(R Z2432 u127 127)⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,(R u21 Z1086 21),Z1870,(R u120 Z2679 120)⟩,⟨⟨Z484,(R Z3943 u20 20),Z484,Z484⟩,(R Z1311 u28 28),Z2059,(R u57 Z2926 57)⟩,⟨⟨Z675,(R Z4019 u20 20),Z675,Z675⟩,Z1536,(R u12 Z2239 12),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z925,Z4115,Z925,Z925⟩,Z1762,(R u57 Z2490 57)⟩,⟨⟨Z332,Z3813,Z332,Z332⟩,(R u21 Z1142 21),(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z518 12),(R Z3963 u20 20),(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1366 u28 28),Z2122,(R u57 Z2948 57)⟩,⟨⟨(R Z722 u110 110),Z4037,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u63 Z1562 63),(R Z2273 u76 76),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z972,Z4135,Z972,Z972⟩,Z1801,(R Z2589 u122 122)⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1969 37),Z2797⟩,⟨⟨Z557,(R Z3982 u20 20),Z557,Z557⟩,(R u92 (R Z1441 u76 76) 92),Z2191,(R u57 Z3013 57)⟩,⟨⟨Z773,Z4055,Z773,Z773⟩,(R Z1602 u127 127),Z2333,Z3339⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3707,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1038,Z4165,Z1038,Z1038⟩,Z1843,Z2641⟩,⟨⟨Z455,Z3903,Z455,Z455⟩,Z1235,Z2029,(R u120 Z2901 120)⟩,⟨⟨(R Z642 u5 5),Z3998,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1493 85),Z2221,Z3105⟩,⟨⟨(R u12 Z795 12),Z4074,(R u12 Z795 12),(R u12 Z795 12)⟩,(R Z1656 u128 128),Z2389,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1750,(R u64 Z2447 64)⟩,⟨⟨Z291,Z3775,Z291,Z291⟩,(R u85 Z1108 85),(R u37 Z1879 37),Z2683⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,(R u92 Z1316 92),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z693,(R Z4023 u20 20),Z693,Z693⟩,Z1541,Z2250,(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z931,Z4119,Z931,Z931⟩,Z1771,Z2541⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,(R u85 Z1156 85),(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z522 12),Z3967,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u92 Z1375 92),Z2140,(R u57 Z2953 57)⟩,⟨⟨Z727,Z4041,Z727,Z727⟩,Z1570,(R u37 Z2284 37),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,Z4141,Z983,Z983⟩,Z1813,Z2594⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,Z1216,(R u101 Z1988 101),(R u63 Z2823 63)⟩,⟨⟨(R Z562 u76 76),Z3986,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1447,Z2195,(R u121 Z3028 121)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1606,Z2341,Z3372⟩⟩,⟨⟨⟨Z174,Z3713,Z174,Z174⟩,(R u85 Z1060 85),Z1849,Z2645⟩,⟨⟨(R u12 Z463 12),Z3907,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u57 Z1251 57),(R u120 Z2045 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z647,Z4002,Z647,Z647⟩,Z1506,Z2225,(R u121 Z3138 121)⟩,⟨⟨Z806,Z4080,Z806,Z806⟩,(R u37 (R u1 Z1677 1) 37),Z2395,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z4105,Z901,Z901⟩,Z1754,Z2468⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u101 Z1891 101),Z2687⟩,⟨⟨(R Z508 u76 76),Z3951,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u92 Z1328 92),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z700,(R Z4027 u20 20),Z700,Z700⟩,Z1546,Z2255,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z4125,Z954,Z954⟩,Z1782,Z2562⟩,⟨⟨(R Z349 u69 69),Z3840,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,(R u92 Z1424 92),(R (R Z2164 u110 110) u122 122),Z2999⟩,⟨⟨Z749,Z4045,Z749,Z749⟩,Z1580,(R u37 Z2296 37),Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),Z4146,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1818,Z2615⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u120 Z2838 120)⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z3990,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,(R u21 Z1467 21),Z2203,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z783 12),Z4066,(R u12 Z783 12),(R u12 Z783 12)⟩,(R Z1627 u28 28),Z2347,Z3403⟩⟩,⟨⟨⟨Z183,Z3721,Z183,Z183⟩,(R u85 Z1068 85),Z1858,Z2650⟩,⟨⟨(R u12 Z472 12),Z3911,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u121 Z1277 121),(R u120 Z2049 120),(R u57 Z2916 57)⟩,⟨⟨Z660,Z4007,Z660,Z660⟩,Z1513,(R u12 Z2230 12),(R u64 Z3160 64)⟩,⟨⟨Z813,Z4084,Z813,Z813⟩,(R u101 (R u65 Z1703 65) 101),(R u63 Z2402 63),Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z920,Z4109,Z920,Z920⟩,Z1758,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z309,Z3789,Z309,Z309⟩,(R u21 Z1132 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2691 120)⟩,⟨⟨(R u12 Z513 12),Z3958,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1362 u28 28),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z714,(R Z4032 u20 20),Z714,Z714⟩,(R u63 Z1557 63),Z2263,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z4130,Z967,Z967⟩,Z1797,Z2567⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,(R u85 Z1171 85),(R Z1957 u110 110),(R u120 Z2793 120)⟩,⟨⟨Z551,Z3975,Z551,Z551⟩,(R u92 Z1431 92),(R (R Z2169 u110 110) u122 122),(R u57 Z3003 57)⟩,⟨⟨Z753,Z4051,Z753,Z753⟩,Z1587,(R u101 Z2320 101),Z3327⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R u92 Z1030 92),Z4156,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1834,Z2626⟩,⟨⟨(R u65 Z441 65),Z3899,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2011,(R Z2858 u127 127)⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,(R u85 Z1484 85),Z2217,(R u64 Z3069 64)⟩,⟨⟨(R u12 Z789 12),Z4070,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u92 Z1643 92),Z2383,Z3432⟩⟩,⟨⟨⟨Z258,Z3746,Z258,Z258⟩,(R u21 Z1080 21),Z1866,Z2675⟩,⟨⟨Z476,Z3916,Z476,Z476⟩,Z1296,(R u120 Z2054 120),(R u57 Z2922 57)⟩,⟨⟨(R Z668 u69 69),Z4013,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1524,Z2234,(R u64 Z3174 64)⟩,⟨⟨Z823,Z4088,Z823,Z823⟩,Z1724,Z2415,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4093,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1732,(R Z2434 u127 127)⟩,⟨⟨Z287,Z3764,Z287,Z287⟩,(R u85 Z1104 85),(R u37 Z1874 37),(R u120 Z2680 120)⟩,⟨⟨Z492,Z3944,Z492,Z492⟩,(R Z1312 u28 28),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z681,(R Z4020 u20 20),Z681,Z681⟩,Z1538,(R u12 Z2241 12),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z4116,Z927,Z927⟩,Z1763,Z2511⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,(R u21 Z1143 21),(R u37 Z1909 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z519 12),Z3964,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1367,Z2135,(R u57 Z2949 57)⟩,⟨⟨(R Z723 u110 110),Z4038,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u63 Z1563 63),(R Z2274 u76 76),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z4136,Z980,Z980⟩,Z1808,(R Z2591 u122 122)⟩,⟨⟨Z402,Z3866,Z402,Z402⟩,Z1213,(R u101 Z1985 101),Z2799⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,(R u92 (R Z1443 u76 76) 92),Z2192,(R u57 Z3014 57)⟩,⟨⟨Z774,Z4056,Z774,Z774⟩,(R Z1603 u127 127),Z2335,Z3341⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3708,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1046 21),Z1844,Z2642⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,(R u57 Z1239 57),(R Z2035 u56 56),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z3999,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,Z2222,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z796 12),Z4076,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1659,(R u63 Z2390 63),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1751,(R u64 Z2451 64)⟩,⟨⟨(R Z294 u69 69),Z3776,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2684 120)⟩,⟨⟨Z505,Z3948,Z505,Z505⟩,(R u92 Z1317 92),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z694,(R Z4024 u20 20),Z694,Z694⟩,Z1542,Z2251,(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4121,Z932,Z932⟩,Z1773,Z2545⟩,⟨⟨Z343,Z3833,Z343,Z343⟩,(R u85 Z1158 85),(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z525,Z3968,Z525,Z525⟩,Z1393,Z2141,(R u57 Z2954 57)⟩,⟨⟨Z734,Z4042,Z734,Z734⟩,(R u63 Z1571 63),(R u37 Z2285 37),Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,Z4142,Z985,Z985⟩,Z1814,Z2598⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,(R u120 Z1217 120),(R u101 Z1995 101),(R u63 Z2824 63)⟩,⟨⟨(R Z563 u76 76),Z3987,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u21 Z1449 21),Z2196,(R u121 Z3029 121)⟩,⟨⟨(R u12 Z778 12),Z4062,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1609,Z2342,Z3375⟩⟩,⟨⟨⟨Z177,Z3715,Z177,Z177⟩,(R u85 Z1062 85),Z1855,Z2646⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,(R u121 Z1265 121),Z2046,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z648,Z4003,Z648,Z648⟩,Z1507,Z2226,(R u121 Z3150 121)⟩,⟨⟨Z807,Z4081,Z807,Z807⟩,(R u37 (R u1 Z1678 1) 37),(R u63 Z2399 63),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4106,Z903,Z903⟩,Z1755,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,Z1129,(R u101 Z1894 101),Z2688⟩,⟨⟨(R Z509 u76 76),Z3952,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1339 u122 122),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z703,(R Z4028 u20 20),Z703,Z703⟩,Z1547,Z2257,(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z956,Z4126,Z956,Z956⟩,Z1785,Z2563⟩,⟨⟨(R Z352 u69 69),Z3841,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1937 101),(R u120 Z2790 120)⟩,⟨⟨Z532,Z3972,Z532,Z532⟩,(R u92 Z1425 92),(R (R Z2166 u110 110) u122 122),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z750,Z4047,Z750,Z750⟩,Z1582,(R u101 Z2313 101),Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1024 92),Z4149,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1822,Z2616⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u101 Z1999 101),(R u120 Z2839 120)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z3991,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,(R u85 Z1475 85),Z2205,(R Z3050 u127 127)⟩,⟨⟨(R u12 Z784 12),Z4067,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u92 Z1633 92),Z2348,Z3408⟩⟩,⟨⟨⟨Z186,Z3722,Z186,Z186⟩,(R u85 Z1069 85),Z1859,Z2655⟩,⟨⟨(R u12 Z473 12),Z3912,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1280 121),(R u120 Z2051 120),(R u57 Z2917 57)⟩,⟨⟨Z663,Z4008,Z663,Z663⟩,Z1517,Z2231,(R u64 Z3162 64)⟩,⟨⟨Z817,Z4085,Z817,Z817⟩,(R u101 (R u65 Z1704 65) 101),Z2409,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z4111,Z922,Z922⟩,Z1759,(R Z2486 u128 128)⟩,⟨⟨(R Z323 u5 5),Z3791,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),Z1905,(R u120 Z2692 120)⟩,⟨⟨(R u12 Z515 12),Z3959,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1363 u28 28),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R Z719 u110 110),Z4034,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1558,Z2266,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z4131,Z968,Z968⟩,Z1798,Z2573⟩,⟨⟨Z375,Z3861,Z375,Z375⟩,Z1180,Z1958,(R u120 Z2794 120)⟩,⟨⟨Z554,Z3978,Z554,Z554⟩,(R u92 Z1433 92),Z2170,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z754,Z4052,Z754,Z754⟩,Z1591,(R u101 Z2322 101),Z3328⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3670,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u92 Z1032 92),Z4157,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1839,Z2630⟩,⟨⟨(R u65 Z443 65),(R Z3900 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),Z2020,(R u120 Z2888 120)⟩,⟨⟨Z619,Z3995,Z619,Z619⟩,(R u85 Z1487 85),Z2218,(R Z3076 u28 28)⟩,⟨⟨(R u12 Z790 12),Z4071,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u92 Z1644 92),(R u63 Z2385 63),Z3433⟩⟩,⟨⟨⟨Z261,Z3749,Z261,Z261⟩,(R u21 Z1081 21),Z1867,Z2676⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,Z1305,Z2055,(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z4014,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,(R u12 Z2236 12),Z3178⟩,⟨⟨(R Z824 u76 76),Z4089,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1726,Z2417,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1735,Z2435⟩,⟨⟨Z288,Z3769,Z288,Z288⟩,(R u85 Z1106 85),(R u37 Z1875 37),Z2681⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,Z1313,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z687,(R Z4021 u20 20),Z687,Z687⟩,Z1539,(R u12 Z2242 12),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z4117,Z929,Z929⟩,Z1765,(R u121 Z2516 121)⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,(R u21 Z1145 21),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z520 12),Z3965,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1369 92),Z2138,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4039,Z724,Z724⟩,Z1565,Z2276,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,Z4138,Z981,Z981⟩,Z1809,(R Z2592 u122 122)⟩,⟨⟨Z403,Z3868,Z403,Z403⟩,Z1214,(R u101 Z1986 101),Z2804⟩,⟨⟨(R Z559 u76 76),Z3984,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 (R Z1444 u76 76) 92),Z2193,(R u57 Z3015 57)⟩,⟨⟨Z775,Z4057,Z775,Z775⟩,(R Z1604 u127 127),Z2336,Z3351⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3710,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1050 21),Z1845,Z2643⟩,⟨⟨(R u12 Z460 12),Z3905,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1242 57),Z2042,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4000,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1500,Z2223,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z801,Z4077,Z801,Z801⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2392 63),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4103,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1752,Z2457⟩,⟨⟨(R Z296 u69 69),Z3780,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1889 101),(R u120 Z2685 120)⟩,⟨⟨(R Z506 u76 76),Z3949,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1325 92),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z697,(R Z4025 u20 20),Z697,Z697⟩,Z1544,Z2252,(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4122,Z934,Z934⟩,Z1774,Z2551⟩,⟨⟨Z344,Z3835,Z344,Z344⟩,(R u85 Z1159 85),(R u37 Z1915 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,(R u92 Z1421 92),Z2142,(R u57 Z2955 57)⟩,⟨⟨Z747,Z4043,Z747,Z747⟩,(R u63 Z1572 63),(R u37 Z2287 37),Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1017 92),Z4143,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1815,Z2604⟩,⟨⟨(R u1 Z417 1),Z3880,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R u63 Z2826 63)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3988,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u21 Z1452 21),Z2198,(R u121 Z3039 121)⟩,⟨⟨Z779,Z4063,Z779,Z779⟩,(R u64 Z1616 64),Z2344,Z3388⟩⟩,⟨⟨⟨Z179,Z3716,Z179,Z179⟩,(R u85 Z1065 85),Z1856,Z2647⟩,⟨⟨(R u12 Z470 12),Z3909,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u121 Z1271 121),(R u120 Z2047 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z656,Z4004,Z656,Z656⟩,Z1511,(R u12 Z2227 12),(R Z3155 u127 127)⟩,⟨⟨Z811,Z4082,Z811,Z811⟩,(R u101 (R u65 Z1692 65) 101),Z2400,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z4107,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1756,(R Z2483 u110 110)⟩,⟨⟨Z305,Z3786,Z305,Z305⟩,(R u21 Z1130 21),(R u101 Z1895 101),Z2689⟩,⟨⟨(R Z511 u76 76),Z3953,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1341,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z709,(R Z4029 u20 20),Z709,Z709⟩,Z1553,Z2260,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨(R Z957 u20 20),Z4127,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1788,Z2565⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,(R u85 Z1169 85),(R u101 Z1938 101),(R u120 Z2791 120)⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,(R u92 Z1427 92),(R Z2167 u122 122),(R u57 Z3001 57)⟩,⟨⟨Z751,Z4048,Z751,Z751⟩,Z1584,(R u101 Z2316 101),Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1026 92),Z4151,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1828,Z2618⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u120 Z2842 120)⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z3992,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,(R u85 Z1481 85),Z2214,Z3052⟩,⟨⟨Z787,Z4068,Z787,Z787⟩,Z1635,Z2353,Z3417⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3724,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 (R Z1075 u69 69) 85),Z1860,Z2661⟩,⟨⟨(R u12 Z474 12),Z3913,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1282,Z2052,(R u57 Z2918 57)⟩,⟨⟨(R Z665 u69 69),Z4011,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1518,(R u12 Z2232 12),(R u64 Z3172 64)⟩,⟨⟨Z818,Z4086,Z818,Z818⟩,Z1712,Z2412,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4112,Z923,Z923⟩,Z1760,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R Z326 u5 5),Z3792,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1140 21),(R u37 Z1906 37),Z2693⟩,⟨⟨(R u12 Z516 12),Z3961,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1364 u28 28),Z2112,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z720 u110 110),Z4035,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1559,(R Z2271 u76 76),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,Z4133,Z969,Z969⟩,Z1799,Z2586⟩,⟨⟨Z381,Z3862,Z381,Z381⟩,Z1182,(R u37 Z1959 37),(R u120 Z2795 120)⟩,⟨⟨Z555,Z3979,Z555,Z555⟩,(R u92 Z1435 92),Z2187,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z763,Z4053,Z763,Z763⟩,Z1596,(R Z2325 u110 110),Z3331⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3694,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u92 Z1033 92),Z4158,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1840,Z2636⟩,⟨⟨(R u65 Z449 65),Z3901,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1227 120),Z2022,(R u120 Z2897 120)⟩,⟨⟨Z621,Z3996,Z621,Z621⟩,(R u85 Z1488 85),Z2219,(R u92 Z3088 92)⟩,⟨⟨Z793,Z4072,Z793,Z793⟩,Z1646,Z2387,Z3436⟩⟩,⟨⟨⟨Z262,Z3756,Z262,Z262⟩,(R u21 Z1083 21),Z1868,Z2677⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,(R Z1309 u28 28),(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),(R Z4017 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1530,Z2237,Z3183⟩,⟨⟨Z830,Z4090,Z830,Z830⟩,Z1727,Z2421,Z3495⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
