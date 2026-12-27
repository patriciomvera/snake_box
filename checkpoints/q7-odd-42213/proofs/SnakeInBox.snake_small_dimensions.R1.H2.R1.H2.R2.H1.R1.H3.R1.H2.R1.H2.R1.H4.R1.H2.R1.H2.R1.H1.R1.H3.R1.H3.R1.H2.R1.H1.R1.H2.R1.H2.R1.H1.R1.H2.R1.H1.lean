import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2613234 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1597475) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 53331750395977) (lf 14020088509751603462204)) (node (node (lf 110512261177481) (lf 14227767363) (lf 110512261177481) (lf 110512261177481)) (lf 1080961229026328744) (lf 14967087323) (lf 3326241)) (node (lf 117110136283269) (lf 69823350956079) (lf 129757540286628) (lf 3539287)) (node (lf 999903581552459918) (lf 44535120453701) (lf 62129856946257) (lf 116557896908816))) (node (node (node (lf 2483134469) (lf 1925283) (lf 2483134469) (lf 2483134469)) (lf 7315267629) (lf 6107603027) (lf 17114587327)) (node (node (lf 87420906365063) (lf 116561655005256) (lf 87420906365063) (lf 87420906365063)) (lf 103366241173668) (lf 68725718556749) (lf 3211569)) (node (lf 1677910025) (lf 35738356260897) (lf 130857387704486) (lf 3408231)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 974965) (lf 109961363914776))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 3288719375) (lf 12544308434414017740820) (lf 3252619)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 53332689936415) (lf 3506497)) (node (lf 102815008792731) (lf 46734412161093) (lf 68727060930637) (lf 3482023)) (node (lf 1466531) (lf 14027432133) (lf 2056403) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 138550545711156) (lf 40133852209157) (lf 40133852209157)) (lf 8781505959783715618958) (lf 1761493) (lf 3326231)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311917) (lf 1585320401457348688) (lf 3293515)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 69826572574799) (lf 3359103)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 8523833435) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 13423108168) (lf 1204357) (lf 1204357)) (lf 96768366002312) (lf 53331750363153) (lf 16980484285)) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 1482931) (lf 14698569883) (lf 3309863)) (node (lf 47830433718291) (lf 11732417495893935505438) (lf 57731273252903) (lf 3178845)) (node (lf 35736342749209) (lf 57729796874309) (lf 62129722695761) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 16912769148) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 14430150867) (lf 2089213)) (node (node (lf 927837190414786694) (lf 13422649416) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241058964) (lf 139103053766813) (lf 3424565)) (node (lf 10268876937) (lf 4362575905) (lf 62129454243881) (lf 3178861)) (node (lf 88521357598865) (lf 1695939) (lf 1007735) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 14832803989) (lf 3350935)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 12819341499) (lf 69825364418639) (lf 3195205)) (node (lf 981886983818403986) (lf 11953868503918561476612) (lf 16980517101) (lf 3424627)) (node (lf 99517413531813) (lf 15906480325) (lf 1728691) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 13422362688) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 1843413) (lf 3522841)) (node (node (lf 99516071190675) (lf 17046683755) (lf 99516071190675) (lf 99516071190675)) (lf 68723570745373) (lf 1585320401457250336) (lf 3211601)) (node (lf 1302559) (lf 56630687883271) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 15503532199) (lf 16040730831) (lf 16980598971) (lf 123155906297886)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 101553901283135817486237712) (lf 14093884496544902529086)) (node (node (lf 95117487743109) (lf 1925187) (lf 95117487743109) (lf 95117487743109)) (lf 1466515) (lf 68725987057755) (lf 3162411)) (node (lf 47830836371475) (lf 17114325179) (lf 108203214782563847118798886) (lf 3408225)) (node (lf 35736342732825) (lf 12101532526851584983048) (lf 13577312605488510992432) (lf 86871619387416))) (node (node (node (lf 13221601413) (lf 11274813480) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 14430134419) (lf 2072801)) (node (node (lf 6493974569610265067656) (lf 117661971955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1458342) (lf 1826911) (lf 3440955)) (node (lf 17044376608787) (lf 581699) (lf 909419) (lf 3211631)) (node (lf 1008894837821505688) (lf 1053962173398220994) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 11879702671) (lf 12618104422856248672326) (lf 3547567)) (node (node (lf 46730922074131) (lf 15033262176) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 140202699612319) (lf 3408201)) (node (lf 85837127663781805736280084) (lf 14295867589) (lf 16980484269) (lf 3187075)) (node (lf 12148088997) (lf 8707854109071898083468) (lf 7852433461) (lf 138548935098396))) (node (node (node (lf 110510650499207) (lf 15435874368) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446929) (lf 1843353) (lf 3277083)) (node (lf 86321931657349) (lf 103915996946589) (lf 1843361) (lf 3473749)) (node (lf 86441664369572614550798358) (lf 127007083520135) (lf 140203773452495) (lf 85771570872336)) (node (lf 15503515783) (lf 13893165199) (lf 9372081034554964132026) (lf 139648580960286)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 132505178546321) (lf 115457101795695841518534718)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661834773) (lf 53332555767837) (lf 3309867)) (node (lf 18143619768341) (lf 17114325151) (lf 108203214782563297027211302) (lf 3514795)) (node (lf 35736342700049) (lf 13490512009) (lf 16175194349) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 51132995510293) (lf 3187075)) (node (node (lf 7674638256168252850312) (lf 15772319828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362510361) (lf 53332690001999) (lf 3326271)) (node (lf 10404368998033204142098) (lf 1630403) (lf 1958123) (lf 3375473)) (node (lf 417827) (lf 5436448781) (lf 811059) (lf 10940022812))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 12618104422856248573974) (lf 3326223)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860085) (lf 9371954918370892693662) (lf 3162443)) (node (lf 121506572230797) (lf 7822338331541218279556) (lf 1957999) (lf 3416479)) (node (lf 11611185285) (lf 7449747535) (lf 2056315) (lf 92369580261406))) (node (node (node (lf 92918464454789) (lf 16912449600) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849681) (lf 6376087579) (lf 3440925)) (node (lf 117110136316053) (lf 1135011022429913260) (lf 15906414757) (lf 3408215)) (node (lf 999887088878043278) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 98965710602256)) (node (lf 2751782921) (lf 53331750412361) (lf 14020088513050675347548) (lf 12080930868))))) (node (node (node (node (node (lf 286739) (lf 1335363) (lf 286739) (lf 286739)) (lf 96768366002340) (lf 62127843418185) (lf 16980599021)) (node (node (lf 110512261243017) (lf 14228676692) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026328720) (lf 14832853147) (lf 3227941)) (node (lf 7822122132367603810436) (lf 69823350956063) (lf 15839297700) (lf 3359067)) (node (lf 1318945) (lf 57729259987013) (lf 62129856913489) (lf 117657408552976))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 5704933395) (lf 140204578824415)) (node (node (lf 113809185431687) (lf 117661166649416) (lf 113809185431687) (lf 113809185431687)) (lf 103366241173652) (lf 68725718556701) (lf 3326257)) (node (lf 2214797333) (lf 4362592305) (lf 127008761233574) (lf 3424615)) (node (lf 88521357631641) (lf 1679555) (lf 1007733) (lf 116558433779736))) (node (node (node (lf 1543626759) (lf 15771959336) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 12544308438262509764628) (lf 3260675)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 4228358203) (lf 69825498701855) (lf 3522881)) (node (lf 120407194837147) (lf 42336097181701) (lf 68727060930605) (lf 3506545)) (node (lf 1859747) (lf 15906513101) (lf 2056371) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 1843415) (lf 3375385)) (node (node (lf 46732801122309) (lf 16107044971) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311901) (lf 12986944728738600452128) (lf 3342667)) (node (lf 8117414157133615939724) (lf 47833655336967) (lf 69826572574767) (lf 3383707)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 8523833403) (lf 109961766567966)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 96768365985928) (lf 62127843385361) (lf 1139548160517701820)) (node (node (lf 15944059559941) (lf 15033983072) (lf 15944059559941) (lf 15944059559941)) (lf 12550840499) (lf 9224371956933029675162) (lf 3375401)) (node (lf 17044108140551) (lf 11732696719620923932702) (lf 61029808365639) (lf 3277149)) (node (lf 53328528793625) (lf 44535120437257) (lf 62129722499121) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 14698586323) (lf 2089201)) (node (node (lf 927837191354310790) (lf 131954818023496) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819259559) (lf 121510330736797) (lf 3506485)) (node (lf 10805780617) (lf 4362477601) (lf 57731273269289) (lf 3195245)) (node (lf 123705863954585) (lf 1794255) (lf 974947) (lf 10201423896))) (node (node (node (lf 9597689991) (lf 12080119860) (lf 9597689991) (lf 9597689991)) (lf 91277957943850287122137102) (lf 14295802005) (lf 3416479)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 52232641437727) (lf 3227973)) (node (lf 981886983952621714) (lf 13758963909) (lf 16175177933) (lf 3506547)) (node (lf 95119098552453) (lf 13758931085) (lf 137454121795762) (lf 126454307012636))) (node (node (node (lf 40134926082057) (lf 14227767360) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 1745097) (lf 3162395)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (lf 103916399665309) (lf 1585320401323032608) (lf 3375445)) (node (lf 34636831121431) (lf 98531217785703672605851654) (lf 140203907735783) (lf 3506559)) (node (lf 127004935774343) (lf 14027448463) (lf 17114816731) (lf 126454441230366)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 114912858284177) (lf 14093884496544902398014)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 68725718605909) (lf 3195179)) (node (lf 47830836371463) (lf 140200551866527) (lf 108202919607636519910162470) (lf 3440993)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 13577312605488510795824) (lf 10200834072))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 14698569875) (lf 1974497)) (node (node (lf 7674566190327676371080) (lf 123159530176596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1556646) (lf 53332690034775) (lf 3522875)) (node (lf 32437673631771) (lf 680003) (lf 876643) (lf 3244399)) (node (lf 1335331) (lf 1679437) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 29139004465171) (lf 15772418144) (lf 29139004465171) (lf 29139004465171)) (lf 1548349) (lf 140202699579551) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 117111747289221) (lf 15906480301) (lf 3219847)) (node (lf 11342749829) (lf 1695823) (lf 8523800679) (lf 139648446742556))) (node (node (node (lf 92919001325703) (lf 876608) (lf 92919001325703) (lf 92919001325703)) (lf 91882494582086001678942224) (lf 1646745) (lf 3293467)) (node (lf 99516339658901) (lf 139100905971885) (lf 1859683) (lf 3490133)) (node (lf 86441664369572614550798350) (lf 127008023109831) (lf 140203773452463) (lf 86871082516496)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 2072701) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 876579) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 8855446076609906966728) (lf 17114816703)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (lf 4094074901) (lf 68725987057741) (lf 3326251)) (node (lf 13745439023113) (lf 140200551768223) (lf 127008828350631) (lf 3539297)) (node (lf 53328528744465) (lf 13490495625) (lf 16175194289) (lf 10201071640))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 12544308438262509879364) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 131955623329876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557105689) (lf 69825498701911) (lf 3350935)) (node (lf 10404369013426366930962) (lf 1728707) (lf 1925347) (lf 3408241)) (node (lf 811043) (lf 6241755205) (lf 679987) (lf 92369446043676))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 12819226767) (lf 14430134471) (lf 3178773)) (node (node (lf 46730922074117) (lf 15435915366) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977645) (lf 1843297) (lf 3195211)) (node (lf 88521223348365) (lf 1630279) (lf 69826572574823) (lf 3441021)) (node (lf 12148056197) (lf 6375989319) (lf 8523849851) (lf 98966650126366))) (node (node (node (lf 92919001325701) (lf 17046683712) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 6107586587) (lf 3522845)) (node (lf 99516339626117) (lf 1135011022429847708) (lf 15839543492) (lf 3424599)) (node (lf 999903581619609754) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 9664200720)) (node (lf 7046832169) (lf 62127843434569) (lf 14020088513050675347516) (lf 524323))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 62128917192781) (lf 16980598973)) (node (node (lf 7379382255801213173892) (lf 14362001475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1466419) (lf 14967070931) (lf 3211559)) (node (lf 7822230218758660702340) (lf 69823216705567) (lf 1892455) (lf 3391835)) (node (lf 35736342749213) (lf 40136939708425) (lf 62129856913457) (lf 123154966773776))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 6107619411) (lf 140204578824383)) (node (node (lf 96217938927759) (lf 123158724870216) (lf 96217938927759) (lf 96217938927759)) (lf 99517749035156) (lf 105181121517887267174711324) (lf 3375413)) (node (lf 1677893641) (lf 4362592289) (lf 130857387475110) (lf 3457383)) (node (lf 88521357631633) (lf 1794253) (lf 958563) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 131952670539816) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 14295916741) (lf 3293443)) (node (node (lf 5570224147) (lf 14362173526) (lf 5570224147) (lf 5570224147)) (lf 8254873627) (lf 69825364451415) (lf 3547567)) (node (lf 102814874558611) (lf 46734143692805) (lf 13429734148749316948012) (lf 3359091)) (node (lf 1351717) (lf 14027432077) (lf 1859795) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 548928) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 1761481) (lf 3408153)) (node (node (lf 83417800140907063963435012) (lf 16912449643) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570810925) (lf 1585320401457348640) (lf 3359055)) (node (lf 8117414155484147122316) (lf 56629748359175) (lf 69826438291535) (lf 3408255)) (node (lf 127005338443943) (lf 14027448519) (lf 17114833147) (lf 116558836432926)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 483375) (lf 62128917192721) (lf 2089087)) (node (node (lf 9887797121270329483268) (lf 15435874371) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 1810525) (lf 3408169)) (node (lf 47830836387863) (lf 11732696719620923834398) (lf 61029808365607) (lf 3318163)) (node (lf 35736342749201) (lf 12101532530700077023300) (lf 62129454063665) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 14295916691) (lf 2089185)) (node (node (lf 26939175854089) (lf 138551887888456) (lf 26939175854089) (lf 26939175854089)) (lf 12752142502) (lf 139103053652125) (lf 3522869)) (node (lf 87971199090824) (lf 11806208975238779502624) (lf 62129453998121) (lf 3309933)) (node (lf 88521223381137) (lf 1925327) (lf 974931) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 990909030104334484) (lf 3449251)) (node (node (lf 945853788618653843) (lf 139652339056726) (lf 945853788618653843) (lf 945853788618653843)) (lf 16845873339) (lf 69825364418591) (lf 3211591)) (node (lf 1286173) (lf 14295834821) (lf 16175177901) (lf 3252619)) (node (lf 11611218085) (lf 14832738445) (lf 8389566549) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 14362001472) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 1745049) (lf 3195163)) (node (node (lf 117108525670547) (lf 139654083887216) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021045) (lf 1843423) (lf 3391829)) (node (lf 52228882915351) (lf 127007486189767) (lf 132507192058063) (lf 3539327)) (node (lf 11745419399) (lf 14966972615) (lf 17114816699) (lf 131951999451166)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 114912724066449) (lf 14093884496544365527102)) (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 53332555767885) (lf 3244331)) (node (lf 10256524826167014998022) (lf 12819226783) (lf 108203214755541699262988326) (lf 3473761)) (node (lf 35736342732817) (lf 12101532530700077006856) (lf 13577312605488242360368) (lf 10939990040))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 8043744303020015894674) (lf 139654890127584)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12752142502) (lf 69825498701915) (lf 3211583)) (node (lf 50029859676187) (lf 811075) (lf 1007723) (lf 3285391)) (node (lf 303139) (lf 6241787981) (lf 1007667) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 12618104422856248672278) (lf 3326221)) (node (node (lf 46732801122323) (lf 131956428636256) (lf 46732801122323) (lf 46732801122323)) (lf 35738222026805) (lf 140202699514015) (lf 3457353)) (node (lf 88521223397517) (lf 13758931077) (lf 139104127393965) (lf 3375485)) (node (lf 99517413499013) (lf 5436465223) (lf 8523800663) (lf 10603487262))) (node (node (node (lf 110512261111943) (lf 1925184) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 1008923978503880856) (lf 3326235)) (node (lf 117108525703317) (lf 139100905971869) (lf 13060772241828601151522) (lf 3539285)) (node (lf 86441664369572614550765582) (lf 127007486173319) (lf 131407143362735) (lf 10939924496)) (node (lf 1384489) (lf 16040714383) (lf 68727329366077) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1728595) (lf 17114718431)) (node (node (lf 9961593097067841052678) (lf 17046683715) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 93091568025196665124454420) (lf 53332555702301) (lf 3457327)) (node (lf 1677910037) (lf 1144019321196232862) (lf 131407143297191) (lf 3309923)) (node (lf 53330676293657) (lf 936859236700815496) (lf 16175177905) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 3219847)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 4362412057) (lf 53332690001951) (lf 3375425)) (node (lf 10404369013426501148690) (lf 1859779) (lf 2056427) (lf 3441009)) (node (lf 1351843) (lf 7315497029) (lf 111830139851395718072385586) (lf 98966515908636))) (node (node (node (lf 40134925950983) (lf 15772057652) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 14967038151) (lf 3211543)) (node (node (lf 46732801155093) (lf 131956831289446) (lf 46732801155093) (lf 46732801155093)) (lf 35738221977629) (lf 53332690051105) (lf 3244363)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 62129856897103) (lf 3506557)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 8389615707) (lf 10603724830))) (node (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833321) (lf 8255135771) (lf 3359007)) (node (lf 117108525670533) (lf 1564735) (lf 15839543460) (lf 3473751)) (node (lf 8191210140627843104910) (lf 8486466154191170060422) (lf 9372022478413690945710) (lf 13087408144)) (node (lf 7046766601) (lf 62128917192783) (lf 14020088513050675216444) (lf 1335360))))) (node (node (node (node (node (lf 1106053) (lf 13422362659) (lf 1106053) (lf 1106053)) (lf 92919873962120) (lf 62128917192777) (lf 139105067180221)) (node (node (lf 7379454317793297612932) (lf 14362894422) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3959857203) (lf 14967070875) (lf 3227943)) (node (lf 7822230220957885309060) (lf 69823216607263) (lf 61029942616135) (lf 3440987)) (node (lf 53328528793629) (lf 57729796874311) (lf 62129856716849) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 16912449571) (lf 9463472261) (lf 9463472261)) (lf 7315234829) (lf 5839151123) (lf 1148555359906676926)) (node (node (lf 113810124972175) (lf 126457259802696) (lf 113810124972175) (lf 113810124972175)) (lf 846776247694688404) (lf 121510733455517) (lf 3391797)) (node (lf 10330320810210796666888) (lf 4362575921) (lf 62129454243913) (lf 3506535)) (node (lf 123705863954589) (lf 1925325) (lf 958547) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 117112149942421) (lf 3326211)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665754) (lf 52232909938719) (lf 3178821)) (node (lf 120407060603027) (lf 11953832472922519257092) (lf 13429788191944845393964) (lf 3391859)) (node (lf 10773096719422698307588) (lf 14832738501) (lf 1859763) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 1597504) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 1761433) (lf 3473689)) (node (node (lf 86321931657363) (lf 16913358972) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810909) (lf 12986944728738600452128) (lf 3178833)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 69826438291503) (lf 3441023)) (node (lf 11342766215) (lf 14966989007) (lf 16980599003) (lf 117658348077086)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 101553310987325458780586000) (lf 14093884496544902529118)) (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 1532083) (lf 53332555817045) (lf 3424553)) (node (lf 47830433718279) (lf 12819325087) (lf 108203214782563847118798918) (lf 3375457)) (node (lf 53330676293663) (lf 12101424440460528091144) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 14698602707) (lf 2072817)) (node (node (lf 97316511015053) (lf 139651399532616) (lf 97316511015053) (lf 97316511015053)) (lf 1556658) (lf 9298167940976811344076) (lf 3227961)) (node (lf 1269787) (lf 565315) (lf 893035) (lf 3342701)) (node (lf 123705863938201) (lf 1794243) (lf 974899) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 1761367) (lf 3514795)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 122610245099679) (lf 3375433)) (node (lf 51129237069845) (lf 13490495621) (lf 16980484301) (lf 3449251)) (node (lf 99517145063557) (lf 15906480269) (lf 8389566517) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 15033172032) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 1843401) (lf 3244315)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021021) (lf 1843421) (lf 3424597)) (node (lf 52231030431771) (lf 127008023060679) (lf 132507192058031) (lf 83572547584016)) (node (lf 15503581351) (lf 16040714439) (lf 16846119099) (lf 138549069316126)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 123709085524113) (lf 14093884494345342271550)) (node (node (lf 95118293049477) (lf 16107724912) (lf 95118293049477) (lf 95118293049477)) (lf 3557187605) (lf 68725987057749) (lf 3260715)) (node (lf 1253401) (lf 17114325167) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 53330676293661) (lf 13490512069) (lf 13577312604388730732592) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 1744981) (lf 3162371)) (node (node (lf 7674638256168252850316) (lf 14227955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4362510377) (lf 53332690034719) (lf 3309887)) (node (lf 10404224882845128286226) (lf 1614019) (lf 1941739) (lf 3342703)) (node (lf 319523) (lf 7315529805) (lf 811091) (lf 10469269532))) (node (node (node (lf 891803995215036551) (lf 123157382692916) (lf 891803995215036551) (lf 891803995215036551)) (lf 11745419407) (lf 12618104419007622332438) (lf 3244303)) (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 68723839311931) (lf 9371954918371161194702) (lf 3490121)) (node (lf 86322065875085) (lf 14295801989) (lf 9298240007368015970476) (lf 3391869)) (node (lf 12148121765) (lf 6376005711) (lf 7986798679) (lf 10940039198))) (node (node (node (lf 84122371432581) (lf 16107044928) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 6376104027) (lf 3391773)) (node (lf 99516071190661) (lf 139100905906333) (lf 1892579) (lf 3359063)) (node (lf 855771900802187406) (lf 127008023044231) (lf 9372026984762366017710) (lf 92368640737296)) (node (lf 3288670247) (lf 1712209) (lf 68726792364093) (lf 12080021539)))) (node (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 5839167571) (lf 17114718399)) (node (node (lf 9961593105863934074886) (lf 17047249022) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103915996881045) (lf 68725987057693) (lf 3522863)) (node (lf 2214797335) (lf 4362592317) (lf 130857387704518) (lf 3359079)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 12544308438262509879316) (lf 3227907)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 171528109326376) (lf 69825498701903) (lf 3408193)) (node (lf 87421711769747) (lf 1613893) (lf 1941613) (lf 3457393)) (node (lf 1368227) (lf 7315628109) (lf 2056419) (lf 10469507100))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 16040452239) (lf 122060220809414) (lf 3277079)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 68723839311925) (lf 53332555735073) (lf 3260747)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 62129856897071) (lf 3539325)) (node (lf 1368103) (lf 5302181903) (lf 8389615675) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 13423370312) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3522847)) (node (lf 117110136348821) (lf 69823350956091) (lf 15168209060) (lf 3490135)) (node (lf 999903581619609742) (lf 1646665) (lf 1974385) (lf 109960827043856)) (node (lf 89464347790445215167578120) (lf 53331750412305) (lf 14020088513050138345532) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142478c36108a1 0xaa2479c3670972 0x23d607d81d505e2 0x184a47bc289055d) (w 0x107c22a48f98bb6 0x17e42d9843a91f7 0x16b42d9861291fb 0x11642d6845291ff)) (q (w 0x1bda22cc4bd08a7 0x240e36789018ec6 0x1c44482c7590ead 0x1394484c5f9120f) (w 0x243612c82b49217 0xec2054c25f0151 0x5740b083cd0902 0x12062e38520879b))) (q (q (w 0x52a487c55b0c21 0x52e0af81670596 0x62488c41f087d 0x1d82489c0e901ee) (w 0x245e3aa89158ec6 0x13342fe89198c26 0x1cea48dc5db0baa 0x163c2fc891d920a)) (q (w 0xa441478148923f 0x116608684589243 0x2184491c62910c5 0x249e318886e924b) (w 0x11ac429492990f2 0x11cc450492b90a2 0x11ac3d1492d88da 0x2292497c92d0f42)))) (q (q (q (w 0x1e9a498c47308e2 0x24ce49887a108de 0x1baa33bc7590ced 0x24de37b89358ec6) (w 0x21e249cc7590d7d 0x24f643d893b8c52 0x1d8449fc7630e1d 0x16f24a1c4e91283)) (q (w 0x1bf23a2c6530e8a 0xaca4a2c7250e82 0xc6415749478632 0x252e3ac86ec9293) (w 0x25243d9494d8e22 0x24fe49f86f6929f 0x24fc228495189c6 0x25560f4852292a7))) (q (q (w 0x1b044abc7190e2d 0x4f24acc32d09d2 0x21ea09ec47d058a 0x1d3c37742c59292) (w 0x11442d9860e88fb 0x25763b1875492b7 0x1f1232ec65d0229 0x21424afc7bd01f2)) (q (w 0x68c0bc496188e6 0x2596317887892c7 0x184c2ad85db10ee 0x1d8c39c49678c2e) (w 0x13a24b5c71f12d3 0x1c34370496d8e1e 0x25be107839f0d32 0xa8a4b8c1e70561))))) (q (q (q (q (w 0x3bc00c4973851a 0xf7c1f0895a92eb 0x256e0e482a887bf 0x110a4bbc2fd055d) (w 0x1a6a21ec43d0b4e 0xaca34dc20f0c92 0x1c44275497983ce 0x25f6073812c92f7)) (q (w 0x15a4bfc291055d 0x3d4429405783ce 0xa8a07ac95f01e6 0x1924330495f8512) (w 0x2606114821a8cc3 0x1462353c7590d4d 0x119c45149838ba6 0x2534275498588e6))) (q (q (w 0x14960f48524930f 0xaca4c4c2f50545 0xc4410d498b83c6 0x110e4c38442931b) (w 0x1fa24c7c7190de5 0x81a0d7c1af0346 0x1c7a4c8c1bd037e 0x178430949938ec6)) (q (w 0x265e2e482b0932b 0x83a4ccc4a90761 0x25a43b0499b8d32 0x10cc0a3848a92d3) (w 0x10ce13e820a828f 0x1f863eb87e10031 0x26760df81c10561 0x13fa4c4c2891311)))) (q (q (q (w 0x25d24cfc0350066 0x127c2fe49758202 0x268e29f84fc9343 0x13ea48bc9170bf5) (w 0x269620d83c10786 0x269e07880e70031 0x22fa4d4c9390ead 0xf242ab49ab8c56)) (q (w 0x26be24384d6935b 0x26c60bf817707da 0x1e424d9c5ef0b95 0x1d3c37d49b5831e) (w 0x11444dcc767136f 0x26f63a786d29377 0x27061c989bf8e26 0x67c03489c389d2))) (q (q (w 0x271e3a6863e938b 0x13ea4e4c0050d2a 0x273629f89cb867e 0x13ec27f82350aad) (w 0x8bc11a820a939f 0x17c42e549d18aae 0x2756179821a93a7 0x13fc2a8803303b9)) (q (w 0x275e19c897509f6 0xa8c4eac2ed13a9 0x1e6414481ef13b3 0x1540df89d7056e) (w 0x183431a87ad0a36 0x275e3cb84db0afe 0xbf44edc9b10f21 0x13a447f8183031e)))))) (q (q (q (q (q (w 0x1bdc3b0871308a2 0x1b3c36986530c9a 0x14b44eb833f071a 0x101c3cd81e90f2e) (w 0xce41bc83f109b6 0xd6c02a846b0f42 0x1e9425d85d50c1a 0x60c4ed49d788c2)) (q (w 0x23e427482fd0606 0x194c32687610e26 0xd6c1c686cf0da6 0x12ec2ea860d09b6) (w 0x60c0be49db8f4a 0x109423f84e5025e 0x18f436d839f0922 0xc042b487910e62))) (q (q (w 0x23e430782fd0606 0x1eac38387130ece 0x176c25d85d50f3a 0x144e386dc8e0f) (w 0x109406289c7873e 0x1144229805d00c6 0x193436986fb0722 0xd6c4ed84010e0e)) (q (w 0x17543ce87ab0f26 0x15a2031c7a50976 0x176c47c860f0602 0x6040d2892093b7) (w 0x274a490c2af02fe 0x1e4449082ab061e 0x1e4c3d680050226 0x14fc2fd49d38f3a)))) (q (q (q (w 0x7fc27d832713bb 0x194c3aa89d3004a 0x1cc431f89db0ec2 0x1b6c36e863d0c82) (w 0x169c21280c5073e 0x1bec2288453083a 0x1c1c3b7864d0d1e 0x77c20084090716)) (q (w 0x1754306879d0f56 0xcfc3d885db0976 0xe4c4de87068717 0x17e21a1c01f0686) (w 0xeec1de86530eaa 0x1b744ed839f0ec2 0x18fc31e86410e62 0x109406289d30c76))) (q (q (w 0x1e743d5841d0b4e 0x1ec42ed85d50c1a 0x1c1c1dd84e0818b 0x1bec329864d0e1e) (w 0x1dba347c4bb0dee 0x11444e28453018a 0x18c1c583430d1e 0x1e9425d85d506b6)) (q (w 0xc7c2fd40638f62 0x192c3b0875711f2 0x13a438787110ca6 0x3321a1c5db033e) (w 0x3bc146809902aa 0x21c0ee80b9016a 0x1dbc062801b0032 0x167420e85a70686))))) (q (q (q (q (w 0x1144229853f0a9a 0xcfc34784fb09fe 0x1540df835b0672 0x1ec43d784bb0baa) (w 0x1c1c24d84e08133 0x13a2062c4bb0e26 0x7f41c7415592ae 0x264062864d0da6)) (q (w 0x1e5c3d887a106b6 0xabc16785f08133 0x64062c2910b96 0x190431f89d30036) (w 0x1094213839f0dba 0x1bec2288453083a 0x1024383876f0c9a 0x1e5c03180990802))) (q (q (w 0x1eac3d681bf06b6 0xeac1d087a10f3a 0xfb41f283f107a6 0x183402a833906f2) (w 0x1ec43d284bb0baa 0x1ebc317879b03d2 0x11ac230850513ae 0x242427040638a36)) (q (w 0xc642e186268133 0xaba1a1c791129e 0xe2e14885cb0c36 0x1a3e32587570bf9) (w 0x13ac383c9070bf9 0x27161ab89ce9213 0x2714222838b0031 0x1540df8339139e)))) (q (q (q (w 0xa92222c7ad0a36 0x18ac22249c58512 0xe8403187b30c52 0xce4235846106f2) (w 0x12ec228406380aa 0x13ea4e9c5d5088b 0x27342fc49d78a7e 0x1b424f0c43b13bf)) (q (w 0x11d24f1c6ed0eb2 0x18c26d89e5889e 0x8bc27e49e786fe 0x27ae15b879893d3) (w 0x1e6c0f487970512 0xec421785e70b96 0x1e9419c87ad06e6 0x165a4f6c51b13ce))) (q (q (w 0x14b4136838d139a 0x27be2a784fc939b 0xa4e14985e90b95 0xd540e680190436) (w 0x7942a784fb09fa 0x1eb402a81bf0672 0x75c15049f18a36 0x172c16786050436)) (q (w 0xadc3cc8289055e 0x1e5c0f7879b0f5a 0x6fc4f6845b13e2 0x27b64f387a50a36) (w 0xbbe17782f70435 0xf424ccc4ad1331 0x86c00c8555006a 0x50c0a080c70762))))))) (q (q (q (q (q (q (w 0x2664177816702c6 0x642f38146818f 0x31c04a808f0762 0x74427e40c79332) (w 0x15564a08612828f 0x27c618184c309d2 0x26b2323c6490c8d 0x82c27f822f0b3a)) (q (w 0xcb22cec1d109fa 0x8c410d464985c6 0x23dc15282a3061e 0x1e444f589ad8512) (w 0x18f439889db0986 0x1084067839f0db6 0x141421d843d0b5a 0x17343ce87ab0f5a))) (q (q (w 0x1ecc3cd857f092e 0x624f9c7650c56 0x27d615180fb01d6 0xb8c3cc878f0512) (w 0x172a4fbc2d305be 0x10bc2f789f9851e 0x152c2a683b10436 0x17be3d6833f09f6)) (q (w 0x192c20083f913e5 0x1d6c32686ef0eae 0x17343cd89f70bfa 0x125c31587b30bb6) (w 0xe3c0fe838c93e7 0x192c36885ef13e6 0xce44fb85fd0eae 0x146c02a81bf06b6)))) (q (q (q (w 0x125c2e687a506e6 0x7a43cb80630f46 0x1ecc2ed879b13ce 0x7bc4f687b10c56) (w 0x1dac4ab84e083fb 0x1b4439d89cc93cf 0x14fc4e5843a939b 0x17f430085b313e7)) (q (w 0x192c376875713f7 0x101c3cd89f7139a 0xd6c19c81fd0f5e 0x173428d8055037e) (w 0x18c3d187b1092e 0x7f64f681e90f2e 0x1bfa4e6c9010ea9 0xca430049ed8e32))) (q (q (w 0x10ec272833f13ae 0x107c375870f0eaa 0xd0a4fec4970b9a 0x192c38884e5031e) (w 0x16a44fb85fd0eae 0x27f432986f708a2 0xd6c3cd841f0672 0xd0e30684970b9a)) (q (w 0x27f631c86c7068d 0xecc4ffc39f0db2 0xc6431385eb0762 0x8c3ce87ab0f5a) (w 0x1934377843b087e 0xdb428e83390eb6 0x1ec424b85cd083e 0x12cc25c80630f46))))) (q (q (q (q (w 0xdbc3d284bd0f22 0x27dc3004a018f42 0xe5c4eb4a03837e 0x125c1a18a011406) (w 0xce43d886350b9a 0x146c02a81bf09b6 0xdbc3d2879b0a3a 0x18c3d181fd0f42)) (q (w 0x1e440f780c68687 0x65c0c7876f0f1e 0x13941fb840d0306 0x1540df833909c2) (w 0x1e943d984bb0f5a 0x25ce0758972818f 0x27ac4ebc0eb1311 0x59424485ca93d7))) (q (q (w 0x153c01786030762 0x86a017c4ff09f6 0x15440178165851e 0xbbc19c899f09f6) (w 0x3ec4c4402f8f5a 0x641cb802e9403 0x7a40f7879713d6 0x31c24684990f1e)) (q (w 0x114437b86530e1e 0x18a43d985d50976 0xce43d7879b0686 0xdb428d8055037e) (w 0x1e841b787a5083e 0xd6c03187a303fa 0x17f419088f8805f 0x1c3c3aa876709ca)))) (q (q (q (w 0x1bdc37d86530c9a 0x173424b80c788a2 0x1ec42ea84bb0bb6 0x18ac317879b0f66) (w 0xdbc3d2841f005e 0x1e8c1ad81fd0f42 0x1754063402f80c6 0x125c2e685db083e)) (q (w 0xd0e4fb85fc818f 0x4da1b6c1bf0eaa 0x11fc21f81378182 0x1b6c377839f0842) (w 0x1d6c31e864d0cda 0xc844ed85fd0e62 0x138427283f9032e 0xbfc24b85cd0bb6))) (q (q (w 0xd0a190c8f90606 0xc84388864b0eae 0x1e4426783b10766 0x1eac3d688f90606) (w 0x17342ed84b10f3a 0x1d6c1a14321892e 0x17bc21d86ef0c9a 0x1d8419085ad03de)) (q (w 0x1e841b686530e06 0x125c06387a506de 0x1ecc3d885db0b9a 0x15fc315862f0f36) (w 0x6fc282835b0672 0x18c3d1851b00aa 0xc8601783ed0962 0x1e3c1e681ef05dd)))))) (q (q (q (q (q (w 0x13940678183032e 0x194c375870f087e 0x175424384510dee 0xce431487b309ae) (w 0x12c43d681bf09b6 0x1e6c20f802f07da 0x7f43d0836f0f4a 0x7f61ad80630f46)) (q (w 0xadc1a1c8f70f31 0x18d431081e90f2e 0x1e6c01784db03fa 0xa242e541fd8642) (w 0x113c26b84850bce 0xc8422e87a48643 0x17343cc87b10c52 0xba190c3ed0ba2))) (q (q (w 0xe5c01c436d88ba 0x267c04b82350732 0xbbc00c821b0c16 0x172c0f78291051e) (w 0xde426b84850bce 0x1e3c3d8862906da 0x7f42468499092e 0xce401783ed0642)) (q (w 0x146c02a81bf09b6 0xbe03187a30f5a 0x174424c80e1087d 0x7f62ed85fc80c7) (w 0x13aa190c40709d1 0x254c272436d920e 0xece4a684e4872f 0x1bbc326875b0bf1)))) (q (q (q (w 0x101c27543cd887e 0x121638384e488bb 0x1164243c93f09c9 0x17b410d44598316) (w 0x135e2a185fa899f 0x19a22f7c7190dad 0x1034274463d8ca2 0x19b606c87bc8cd3)) (q (w 0x10f4381c47d0eb5 0x13fc29f833f0bf2 0x10fa4edc5cd09fa 0x1bcc4f5c5fd0b66) (w 0x1aac326864f0eb6 0x18fc002464f8d52 0x173432746418c82 0x1934377843e8c9f))) (q (q (w 0x10fc49b84448d53 0x13aa222c41f0baa 0x5040bd46f38336 0x26ce21789b293ef) (w 0x15342a5821b0762 0x1a6c39b4a038a6e 0x281e1de85f8940b 0x1b6431c87290a89)) (q (w 0x5941574a09873e 0x280a505c1bf03de 0x6fc0f78a0b0556 0x312501c5370a9a) (w 0x641ac83a5074e 0x283627d84fd006e 0x1de2507c2890541 0xb3c2e54a118812))))) (q (q (q (q (w 0x86c505828f1427 0x20ba50ac1ef037e 0xe3a50bc2bd03d2 0x6250cc4eb137e) (w 0x79410d4a1b851a 0x1ac2968390943b 0x1b44428882f10be 0x1d5c4ed864b01ba)) (q (w 0x280c50a85f9046a 0x107450685370a7e 0x1540df835b0672 0x176c30685f30a36) (w 0x173421b837306de 0x116c5064a0383d2 0x17e429f8a0d8672 0x10ec377864d0eb6))) (q (q (w 0x146c02a81bf1406 0xdbc2ed860d0be6 0xe4a501c5cd086e 0x285250fc4070a5a) (w 0x13fc29b823508b6 0x146c501833f09f6 0x19443564a03892e 0x1ab64e4820e8ca3)) (q (w 0xba4e4c6d10719 0x76c50d4a039406 0x283a50dc2a90546 0xf241ac4a2183ae) (w 0x167427e84ff005a 0x6fc5064a2383a2 0x10c450a4a0d80aa 0x13fc0eb81db0032)))) (q (q (q (w 0x33c4e24a25837e 0x289419f84f9087a 0x17e43ad864d0dde 0x15419c85370a7e) (w 0x176c24b85cd0a36 0x146c3068a0d1406 0x19362f9836f086e 0x2862501c9bf09d5)) (q (w 0x1dec03584070336 0x2896434883110ee 0x1ddc20380671431 0x67415e8837108a) (w 0x95c12680b5144a 0x28342f6862b0436 0xe9c1e083cb0b96 0xd640438431051a))) (q (q (w 0xdc0e881d70032 0xce427d84fd067e 0xf2e02a81bf06b6 0x13ac41b84071089) (w 0x1bca506c19d057a 0x21a443b877b080e 0x95c12680b5141a 0x155c10d83cf0786)) (q (w 0x14dc0df862b0bda 0x212415e887a8787 0x1d5c32587110786 0xa342e585d90bf2) (w 0x76c00c80870862 0x1540df833903ae 0x2712043c53f0be6 0x13fc1e48359006a)))))))) (q (q (q (q (q (q (q (w 0xf2c29b8a23010e 0x212a043c5f30672 0xf2e15d83c3857a 0x1bce41882b9105d) (w 0xae443443cb8796 0x21c0f483ca941b 0x10dc017851b0c9a 0x21e24b85cd06de)) (q (w 0x83a326c4070719 0x7a442246958d2a 0x7a441b4a19857a 0xaf40f488489447) (w 0x289e36e839e944b 0x28a617882eb0435 0x17f2515c8750f7e 0x1d5c21d8a2d8b66))) (q (q (w 0x1cfa517c64b0dda 0x28c638a873f8e82 0x23aa519c4eb0b2e 0x28de3148a358c56) (w 0x28dc477862f11d9 0x13440a1848a9473 0x10c4149448b8bd6 0x74c0e680190436)) (q (w 0x10dc0eb81068527 0x28ee11882a2820f 0x275c1448a15020e 0x210c41882b9105e) (w 0x28f60eb8a14820f 0xaf415d88751096 0x6fc19c8019020e 0x2852083c51b00aa)))) (q (q (q (w 0x21d442581d583aa 0x20ba51fc2bd0576 0x210c41882b903aa 0xbc28d8107147e) (w 0x286443b410788b6 0x14dc1ac84fa83ab 0x6fc19c8293074e 0xdbc21b851b00aa)) (q (w 0x41e08381d303ca 0x172a0eac62f03a9 0x1b520f2c2a10c0a 0x181633382938e82) (w 0x13f2333c0dd0cd9 0x278c220466d8c06 0x192c376843c8dab 0x13ac27f8711067e))) (q (q (w 0xaf43dd849901b2 0x182a50cc407033a 0xce442189990aa2 0xdcc22d8a150cda) (w 0x146c50c81ef05de 0x19b615e81bf1086 0x7924ccc2bb1061 0x2664425828908b6)) (q (w 0x41c017851b0cda 0x154427e410783d2 0x20dc15e886883cb 0x7a4017836f020e) (w 0x6740c987be820f 0x19b62da861288b7 0x41e017810703a9 0x10ea0eac94b0cc9))))) (q (q (q (q (w 0x18dc0024999892a 0xaf442346398c72 0x7a44234a1983d2 0xaf443c4a3f8576) (w 0x7a4521c8471483 0x21e0178087020e 0x41e1448a2913e9 0x18de00289fd0c6d)) (q (w 0x12644fac19309c9 0x12ec0f781070fa2 0x7a442382bd127a 0x28fc43088e7037e) (w 0x274c50c893c91cf 0x239c38786530dee 0xbc02a835b0672 0x239e04388cb083e))) (q (q (w 0xe2a063c4bb018d 0xa8c01980190192 0x23da1c5c289141e 0x12f422c49fd85fa) (w 0x133e29e84ce88b3 0x114421d85a913bd 0x192c37b86ed0eae 0x139438787110ca6)) (q (w 0x192e20f84970b9a 0x1734376875713c1 0x7560ea843e93bf 0x27860df81ef020d) (w 0x1d5c37685cd13f5 0x20ec15e886c93f7 0xbc04381e91433 0x274c0918486947f)))) (q (q (q (w 0x48e20f84bb088a 0x212c522c31911ed 0xaf415d887b0fba 0x292652287d8948f) (w 0x7a452386f31092 0x125c51f84590246 0xbc1ad88e70b9a 0x1bce512893c88b3)) (q (w 0x21d442581070f7d 0x1744272819d0326 0x1c3c25d83390246 0x107c4e986f70ca6) (w 0x2784425410786b6 0x20c443a87bf0576 0x27843dd412383d2 0xae415e8843105e))) (q (q (w 0x2862091c1e90246 0x7bc0918499020e 0x1540df833903d2 0x41e2f986290de6) (w 0x194e25d848713a5 0x1bb2379c41f13a5 0x41c22c48e79272 0x2812043c02f010e)) (q (w 0x184c124856905fe 0xaec42541078c1e 0x276249cc83108b3 0x624ecc1bf0512) (w 0x28fe2e5842d03b6 0x28fa523c35709fd 0xde41d6821b059a 0xa8c118846108d6)))))) (q (q (q (q (q (w 0x25d40f78289138a 0x146c02a81bf0672 0x28fe15e802e92eb 0x25d451f81e91071) (w 0x21c4ba886b010e 0x25d618c8626810f 0x19aa51fc13f02c1 0x24fc274466b8ea2)) (q (w 0x17c2526c4531497 0x285415782150c36 0x17062e185c10a7a 0x293e41d84bb1091) (w 0x294621682910b95 0x3b4529c13f0199 0x189a216c42d0522 0x2956267821b0626))) (q (q (w 0x21c0178a171095 0x285e0f48830810f 0xbc04382bb0572 0x86c16488f6805f) (w 0x7bc4e282a30462 0x32c21a40878512 0x83c10e8a1502f2 0x158c2f1870d0d32)) (q (w 0x1f6c30b86130dc2 0x60c0c78325073e 0x1384274848f092a 0x1d8c3a7870f0ece) (w 0x175437986f70df6 0x212c43184070976 0x2154317862910be 0x21843fb884d10b6)))) (q (q (q (w 0x146c1ad896110a6 0xf4c1d583ad08da 0x119c1bc83f107da 0x15401784730672) (w 0x1bcc4818a1e942b 0x1bcc2038a4a94af 0x285448980869497 0x119c2398379075a)) (q (w 0xbc02a8339037e 0x285624c8444810f 0x21b44348a5710ed 0x18bc435893d1062) (w 0x154401581dc94af 0xe3c19f84fb09fe 0x1bcc37b87630d9e 0x20dc4228849080e))) (q (q (w 0x295c15b88391076 0x18a4317829500b2 0x21145258848871f 0x20e441d8837149e) (w 0x21dc25d8a4a94af 0x21ac49e886d10d2 0x4b40c18a57056e 0xe3e3178629071e)) (q (w 0xe3c42382b710f1 0x111449e438f837e 0x1f442e882b70932 0x292e45e88cb108e) (w 0x295e49e82b71091 0x296641d82b710d9 0x20e250ac5d11429 0x1eea52dc86b056e))))) (q (q (q (q (w 0x28543df8a5d856e 0x18a452b8a5914b6 0xe3c06789a71496 0x15419c835b037e) (w 0x285624c87d0871f 0xba1c7c467071d 0x1dc0594a4b88ce 0x7a428d838e94af)) (q (w 0x172a043c087005e 0x51418e438f886a 0x63c3f74145827e 0x2986239802e94bf) (w 0x21e017846d010e 0x107c24c898700c5 0xb7c0c7848494c7 0x193c14e4a658b9e))) (q (q (w 0x1d4c395854494cf 0xf642c085690e62 0x14bc1db8225060e 0x17f427086130c1e) (w 0x1d5438787670bf2 0x1bdc37d87630e9e 0x176c2e785d508a6 0x61c242472b8986)) (q (w 0xe3a534c5cf05ce 0x258c4d8813f0556 0x29621c7c3390346 0x26c601781e908ce) (w 0x11cc1bc4a6b8976 0x15a40dd8a0494db 0xa641ec82490b7a 0x14bc112858105b2)))) (q (q (q (w 0x17f4270860f11f2 0x1c3c3b3874b0bf2 0x1d8c3a787190eaa 0x111437b86fb0dfe) (w 0x173c2ea841f0de6 0x29b214cc4970bb6 0x26c237fc3ed08ce 0xd6c2828a6b0532)) (q (w 0x65c43549b1810e 0x1f1424f82e7090a 0xfb41f885c1071e 0x119c23983790756) (w 0x15419c846d0fca 0x17cc01784db0a36 0x21c2ed80870b9e 0x11b4017438f9362))) (q (q (w 0x170423388b08b83 0xbc4d8838f0976 0xce41d68a6c871f 0x150c17285fa8b83) (w 0x1a6410785691363 0x1c3418383050e62 0x1b8430788f90ea6 0xe7c3aa87670db6)) (q (w 0x126c24887630e9e 0x114c39586f70df6 0x22dc2ea85db0b9e 0x130c14c880b1102) (w 0x1bde181886a8d33 0xe7c24d840109c1 0x1431f874d0dba 0x109406280190036))))))) (q (q (q (q (q (q (w 0x1d3c37d89d3083a 0x17cc37b86130ece 0x22dc2ea84c30bb6 0x44c088880b1102) (w 0x1dac37b88f8818b 0x1a6406287170e32 0x6fc2ea82991142 0x21c28d835b0a0a)) (q (w 0x11b42e0838f0986 0x11cc1bc83d30756 0x31602a8339005e 0x22c424b8a6510d9) (w 0x176c017846d018a 0x119c1c784c3010e 0x24fc27040c5805e 0x212415b887a8533))) (q (q (w 0x164096438f83d2 0x1b4c4888a1f019e 0x1c4c3ac874f0dda 0xf4e20384e10e22) (w 0x254a2e0c9b708a1 0x63c53284e50b52 0x3141c7463f897a 0x12f41e98a16818b)) (q (w 0xf4e2398868871f 0x21dc3258183071e 0xd6c20f84bd0c7e 0x18ac2e7802f0a36) (w 0xe3e0438497018a 0x18fe27584071309 0x63c4fd87590e22 0xe3c464886d05be)))) (q (q (q (w 0x314315802f0a36 0x18fa1c7c087092e 0x23c52b463f892e 0xfc44e783590d33) (w 0xdfc1bc83a107ca 0x67c3e38783130a 0x1c4431f8183032e 0x21b416f89fb0eb2)) (q (w 0x15419c88c71192 0x18fe24b84370be6 0x8ac165c2cb05f1 0x1b7605b816702be) (w 0xc462f683110c4d 0x1b74049855709f5 0x6fc4d3869906b2 0x10dc31582950be6))) (q (q (w 0x1fc52e45ed86fe 0x9341168a548dbb 0x1ed436e80b90166 0x60c0df85ed045b) (w 0xc640bf46dd832e 0x12bc36e87730def 0xeac1f683e507e2 0xdfc1bc83ad0742)) (q (w 0x17cc26d80550672 0x1b760cf8183086e 0x67c01784730efd 0x6409f81788e57) (w 0xfb41f283f10d32 0xde43f187c302f3 0x6fc36e872b14c2 0xe3c28e80550672))))) (q (q (q (q (w 0x21c28d802f018a 0x5e234cc1970306 0x101c53141798672 0x6b43f687e30f6a) (w 0x1fc42246dd8352 0x22451180b3080e 0x1d3c33c8153056e 0x18c0708a630dde)) (q (w 0x1cae16f841f092e 0x6fc0bc85ed0fc5 0xe841d680550672 0x1cac11683f107ca) (w 0xf941f884af0dba 0xeb41d083ab07da 0xce40df8a6106f2 0x17cc26d851d00aa))) (q (q (w 0x18ac1c7863f086e 0x21c28d802f018a 0x9c4196422d8d32 0x1bb44f986008bdb) (w 0x1c4438c87590eba 0x101c36ec4eb0e2e 0xadc5114717892e 0xb7c2e7851b0e2e)) (q (w 0x102436e4717810e 0x146c38b87891156 0x21c16f84970b9e 0x107c34c822d08e6) (w 0x21c062862b0c7e 0x1efa116c51b005e 0xc643ee469985ce 0x13ac20383d28dbb)))) (q (q (q (w 0x17644ef87590e22 0x147428d86dd0c4e 0x107c0438497005e 0xfc437b46dd90ee) (w 0x1b740c18a6106f2 0x21c31f80550672 0xe3c3ee851b005e 0x316062862b045a)) (q (w 0x3141f68a6106f1 0x296a062c0550672 0x314017846d03d2 0x277a062c02f08ce) (w 0x12c43ac86270bb2 0x67c275864b0e22 0x8b620f8497081a 0x1de4239817906f1))) (q (q (w 0x65c0cf87db0f7a 0xce40df8183031e 0xfc40bf417980aa 0x15419c8a6d07da) (w 0x8b43bc438f8352 0x1f6c0638863071e 0x214c0bc864b097a 0xc6442a835b08da)) (q (w 0x5e432584bd0fb6 0x31c431862b10be 0x21c28e851b06b6 0x2154017846d10a6) (w 0x31442580c51496 0x31611882fa810f 0x27844e2838b0622 0x146c02a8339037e)))))) (q (q (q (q (q (w 0x76c15241798a3a 0xc460df8a1a845b 0x8c410d82c91415 0xc440f781bf138a) (w 0x244c2398379075a 0xce40df8a4b010e 0x13f2017c02f00aa 0x1eca043c4ff0792)) (q (w 0x21ec512831188e2 0x5e21c5c02f11b2 0x1e9c42b89130dfe 0x7a441e82bd056e) (w 0x18a402a8339037e 0x18b4017886f11a6 0xc0c30941798716 0x1c0c2fe438b899a))) (q (q (w 0x3842518911071f 0x2aa1d6c5cf05ce 0x16c430c43ed84ae 0x1334229451b8a1e) (w 0x76c507461986c2 0x115c2db850e8c7f 0x1b7614482b08c97 0x128c488445988b2)) (q (w 0xe3e1c7843e8def 0x17342ed86ff8946 0x1cae2ad860e8e2f 0x1652489c4a3087d) (w 0x75c10d495392d2 0x277e3a78766934f 0x93c18e82150501 0x84410a831c93c3)))) (q (q (q (w 0x27ee27b852293e7 0x21b2502c9e30729 0x9541574a1788c6 0x23ec49b843e9437) (w 0x286e1448a1a9447 0x49a38cc7190e4d 0xb143ee41d583aa 0x1ac2378868944b)) (q (w 0x1d843b1868b03fe 0x77c47b82fd0c22 0x292e294855b0bb6 0x32451ec4f71479) (w 0x292c43881f10032 0x18fc43a8867037e 0xa241518a0f038a 0x21ec2ea863310ee))) (q (q (w 0x212c49388790c5a 0x116450b84db0576 0xbcc50d821a9497 0x295643a81bf05da) (w 0x1b2238fc95d0e3d 0x11041a386e90ea6 0x17c1b38541081e 0x1654092806b00ca)) (q (w 0x1bbc0ff85170b22 0x1d3c34687210e76 0x107c3ab875b0eb2 0x28aa02fc5290b9a) (w 0x17c2fe84a31436 0x6fc0ef84db0ab6 0x176c2e682d310ca 0xaec4258a5510f2))))) (q (q (q (q (w 0x128c06c838e80bf 0x17c43881f10246 0x295443c85cd0bb6 0xb4c15d884b10ce) (w 0x251422b405f883e 0x7b400c40658a2e 0x1efc51580eb01f6 0x33c52a88790e2e)) (q (w 0x6fc02f81c5138a 0xb4c15d884b10ce 0x1c6436b405f883e 0x2892092c5150247) (w 0x18b443d41ed821a 0x18cc43b805f081f 0x17c2ea840e80bf 0x17c234886a80bf))) (q (q (w 0x17e22c8a171496 0x49a22cc0d90e2d 0x1c82302c3930c0a 0x154158468d8eb2) (w 0x1b261f7857a80ab 0x1b5e2b2856712dd 0x7f238cc5b70a29 0x240c1c8473b8e06)) (q (w 0x257627b85208eaf 0x115a50dc74f0e79 0x175c1b08911126e 0x16c42874a4b883e) (w 0x295e25185fc94ab 0x1d824efc9df0e45 0x1d043924935926a 0x145434686ec8e4b)))) (q (q (q (w 0x297606787168d1b 0x7fc530c1df0561 0x7fe3b087630d16 0xa9415182c90189) (w 0x165c50d86d2818b 0x1a6034840b072a 0xb42345c1ef0559 0x26e447d46d38282)) (q (w 0xa401582a89437 0x17e02f879a94cb 0x29ae45d855b1169 0x29b645a841f1185) (w 0x29be46483611155 0x148a4c0c24f1301 0x171c1504a71809e 0x29d62e382a494e7))) (q (q (w 0xac2323c6470009 0x1c842884a7783e2 0x29ee1b0851694f3 0xe2a53ec0a502fd) (w 0xb2418e4a7f8baa 0x11440b681509503 0x1d643a786f90cf2 0x246a33cc6ed0dde)) (q (w 0xc5c4c646ed8606 0x263610b82fa8ddf 0xa2447b82550561 0xbcc176821b1507) (w 0x23dc5418a8085e7 0x28ee51d82a49503 0x77c542c2fd0565 0x239e473832c950f))))))))) (q (q (q (q (q (q (q (q (w 0x8b2544c2cd0b95 0x1b143614a8b81ee 0x1db4546c32d0d87 0xacc12b817e951f) (w 0xbcc1514a91862a 0x2a5637788f69527 0x1152549c2891525 0x176c266838b1372)) (q (w 0x8a41404a978baa 0x2a0c4d68a808503 0x19254cc2890546 0x2a6e2ea855b06c2) (w 0x2c222cc41f08b1 0x21aa54ec04d00a2 0x118c234886d08b2 0xb4c4ea8a2b10f2))) (q (q (w 0x269a54fc8751506 0x2a8647b89a7861e 0x13dc00c80c90b95 0xb3c54d887103e2) (w 0x219c3ee831d021a 0x18cc43b89a70c1a 0x21b44358869083e 0xa84231846908de)) (q (w 0x183454c8a9f0c7e 0x1e6c02f81f703f6 0xac447b887508e2 0x17e2078a830512) (w 0x11c413686330f5d 0x40a0fbc05f057a 0x28ea0fdc00f000e 0x86c3d8878f14ba)))) (q (q (q (w 0xb2418a89d51452 0x269e16982890f5a 0x156c28b89df0c2d 0x2a8252ec5d506c2) (w 0x136c4994a9f9506 0x7fc1c284409543 0x1bac20f85cd08a2 0x1d3c37d87610ec6)) (q (w 0x61432441ff8ece 0x7fc3d180ff0f1e 0x283c15181c5019e 0x1d843b186bd1502) (w 0x1e4418184cd0716 0x1ecc2ed85d50512 0x107c4d3834283ff 0x1d3c3914343852a))) (q (q (w 0xd0c23487a2870b 0x2a7c50743438f66 0x2a8429681ff0686 0x18c431987b10f5e) (w 0xaf423887ad0c5a 0x1e920fbc1f700be 0x17c15e81f708c6 0xaba02fc99d08e2)) (q (w 0x38448941f7851e 0x13dc28f41ff8ba2 0x192620f8a228687 0x17063b384cd0b81) (w 0x19fa37dc26f10ed 0x245c47c467f8d8a 0x11c41e187988e47 0xaec3cd405f80be))))) (q (q (q (q (w 0x17c3b0c2b70787 0x176c1c5405f88e2 0x2a61fa80a88717 0x17c21f6c05107d9) (w 0x14e42be453d8a7a 0x15e629c85788afb 0xdea2bbc5390aed 0xce41bc437b8672)) (q (w 0x10d619d843486f3 0x7ca1acc33706b1 0xce41be41f3837e 0x15ee29c857a86fb) (w 0x7722abc5370aad 0x6f44c041dd837a 0x1b2629c86c88be3 0x15122a3c52f0a8d))) (q (q (w 0x6dc0f045458a5e 0xd26197834883c3 0xdaa1a3c32f068d 0x14c42b4436b8662) (w 0x13d629984f48ad3 0x28aa0e3c1b5038d 0x175c47849178ffa 0x26062e9890e91e3)) (q (w 0x1862479c5d711e5 0x17344894619821a 0xe2e2ea838a9227 0xf7a4d3c53713a1) (w 0x127c53443df8992 0x1962eb806493a3 0x146a1e6c5cd0799 0x9bc034451b8ba6)))) (q (q (q (w 0x9be2938a5c80d3 0x1b5a511c5271535 0x2a0c4d646d78a62 0x19163228004935b) (w 0x1231dc63b0009 0x1a4410740058c86 0x1a46349820e8c87 0x92a107c697041d)) (q (w 0x1a7c12546938d3a 0x1a5e35882c68497 0xe7a163c6b3058d 0x1b6c1cf469d8db2) (w 0x1ac636f839e8d3f 0xe7a359c6e1073d 0x1b941f1439f8dc6 0x11fe382847e87c7))) (q (q (w 0x16f227ac71d09e9 0x1d242de46d98e8e 0x16f63a585bc8db7 0xf8a33ec7630cf9) (w 0x1d6423f43e38ec6 0x1b663ac86d888ff 0x1b6a349c7410d25 0x1b1433d46db8e9e)) (q (w 0x92e362824a8cf7 0x190a163c6c5058d 0x1d4434e46438ea2 0x18ee3a9863a8d3b) (w 0x1a7a348c7530d21 0x1d34341469f8ea6 0x1a1e3a686868d07 0x1b2a357c74d0d5d)))))) (q (q (q (q (q (w 0x1cd400246c58e9a 0x83e39a820e800b 0x19ca358c7350d61 0x1c3432246738e1a) (w 0x1ace38686b28c8b 0x196235cc6bb0d71 0x1aec33a46598d76 0x195635d86548ceb)) (q (w 0x1a8a340c6bb0d01 0xea400c46a38d76 0xcee19d80188753 0x6219bc3370031) (w 0x224c00c46bb9002 0xce619c80188d97 0x6219ec33d0031 0xebc00c43a38746))) (q (q (w 0x1b7e41a8018875f 0x62370c87f0031 0x219c00c46e39106 0x1c1644d80188dcb) (w 0x62386c89f0031 0x221c00c471d912e 0x1d0644780188e6b 0x623a3c79f0031)) (q (w 0x213c00c47499116 0x1d363be80188e97 0xec200cc7c10031 0x20141d84017802e) (w 0x3600683b08e9f 0x1d3a009c0130761 0x6cc35d43b19042 0x1b2e40f86ca8d77)))) (q (q (q (w 0x13d219ec1c30679 0x1fd436f44f58376 0x1b8640486e08dbf 0x1b92371c80d0dc5) (w 0x20a438246e58ffa 0x1c36416870c8e0b 0x1cd238ec8250e39 0x20643a047359022)) (q (w 0x1d1e3ca87468e83 0x1d2a3a4c8150e91 0x1dd43a6474b8ff2 0x663dc80188e9b) (w 0xf7a3a7ca0b0565 0x63c4f843df8baa 0x1a629680688ea3 0x292a3a9c5d312cd))) (q (q (w 0x38417381ff0cf2 0x19e62518361083e 0xa92141c24f0505 0xaba3acc1d1051a) (w 0xd8442c47638dde 0x156c42c477590a2 0x73c152477d90be 0xb8c3de41cf8512)) (q (w 0x79c19d479f85be 0x175c33c47b9932e 0x22ac138877e8cf3 0x20060ce845c8f83) (w 0x271a402c0330541 0xe5240fc4230842 0x3642214821880e 0x280c1ca48358932))))) (q (q (q (q (w 0x219e25a8994909f 0x21fe1fe8405073d 0x1392441c0eb0dc5 0x14c42c84887896e) (w 0x1cb42a3488b8a5e 0x2504272488f8d66 0x123c25a88671127 0x123c25a84e4912f)) (q (w 0xc2c106830c9137 0xc3624788868617 0x252c48a88ff087d 0x227e27287110e1e) (w 0x259e3bd81a50f7d 0x3400980170dc9 0x271e29f858e932b 0x27c605080930161))) (q (q (w 0x184a501c40509d5 0xfd40554305860a 0x28ae24b84ea9417 0x14bc29a85fb11c9) (w 0x297629a85f89497 0x10ea534c5df0bf9 0x1b9a540c333065e 0xe7a373c4110d3a)) (q (w 0x9644ea46618cc2 0x297229cc1bf0a72 0xb5c5344a5d8a5e 0x1f74269887a9537) (w 0x1140238514953f 0x23bc26987ee9543 0x2a9609d81729547 0x2a9e29a85310c1d)))) (q (q (q (w 0xe72554c3190fdd 0xdc19b44198832 0x2ab61208aa49557 0x1132557c1010e09) (w 0x184a214c42901fe 0x6f45554ab185fa 0x265643a89949557 0x1512559c5e30c21)) (q (w 0xb843564ab58e5a 0x15bc0f785208d5b 0x340098734956f 0xe52463c8c7002e) (w 0x13aa4dfc4e9137e 0x16a430a49c19382 0x185e48a86158c2e 0x184a55cc5e90c15))) (q (q (w 0x1c8428a4abb922a 0x224e44988f8957b 0x130c55fc5db0909 0x12fc25a86b29583) (w 0x185e30b870e9587 0x1392562c49709c9 0x6f41504ac7893e 0x40400c4ac98382)) (q (w 0x1bea565c0ef01fe 0x253421f46fb84d6 0x40a567c4e5159b 0x2b464e28a0f05ea) (w 0x183a402c8050545 0x183a569c4e51282 0xc543454ad58bb6 0x3fc51482a28d17))))))) (q (q (q (q (q (q (w 0x2b6605080b095af 0x21f256dc0d91225 0x2b76198832f071a 0xab256fc4c109d1) (w 0x5e42904ae183c6 0x17ea0bcc60d0a3e 0xb3c29e4ae385be 0x101c270461b8c36)) (q (w 0x2b9e079898895cb 0x2ba60cd840909d1 0x1852575c31d055d 0x14fc2814aed8ed6) (w 0x29c60268a7095df 0x1152578c5b308a9 0xe5a579c4e5127e 0x17241574af586c2))) (q (q (w 0x2be6067829c95ef 0x7fc17385b30909 0x1394388894b0ba2 0x19540464afb892e) (w 0x19560eb86ee811b 0x2bf62ae835f0a1d 0x130c57fc55b0c29 0x3a436f4b018606)) (q (w 0x165451884ea9607 0x12142d98af2960b 0x292625e8a48960f 0x20ea584ca45105d) (w 0x1802524ca4f1492 0x2a4313436d86da 0x158c2f1896e9617 0x114430a861307ba)))) (q (q (q (w 0x184a586c901122a 0x168c55d4b0f8b46 0x25ae4b585169623 0x2c2a589c8f7105d) (w 0x1c644784b0b8b86 0x15340eb84fc8e33 0x2c5e38784e0962b 0x298a581c63f1605)) (q (w 0x3c436f4b19832e 0x20bc58c87bb01ce 0x63c2744b039606 0x1dac4b189570fb2) (w 0x15642bd861507ea 0x51406685c50a3e 0x33617e88491062 0x67c09680770eed))) (q (q (w 0x15641a14b1b8306 0x13a438789150c2a 0x1eec06686df1636 0x2c0c151882f1632) (w 0x9bc41f802f03e2 0xac417e81df04aa 0x20e45278831055e 0x119c41d884908da)) (q (w 0x11cc41b8845080e 0x5fa066c471107a 0xc0c1fa87d90346 0xaac12c86150af6) (w 0xd6c28f85230ab2 0x245447886f3107e 0x171c20f88491202 0xa244178b190f76))))) (q (q (q (q (w 0x14821a1c845080e 0x20fc581c51f005e 0x14fc2c985590ab6 0x1384195848d0c16) (w 0xd0c387873909d2 0x20c406685c30b8e 0x21242368839149e 0x101c233883b0c52)) (q (w 0x11cc41b862f108a 0x2bb2066c471107a 0xd0e478855b13da 0x844576c3150e9d) (w 0x2c0c1f9857b09b2 0x2404192896c89b3 0x25b620388f10686 0x25b441f84f709b1))) (q (q (w 0x293c422841f019a 0x18bc41d88391092 0x210c233846d0c52 0x11cc41b8471107a) (w 0x12f427440cd9062 0xc5415744d9831e 0x23c427b883e9637 0x12f426c870f1202)) (q (w 0x1eec1778b1b0fb2 0x3343fa88431632 0x11cc41b84071062 0x2c762e38471107a) (w 0x13dc41f8a4911e1 0x65c275870f1202 0x20bc17a87bb0932 0x20c422780cd163a)))) (q (q (q (w 0x20f42398837080e 0x18a45274b1d88e2 0xd6c3794b1f889e 0x15cc12c85231092) (w 0x2c7c478883f1606 0x13ac4ea870f1202 0x12640318197105e 0x2c0a590c7f51086)) (q (w 0x25b441f874f04ba 0x11cc41b88311086 0xaca591c471107a 0x18a44244b2584b2) (w 0xbdc58f8b23164f 0x210c59087bb05de 0x101c41880cd0fea 0x11c441e8473106e))) (q (q (w 0x2bb258ec94b163a 0x12643dd82ef05ee 0x210c47884e1107e 0x1f6437c80cd0fea) (w 0x101c58e871109b2 0x20f44188473106e 0x11c441e8b1f08e2 0x3343178844819b)) (q (w 0x2bb62368838819b 0x107c57640cd819a 0x119c41d40cd819a 0x240422a40cd819a) (w 0x2c760c7839695db 0x107c5228a490fb2 0x31c42485d7092e 0x20ec239883706c2)))))) (q (q (q (q (q (w 0x20c4238883d08ce 0x11b441c80cd108e 0x2c861c48514963f 0x1c3c2fe84e10b62) (w 0x24044828a2f0e4a 0x173447886f90dfa 0xd842eb8497083e 0x29c31585789647)) (q (w 0x12c40bf862704ae 0xacc2e181df1646 0x1f643bb83191292 0x21240c1818f033e) (w 0x95e41f8361018e 0xe840038359139d 0x18ac12c857903e6 0xacc2e185c70c4e))) (q (q (w 0x12f43ec83191292 0xb7c12b83970962 0x31c4248b1f105e 0x210c41f85d706c2) (w 0x11b441c8497083e 0x33442384671076 0x20f423988371062 0x1dc096425788e2)) (q (w 0x2a436f8b1f81e2 0xa440bf81f10c4e 0x25240d182b30b86 0x1f6458c87bb0632) (w 0x18ac4228407097a 0x20e42588257149e 0x20c4233883b08da 0x11c441e8473106e)))) (q (q (q (w 0x2cae27b84fa9653 0x180419f8b2d8a7e 0x2cbe2e68905145e 0x119c5948a49105d) (w 0x257a524c471107a 0xb4c17187bb01e6 0x2ca641880cd108e 0x2124598c5d511f1)) (q (w 0x101c19288450c56 0x1c443b284e109ca 0x125c5948b2f965e 0x119c41d846d1072) (w 0x20dc41880cd108e 0x95c238883d08e6 0xb7c5974b299492 0x95c5248b29105e))) (q (q (w 0x11b441d8839092e 0x20c4066884708ce 0x11c441e8473106e 0x1eec5418ad6819b) (w 0x20e42728257893e 0x1fd44218711158a 0xae44178289033a 0x2432524c0cd0f2e)) (q (w 0x210c12b490d84ba 0xae441782890fea 0x20ba12bc0cd0f2e 0x3343cb82b91506) (w 0x2cbe080822c9653 0x2b43bb4b338512 0x4340ba8a9d024e 0x21244a487d90362))))) (q (q (q (q (w 0x24541968b3104c6 0x1c3c361863d0cfe 0xac426d84e50e36 0x2ccc07786df05fa) (w 0x31406781530112 0xb8c0ce85f311ee 0x1fd45948ad70f76 0xae441788430512)) (q (w 0x19dc12b80cd0f2e 0x118441d40ad9492 0x40c06240ad815a 0x212212bc007001e) (w 0x283c067889f0caa 0xbf412b8a290546 0x1fd442188f71506 0x125c2e685f3033a))) (q (q (w 0x20bc14480ad1072 0x95e06687970572 0x18fc3dd80eb0dbd 0x16cc2fe82d305c6) (w 0x19562e680cf087e 0x19541518a290189 0x125c12b88f71506 0x252c48280ad1072)) (q (w 0x1fd442185f31492 0x1e5c15c882f0512 0x175c47d40ad819a 0x211c4218a9284af) (w 0xae441787f5015a 0x1b7a33bc0cd0f2e 0x18fa3bbc10101de 0x211c3fa884305e6)))) (q (q (q (w 0x1e5c15c882f015a 0x28f450742f3819a 0x2a0c15889d503e6 0x19dc17986df0192) (w 0x20bc14487f51086 0x211c06687970572 0x7c44fd42f3815a 0x227c2e98b0e947b)) (q (w 0x23dc54a82fd1092 0x1c3c48a87f51086 0x75c51e883f09ca 0x33c0ce828900aa) (w 0x2b4423843715a2 0x20bc179800f000e 0x292606687970572 0xfdc203839d106d))) (q (q (w 0x2c043b5895709d2 0x1f642a484f9108a 0x134167830f0c16 0x15454182b10436) (w 0x75c37788490512 0x13e641f88430fea 0xa7c524848d147a 0x23dc1448055033a)) (q (w 0xae4417843715a2 0x3343cb80ad108e 0x19dc179800f000e 0x1c3c2d98aec9493) (w 0x2a4e2ea84e90ea2 0x27540f884f9141d 0x1fd44218a830562 0x2b44238289033a)))))))) (q (q (q (q (q (q (q (w 0xae441782f311ee 0x19dc22480cd0f2e 0x1392056ca491072 0x13dc58142f38aaa) (w 0xd741ef83e28893 0xf7e48a89010ac2 0x114c1f1c9450a1d 0x15562e9872a89f3)) (q (w 0x192233bc9690b1d 0x119441b472b8baa 0x2b60568830928b 0x10fc32a803b103d) (w 0xd041a2894b120a 0x173422e84430e22 0x210441987f3092e 0x19560678407033a))) (q (q (w 0x2c224b4c0fb0459 0x3343cb88310572 0x20e432a89449493 0x23dc3778a3b08c2) (w 0x1f6425e84c11076 0x211431488471492 0x2b43fa88430c56 0x20c415c882f0512)) (q (w 0x2882260c0cd0f2e 0x1184081865585e2 0x3e066800f000e 0x127c48985cd0e75) (w 0xb4c4ea87bb108e 0x32436f863f11ea 0x20e4017845f083a 0x86c007877703e6)))) (q (q (q (w 0x23dc15880cf061e 0x130c3ec8a991506 0xa242608849149e 0x210c41882b9105e) (w 0x12c406687970fea 0x264c325400f815a 0x1b3c1c940ad9202 0x13064ef8610883b)) (q (w 0xa4c1c8812108ad 0x110437586f11202 0x33c51d4121883e 0x1cee20f8a228c97) (w 0x1e5c41882b91625 0x3ac54c47d9819a 0x1fd442189690dbe 0xae4417862d0512))) (q (q (w 0x20f406687971062 0x118c41d47f5801e 0x1ddc41c8459128b 0x1fd43dd80c505c6) (w 0x212415c882f0512 0x20c431888470c5a 0x3c41e80cd0f2e 0x298428b47778fb2)) (q (w 0x149c2ad85d306c2 0x1d9c1c2846f106e 0x15451e883f1302 0x1ddc15c882f0512) (w 0x211c2ed8633108a 0x21243ec82fd0c62 0x3343cb88310c5a 0x20f44a2800f107a))))) (q (q (q (q (w 0x241c300400f801e 0x33624d854108ba 0x13aa3bbc4f70b95 0x173454047978326) (w 0x126421e47bb892e 0x156422447d981b2 0x1dac44686150feb 0x13924a2c9ed0686)) (q (w 0x292625d8499032e 0x2232527c1d10551 0x1fc0964a818a1e 0x63c2724ad18352) (w 0x2c260c584e495db 0x1932587c5590a1d 0x13fa326c32f0662 0x24dc3dd4b1386b2))) (q (q (w 0x8ec2ab49379132 0x2cce27b84fe9653 0x165226bc2e109ad 0x165259ac2710816) (w 0x251443e4b3784da 0xccc198847308a2 0x240c56e49458976 0x21f420388f10a4e)) (q (w 0x48c2874b398666 0xcc42ad852715ba 0x1852091c87d066a 0x12f42724add9286) (w 0x1d6607487589677 0x81a59ec2910561 0x8d43a74b3f83d2 0x2cac22484ff0c3e)))) (q (q (q (w 0x1754446889d09ee 0x119c44488850bae 0x1d3a5a0c89108e2 0x2d0e44888030dde) (w 0x2cac5a1823509fd 0xbf44a24b4389ee 0x8d42cc874f112a 0x13fc44488851606)) (q (w 0x224423884671656 0x2d0c44e84f71682 0x2d0e067812c928b 0x189c5a2c59909f5) (w 0xc644a485c30b8e 0x227425884bd0fbe 0xccc19889d308a2 0x22640638864968f))) (q (q (w 0x2254315862f113a 0x2d2e19885271693 0x24de3178937168d 0x264c4a381df0a29) (w 0x12f4367889d0fbe 0x225459c864d0976 0x21f44408b4b126e 0x11cc2368889110a)) (q (w 0x2514446847108ce 0x1f7e19a83311682 0xac249bc1e90561 0x22524a2c9550b8e) (w 0x1eec32688990c5e 0x1eec31488989683 0x225432686d11296 0xcc44e9889d0c56)))))) (q (q (q (q (q (w 0x21f423688810666 0x1eee23888888c9b 0x2d04440464d8c9a 0x252c14987bb08da) (w 0x21f432686f90dfa 0x193423388848c9b 0x2cfc419464d88e6 0x13f42cc88950a5a)) (q (w 0x1eee27b802d006e 0xacc147825d0435 0x200c0f481cd0562 0x14b45a448039122) (w 0xf2427e88031066 0x112427b87bb06b2 0x222443e8b4b111a 0x119c2388473110a))) (q (q (w 0x22043ef83310c9a 0x7444e2464d88da 0x1f7e03e82068f77 0x4c00680170dc5) (w 0x3dc37148039172 0xa2c150483381d2 0x11dc1cf489183a2 0x176c48548b9877e)) (q (w 0x772485c5cd092e 0xbd43df4b41806e 0x145412381e0968f 0x13dc4aa4b498a1e) (w 0x17e41dd838c9697 0x2b4a5a6c5410806 0x2bf25a7c4970bb6 0x63c3b94afd8a4e)))) (q (q (q (w 0x6744da4b51833e 0x86c1778ab8936b 0x35407186469573 0x2d5624b8a2e96a7) (w 0x3400980170e8d 0xb2410d4b578f5a 0x176c17389a096b3 0x2d6e17285fc9343)) (q (w 0x2d7612f83f50af1 0x12ec2de89ed11f5 0x6ec0dc841f0baa 0x4542b086608b7b) (w 0x13843078495091e 0x1b6c2de870f0ece 0xc00081b90e8a 0x12ec40d87ff0376))) (q (q (w 0x16f62ea8751083e 0x1b6e24f82e30909 0x1eda3a8cad70f6d 0x283c27282f1093e) (w 0x86c3b581c912ae 0x1f5417e830f11f2 0x6cc08688f71506 0x67425d85d5103a)) (q (w 0x1eea56bc2bd001e 0x127c40587b701fe 0x67425d84e5158a 0x1d425afc2bd001e) (w 0x7f4156849f03c6 0x202c2d382fd063e 0x245447d845511f2 0x1c4438789051202))))) (q (q (q (q (w 0x20740d98ad716be 0x3c25d85d50512 0xaf43c94751857a 0x1fec15180f315af) (w 0x275415081d10fe6 0xa240d9881d1506 0x1c3c48a8b0096bf 0x12640f884e5102e)) (q (w 0x1aec158880b0986 0x11c407480f91026 0x2d7c3db818515ae 0xc3c41587d50ff6) (w 0x208c10d86ef0fe6 0xa8431781d703a2 0x2a0c4ea863f0546 0x23dc144881d0366))) (q (q (w 0x2d7e15e87f295af 0x203a5b0c4071381 0x18b4231882b08b2 0x4344a487d496c7) (w 0x107c3a881d51056 0x31406787fb0322 0x128c2e688f70512 0x28a43db8ad7104e)) (q (w 0x7560d9881d1506 0x101c293835b1381 0x18ac310882308be 0x13ac1ad8b208ea3) (w 0x11f44ab845f0fb2 0x1d6c3ae84b11326 0x174c0fe889f0eaa 0x119440387511056)))) (q (q (q (w 0x2d8c40981d5101e 0x1734251820b00b2 0x6dc07780c91016 0xb4c17e88270376) (w 0xb2410d82310456 0x33c3fd87b70322 0x207447b8a29018a 0x205c56b81b31506)) (q (w 0x75614482b103d2 0x1aec3a8c0290415 0x31415881e703aa 0x8ac56b82891452) (w 0x23dc164821b0462 0x75640e8a830366 0x2d7a118c33f0a05 0x2d20eac7fb03aa))) (q (q (w 0x2d7a0adc0b902b6 0xa240ea82a103a2 0x192c21f41d58ff6 0x2bb4388894b152a) (w 0x173424b841f097a 0x11b4233880b101e 0x209c144881d0366 0x1e4c52287d515ae)) (q (w 0x204a325c7fb03aa 0x7543c9864b08e2 0x2c864bb86108c97 0x2d7e0ea84710f25) (w 0x2a6437580cf1221 0x125c2ea841f0e8a 0x119c405880f0b9a 0x20740d981b908da))))))) (q (q (q (q (w 0x176c0ea87930376 0x2b5c413864b1056 0x73a0d9cb5f1026 0x7bc4ae41bb81ee) (w 0x7920eac90d039f 0xf241ac464b83ae 0x176c25d860e903b 0x2d7e24b891095af)) (q (w 0x13aa5b1c07b0d75 0xf244d34b658812 0xde25b3c4fd09fe 0x4b25b4c52107de) (w 0xa4435d4b6b80e6 0x2dac09682b100f6 0x113c1be86bb83d2 0x1fda5b6cb6b06fe))) (q (q (w 0x1fec5b7c1b30572 0x62c59d4b718f26 0x6cc15b87f69677 0x2dbc236879296e7) (w 0x72c1054b6f8ff6 0x74c1054b7580f6 0x202e5b7880a96ef 0x299a5b7c56b02f1)) (q (w 0x6e417380e10946 0x6cc3fb85cf036a 0x6d40dc8a6696f3 0x299e0d987f70b9e) (w 0x2d2a5bdc2b70fe5 0x2c8c1cb881706b6 0x60c0d187d5097a 0x11cc403841f036e)))) (q (q (w 0xadc3f98b790f6e 0xb7c2388813092e 0x6cc3fb87fb1016 0x4b409f8b6296fb) (w 0x20ac3ea831902f6 0x2c8c06384b1097a 0x2dac5a5881706c2 0xadc3f98b7d16da)) (q (w 0x1edc24b8a67019e 0x6dc2388b791026 0x1fec0d987f705be 0x2dc423988071016) (w 0x36f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(7,1376296),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(23,127006949040225),(42,13356122247),(43,891805644482478215),(47,1843241),(49,12544222866021097578525),(50,272378244514514778272773226518),(52,4169450589554852831249),(67,15168282788),(70,15089778950056423038980),(76,309521886338974382107604516944),(84,131401304367238),(86,1022574139820154865835366203414),(98,9298019300196190748820),(99,38388006895679902000398401),(102,309520072839514945129158246432),(122,689132662241525788),(131,4259615216634865394156568640973637368391499810),(144,19608465954859358163311341174744358932),(145,60450976985213066310975555),(146,99438502563335637746368550),(155,10404224882845128286229),(158,1270082716897075218),(162,9371806272641328963731),(163,129757540163753),(165,544759509646406076895413289100),(170,1932097572764778528),(173,62870636581021727692275848),(178,1053940730773733538),(188,140203706343650),(215,725165861937872926),(217,1482787),(219,68727396294691),(221,99517144965253),(227,1315075283132653572),(231,15973802159),(234,15503605935),(238,810742502202318980),(240,1324083581899038726),(242,139103388934308),(246,6567608391626700038167),(249,1035923583082487942),(251,1556667),(253,954848893111279751),(254,14020097521899197399100),(255,12544348966810663952413),(263,14794766160564486242338),(278,99517748904069),(280,15839035461),(293,130870278536229392593764366),(299,12618036868861838139414),(311,314470925933343368481358725158),(320,1080961229026295973),(321,1080968925809049744),(329,3481929),(332,1544788004811014224),(354,97867206213696),(355,130870721258093759498174490),(357,1135011022027194523),(375,9335106447525364908189),(377,314473646569853338256736239648),(386,115457101795695840444506143),(389,1432213955031851038),(390,12986944727088862855199),(392,139653077254168),(400,12987016787982039982112),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,314470925933343368481962795070),(419,1459208065542299652),(420,1459212463857246212),(428,954875284611965060),(437,12027736546106405347334),(438,309520072655047512638869700640),(444,963883583378350214),(445,1035941177416278150),(446,1035945575462789254),(450,3449191),(453,14093884498192089227295),(455,309521886338902317915691253780),(459,292183169190877664491053039648),(463,15053020595190753755202),(465,923326993851793540),(468,932334193106534532),(470,4612235505416387600413),(471,986377388634980484),(472,119860593524899),(473,1535780805556273184),(481,83567179112489),(485,12080971801),(486,37783433354950489835978772),(489,10268246080),(495,1022576860013884418400430186569),(497,103669742959008987713650758),(502,113260906135695),(519,15100526656),(524,8892235975917911023752),(526,15200585535083281694728),(532,8117535783463230546077),(534,117108659953811),(537,1085462629294833800),(538,981902380739747986),(542,1531274456545656852),(545,287231408959917638049996210196),(546,314471832406338143370275766292),(548,15973802081),(553,1540282755446259734),(556,38388006850642804537008153),(557,85768416796697),(558,12987016787981905764384),(574,3449173),(575,126035018123768025208995866),(576,130857387319462),(578,309521886338924840862301519904),(579,1544788004811014176),(581,9408830389920510238877),(608,13245334269154263154750),(615,1148555905367113890),(619,114852565098911132782436397),(620,12986944724889504325663),(634,222108194725954),(636,2393596711475411674350242536931350),(653,7748766872050519959116362566647870),(658,130857387475113),(668,1139542110049312935),(670,1144052860663316666),(674,1639371844329504812),(675,1639378441399271468),(682,14093884496544566927454),(683,1135039063399170220),(692,13503521126143398363182),(699,1144046262788341934),(700,1080995317645164718),(701,1144046262788145326),(702,1144045712428351662),(718,9298212979719380738184),(734,172883715475811777198589590726551980498968),(736,115759333232568055993253919),(758,96718234826099057001496593),(759,3514697),(760,1053947328648847525),(770,2109568691251538281200733216997384),(778,1720444884026638398),(779,1589840494832894014),(780,103367843513964111937658905),(781,138555311210687),(795,188188649182078803550041849860),(796,14351864145614343290884),(797,14499438098204019703812),(798,3547417),(799,12617949317),(800,14647012050793696116740),(801,14352044302795457003554),(802,14942159955973048942596),(803,15089733908562725355524),(804,292188911588520833979833827348),(805,139103388999853),(806,1253443),(807,11400650838089163833364),(808,3547445),(809,38386973855493775927328800),(810,12148121757),(812,3350799),(814,14462382474972792766470),(816,10293760624173689438274),(819,810733700538114069),(820,12987016787982039646225),(821,3186971),(822,14093884494344268267571),(825,3318043),(826,3350811),(827,14130714927699797540944),(828,20771540448695279473531402454426705949),(829,3547421),(830,3383583),(831,3547423),(832,3350817),(833,3252517),(835,3252519),(837,127005539819679),(838,103065280022179525270487078),(839,15385147574505182036028),(840,14499618255385133416482),(841,128452426897000134244352014),(842,14610298719827390726178),(843,126941712344346214680379418),(844,702630265642000437),(845,15089914065743839068194),(846,14352044320389790793794),(847,14499618272979467206722),(849,3350833),(851,3416373),(852,15532680978203457241108),(854,170158797070213366351379405195609278300164),(855,3252537),(856,14794766178158820032578),(857,14942340130748496445506),(860,3350847),(861,8523156958362037551139),(865,3547457),(866,3252549),(868,1144046262788087982),(869,80273342496875),(873,75564874335441879278280861),(874,12138480064792407605268),(875,2576140873485644109582156943425570),(876,126035018231867610875183154),(877,309521886338924840860489351197),(878,1482918),(879,756685010740740136),(880,900800198816596040),(881,954843394345042004),(882,80273342496832),(883,2271892346101135253292025345753104),(886,314474553190408551085539557407),(887,1148546560659128482),(889,12618144956902162473030),(891,102763306875727298473205780),(893,131944684003345),(895,309521886338870791067555569684),(897,3121493),(898,1134987379439861884),(899,13023964333070359429180),(902,1143994578694602878),(907,38388006841633956014825492),(908,59489889687644719326842746525016703014),(910,1080944183911415920),(911,3121511),(913,2576175541550174941234547688718396),(914,3481959),(917,314471832295657678928018063380),(922,963850593599782998),(925,314470925933311842184455307286),(927,3481969),(928,1035908187637710950),(930,124826092412252981700476978),(931,684627416702812184),(932,1008886589873487968),(933,810728206269186100),(934,657604719426961424),(935,128658364154028),(936,792726454156828805),(937,14093884486097931075646),(939,12654934849062871531528),(940,99517144965267),(944,10200981545),(945,1148546559786713250),(954,8486403092793753395252),(955,137454457340082),(958,8855473082259450224692),(971,12986944727638283100185),(975,810733703222796349),(988,950352440980553860),(989,12148088980),(992,8855337954475728445489),(1004,12544222866020157857817),(1007,905316444975431813),(1008,711649014467035166),(1018,15503056993),(1024,106389641527147772022104089),(1025,981901280825409620),(1026,103366241173637),(1029,688163),(1038,1067469673342738564),(1039,2150145892881844370974053398265860),(1040,99136086640987943144554504),(1049,7822234722908043788372),(1050,287231408701640696420439924761),(1063,257520848017045989605989679112),(1075,14093884494344469831742),(1087,123314603042287727034376258),(1089,64079746868077093224218708),(1091,12986944727639021322271),(1093,1657386792460812336),(1095,307042076882473917298936135724),(1096,103366643851433),(1097,314474553264218049228617269280),(1099,38387748641265069089865760),(1101,12987079838376621940768),(1103,2576153251072795879983591515750420),(1116,123314455468334038047637570),(1123,981902380337037398),(1139,12580972226334580670496),(1144,12618036868861838114889),(1145,12618036870511105556559),(1146,99517413433477),(1147,1556661),(1148,14093884498194169839678),(1149,12618104422856248696854),(1150,940937193163764747767149928516),(1151,1720444882952806462),(1152,3383639),(1153,2810185),(1154,3416445),(1155,3121505),(1156,309521886338924839761984585760),(1157,38388006945224996063715360),(1158,16040476847),(1159,115457101795695841719935038),(1160,12544308438262644121620),(1161,12544348966810663755796),(1162,3383679),(1163,851279847052804124),(1164,14056991008397483294782),(1165,314474553190408551085338230815),(1166,3121521),(1167,2535603292889062664220725840937040),(1168,8191336257910083821710),(1169,139100301541428),(1170,98964503232564),(1171,16979329088),(1172,8322285632),(1173,98961684234292),(1174,10268344392),(1175,5637734424),(1176,10268442696),(1177,6443040792),(1178,3137877),(1179,15503605929),(1180,98967321313305),(1181,17113776192),(1182,8456732736),(1183,2892119),(1184,3137889),(1185,1724931989905735712),(1186,127006881947814),(1187,17114120351),(1188,17114218655),(1189,3416405),(1190,2892117),(1191,801728155047936024),(1192,12654903335411828523040),(1193,14130714927699528908848),(1194,127008761233577),(1195,3514721),(1196,240188780329896536974230421536),(1197,846776247359185044),(1198,15973802150),(1199,12617949332),(1200,98966314745908),(1201,8191070527389791625358),(1202,16174252096),(1203,725166955476254736),(1204,99517748977797),(1205,111527760786504077349011494),(1206,2576145825246059586596628249256001),(1207,2150158270771006118241827568320546),(1208,11946762375),(1209,103366241001619),(1210,1148555359906676895),(1211,1458239),(1212,12752068743),(1213,1873550777474744352),(1214,720662262310920328),(1215,1556627),(1216,14093884496544566927422),(1217,108203546823956623799140390),(1218,10268360776),(1219,1535780805421957152),(1220,139100368904340),(1221,12752117929),(1222,1135011021691650204),(1223,3514709),(1224,11342733448),(1225,3383655),(1226,119860593524800),(1227,1728678),(1228,102762974748764479068676164),(1229,14905446625006743552034),(1230,163),(1231,15167824005),(1232,114852638899398225428914205),(1233,15167946861),(1234,8855455092055700259016),(1235,9298240007366002417800),(1236,3121473),(1237,132505379258452),(1238,1053941829479948436),(1239,9371954918370892693659),(1240,114852565098911132782338093),(1241,1017933926738911410),(1242,711652310518341665),(1243,3449175),(1244,3137879),(1245,14130737436900431904838),(1246,3449161),(1247,257520848090832965900827885576),(1248,257520848017045989606123896840),(1249,257520848090832965900962103304),(1250,12148048020),(1251,13577871053491706593360),(1252,15348159487672958107716),(1253,15839543365),(1254,3121495),(1255,9298240005718211657924),(1256,37783433305411991298629661),(1257,12618144956902162448454),(1258,9335106447525834768546),(1259,139100368904339),(1260,9335106443127318438036),(1261,68310359903299754909147156),(1262,14020592917858611003452),(1263,3137895),(1264,9372026958370261237918),(1265,2793801),(1266,1008922878186553431),(1267,1724931989905834064),(1268,124256693624996),(1269,940937193163764738970586939412),(1270,3514711),(1271,139103389196452),(1272,435807185773826451725500874887),(1273,139650795937950),(1274,12986944728738600034329),(1275,8191210155471317229725),(1276,137454121795771),(1277,15503769766),(1278,1482815),(1279,262470492037476336092465086468),(1280,139100368904325),(1281,12987016787981905797152),(1282,12581147876616525348872),(1283,114852565098911131373248581),(1284,277331515939624790701357154348),(1285,1076455979057537158),(1286,109955995050009),(1287,12617949348),(1288,6641476438213530296372),(1289,1017928977325973682),(1290,9297861642867715055701),(1291,15100198976),(1292,117659019165721),(1293,14130737436900431929366),(1294,70730683680981960566825122),(1295,99136086609449551411879944),(1296,12617949357),(1297,314470925933311840535187865622),(1298,97864991113246),(1299,14610298737421724516418),(1300,8633927506343123763357),(1301,12987070831176964505632),(1302,14020088509750529646652),(1303,126035128903311658865688636),(1304,3023201),(1305,279807093712985204193264795680),(1306,140204644991088),(1307,17113776240),(1308,8456732784),(1309,99517749108884),(1310,15503769735),(1311,66497856775239681491239059),(1312,138546786934809),(1313,138549740404761),(1314,17114243231),(1315,124259109470341),(1316,106390158035979087915786269),(1317,1711506404651393084),(1318,29319919505397767626555414),(1319,103366241099924),(1320,137454121820307),(1321,7748434239113395339411),(1322,108203399286036679835312198),(1323,114852565098911130903347229),(1324,117659019165749),(1325,116559507521589),(1326,1711436585663029340),(1327,9297870650066969567265),(1328,1458215),(1329,29319661241973535297241117),(1330,103366240837765),(1332,14020088509750529458235),(1333,8855473099851636269140),(1334,1035945576267300947),(1335,8855401035659521876039),(1336,127008760733831),(1337,124807187701924),(1338,124806717800596),(1339,15503605895),(1340,125732639166975970152038438),(1341,886400735498763035596462563366),(1342,8191210148874247463057),(1343,14093884496542821785631),(1344,886434585716887172540965371971),(1345,1482927),(1346,1359935),(1347,516135),(1348,1017928977191755954),(1349,99517748945029),(1350,15975173135897138167840),(1351,14130498728526183006240),(1352,122057536045215),(1353,2576106208444350362350948876279830),(1354,1148546559988039842),(1355,38388006850641155605127190),(1356,1144042960360587412),(1357,14020088509750529499195),(1358,6494006103054195196039),(1359,1004420922859847710),(1360,108203214755541699262603271),(1361,9298163434072474353694),(1362,389329884951174371177438968872876080513038),(1363,1720444884563615838),(1364,1148556456263385118),(1365,108312969494662),(1366,3189390417520020448685580660267959151621275666),(1367,76170185763930494244798588),(1368,14094172729670101811294),(1369,14093884494345342009403),(1370,1819515829424324652),(1371,132506655146159),(1372,626468995135826796303411855517),(1373,15237582629114894598206),(1374,125732639139953822296227878),(1375,314474553190431072933779046432),(1376,314474553190431071832119705631),(1377,122408425186410819356295234),(1378,12987070831177568526368),(1379,12987070831177568092189),(1380,12617949347),(1381,959366236432547868),(1382,13023923784178958221332),(1383,287231409033736142291944603668),(1384,761195758468890769),(1385,314473646569911886701293961248),(1386,14093884498194169970782),(1387,115457101809206640400670807),(1388,53198639737299335484866695),(1389,12544348966810663755801),(1390,38387453493361538668937248),(1391,12986944721041146249247),(1392,104465551450281),(1393,114852565098911132446892085),(1394,12987016787982040137801),(1395,139100368904345),(1396,12986944728737324933137),(1397,1144016571880292510),(1398,12986944728738600329247),(1399,13154680941),(1400,12618126954048994861078),(1401,292183169190877664491052728342),(1402,2393579378198909426282019731087392),(1403,1728702),(1404,93092785762510957579747364),(1405,37782510954692559136620573),(1406,108203214796074095909396553),(1407,14093884491596093440062),(1408,115457101755155197662339103),(1409,130857387704417),(1410,279807698175895011507852148768),(1411,20771581045703950444968154482511970326),(1412,12986944728738600050713),(1413,77077212210583682084364422),(1414,309054892208587513470924364779689657658346083675635746),(1415,108207678930658481849253958),(1416,15237582626915804233790),(1417,8338883196601329025156),(1418,132506319233197),(1419,1855536379099578448),(1420,29319661241973536102719517),(1421,11946811551),(1422,2393564522011669827510706501066783),(1423,720662262310903941),(1424,14094114182874945994862),(1425,2535556245424471096730552237522982),(1426,16040575151),(1427,139099496235048),(1428,1135039063399170189),(1429,15839584452),(1430,15503753325),(1431,117110136520837),(1432,14093884498192559169598),(1433,15503753380),(1434,111225344864159680946511889),(1435,111225344864159681416273961),(1436,60450460408816211336028227),(1437,12986944727638752878617),(1438,1360019),(1439,127004935749768),(1440,887308094182588581),(1441,87971198992405),(1442,132507192017092),(1443,1139514621720789020),(1444,7261830582517546880698291272876038),(1445,15503769769),(1446,63144982739655388049826794014629240902),(1447,314474553264276597673174933536),(1448,711647912471830561),(1449,123615801299355078483943430),(1450,126035128903314407644758076),(1451,981897982155882520),(1452,8633936517940425097378),(1453,114852565098911131373051949),(1454,131957436235919),(1455,102763306875732796166021140),(1456,279805884528888644087987830792),(1458,12986944727637813362705),(1459,9298240001316339613832),(1460,69823804974946436332699782),(1461,761196308224704647),(1463,140203907670242),(1464,1245219),(1465,4362412067),(1466,792728653515661445),(1467,96768365756549),(1469,92363339243555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613234,get4 s2613234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19823dbc4951405 0x13642708115092a 0x24041ef895711f6 0xc00086a50d56) (w 0x178425d881b0ffe 0x11cc40384070b7a 0x18bc4118b71022e 0x6cc3fb85d10ff6)) (q (w 0x18a441586311026 0x2512000c1b7104e 0xe0f486f306b6 0x60c1948af90d75) (w 0xc480870f09d2 0x101c4b688170002 0x1fcc5b88473100e 0x20ac41184bb16e6))) (q (q (w 0x18a431788130ff6 0x107c0da81b90c62 0x209c0d987f70ba2 0x1292000c80b036e) (w 0xa3c3694003876a 0x187c0f482b2836b 0x204c2eb88170892 0x42ea882b0c5a)) (q (w 0x1fec0d987f716f6 0xae423387928003 0x203c3fd81b30fee 0xdc1ac40018002) (w 0x6de2f489f88367 0x13d20dcc64d0f39 0xf3c5944329866a 0xf3e07c8832866b)))) (q (q (q (w 0x48a27ac52f1171 0x173c4d041238ba6 0x19362e68a2e8b7b 0x2b2330c52f111d) (w 0x64c41a40ad8bae 0x19e62e886788d77 0x2a4a1efc4c907bd 0x175456b46d38976)) (q (w 0xd0e25d83428f27 0xe7a1efc3fb07bd 0x10ea3cec48f092a 0x431b47d5940a) (w 0x109c08484568c6f 0x143a3f9c5d706c2 0x17942e547f786c2 0x115c02285168ff7))) (q (q (w 0x191c19483630ab6 0x16ac1ef839f0d66 0x44c989010b6e 0x16ae01f81e08653) (w 0x1ffe03981e7040d 0x201e2eb836108ad 0x5fc0c081a30291 0xe7c249843a8293)) (q (w 0x60600086470c6e 0x252c2508a070875 0x8c3564637920a 0x252c21f843b0bfa) (w 0x392356c001120a 0x39600086390cb6 0x196e26184bd1199 0x196c3f384bb0fe1))))) (q (q (q (q (w 0x103420488aa8cb7 0x10f41a2881e9017 0x42fb8541087e 0x8fc12385948bef) (w 0x16541108660847f 0x250c2aa480f8b1e 0x205e17085fc9027 0x58412d823716b1)) (q (w 0x8de0bd896302be 0x183a12dc9530c29 0x113240dc5e1098a 0xed427248238b8a) (w 0x4083482789d2 0x1b5e00086d6820f 0x1231cc0010c71 0x431d40058002))) (q (q (w 0x207e000881e8c77 0x1902323c0010c8d 0x432246418002 0x20ae000899a8c8b) (w 0x1a5234dc0010d35 0x432146958002 0x1a4600086908c87 0x25ba107c001041d)) (q (w 0x458648338002 0x60008b52906b 0x19b2447c3f91065 0x11b43d245af8b5e) (w 0x119c465466d88c2 0x23224a2c7b11173 0x251431787af08ce 0x99c208856911e2)))) (q (q (q (w 0x1a7c41986e90e62 0x13a4413858707b2 0x104612181b90a62 0x158434d879d09cd) (w 0x90c29882690b0e 0x1cc0f3820889cf 0x1afc208832c8dd3 0x1aac353890112ae)) (q (w 0x185447f818f0d4a 0x184c2f1886711f2 0x1e1a208c3030986 0x2c040f487a900fe) (w 0xadc00782b904e2 0x22c423387a28d4f 0x19b409d80630d57 0x5d40b989d30186))) (q (q (w 0x1c3c33f894b1202 0xf84274871b0e22 0x23fc2b483ff07ba 0x184c2f188670c2a) (w 0x23c445840c38986 0x1e7444f4175925e 0x11b4233817487ff 0x22f431788ba82eb)) (q (w 0x23c433687a292a7 0x24041ff892f02ea 0x159436b88270e1e 0x80c35382730186) (w 0x219c47f818f0416 0x3c15c81b90b46 0x1a8434d8263056e 0x83c33886910e62)))))) (q (q (q (q (q (w 0x178c30a85310486 0x87c18184c30c26 0xae4208829d038a 0x130c30985a30b5e) (w 0x101c4ac40c38606 0x11b445d4175925e 0x18bc3d8421f8f5e 0x1a864a9846d07ff)) (q (w 0xae447c8175043e 0x30c181818f0986 0x1a9e1c086f282eb 0x1ec423988ad128a) (w 0x1a9c46447318882 0x1ebc23984671156 0x256422087310c5e 0x252c35e89010572))) (q (q (w 0x23e447f832d0d7e 0xd1a353c6130b46 0x101c51380250d8a 0x15844ac88270882) (w 0x185429888ff0d4e 0x168c15c81b910ce 0x255c35f894b0c26 0x30c0ba832d0d82)) (q (w 0x63c15c8411053a 0x130c30985a30b5e 0x1ac438540258606 0x191a0bac0030187) (w 0x34c0b881730086 0x5ca069c0df029e 0x10e09d81710086 0xc06a80df8002)))) (q (q (q (w 0x1a7433a870901a6 0x13a441383d9073e 0x1af433e853109ca 0x3a001c6c112ae) (w 0x19144154411856e 0x2fc06081708cfb 0x5c61f081728183 0x12740a780d3073e)) (q (w 0x19d406f40d38a62 0x4ec0b840df873e 0x1294384866b0d3a 0xd6c292414f8a62) (w 0x5c647889d311ba 0x13a441383d901bd 0x1c04480867f0e1e 0x37e06a80e10a62))) (q (q (w 0x119c45581711191 0x1cca0b8c7af08e6 0xf741b185690c82 0x25121ecc8f113a6) (w 0x90c47f83d90c5e 0x6e406f80e301aa 0x20ca1ecc4c30c2a 0x13a441386e704ce)) (q (w 0x5c44c283fe87c3 0x184c2f181b901be 0x18542ac818f10ce 0xc0c26188f911fe) (w 0x99c04f8172893b 0x19bc34a867f0276 0xf84320871b0cae 0x274c22a83dd008e))))) (q (q (q (q (w 0x23fc0b883d9093a 0x90c47c85310ab2 0x37c07180d501c2 0x219c30985e30372) (w 0xc0c261818f0c2a 0x19cc0218644813f 0x9a438d882b0cfe 0x354071809f09ce)) (q (w 0x219c298818f01c2 0x90c0dc86130bc6 0x10e26183030c2a 0x1aaa04fc11308a9) (w 0x8c4df40df8cda 0x37c04f8641003a 0x19fc48080c1125e 0x13a434a871b0e1e))) (q (q (w 0x63c2c3858504d2 0x184c2f1853111fe 0xc0c30a82430372 0x1a840b8413b8986) (w 0x209c069814e82e7 0x19fc38780c109ca 0x4ec0b987011202 0x1044001832d0086)) (q (w 0x23fc0c782b90372 0x219c47c86150ab2 0xc0c26186130bc6 0x7a44ae4003804a) (w 0x10e15c87a4804b 0x9446184670f51 0x174c2ea86150ab2 0xc0c26180030572)))) (q (q (q (w 0x30623988a68007 0xc20840d38f52 0x1acc1108ab48007 0x173c2ed84910bf6) (w 0xfe420387af07fe 0x6e426184e9104e 0xa1c14e413b8f56 0x82c34d8001038a)) (q (w 0x20443f86f306d2 0x11943b784e90f4a 0x1ebc132826904e2 0x174424b848f07fe) (w 0x4ec3d0846b0f46 0x1d9448286510986 0x1dac4ab8767136e 0x6e4208832d04c6))) (q (q (w 0x1db436182b90f56 0x4ee0c783030006 0x83412080bd1549 0x1a8c03782730e8e) (w 0x10241cf876f0cea 0x88423587a107f2 0x12442fd87a30b16 0x173c2ed89d1092e)) (q (w 0x53e3d581b90986 0x9c43d080810edd 0x53c1ff87af080e 0x80c01584e9104e) (w 0x4ec3d481e90412 0x104427282b70cfe 0x1b0c19682630572 0x1dac4ab83030eda))))))) (q (q (q (q (q (q (w 0x63c0018765120a 0x6b44be413b8986 0x126420487d10f16 0x53e45e8705115a) (w 0x5c445d841f1191 0x20cc160831c82e3 0x24bc148848f055e 0x9a41fe88a90dc2)) (q (w 0x119c0b8840704ca 0x6e40a7862f0aee 0x7a4306847308da 0x98c10481e303ce) (w 0x1d9c4db820b03a6 0x209c0b482b909ca 0x130c3b5895709d2 0xcb413184110276))) (q (q (w 0xc0c001876d0d86 0x10243c5414f831e 0x101c3c44171915a 0x5c4317880b0f82) (w 0x13a4239814f00fe 0x4ec261876b12ae 0x1db4361832d0822 0x53e0c783030006)) (q (w 0x82405c83f507d9 0x1e042cf807f035a 0x14fc2c584091176 0x125c2fd87c51142) (w 0x53c2e785db13a2 0x139427483f708e6 0x255c19682630822 0x130c3b289050ed6)))) (q (q (q (w 0x1b0c09d846d02d2 0x63c18180030eda 0x4ee2be859e8007 0x2ae42e181e30561) (w 0x8a42cf414f8c16 0x19bc5564173846a 0x83632286411056 0x78634a868703c1)) (q (w 0x1652114c40704b5 0x12ec44f4241880e 0x12cc2478ace84cf 0x34009874884e7) (w 0xe7a160c8d3002e 0x12a45ab43d98c8e 0xd741c643dd895a 0x65c56343e187f2))) (q (q (w 0x824015820287db 0x37406b87c487ff 0x8ec11c8166893b 0x14960df8a1c89cf) (w 0x19722bbc1d90a05 0x2fc072457d8c76 0x12e42598a2681cb 0x161e2ea88668b0b)) (q (w 0xabc0b2c1e302c9 0x5943b145fb8566 0x1bbc31341658566 0x19761a083d88caf) (w 0x1152335c49715d9 0x19be2ea84cd021a 0xe9c27d81b309f9 0xde20d9c53b0a6e))))) (q (q (q (q (w 0xd64281404f809e 0x1a762ed890e874f 0x20ca350c94b0875 0xd841c646a38a86) (w 0x1aae01a83588d4f 0x1ac627e8b4109f5 0x3a360c0f10259 0x14dc0a346c580be)) (q (w 0x1c620a3c85d0a76 0x39c568453786c2 0x5dc31089628a77 0x284059812d02ae) (w 0x1c264cb845e82af 0x14de48089930a6d 0x6ca385c55f1065 0x51c42141b388e6))) (q (q (w 0x6ca0a3c2bd0572 0x51c43a41b388da 0x1a220a3c1b30f5a 0x1a720d9cb490c8a) (w 0x16dc3fb468985fa 0x1d9c4db838511e2 0x1c662e984bb0f26 0x1cc6261818b1025)) (q (w 0x1cce20384bb09c1 0x1eb62e989bb0aa9 0x1d9c2db83850fed 0x156c2e985550f5a) (w 0x28c412047c186c2 0x14e029837a9017 0x183a421c2210a89 0x1ca242ec4bf0aca)))) (q (q (q (w 0xbfc55946438c86 0x21d603583948e53 0x234e084810f0c8d 0x27d2487c5db0aa9) (w 0x9944154945893e 0x25b606787ba92b3 0x25be18082ff1055 0x18da4beca551301)) (q (w 0x77c28b4997883e 0x16c4288499b8566 0x27462ad85551343 0x582360c07b0d81) (w 0x92428849f5891a 0xb41ac4a03848a 0x281e03d812c940b 0x203a2e4c5c908bd))) (q (q (w 0x163c4714a1d8ab6 0x1f6c4a48862945f 0x176c4cb839e94ab 0x1f8a533c4c50992) (w 0xd741ec4a93948a 0x2b9c3e94aa5868a 0x27445438afe955b 0x2ae60f88522956b)) (q (w 0x2ac62ec8ab1055d 0xe7a182c5e30609 0xb0c3094ac78bc2 0x124c51342c38bc6) (w 0x17c4374ad78942 0x10ec1de860095f3 0x2c363208ad70302 0x2a961a083631549)))))) (q (q (q (q (q (w 0x2ca60bf83f50c4d 0xe7c22b81130001 0x35420f8341154a 0x6ae0d587b49683) (w 0x21fc1cf83bd0b2d 0x132c08a84568b2f 0x141cf865f07b6 0x38c0dc841f0002)) (q (w 0x6f454a400581aa 0x23bc14489c51476 0x86a08ac14710c2 0x51c3a7421b828e) (w 0x1d3e0a389ac8cbf 0xbba2cec1470b39 0x51c51442ef828e 0x273e0a389ce935b))) (q (q (w 0x17c24ecc14713b1 0x51c37745f1828e 0x27560a389d48ddf 0x2a52514c1471531) (w 0x51c3b14a95828e 0x360a3800c8ec7 0x5a009c1470025 0x51c11b4017828e)) (q (w 0x17ee0a385fa846f 0x195a0a7c147029d 0x51c2924657828e 0x51e0a381648a4b) (w 0x5960dc80bf0af9 0x1f4a54cc6c50f4d 0x3925a9c7b5148a 0x1b925acc1b90226)))) (q (q (q (w 0x153427e4b6381d2 0x15342814b6d839a 0xc640a34b71839a 0x2b44585817e96e7) (w 0x2c2e5b583191292 0x82a5bcc3bd0b1d 0x68c5854b7b839a 0xc6e18d821a9617)) (q (w 0x2df63c880dd0fb5 0xe2550caa11691 0xb7c3004b49811e 0x2e0603f877e96ff) (w 0x215a5c1c0810739 0x140a5c2c7a701ba 0xd8c22b4b878a92 0x7040de82a49713))) (q (q (w 0x1ebc06e885e9717 0x1e3c0708798971b 0x6ac3e446678cce 0x6a43b841ab835e) (w 0x6b43b94b8f8346 0x283a5c7cb8f0f6a 0x7445994b9183a2 0x2e560e48a949727)) (q (w 0x2b820a3c6ef028d 0xa2417889170dde 0x26b44ad49178ffa 0x2c24adc3170dde) (w 0x2d2c3ba4b97814a 0x3c43a44b9986b6 0x9f410d4b9b81ce 0x68c3ee4b9d84ee))))) (q (q (q (q (w 0x15e41d58148973f 0x11025d0cb5d0293 0x44c5c44ba38002 0xc54187821a9713) (w 0x5925d2c655061f 0x10343bd416581c6 0x2e9e0c181ad09d2 0x7b25d4c1c9141d)) (q (w 0x8da5d5c79b0512 0x3ec3a34237827e 0x11fa5d6c78f01d6 0xa244b8447f8bba) (w 0x2ec60f38704975f 0x2ece2a882f70c15 0x1f4a5dac291126d 0xa2449b4bb78932))) (q (q (w 0x234c1ea839e9773 0x36c274889b104e 0x46619884bb0232 0xf5643c89890f7d) (w 0x3ac07d89710dc9 0x78c18a82b29137 0x2ef65c889d51777 0x2efe4ea830f1315)) (q (w 0x822168c2d10435 0x2bfc42c4bc1973a 0x19761a2865c9787 0x2b864d6830f15c1) (w 0x2efe4af8a3b177d 0x191a5e2c289102a 0x1ec25e3c0d101b6 0x1e441448795177e)))) (q (q (q (w 0x2f2619789fe977f 0x2e425e5c30f0565 0x206446f8bcd93aa 0x2f462d88980979f) (w 0x920f5c1eb040d 0x4b25e9cb4b0d92 0x6ae06780e10356 0x24dc1cc828f1781)) (q (w 0x86a5e0c1e91696 0x2dc44fbc30f13ee 0x266e17e899a97ab 0x2e1e0de8b871051) (w 0x2b5a5ebc5630b21 0x2f6606a80e30c82 0x86a5edc4410876 0x1d5c22841f783ee))) (q (q (w 0x70449b88188eaf 0x1d5e1b0875697bb 0x23725c3cb871049 0xed41c64bdf9696) (w 0x2f861698b90876b 0x77c0f4851111b5 0x264c15885330a62 0x6f44e287f88a67)) (q (w 0x215c3a787e897c7 0x2b825f2cbe308e2 0x2b8614482a31476 0x7245f3c30f11ed) (w 0x2fa654889ad0552 0x2e6403286330ef9 0x1b425f5c85908de 0x234c32e839114ce)))))))) (q (q (q (q (q (q (q (w 0x2fac08dc10f0236 0x1324262841f06c2 0x216406d80d1109a 0x2fbe237885097db) (w 0x24dc15881df17da 0x12ec2668be50f32 0x2f8c25881a717d2 0x2da42914bf1819e)) (q (w 0x18cc364852096d3 0x14343084bf38a46 0x1be44f686d90ed6 0x21642ea8beb100e) (w 0x2fcc3ba811b0a1b 0x107c54882b305fa 0x1324262860d0962 0x36c068884d0bb6))) (q (q (w 0x2fb208dc46f10a2 0x214408d81df03d2 0x2fc414285c708de 0x2f8c0d38be90f32) (w 0x12c425d84cd17ca 0x1eec3ed411b819e 0x46c3dd866697db 0x12ec2668be517da)) (q (w 0x3643e4411b819e 0x215c3f487a715c2 0x33c5f18be50236 0x218208dc4cd0976) (w 0x69c5f48be58c62 0x26243f741a797c6 0x2f1446b4be98fb6 0x2fa40d38857178b)))) (q (q (q (w 0x2fa6067874e834f 0x2efa5f6c4710ccd 0x2fa43da847101b2 0x2efe0678be317da) (w 0x2efc42b8bc50fd1 0x12ec266811b034e 0x218a08dc4b1019e 0x23620d3c7bb0c5a)) (q (w 0x78c15683170cb6 0xa2457082a3135a 0x140c19a803895c3 0x16565188594977f) (w 0x1de4138840d1609 0x15e45ae83ab1242 0x217c4a3898b03d2 0x170c313862b0ab2))) (q (q (w 0x674430849714aa 0x2c2c18c87990c52 0x218c42b84bd0fb6 0x2f8c22781a715c2) (w 0x2a40a449218962 0x7a42e182910c4e 0x262c10a8ad10c56 0x2dcc4bc82b3055e)) (q (w 0x215c25e87db0632 0x25b443186670c5a 0x2f8c258811b1242 0xb5c356411b819e) (w 0x12142b38711017e 0x107c5a78ac515e6 0xda424b85db0baa 0x292446b4ae1818e))))) (q (q (q (q (w 0x1dd42284b0b8fa2 0x2fac0878644978b 0x8740ef81e91056 0xc0417f85fb0566) (w 0x11425f4c84d05fa 0x2cc43b389b71732 0x34406d846f17d2 0x2f8c20f84710f32)) (q (w 0x25b42ea811b019e 0x1e625f4c96d17ca 0x1dd4570819d08e6 0x2d2c063884d10b2) (w 0x270a570c0c706b6 0x1de402c819f1732 0x21440d18ad1025a 0x74011882097e3))) (q (q (w 0x1b4c3898b59137a 0x2fc43ed818f09b2 0x45c2398851080e 0x1b2200ec14d019e) (w 0x24dc24082b304ba 0x11425f9c1e91696 0x27b44ab88fb0232 0x2ad208cc5d5083e)) (q (w 0x216408c876b0e4e 0x217c00e879917e6 0x215c57088610c5e 0x1754306811b17d2) (w 0x11cc5cc401d92da 0x215c24c81970ca6 0x743de866717da 0x69a00ec41f12da)))) (q (q (q (w 0x2e6422941a7819e 0x2b86335870f1202 0x21445688a1117e1 0x1c4401186a09423) (w 0x125c570866b16b2 0x18a44304ae1883e 0x28443ed8ae116b3 0x218c067811708e6)) (q (w 0x28460d38857029a 0x114c42c835b12a9 0x175c42c84f704ae 0x240424b841f15e6) (w 0x218408e8ac50e1e 0x28443cc819d0c52 0x25b443181a710ae 0x7aa08ec11b003a))) (q (q (w 0x7342b88379009e 0x23c442c84491696 0x1c3c42881471202 0x12640cb84e508e6) (w 0x1ef4333862d10ae 0x744b68863023a 0x2f8c20f844f0236 0x1834514401d819e)) (q (w 0x4764b6884a8237 0x69e0a6891710f5 0x2a5a00ec01d0239 0x26b45d4411d821a) (w 0x2b320f5c315061e 0x245e20f8a490932 0x1bfe2ed82e30dfd 0x25b60ce849704cd)))))) (q (q (q (q (q (w 0xc743dc833d1425 0x28a40f580eb01f6 0x2a0c15881bf03ce 0x7ae144860d11ee) (w 0x26b43868b95141d 0x2a0c15881bf03ce 0x7ac3dd80eb01f6 0x11c416041eb8512)) (q (w 0xebc1d183a9122e 0xc7607b80e90032 0x156c34e89df0a2d 0xd8431987cf0f73) (w 0x25b43e4846f0f86 0x107c37f878f0f96 0x197422049df8baa 0x1c844a581091423))) (q (q (w 0x43c26284c90a2e 0x288c137855b1427 0x18cc45688eb06c2 0x237c48b88d708de) (w 0x107c3e887b11132 0xc745e689df0baa 0x77c0df81e71452 0x23dc54182b105fa)) (q (w 0xa2400e860d1772 0x2754062426f83d6 0x90c107431d8546 0x4f42d886710a22) (w 0xcb40a885fd1536 0x1b0c33d89930eba 0x175c37a86eb131e 0x644251891302d2)))) (q (q (q (w 0x1f4c47789f311c2 0x87417e841f0f66 0x83e24b8af2827b 0x82c121c39b08e9) (w 0x4f4338c62d0a06 0x113c21b80bd01d2 0xcf419b8500827b 0x1d4415881e7037e)) (q (w 0x86c1158239027a 0xb4c14f82c913aa 0x6fc18e81df1772 0xa2447b8a830562) (w 0x740f5826f1722 0xa8c08d81a6827b 0xa2444d828917c6 0x2cec437411b827a))) (q (q (w 0x21a4239846f0f36 0x145416283610fba 0x1d742fe85b10bb6 0x252c4c789930e22) (w 0x21e425189130dd6 0x175c20f82d313aa 0x2ee43df88711722 0xac40df81df1506)) (q (w 0x7409e811b0512 0x12ec24b872a8237 0x18b442b413d90ae 0x215c24b8b58834f) (w 0x9be2eb86490c5a 0x214214fc1a316d5 0x176c09e846f0a1a 0x27b412b413d883e))))) (q (q (q (q (w 0x215c25d8aff0ed6 0x2184317885f0c62 0xa1400e8859027a 0xacc17e811b0562) (w 0x13e0278208827b 0xfbc10d827d1782 0x12044aa825d0d92 0xac414785c70566)) (q (w 0x13244a58a10858b 0x1a743e08765098a 0x18cc237885f10a2 0x1e644b6810910ae) (w 0x7420f803b053e 0x175415982fd109a 0x1834162813d10b2 0x176c227811b0ff2))) (q (q (w 0x1f0453387648077 0x1e6442f88d30d3a 0x31c42b84710c66 0x72c3ef88510eea) (w 0xc3c01d874b0036 0xbf41588291109a 0x4f442c85d50566 0x46c3fc860d058a)) (q (w 0x2f1201dc5db089e 0x1d9c3cc89b708e6 0x1f6c1c584cd023a 0xb142ea841f0076) (w 0x113c08d87f90c1a 0xfdc5c187788077 0xcfc1ad84e90cd2 0x1e642208451033a)))) (q (q (q (w 0x11cc4a589b712ae 0x21443b287670ed6 0x107c25d834315fe 0x18c442b413d8baa) (w 0xbf4317885f027a 0x31c2388856863b 0x81a1a1c4730eea 0xe2a019c0290066)) (q (w 0xd0c082450d8b82 0xc74430803b0066 0x10dc30682c510b2 0xa443fc801d089e) (w 0xce159811b0562 0x1f6c13784bd034d 0x125c492403b90b2 0x215c25e818f072e))) (q (q (w 0x1e64239877508e2 0x21642eb803b021a 0xee3ed8863083e 0xec0d3c61f0901) (w 0xacc0198863128e 0xce08d801d0562 0x1dd45f580c710ad 0x9be0f481df083e)) (q (w 0x215c0ce84bb041d 0x9bc239846f0f32 0x7a442c85d7083e 0x1e6450987c0841f) (w 0x18cc238885f0efa 0x21443ba80c710ae 0x77c426801d083e 0x176c0f488590bae))))))) (q (q (q (q (q (q (w 0x1c42137c11b041e 0x2b1418082ff0d5a 0x43c25d896d092e 0x1e6442b819d0212) (w 0x83c137847308de 0x213400e841f0bb6 0x874419420f8236 0xc0417f84950bf6)) (q (w 0x4f4579827305fa 0x1e6442b819d0976 0x1944b083670c62 0x1fe4426841f0e76) (w 0x1df442f88590bae 0x77c10788610c5e 0x46c01981e9003a 0x18c4379885684df))) (q (q (w 0x1dd428b872713da 0x1df442c85d703be 0x191218ec1e90c5e 0x8743a5896f0036) (w 0xbf415785fb0522 0x215c084810f027a 0xc74239846f0f32 0x2184317885f04de)) (q (w 0x1fe4426801d041e 0xcc0f4885903ce 0x13cc4ed413d8236 0x1bac4c985150b62) (w 0x18a44308497087e 0x1dd431681cd10ae 0x83e42c85d7083e 0x1f40d28b5d0165)))) (q (q (q (w 0x4143bc8627012e 0x103418c85c30522 0x2954258892107ee 0x2cec27284eb0fb6) (w 0x125c21f894b0e22 0x18ac0ce886110be 0x11bc3cc88570c52 0x218c0a3820f08e6)) (q (w 0xcc0ef81e9027a 0x1fe400e841f086e 0x2f9442b40338236 0x107c48b86ff020b) (w 0x218c4a3803a827b 0xec0ef820e8077 0x4f443187f9028e 0x16c4501832c8077))) (q (q (w 0x180411388330b16 0x13ac3db8a9b0bfa 0x1c443ae815311e6 0x1b0c33d89011326) (w 0x1bd4375894b131e 0x217c139843f0f3e 0x18ac0c8849910c2 0x11bc3cc88570c52)) (q (w 0x21642eb803b08e6 0x4f4431884d083e 0x7408d80330f7a 0x12f44a387da8077) (w 0x244c4a5871107da 0x18b4314885710c2 0x4f4431803b03d2 0x7420f80330f7a))))) (q (q (q (q (w 0x7a4162401d8236 0x46c00e884a8067 0x23ac5de87ec803b 0x18bc3198b0a8077) (w 0x1da453f89810076 0x1454393872512ae 0x2f3c0ef81bf06c2 0x23dc54182b105fa)) (q (w 0xa242d281eb1772 0xee2d085a30b9a 0x6ec3ac87ff0679 0x18c4304847509fa) (w 0x22b408dc1d11722 0x10dc2e6844f0076 0x1c3c25d8aba8077 0x2e444ea8b0b11ae))) (q (q (w 0x2a0c15882fd037e 0xec23781eb11ee 0x16842d185cd0512 0x2e444ea88788077) (w 0xec54182b1037e 0x19c201dc5cd0512 0x8ac11c820b0252 0x27544d682fb11de)) (q (w 0x1eec0e88b910592 0x23dc54182b1037e 0x113c21b803b0512 0x1fd442c403b8b9a) (w 0x79209ec5550c1e 0xc3c2e381bb839a 0x77c3ed82b10566 0x1df43cc8511021a)))) (q (q (q (w 0x2e645a5847310b2 0xe1422888fb06b6 0x12ec09e8767136e 0x18c4314885710c6) (w 0x1fe4430862f10be 0x168c2d285cd0076 0x7620f801d0b42 0x2d9201dc56f0a41)) (q (w 0x63c57941eb833e 0x1bc4f8420f897a 0xf7c1ae841c84df 0xd0e0f2821a863b) (w 0xd0a1c2c3c706b1 0x9344ea889114e6 0x27221a1c2070416 0x207427e43c796aa))) (q (q (w 0x3cc4d682a887bf 0x10764a687328553 0x233c46e84990e65 0xd0a2b7c8e10f96) (w 0xd621a1c1d11322 0x26e44c045c193de 0xd440e4671900e 0x1c12356c4ff09fa)) (q (w 0x2bca37fc0fb01d6 0x1504351473b8316 0x1efc4b986e48d47 0x1cea3a8c499168e) (w 0x18bc42f473b897a 0x1e7e1ac89ce8eb3 0x12041f78b9d009d 0x7a449b8b4b051e)))))) (q (q (q (q (q (w 0x263c3ae8b7e809f 0x7fe2e881ff0946 0x13e2240c26517ad 0x13e62ea84c906ce) (w 0x132448286a315c5 0x1f0437c830105fe 0x19c62ed88070ce2 0x723ddc33f15dd)) (q (w 0xe6c21947df8572 0x192219cb71039a 0xfec2c08bdb007e 0x17f421c838d0722) (w 0xd8416f85d115c6 0xa4c37c89051296 0x19620f88070dfa 0x189a40ec1850cf1))) (q (q (w 0x812448c17f16ba 0x27da102c1cd13d2 0x2da213bc27704fa 0x19c244dc4f703d2) (w 0x19c63d487c1098a 0x14fc220870315c5 0x174427f84fd067e 0x1e5401986708e07)) (q (w 0xae42ed844f0f5e 0x19c600e85d1083e 0x7433882b90371 0x19c415c89328ce3) (w 0x1b643904671803a 0x11427e851709e6 0x33c0b2829709ce 0xbf426046d98ba2)))) (q (q (q (w 0x171c27982af0fee 0x27dc0e686d90e06 0x1f0426687911522 0xcc3d4855b06c2) (w 0xae43d787950f1e 0xeb42ea841f089e 0xc3c2fd44c18bb6 0x1306260801c8db3)) (q (w 0x19c426087df1265 0x19c615c87b28983 0x13bc27684710982 0x18cc31684db09e2) (w 0xae43d844c1803a 0x74260847109db 0x13be2d484848983 0x12ec0fe89cd11f5))) (q (q (w 0xcc47044f1892e 0x17542eb882d0e07 0x59435447df889e 0xc0fe80470eb6) (w 0xb7c2e8841f018e 0x77c34646a9892e 0x13c635484f08d1b 0x7a449b81a70565)) (q (w 0x1aa625e8aec834f 0x13c2490c90516fd 0xce2278c2df0ba2 0x38448b492580aa) (w 0x240c47d496d8ba2 0x19043ce858507c2 0x125406a80e30002 0x25ce15c87a687c3))))) (q (q (q (q (w 0xa7c11b86c10e91 0x12c426687e9035e 0xe2c0d54237902a 0x1d5c4f680590ed6) (w 0x123421c823708a2 0x6ae0678361083e 0x12c419f8a9117a9 0x240423e84510876)) (q (w 0x1d543ad87e9035e 0x205420f81fd0dda 0x2e6c13b86e88ddb 0x133411b87e9035e) (w 0x17ea11bc8150962 0x184c19f82fd16e2 0x27b44a5876b0882 0x6ac11b84510df2))) (q (q (w 0xd843e486ed091a 0x174420f8931075a 0x6ae2ed881505be 0x4743f484330db1) (w 0x233c0d584750f4e 0x10dc31a88d90066 0x6ae40a841f089e 0x252436082910e91)) (q (w 0x14520d7c7e9035e 0x1c942d88391007e 0x44c37e80650526 0x1961b0841f1712) (w 0xfec22889030719 0x194323839f0996 0x107c25084930872 0x8de07180d506c2)))) (q (q (q (w 0x1be41c684030009 0xb7c32680650da2 0x16263823706c2 0x140c37c853f1241) (w 0x131c002833f1682 0x1611b85d10996 0x241432687bb16fd 0x8dc00284510df2)) (q (w 0x107c07087c9035e 0x222400e82df0ba2 0x51c0e687ff022e 0x7fa002c361102a) (w 0x25243e485c71346 0x7343ff87e9035e 0x269a032c815028e 0x6be2a984e70256))) (q (q (w 0xcfc158868d0881 0x13f428185c709e6 0x120c095815c83ff 0x8e40d784af134e) (w 0x2e6c0ff83350aa6 0x14032881d0f92 0x10dc49887ff06c2 0x235400e85d1083e)) (q (w 0x25cc40a8147039a 0x6ac31581a7119e 0x233a002c4c1003a 0x17542eb88d9034e) (w 0x2af2002c4c1000a 0x80c5aa84f303be 0x15340e6833f09fa 0x2c72032c27d16e2))))))))) (q (q (q (q (q (q (q (q (w 0x19436c87f10cb6 0x22bc02788e106c2 0x107c2278635105a 0x68c3604065892e) (w 0x2c643a087cb02bb 0x229c4a484070522 0x113c1be8bdf0fd6 0xf2403d89a68357)) (q (w 0xa4427f84fd066e 0x2dfa0d7c7ff0b8e 0x13cc29f85150e3e 0xf1c19f84ff0a06) (w 0x1fb43f1840706c2 0x125c16f85d10356 0x26740a381cd0ffe 0x10fc011820c83ff))) (q (q (w 0x19fc4a58b55065a 0x44c2ee85df0d86 0x121438d87110222 0x63c335820f15f6) (w 0x77c17e81ff097a 0x6bc15882af1292 0x51c0d3821d039a 0x11cc032862b133a)) (q (w 0x125c16f85d1083e 0xae427884c10372 0x1d1a032c01d000a 0x171c14884ff069e) (w 0x73418c894912f2 0x2c320ffc795028e 0x24145aa843f0046 0x44408983671296)))) (q (q (q (w 0x19ac10783970e22 0x7fc4da8791097a 0x1ecc1bf81a70f52 0x10dc278806508ea) (w 0xb7c2e8841f089e 0x1415c81b9092e 0x6aa032c01d0982 0x255c3ff84730d52)) (q (w 0x69c3ae81cd0f52 0x17f45ee862b028e 0x1942d485d70fbe 0x174400284970572) (w 0x1d5a002c01d05be 0x73419f820b00b2 0x1962eb827d16e2 0x6ae41382db0dad))) (q (q (w 0x18540c78003060a 0x1b6417e87ef0b0e 0x1c3c3b580650bf6 0x12ec4e9890113da) (w 0x20a446b863511de 0x1961b085d71132 0x12f426c85370e1d 0xac44a481df0fde)) (q (w 0x51c20381cd035e 0x175c032862b146e 0x11cc456882911ae 0x7fe0d3803280cb) (w 0x107c227806511be 0x1441484c1003a 0x16002801d09da 0x21ba032c6a10ec9))))) (q (q (q (q (w 0xaca106c00508e2 0x27b40ef876b0d12 0x83e2ea88071446 0xe445a680610651) (w 0x264c149875d0a1e 0x110437586f1131e 0x1314084810f0cba 0x1f041b0820f0992)) (q (w 0x21c42ad846f10d2 0x174420f844f0066 0x18cc43b87fd10ca 0x176c2ea801d01ba) (w 0x143cd862d10f6 0x24a4002820d10de 0x190c2a24109800a 0x23e416c8249041b))) (q (q (w 0x17f42fc8b5b0f26 0x27b448289970ed6 0x125c2e888fb0df2 0x2c5a107c4bb0bb6) (w 0x1bcc43489010812 0x2b44023877b08e6 0x1e6c25d80cf02ca 0xd841e9423782d2)) (q (w 0x125c2e88237088a 0x5ac48d42378f36 0x1c641e942779582 0x5ac27243298f36) (w 0x252c48a871111f2 0x1914071843f0dd6 0xb9419485671056 0x444089827705b2)))) (q (q (q (w 0xcc43882370fba 0x742e8841f089e 0x12ec24b87fd10ca 0x21ec00e820f10f6) (w 0xfdc13e859e82d7 0x1e4c27086d90ab2 0x43448a87110fba 0x1924375894b0a7e)) (q (w 0x5ac06e843f079a 0x21ec2bf85db0976 0x742e8841f0c6a 0x21e424b87fd09b6) (w 0x6ba0b5c109000a 0x25e414886e50396 0x51c31583191292 0xa6447841af8ffa))) (q (q (w 0x12f41e9820f880e 0x69c43881af0fba 0x21dc43c8497083e 0x5ac084879b0c56) (w 0x90c5b341af800a 0xa4437281cb09fe 0xc644a489790b8e 0x136c2278437028e)) (q (w 0x45c0b5862b0ffa 0x252c3888b3b0fba 0x174420f80dd087e 0x42443c8497003a) (w 0x2e02084c005035e 0xf320b5c12d08e6 0x107c2ed87930b02 0x245438884e1092e)))))) (q (q (q (q (q (w 0x107c21f86eb1296 0x16c41f141af892e 0x12ec3e0836111e2 0x12ec0d742378ab6) (w 0x66c20684ea835f 0x9de1fe89fe8487 0x27b4392876b1569 0x64c1d942998dfa)) (q (w 0x21ea194c0630932 0x17542eb8871034e 0x1382002c0050212 0x21e2084c43f129a) (w 0x128c3c743358572 0x6f40df820286fb 0x25541cc82088723 0x71414e439983d2))) (q (q (w 0xda41b383d88767 0xf6636a8820878f 0x16c40ef8a851301 0x264c48a87f70a2e) (w 0x8021f1c55b06c2 0x1fc5e581cd04f6 0xd8414c84508867 0x53c2df81ba8907)) (q (w 0x245455a414f8c16 0x26ec57f44af9326 0x9d410d44c186c2 0x101c13b44c784f6) (w 0x9de09384e9003e 0xf841ca80410719 0xe5614d80028083 0x1e1403f827b16f5)))) (q (q (q (w 0xf8c2ad8739166a 0xcc36c88a5119e 0x175440a844f08e6 0x744b983e191b2) (w 0x18bc46a85f31252 0x18a446c84cd0fd2 0x233a1f1c0050c62 0x229418184c10066)) (q (w 0x113c1f084730fd2 0x23642ea8815083e 0x17cc494801d12e6 0x18c4314862f11aa) (w 0xd621f0c3e3000a 0xbdc281814f095a 0x1f4c0e6855102ba 0x1b6445784071632))) (q (q (w 0x196c21b87b308e6 0x17cc51c893d089e 0xae425d8629105a 0xf8425d893d003a) (w 0xe4a1f1c0050be6 0x1e2402c83610812 0x2b4409688ab11ba 0x1fb40d184730066)) (q (w 0x113c3d788250f9e 0x139e0cf86688983 0x2b445ee80330f0d 0x1dac37e8725156a) (w 0x1e5401944ed93da 0x13c414c87a889e3 0x14314844f09da 0x17541f188fb019e))))) (q (q (q (q (w 0x1fc0d6812c8533 0xa643c887b50ee6 0x23ec37e82930982 0x7407085d507c6) (w 0x18a431783e1019e 0xc26084e7000a 0x1431786290536 0x7407080cf07c2)) (q (w 0x240438786fd0526 0xa662ea83e311f6 0x101c39984390081 0x1e6c43b847310d2) (w 0x2404149870f0532 0x1431788fb0dfa 0x17540dc83e307c2 0x1b5c28d4041803a))) (q (q (w 0xc34182882705b6 0x13040c780030606 0xa4c392870f0ed6 0x114437e890113da) (w 0xcc46e847314de 0x107c22787af104a 0x139a14cc5d50372 0x114448084ed0e1e)) (q (w 0x113c0b48165008e 0x10e606785d5083e 0x1f5c11b80330fd5 0x13062ea844f0fc6) (w 0x10e620f843908e6 0x274421c84f10f51 0x1bf44f687250ed6 0x594023804508a2)))) (q (q (q (w 0x107c2278299072a 0xf84002862f0c52 0x38406785d507c6 0x21a2020c041003a) (w 0xcc23988710906 0x1163fe879b10ee 0x18a420f844f0082 0x17541f180050c5e)) (q (w 0x5960e687fe8083 0xa3c37485f10ffd 0x1c744bc81e70562 0x1f3c14c80f101ce) (w 0x270a14cc96d0f5e 0x2f44df8273154a 0x1e1c3a08059033e 0x107c568829f025a))) (q (q (w 0xf8c1f0801d0ba2 0x113c5ee8033114e 0x68c00284730c52 0x5943a040bd82ba) (w 0x57420380bd01ce 0xcc36c87cb114e 0xf84314844f17ba 0x96a05ec00508e6)) (q (w 0x1034138829112ee 0x68c14f816b0dc2 0x594370416b82ba 0x1b640ae816b01ce) (w 0x156c24188090f86 0x17541f1841f017a 0x11cc00e83e112da 0x1a6c3308480817b))))))) (q (q (q (q (q (q (w 0x1ce4274887f07fa 0xb5424a88350e1e 0xc0c139889f05b6 0x174420f818f0006) (w 0xf8400285f3003a 0x13020b2c5d507c6 0x18a420f8473017a 0x139a05ec3e1000a)) (q (w 0x5ae20682710b2a 0x1d1c1ee813f02c5 0x82c05d81cb0826 0x204049827b04de) (w 0x156c0b5876f034a 0xcc36c87a905ee 0x1e543c7879113ca 0x18c42278437017a))) (q (q (w 0x6e41f180050c52 0x59400e83e112da 0x18bc314801d0532 0x6e41f183e1000a) (w 0x113c2ea80450082 0x143178629083e 0x15440a7404187c6 0x10cc54e870c808b)) (q (w 0x1b64073809304f6 0x1fc409686c10f1a 0x136402c8183033e 0xa4c387839309d2) (w 0xd8447886fd1202 0x2c643e9803311c2 0x1ecc23988af080e 0x10449e8a39105a)))) (q (q (q (w 0x17cc00e841f089e 0xf8c1f080050c52 0x2f62068a628083 0x53e00e82b90081) (w 0x24540198ab510e1 0x17543fe844f1326 0x203c2d884f882cb 0x2fcc438855b0aaa)) (q (w 0x123c24a873910ca 0x21dc0b286eb087e 0x10406e86290c5e 0xf8400e85d1083e) (w 0xf8c47d89ed0ed6 0x17cc0a7893d0baa 0x137c13b425b800a 0x1c3c331886504b6))) (q (q (w 0x10fc24784950882 0x18bc43b81650dd6 0xf8c0a785f3127a 0x10406e80050c52) (w 0xf8400e85d1083e 0x1b6417b804484b7 0x96c08687dd008b 0x594375843f091a)) (q (w 0x1ff406e86290ba2 0x21dc20f83290f7e 0x1042f9893d0c5e 0x1400e83e107c6) (w 0x11c44674005829e 0x53e2ea84828083 0x13a20b2c93f11e1 0xeca12dc58f1462))))) (q (q (q (q (w 0x1754257426f85a6 0x107c20e843e8533 0x215c11b885e8767 0x294a1eec5d510b2) (w 0xcf41f0c5c70b8a 0x104e239879a87c7 0x15440f28aab09f5 0xfcc4b189f7027e)) (q (w 0x4fe27b857507ea 0x15ec1bc825913f5 0x38424c83b283cb 0x4fc0f243f38ba2) (w 0xacc18a86c8827f 0x4fe09f81f1147a 0x10762e185e915d5 0x287c410881b1549))) (q (q (w 0x1bf44f682930ed6 0x245440d42938baa 0x1ccc3ea870f1682 0xa4c5c480010f3a) (w 0x17442ea841f01aa 0x772149c407063a 0x182c27f823b004e 0xf64246833f02ce)) (q (w 0xbbc20e82930766 0x16453881e50aea 0x13dc2e8841f025a 0x113c224813f0ab2) (w 0x8443648a3c804f 0x3c407381dd0dca 0x1f720eec4f70d5a 0x6e4227813f004e)))) (q (q (q (w 0xfcc3df81dd0ffa 0x53c43888310892 0x24f449384bb10d2 0x212c209841f10ee) (w 0x18bc2f9893b0f36 0x902013c437000a 0x1dec38a86fb0e7e 0x1efc01381ad174e)) (q (w 0x21c4224855907e6 0x212c2098869029e 0x1e6c3178877083e 0x249c25d80051062) (w 0x2d8a013c5f3127a 0x24343648a29147a 0x11243fe82891516 0x17cc493862f1276))) (q (q (w 0x21c411b83d2827f 0x21dc20f8027027e 0x1754493879b0c5e 0x3a013c5f3127a) (w 0xcbc32e413f8576 0x1409f802683bb 0xa4e2e18ab083cb 0x1d944a589cb0881)) (q (w 0x107c2df86030526 0x21c218ec4bb0baa 0x1dac2aa860f0fea 0x175425d88fb13da) (w 0xc3c4ea8a2087b3 0x10762d183d887e7 0xf5606780d907a9 0xbf43a98a3d10e1)))))) (q (q (q (q (q (w 0x2804372805511ee 0x192424c87bf13ae 0x79442583d50512 0x23ec4f6876b004e) (w 0x17cc49e84bb0baa 0x18bc43b841d124e 0x1562f9893d124e 0x2a0c47b83f30fb9)) (q (w 0x7944258055021a 0x1fda013c7fd004e 0x21cc01340558bae 0x20c429683d2804f) (w 0xcc3178877004e 0x79630687fd089e 0x794438852707a5 0x1e6c013862f10ee))) (q (q (w 0xe620f2c5f3127a 0x13dc2248bd304a6 0x21c4317813f08ea 0x45c26d844f086e) (w 0x1852129c1e50c1a 0x154436c4399926a 0x9bc28143d58ffa 0x62c3ee83d50c16)) (q (w 0x1c3c220833f04ee 0x176431e86511296 0x123424a848f0b6a 0xf6438086f91202) (w 0x219420f88fb0e56 0x3742e884bb0baa 0x18bc43b85291062 0x2ecc36c426f804e)))) (q (q (q (w 0x2b3c18e87dd091a 0x20c4137811f021a 0xca443b87bf0a52 0x174406e82530c5e) (w 0x7943fe8027083e 0x75c5f3411f8976 0xa2434589d5141e 0x1cec31f875084a7)) (q (w 0x1f744ea8a3d021a 0x1124129890d0d92 0x1ff420f88710512 0x18bc2ea860d03ca) (w 0x29ca0f2c11f1096 0xe6c27f85030c12 0x21a4129c1d10686 0x79429485271062))) (q (q (w 0x47c425862f10ee 0x249c2f9893d004e 0x158c419402790e6 0xd3c0ed84fe823f) (w 0x9be3068bf283cb 0x138213bc5730a41 0x24544e8431d8e22 0x4c37043299326)) (q (w 0x2e1a1eac017001a 0x2c0de81c30b82 0x149413b43d98be6 0x6d410d42778436) (w 0x22bc23788d8836b 0x10ce0c887c8883b 0x10e62f384a90c15 0x1ea2189c3130635))))) (q (q (q (q (w 0x2adc10d40418082 0x197a18dc5bf0bd2 0xc3c0da4481861e 0x1ea20dac60b0aa2) (w 0x120e2ac855b0892 0x2b4a254c411004d 0x1e62257cacf0b46 0x20bc15e84c192c2)) (q (w 0x287a26fc0270952 0xc3c0fb405d80ba 0x13b618c87da83ef 0x248a278c6c510ad) (w 0xc940aa44f98952 0x101c12082290e86 0x12ec1ee87f502ab 0x9b4296841f09b6))) (q (q (w 0x13e4278802710be 0x18bc26f84a9105e 0x12a62b981ce87bb 0x224226fc55d0e15) (w 0x2541e844f18632 0x153c1a584ad082a 0x32c24484348697 0xf461448a8a8197)) (q (w 0x207a20ac5d51035 0x173c5ad43338666 0x13e62e9869c8913 0x39228dc1b90af9) (w 0x173c4d840e58372 0x153e2e9885c8a4b 0x2dfa2b1c5cf15c5 0x2e2c3a745758b9e)))) (q (q (q (w 0x161e0c786d28afb 0x18da2e0c5cd16a9 0x175c29b45e78b9a 0x180e1988aa48a6f) (w 0x1a8a304c60d1755 0xcc41e346378a5e 0xca62e98328878f 0x28a226fc53109bd)) (q (w 0x1094139463d9716 0x190e2e989d084e7 0x8da324c5270f81 0x149c0a742378bae) (w 0x55e0d28156829f 0x165a083caa7020d 0x17d42fb432f865e 0x17d62ea88348b2f))) (q (q (w 0x1cea0c0c3330301 0x1b40ab45f7821a 0x55e17781b480db 0x165a0dac88b065d) (w 0x17340c0432f8a5e 0x18a453b870c8303 0x165e1448a0113ae 0x40c10d80c9036d)) (q (w 0x22bc2248473121a 0x13dc0eb8629083a 0xa8c4028a0f1592 0x6de2cb8289086e) (w 0x275220ec6291059 0x107414481b703aa 0x156440584ea836f 0x65c2248499080e)))))))) (q (q (q (q (q (q (w 0x1f4c46c852d04da 0x17cc31486311472 0x9c0db8b270b2e 0xaf43d941b787ba) (w 0x21244578473083b 0x75c0fb4597804e 0x83c4ea865b141e 0x2ab446c84991506)) (q (w 0x18bc476841d08e2 0x238441688490b2e 0x9c20f844f0c52 0x2b3a0dbc1b707ba) (w 0xaf4013441d883e 0x27e406483a88b2f 0x14e410d863f0bd2 0x28f44fd81bf13b2))) (q (q (w 0x192c48686c90af6 0xa2430684f70892 0x165c49945398c5e 0xf740db85390c7f) (w 0xa643878a488a73 0xc3c4f0815a8ca3 0x2d5c47b80710146 0x19541a58439175a)) (q (w 0x14fc1fb82f51312 0x29242c88b370f1e 0x5ac38787390ede 0x14a413684830532) (w 0x18343d087950f5e 0x1c631780270976 0x22ac3e185290ca1 0x34c038847315ce)))) (q (q (q (w 0x9c25d85970c5e 0x6dc1ee85390c7e 0x15642574071801e 0x12ec22481970932) (w 0x175420f88d50f9e 0x15644bb822881a7 0x56e14484bb0892 0x1ea43d7852b046d)) (q (w 0x126457a42998f4e 0x1f3c46e84bb032e 0xd2e2ea841f11aa 0xfce1578b1b07e5) (w 0x34e0138ae701a5 0xa240748a770e91 0x56c40a83d11452 0x11d4069852d04da))) (q (q (w 0xdfc306844f086e 0x34e01386c50c5e 0x56e296852b11b9 0xd2e0138ae70695) (w 0x1f2c3878b11122d 0x53c0208ae70ade 0x9c30685d5083e 0xa241f9434b8696)) (q (w 0x12ec26688150fd2 0xfcc4fe834a87e7 0x1b1431780d30532 0x1c4007841f0b2e) (w 0x22ba038c3dd036e 0x218a069c62908e6 0x9c06986290ce2 0x17a40dd821a81a7))))) (q (q (q (q (w 0x9a0dbc1570b7e 0x1fe402242998572 0x2c040868a1a8697 0x1ef21f9c4bb0baa) (w 0xfcc24c87db0696 0x21643be84af091a 0x674317885f04de 0x107c14c88570976)) (q (w 0xa6601386310baa 0xe621f9c62f04dd 0xe66257843f064a 0x156c1cc848d0089) (w 0x175420f83f30f52 0x18bc3d787950976 0x1bca1ccc02708e6 0x18541ad8767136e))) (q (q (w 0xfdc2c18081073a 0x139c26c833f0ede 0x17d4375870f0882 0x9cc56782db092a) (w 0x1e444da80030606 0x1e3c3d780050732 0x6e420f84730f56 0x9c4b684bb0ba2)) (q (w 0x12b41d343998c5e 0x8440db81cd0aa2 0xe76404815d0db2 0x39c04d80570dc1) (w 0x142409686c10d26 0x274c04f835b06d6 0x1b343b38769136e 0x20cc30a807f035a)))) (q (q (q (w 0x160c2c6877f0d3e 0x1c3c26c84e707fa 0x9cc56784950bea 0x63c18182db05aa) (w 0x141ce87e30006 0x22a43d087c31156 0x107c21b862f0732 0x174414c81b90baa)) (q (w 0x1304013896d0976 0x34c03882991266 0x26e1cd850280af 0x10dc08b825308e9) (w 0xd0a04fc631089e 0x20243d08a290252 0x15c314809f04a6 0x149c381405780e2))) (q (q (w 0x20b447488ed000a 0x18bc314809f889e 0x11d2069c07100ae 0xdfc22784370c62) (w 0x1143f64253822e 0x1c3c220838909b2 0x1be4480848d1296 0x23741b088f1088a)) (q (w 0x12ec48b87cf0066 0x1d641ec88d50ba2 0xdfc317841f089e 0xa66013860d086e) (w 0x4644d80110065 0x11626c80450fd5 0x2064013894b0e22 0x2404387804486d7)))))) (q (q (q (w 0xdac22083830de6 0x25b41d987cb091a 0x2064013841f080e 0x113c1bf860d0022) (w 0x216402085d10a4e 0x113c14c85270022 0x18c4306837f04a6 0x4411b88da8083)) (q (w 0x18bc23888e311a2 0x113c02080050f56 0x94c306837f083e 0x11629387ae8083) (w 0x1c402b804101a5 0x1c402b837f0236 0x27da020c44f086e 0x5ea02bc30f14fa))) (q (q (w 0x6743c740718286 0x33c31e40d3832e 0x50e02083dd0237 0x5e627b857102f1) (w 0x21420a1c6290285 0x1f2a0bdc7c301c2 0x1a52129c85901c2 0xc0436c8641043a)) (q (w 0x2bcc2f18aff021e 0x9bc246813d10b2 0x12ec08c834b0ed6 0x18bc4318b8d0baa) (w 0x213442d87f90c52 0x36c06e819d01a2 0x9c0208667083e 0x10f8286)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,4685909879624235917343),(2,761166618121920597),(6,119860593524869),(7,1376296),(8,1144041313308049577),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,6235476935654773530676),(18,15973802153),(19,139094060081216),(23,127006949040225),(25,1144041313307795618),(29,1085494518957334694),(32,139094060081172),(33,963853888912891957),(34,8855121760255218360344),(39,8892371092703093792930),(41,1035941177416278159),(42,108202919607636519910301769),(43,67101729398244386517786769),(46,99136086609449551411879943),(47,1843241),(49,12544222866021097578525),(50,14130728428601531318340),(52,4169450589554852831249),(54,77076695562125935744524423),(56,8191340761509778415773),(67,15168282788),(70,15089778950056423038980),(76,309521886338974382107604516944),(77,129755862302857),(79,76775644743861945275949129),(84,131401304367238),(86,124825649627337670324174870),(94,279803768539737900817683030033),(96,126454105686088),(97,12876304794493026664514),(98,9298019300196190748820),(99,38388006895679902000398401),(101,117661972979867),(102,309520072839514945129158246432),(105,702645111263600673),(111,5772050456),(114,15717068780757343856017412),(122,689132662241525788),(130,98964368785460),(131,63473212966842433723142138420552802348),(132,287231409033736142291944996884),(135,626452067407034293326969479193),(138,1134988478414553140),(140,8701468188776658409987367395074069),(141,17047134229),(142,38388006850641155605127193),(143,21103786620225480697445307646606786604),(144,19608465954859358163311341174744358932),(145,7379269648765816537155),(146,99438502563335637746368550),(155,10404224882845128286229),(157,628946386445504106124769886382),(158,7748326165396977148652160050511924),(159,11274723353),(161,139099495915605),(162,9371806272641328963731),(163,140199276650658),(164,326710787595978910934708934924408722702478),(165,544759509646406076895413289100),(167,38387564200847579160395849),(170,2576145827361938038853907807477808),(171,76473782453549736482037917),(173,1080990361453142057),(174,761195758737367173),(178,13023865238483448250441),(181,34156213156237184156049425),(184,9298059812248247607377),(185,1085498366040055973),(186,20605184100368234344513846969725632540),(188,17114652879),(189,7379508363184359145493),(192,462804790350056340991316879557594156417028),(211,17114652841),(213,32154452269702457586019453892334388747957619302432),(215,314474553190503132176749076500),(217,487303957653347351237809703411875531767812),(218,8276134276314787336632057165553712),(219,76472675441736982270828701),(220,548888),(221,139103388934313),(227,1315075283132653572),(231,15973802159),(234,15503605935),(238,262470492295739760873408970758),(240,32038674249289998237229062),(242,124258304303237),(245,12986944727637813633041),(246,6567608391626700038167),(249,1035923583082487942),(251,95669055668383),(253,954848893111279751),(254,14020097521899197399100),(255,127007955689634),(258,1017908634884292744),(262,33853944816841031409844268),(263,279805582297442758076450619465),(269,102266259734690),(271,131948912214040),(276,2576145827361938038853907807453232),(278,99517748904069),(280,15839035461),(283,314470925970277394523921989705),(287,13577312602188096593959),(288,111225344864159682557190192),(289,12987016787981905371153),(293,130870278536229392593764366),(297,8486313007608073199637),(299,12618036868861838139414),(301,279807698323500492044639010848),(307,2576153251072722070489298540691476),(311,131956898865279),(313,35062427847049946270531604),(315,77077544414110445611589794),(320,1080961229026295973),(321,1080968925809049744),(329,1720513054888607838),(335,6235715655576512004231),(340,6678505071188846551193),(352,1008926177124515936),(353,14093884494344268259387),(354,9371986438617461735586),(355,130870721258093759498174490),(357,1135011022027194523),(360,619027450555899340452879679642),(375,1139514621251829917),(377,314473646569853338256736239648),(386,14093884494344268242975),(389,1432213955031851038),(390,12986944727088862855199),(391,105014904504479),(392,139653077254168),(393,1148522919883980959),(397,9335183037310157815970),(398,1873550777609060432),(400,12987016787982039982112),(404,124826276857169123925016614),(407,462804790492092631454458246583918480490502),(409,32039670540121858879045636),(410,138546787033113),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(417,139100369002632),(419,1459208065542299652),(420,1459212463857246212),(421,76472675468758579833708596),(428,954875284611965060),(438,309520072655047512638869700640),(444,963883583378350214),(445,1035941177416278150),(446,5756068766866458976280),(450,995412079304810628),(453,14093884498192089227295),(455,309521886338902317915691253780),(456,11812544675),(458,4685909879623765975061),(459,292183169190877664491053039648),(462,626461740326300819687774298184),(463,15053020595190753755202),(465,923326993851793540),(468,932334193106534532),(470,4612235505416387600413),(471,986377388634980484),(472,119860593524899),(474,99135754550044025355288644),(481,83567179112489),(483,262474421489161483201370275844),(485,12080971801),(486,37783433354950489835978772),(487,815235655193903188),(488,12147957893),(489,10268246080),(490,981897982156275784),(492,1139527267380387952),(495,8338883194402104443012),(496,1022404537124814995),(497,8375537968126484332676),(502,12987070831177568362525),(505,139103724445823),(511,96768366002309),(519,15100526656),(520,11274821685),(521,13489405976),(522,1720444884026613847),(524,8892235975917911023752),(526,287231409033736143391657558036),(532,8117535783463230546077),(534,117108659953811),(537,8264843959344669401113),(538,981902380739747986),(542,1531274456545656852),(545,287231408959917638049996210196),(546,314471832406338143370275766292),(548,15973802081),(553,1540282755446259734),(556,38388006850642804537008153),(557,85768416796697),(558,12987016787981905764384),(574,3449173),(575,126035128804232467466305562),(576,127005137059999),(577,5608382217690236592152),(578,309521886338924840862301519904),(579,1544788004811014176),(580,14020088513049064284205),(581,9408830389920510238877),(590,954848886466486293),(596,17114652847),(611,837766848812695697),(615,1148555905367113890),(619,114852565098911132782436397),(620,12986944724889504325663),(623,279808000370424893023302664236),(627,12987016787982039916561),(630,1148522920419950622),(631,309520979644560129890420490272),(632,77078245453459833968918687),(634,15053034108739421585474),(636,14093884498193834369086),(646,314474553264173006633797427231),(653,1106912743459221716996),(658,14020088513050473570349),(665,15237812338534413852776),(667,124825428261900238379884582),(669,6235715655576511996049),(670,1144052860663316666),(674,1639371844329504812),(675,1639378441399271468),(679,14093884496543895789647),(682,14093884496544566927454),(683,1135039063399170220),(689,14020088513050138124341),(692,13503521126143398363182),(698,14020088505352482988085),(699,129755526832261),(700,1080995317645164718),(701,1144046262788145326),(702,12148007060),(706,119687567288493311217205314),(707,38386973832971928358608918),(714,13023910283276955811888),(718,1135031363059392648),(725,1324083581899038729),(727,1720444882952634419),(734,14020097521897922011165),(736,15385147560759206117436),(740,122060220711091),(755,15385147574503101579341),(758,96718234826099057001496593),(759,3514697),(760,105015844151461),(763,35666890761360860283920409),(765,104465148747938),(769,262470492369558262365773406226),(770,2109568691251538281200733216997384),(772,9408654712693148090391),(778,1720444884026638398),(779,1589840494832894014),(780,103367843513964111937658905),(781,138555311210687),(795,309519165997544756919495245870),(796,1751936540138848260),(797,1769950938648330244),(798,17047134356),(800,1787965337157812228),(801,945894393560867997995703713830),(802,1823994134176776196),(803,1842008532686258180),(804,38387896287281850478157897),(805,139103388999853),(806,15385147558010427047996),(807,11400650838089163833364),(809,38386973855493775927328800),(810,12148121757),(811,9408965508355497230498),(812,3350799),(813,1144031963700273247),(815,15503704236),(819,810733705034899477),(821,106390084249006641368277023),(822,14294892568),(823,12618144951404268347417),(824,1143997876692066357),(825,3318043),(826,3350811),(827,14130714927699797540944),(828,2535556242401824443232662807896093),(829,3547421),(830,262463237744553761983627837444),(832,3350817),(833,3252517),(835,3252519),(839,15385147574505182036028),(840,1769972931565568044),(843,126941712344346214680379418),(844,702630265642000437),(845,1842030525603495980),(851,99135754595085519656919108),(852,12986944727638753157151),(853,954875284611965077),(854,1017930077441392789),(855,3252537),(856,1062973768954380456),(857,14942340130748496445506),(860,3350847),(861,35062427820024499074736153),(864,761196308493181061),(866,1843368),(868,1144046262788087982),(869,80273342496875),(875,314470321470415540720478142508),(876,94569342714015),(877,309521886338924840860489351197),(878,1482918),(879,756685010740740136),(880,900800198816596040),(881,954843394345042004),(882,80273342496832),(883,2271892346101135253292025345753104),(884,96768365895815),(887,140200551743650),(889,12618144956902162473030),(891,102763306875727298473205780),(895,9297974251003831173244),(898,1134987379439861884),(899,13023964333070359429180),(900,122060220711078),(902,1143994578694602878),(907,38388006841633956014825492),(910,1080944183911415920),(913,2576175541550174941234547688718396),(914,3481959),(916,14093884494345342033979),(920,314473646385412920765866827801),(922,963850593599782998),(927,3481969),(928,1035908187637710950),(930,124826092412252981700476978),(931,684627416702812184),(932,1008886589873487968),(933,810728206269186100),(934,657604719426961424),(940,139100301426740),(944,10200981545),(945,140199679328418),(954,8486403092793753395252),(955,137454457340082),(958,8855473082259450224692),(969,14093884498193632993367),(971,12986944727638283100185),(975,76171182090807096301387908),(982,314473646385412919117069566022),(987,12987016787981436035104),(988,2576175540341064600133235500367910),(1004,12544222866020157857817),(1008,711649014467035166),(1017,12618036865012607426579),(1018,15503056993),(1021,1148557008368713906),(1023,92919739654279),(1024,106389641527147772022104089),(1025,981901280825409620),(1027,12618036865013211799574),(1031,61147003104704681136571173945312116802),(1033,314473646385412920766806753312),(1035,114852565098911131373150253),(1041,1022438075987951764),(1043,1585320401457225760),(1045,1819512527466643500),(1049,262470492037476332793191841836),(1057,1639371844329504817),(1063,257520848017045989605989679112),(1075,14093884494344469831742),(1082,99135754491495030840434713),(1087,123314603042287727034376258),(1089,64079746868077093224218708),(1091,12986944727639021322271),(1095,17614238560735380151456110419145769004),(1097,314474553264218049228617269280),(1099,38387748641265069089865760),(1103,2576153251072795879983591515750420),(1116,138548733771862),(1123,981902380337037398),(1129,15089828501747556081668),(1139,12580972226334580670496),(1144,12618036868861838114889),(1145,12618036870511105556559),(1146,99517413433477),(1147,1556661),(1148,14093884498194169839678),(1150,940937193163764747767149928516),(1151,1720444882952806462),(1152,3383639),(1154,3416445),(1155,3121505),(1156,309521886338924839761984585760),(1157,38388006945224996063715360),(1159,14093884498193834369118),(1160,12544308438262644121620),(1161,12544348966810663755796),(1162,3383679),(1163,314471832406315624271284772884),(1164,14056991008397483294782),(1165,314474553190408551085338230815),(1166,3121521),(1167,2535603292889062664220725840937040),(1170,896314193254432900),(1171,16979329088),(1173,98961684234292),(1174,10268344392),(1175,5637734424),(1177,6443040792),(1178,3137877),(1179,15503605929),(1180,98967321313305),(1181,17113776192),(1182,8456732736),(1184,3137889),(1185,1724931989905735712),(1186,12987070831177568067609),(1187,17114120351),(1188,17114218655),(1189,3416405),(1191,801728155047936024),(1192,12654903335411828523040),(1193,116556554960980),(1194,127008761233577),(1195,3514721),(1196,122105677222655503525879852),(1197,77076068471913219095765140),(1198,15973802150),(1199,12617949332),(1202,16174252096),(1203,725166955476254736),(1204,99517748977797),(1205,111527760786504077349011494),(1207,14905541226988472623148),(1208,11946762375),(1209,1008889885857685557),(1210,1148555359906676895),(1211,1458239),(1212,12752068743),(1213,1873550777474744352),(1214,63477898215840277688793395428265082942),(1215,1556627),(1216,14093884496544566927422),(1217,108203546823956623799140390),(1218,10268360776),(1219,1535780805421957152),(1221,12752117929),(1222,1135011021691650204),(1223,3514709),(1225,3383655),(1226,119860593524800),(1228,102762974748764479068676164),(1229,108203214782563847118569535),(1230,163),(1231,15167824005),(1232,108203399286036679835312166),(1234,8855455092055700259016),(1235,9298240007366002417800),(1236,3121473),(1237,132505379258452),(1238,851279847053607069),(1239,9371954918370892693659),(1241,1017933926738911410),(1242,711652310518341665),(1243,3449175),(1244,3137879),(1246,3449161),(1247,257520848090832965900827885576),(1248,257520848017045989606123896840),(1249,257520848090832965900962103304),(1250,12148048020),(1251,13577871053491706593360),(1255,1135039062660972740),(1257,12618144956902162448454),(1258,1139514621721690274),(1262,14020592917858611003452),(1265,2793801),(1267,1724931989905834064),(1268,124256693624996),(1269,940937193163764738970586939412),(1270,3514711),(1271,139103389196452),(1273,139650795937950),(1274,6936696433977169444957),(1276,137454121795771),(1282,954875284611965065),(1283,761196308224704645),(1284,277331515939624790701357154348),(1285,1076455979057537158),(1286,109955995050009),(1287,12617949348),(1290,9297861642867715055701),(1291,15100198976),(1292,117659019165721),(1294,500916748117353100495127143215725992837186),(1298,97864991113246),(1299,14610298737421724516418),(1300,139650124759188),(1301,12987070831176964505632),(1302,14020088509750529646652),(1303,111230030337156604477898832),(1305,279807093712985204193264795680),(1306,140204644991088),(1307,17113776240),(1308,8456732784),(1309,99517749108884),(1311,66497856775239681491239059),(1312,138546786934809),(1313,138549740404761),(1314,17114243231),(1315,124259109470341),(1317,1711506404651393084),(1318,29319919505397767626555414),(1319,103366241099924),(1320,137454121820307),(1322,810745797917704222),(1323,114852565098911130903347229),(1324,117659019165749),(1325,116559507521589),(1326,1711436585663029340),(1327,9297870650066969567265),(1328,1458215),(1329,29319661241973535297241117),(1330,103366240837765),(1332,14020088509750529458235),(1333,8855473099851636269140),(1334,1035945576267300947),(1335,8855401035659521876039),(1337,124807187701924),(1338,124806717800596),(1339,15503605895),(1340,125732639166975970152038438),(1341,886400735498763035596462563366),(1343,14093884496542821785631),(1344,886434585716887172540965371971),(1345,1482927),(1346,1359935),(1347,516135),(1348,1017928977191755954),(1350,15975173135897138167840),(1351,14130498728526183006240),(1353,1148527868289548318),(1354,140199880655010),(1356,92369178066968),(1357,14020088509750529499195),(1359,1004420922859847710),(1360,7261830582517546880698291272876055),(1361,9298163434072474353694),(1363,1720444884563615838),(1364,1148556456263385118),(1365,108312969494662),(1367,76170185763930494244798588),(1369,14093884494345342009403),(1371,132506655146159),(1372,127008761233543),(1374,125732639139953822296227878),(1375,314474553190431072933779046432),(1376,314474553190431071832119705631),(1377,122408425186410819356295234),(1378,12987070831177568526368),(1379,123315119627687931564097602),(1380,12617949347),(1381,959366236432547868),(1383,287231409033736142291944603668),(1385,314473646569911886701293961248),(1386,14093884498194169970782),(1387,119688268305299409180672066),(1388,53198639737299335484866695),(1389,12544348966810663755801),(1390,38387453493361538668937248),(1391,12986944721041146249247),(1394,12987016787982040137801),(1395,139100368904345),(1396,12986944728737324933137),(1400,12618126954048994861078),(1401,292183169190877664491052728342),(1403,1728702),(1404,6442975273),(1405,37782510954692559136620573),(1406,108203214796074095909396553),(1407,14093884491596093440062),(1409,130857387704417),(1410,279807698175895011507852148768),(1411,20771581045703950444968154482511970326),(1412,12986944728738600050713),(1415,108207678930658481849253958),(1417,8338883196601329025156),(1418,132506319233197),(1420,29319661241973536102719517),(1421,11946811551),(1423,720662262310903941),(1424,14094114182874945994862),(1425,2535556245424471096730552237522982),(1426,16040575151),(1428,77078245372382394145046687),(1429,15839584452),(1430,15503753325),(1431,117110136520837),(1432,14093884498192559169598),(1433,15503753380),(1434,111225344864159680946511889),(1435,111225344864159681416273961),(1436,60450460408816211336028227),(1438,1360019),(1439,127004935749768),(1441,87971198992405),(1442,132507192017092),(1444,59243416400319521383055493),(1445,15503769769),(1447,314474553264276597673174933536),(1448,711647912471830561),(1449,815237302916988956),(1451,981897982155882520),(1452,140199813152820),(1454,131957436235919),(1455,102763306875732796166021140),(1456,279805884528888644087987830792),(1462,132506319167657),(1463,140203907670242),(1464,132504305901737),(1465,1148512474322190495),(1466,792728653515661445),(1467,96768365756549),(1468,111225344864159681416372293),(1470,6641539518845151330325),(1474,8264952076524132671509),(1476,103367511400510442348732423),(1477,12148039828),(1478,8855247886883912065045),(1479,725163654659670032),(1480,12617949353),(1481,127006747828393),(1483,53199193144132843315757192),(1485,8264848494286016135264),(1486,1085469776657326242),(1487,725165861937610782),(1488,39881687938962269401209586782764736658),(1489,8296347362182232346630691140050950),(1490,860287045503017117),(1494,6678405983748827086872),(1495,12148088967),(1496,9297920213305659523196),(1497,1139548159443574941),(1498,15503532179),(1499,9371648620262064889941),(1500,15503630505),(1501,11745435807),(1503,76171181955672715442585733),(1505,945855709890058257017306857524),(1507,15089819494548301324294),(1508,32039854985043498058162180),(1509,94569141387423),(1512,14093884491596093481022),(1516,2535563671855448907461402336337926),(1518,11342733414),(1520,12148088893),(1527,123707138310196),(1529,139654084747433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c12b83690a35 0x131a12bc4bb083e 0xab41048299851e 0x123420284e086d7) (w 0x78c28c81b7078e 0xbf4040836b03be 0x2bfc20a876f0b62 0x1c3c3b584e70c1e)) (q (w 0x1bf448089ed0e4a 0x2e343d4848304ae 0x175425d862f07e6 0x18a406a80e30f66) (w 0x43c3ca87ab0f32 0x5a401380410cce 0x10dc22784750286 0x1eca087c041170a))) (q (q (w 0x9c3cc8629072a 0x1045c2810f16fa 0x2e343b58bc2836f 0x18bc08c830304de) (w 0x12f4013862910c6 0x50c5c2810f16fa 0x1040db80dd10b6 0x466239810f8c62)) (q (w 0x18bc314809f115d 0x1f8a04fc1190286 0x22940bd839d072a 0x9c0878143086e) (w 0x5ee04f80410232 0x4640a1844f0021 0x6ea0dbc09f0c1a 0xa7c36c815d07c6)))) (q (q (q (w 0x6dc12988190fd6 0x50c0878041019e 0xe5400888ce836f 0x9c0a1844f036e) (w 0x27c30680410232 0x1c741f081ba836f 0x68c14f86c10db2 0xc140d586148377)) (q (w 0xc0c0c78003061a 0x1c3c3b581bb0fda 0x12ec4e9890113da 0x149c1ec88d50f9e) (w 0x107c21b81b706c2 0x45c0dc8143019e 0x38408c8027021e 0x18bc04f85d50082))) (q (q (w 0x19dc553402782f6 0x234447184bb080e 0x1754002852f0a62 0x27c0a1817b004e) (w 0x4442c40278c5e 0x2144317885f0a4e 0x9c42d801d0c52 0x18c40a1844f0232)) (q (w 0x18a408d80408023 0x99434d40118022 0x171c157402784d2 0x171c14782768083) (w 0x27e0f486ef055a 0x104400782bd0f31 0x4662ca84e8821f 0x43c3cd810f1271))))) (q (q (q (q (w 0x50e4ce84808237 0x5ee04780fd02cd 0x29c0bf83e70171 0x69c5ee82c48357) (w 0x86a0dbc1e90a0a 0x113c0db41bb849e 0x2552129c11b049f 0x1d2a12bc33d0672)) (q (w 0x3b451f426f81da 0x4c00b833684ef 0xa7e1ab83510762 0x14da162c4110f35) (w 0x26bc0bf430d94c2 0x29605281ab02ee 0x229a0bbc13f0589 0x56e0ad88ab0a52))) (q (q (w 0x211441b8527107d 0x149c43841ab82b6 0x822162c87710d2 0x64c3d4435184fe) (w 0x3e4514436b8f96 0x19242d9814e872b 0xe6656487f8829f 0x15a2061c0c30949)) (q (w 0x114a1cec60f0492 0x23c41b085b71542 0xec647f88f0874f 0x214213cc2790149) (w 0x24541d843b39526 0x14c451743b19202 0x159c30843c78a5e 0x13342d988f087b3)))) (q (q (q (w 0xf7648a890114fe 0x1d1a1f1c42b0915 0x1fcc0d943e78202 0x2f4402a41b386c2) (w 0xfce2ad8993122a 0x6ce48089930365 0x10560cb819f0ee1 0xf1a1f7c3ef0af1)) (q (w 0x1eaa1e3c8e3080e 0x23a40d38467027e 0x120615c88728873 0x2344224861f11ed) (w 0x231421c885b08c6 0x210221cc8db11d2 0x122e4398483857a 0x247a252c4651189))) (q (q (w 0x173424b8527080e 0x18a431588e511c6 0x22dc29885350a5e 0x234423284611152) (w 0x10e447488c508c6 0x216c2b188728873 0x120e5c88482895b 0x21ca257c4631189)) (q (w 0x126445b44838906 0x238c3e6845d08c2 0x255c525862f05ea 0xb4c3b2876b120a) (w 0x12944548b21033a 0x14c429a848310e6 0x122a17ac8c50512 0xbd42e988db1772)))))) (q (q (q (q (q (w 0x11842e688b685eb 0x1ce2241c62f11ca 0x238c29383c70a66 0x21045dc88db0906) (w 0x21cc25282bd1152 0xa2446282f50b42 0x216a17ac7ab11a2 0x1eac25782f50902)) (q (w 0xbd6462843908ce 0x127c21cc2e70909 0x18cc47544818326 0x14b4120448391ae) (w 0x12961de85448917 0x12ec01983b11169 0x203406f8467125e 0x1dca019c1170c1a))) (q (q (w 0x2152257c1990312 0x200a260c8530022 0x1802273c8c70022 0xf8a28cc5ff0b46) (w 0x149c35343e3894e 0x1b8c21480188a37 0x10a62468497093e 0x14c634d872f0a8d)) (q (w 0xc32299c11701bd 0x1fd459b430d8a4e 0x22d40f488390a5a 0x1c3c38a873f061a) (w 0x22ec0c7840709d2 0x1b7425e862b10d6 0x22cc14489490fca 0x45c497853308e2)))) (q (q (q (w 0xfb407a8a28861b 0x12ec14a83dd0e1e 0x14e631788bc87bb 0x11c4459886b07ba) (w 0x22fc08b892f0a66 0xf7645a880d061a 0x254a2a2c4bb029d 0x3d41d8870f07da)) (q (w 0x1f94157857d05fa 0x151445d83dd10d6 0x24bc1448295116a 0x22cc45f84bb022e) (w 0xf76186853308e2 0xc36186880d1451 0xf741868a77079d 0x6dc52d430d8512))) (q (q (w 0xf76186885308ce 0x7bc32f825d12b9 0xb7c001425d8422 0x10040ba839687db) (w 0x161c43388ff07f2 0x1dac0c783030716 0x5d625e845313da 0x10421c5c4bb1355)) (q (w 0x21ac186885303ea 0x9f45ba86e28a67 0x25e415785fb0522 0xffc3714547901a) (w 0xa3c1558b9d0dd2 0x26aa155c80d0522 0xbf4274870f0066 0x6a450540338a8e))))) (q (q (q (q (w 0x5cc11980bb016a 0x10243c0807f0416 0xe2c019417387ee 0xac40f381e302e6) (w 0x14cc41c85470556 0x1f9429d87808067 0x65c0c7819f0f8a 0x22fc00187e482e7)) (q (w 0x214c40681470db2 0x1b043714233861a 0x60c0cb81730f8a 0x5cc13e803282e7) (w 0xc3442982df0466 0xaac15881e70a72 0x21ac29988390a8e 0x11c44598117125e))) (q (q (w 0x18da019c11701be 0x122a0b9c5df0bba 0x1c3a119c52912d6 0xaae26c84bd0a6e) (w 0x1ec0e589e90415 0x20e45b981e70dc6 0x25242e38291056e 0x20340ef82ab0fca)) (q (w 0x101c293830d10a6 0x22d406f8545117e 0x22ec08b892f07ba 0xc3623888b30066) (w 0x1a140da826d074d 0x7c57e863b0c8e 0x23c428d85b7084a 0x26f439f803f0222)))) (q (q (q (w 0x270c52689011326 0xaac38787130e2a 0x1f9426c84bd031e 0x149c440830d128e) (w 0x22fc20383610bae 0xf7445a80df0a8a 0x45c49780331176 0xce43584711166)) (q (w 0x4ea01fc02d134d 0x95a09dc3a10782 0x7a410387ff00f6 0x70c29141b5976a) (w 0x101c526430d837e 0xeec1da438b86c2 0xdee1f2837a874f 0xed648a8a8509f1))) (q (q (w 0x21e0e181bd010d 0x203a0e1c2bd0dbd 0x150447e43bb8e7e 0x3fc17d43c18682) (w 0x7041098399054a 0x7063fc8219037a 0x674109c46716ad 0xea41d784630582)) (q (w 0x17f210cc99d0746 0xae43a342fb8926 0x2f842fe439988ce 0x173436f8711120a) (w 0x1b8437182bd08ba 0x119423085d90e8e 0xcf414485cb08ce 0xcdc21482190676))))))) (q (q (q (q (q (q (w 0x18a438283990e96 0xebc1d484630582 0xca21ccc99d0746 0x1d0457f8527150e) (w 0x70c48a899d04ae 0x1b8420384e90e1e 0x118c25884650582 0xea419c83af08be)) (q (w 0x8644ce833b0746 0xf020e1c3990e1a 0x70c10942198942 0x26741d783a90746) (w 0x34406d86448387 0x147c12c857a81a3 0x70c4ca42138a46 0x26741d783a30752))) (q (q (w 0xca65c986de8387 0xf521ccc49709c1 0xe8c1d483af08d6 0x15fc4e743c1933a) (w 0x139c1eac337067a 0xe8c1d781c30782 0x1b921e0c99d0752 0x11321eec7470572)) (q (w 0xf96246849f1596 0x10a64ce83a307a9 0x149c29683290e81 0xca61e0899d066e) (w 0x167212bc99d04ad 0x113620389c100b2 0xf94226819d1329 0x151438687fb0e0a)))) (q (q (q (w 0x95c3a08361067a 0x74371846d0e8e 0xcec19482950d96 0x70c46383c1066e) (w 0x26741d783a30752 0x11a416042578512 0x74371825707cb 0xea40e188c70d96)) (q (w 0xa544ce83af0746 0x17c36f42578652 0xaf44ca444d84ae 0x11b43a382570dbe) (w 0x26741d783a30752 0x12f44a487e084af 0x125c11b820f0e1a 0xf04144841f0652))) (q (q (w 0xe8c1d481c3118e 0xaba11bc99d075e 0x40c51d448b859e 0x14f42388a950caa) (w 0x1d0411b82c10916 0x95c27387050dc6 0xea41d183af0386 0x267419d82890b96)) (q (w 0x1fd448f4103867a 0x8de2e68497080e 0x2cb411b844d0581 0xa242e585d90206) (w 0xca419d8337067a 0x139c38283c10dc6 0xe8c1d781c304ae 0xf52081c99d0752))))) (q (q (q (q (w 0xea40e188c70022 0x8de4ce83af0746 0x1c32129c46d04a5 0x94c3a085450c52) (w 0x40c11b86e30852 0xe8c1d481c3118e 0xf941e0899d075e 0x26741d183a9075e)) (q (w 0x152081c2370dc6 0x278c28d42378ab6 0x80212bc41f0876 0x3dc39a42c183ce) (w 0x1ec39a43a381d2 0x16ec1c743c180e6 0x1734327829d0b6a 0x16c2eb81b2871f))) (q (q (w 0x126c27541b380c2 0xfac05843d58802 0x152c27d43e58176 0x10a625e838a87d7) (w 0x11363d982b910f5 0x1462245c18b0851 0x59a174c2e90a86 0x2afa0afc15f0596)) (q (w 0x97c05541678976 0xb2e087884a84bf 0x214421b84650981 0x2162273c92b10c2) (w 0x18bc42f854504a6 0x13042738b5910c6 0x2152129c861089e 0x2c12260c25308c2)))) (q (q (q (w 0x149c3de84990646 0x14ce3cc819d080e 0x98c39f89c70479 0x101c22e8b050e2a) (w 0x14dc24681568a6f 0x67429982ef012e 0x70c23381cb0f32 0xabc29385c30522)) (q (w 0x217c3be86d91776 0xc0c3ed862f12f2 0x215443087f905fa 0x1304429850504a6) (w 0x25e5ac886309ce 0x130c3ed834b10c1 0x156c04b8add091a 0x2d6443184e7080e))) (q (q (w 0x20cc1a0843a82af 0x260455985a30b66 0x1c44387894b122a 0x2c14275826904ca) (w 0x12fc2e988970a4e 0xd2e203855b15ba 0xd2c24c81570f79 0x2d64431885b109a)) (q (w 0x25c27384c110a6 0x6742338798812f 0x55c04b875882af 0x212c129885510c2) (w 0x21645ac8bf2812f 0x1b244ae4097812e 0x18bc04b415784ba 0x119c087409790c2)))))) (q (q (q (q (q (w 0x212c04b825310aa 0x16b421d4097820a 0x13fc1e4803e820b 0x4f201fc1d309fa) (w 0x252c48a833f020a 0x14fc388870f1656 0x125c2e6809909c2 0x26620380970bb6)) (q (w 0x176c38789150279 0x1552082c0970baa 0x138442c870f122a 0x25c2ed84970132) (w 0x173420e4099880e 0x1c1c270413d892e 0x9762e6849704a7 0x1a3a04cc09910a5))) (q (q (w 0x2a3c47c441d8b52 0x97e1fa825e8983 0x139e030805b0c81 0x1292276c10d09d9) (w 0x205c2fc83490a82 0x16942d8872d0d8e 0x1840d986450c72 0x24144e0838d00b6)) (q (w 0x1fcc38989bd0e22 0x674275870f1202 0x264c48a897c80c3 0x107438843498ab6) (w 0x14162cc860a883b 0x10ec21f80231791 0x14de1a089988a67 0x13821cec39d0c25)))) (q (q (q (w 0x10ea29cc4bf07f2 0x14ca06dc0db0666 0x17da199c41f0966 0x20ca299c497083e) (w 0x3f413744b7896e 0x151e2618b0884df 0xb0c41982e10611 0x176c3098ad50492)) (q (w 0x190a2a5c6b30d6e 0x2b7a2aacaff150e 0x173c21c456987f2 0x1e8221cc5db093e) (w 0x15be42887c301e6 0x6ee164822b0375 0xd422b8c1970db5 0x16dc550435180fe))) (q (q (w 0x264c480845308a2 0xdc61b88ab88af3 0x75c27e82390541 0x23dc164895e8b07) (w 0xb3c47b40c98192 0xa2427b80c90b96 0x7bc2c1821a8193 0x32400a828909ee)) (q (w 0x8e415340158dba 0x8b2064c1d709fa 0x8b60ed81e50d5a 0x148c10981f10751) (w 0xa2427b822d124a 0x10d45444583802a 0x15341d582a70436 0x79427e83790d5a))))) (q (q (q (q (w 0x13ea2cac00703b6 0x152418d8505070a 0xdd40ea857b13aa 0xdc40f885230a42) (w 0xc6e27b864b0512 0xc6c2a4833709f5 0x13dc4ce822d0b06 0x86a18dc0150512)) (q (w 0x324153855705da 0x13fc27e86ad06aa 0xce40ed81e50b2a 0x147c0e781bf03e2) (w 0x5414484f70a42 0x32c4ea82d0837f 0x1fec2f285730dde 0xa2427b864b0636))) (q (q (w 0xdc41ac40cb837e 0x273c27e81db1556 0x172c21a83a50aae 0x5414484f7099e) (w 0x32e0df856b0196 0xd43568371066d 0x13dc0eb80c909fe 0x29da0e7c0150512)) (q (w 0x2d1410941e58512 0x79419c83a9066e 0x32c0df801509ee 0xa2427b822d039e) (w 0x32e4ce828903aa 0x10ac14f83eb0025 0xde415a82cf0b96 0x2c5410d82890a3a)))) (q (q (q (w 0x32c4ce84f7156e 0x291c19b41bf8ada 0x2aac5a241e589fe 0x6fc29181f103ca) (w 0x32c4ce801509ee 0xce40ed81e4837f 0x13dc290851f03e2 0x84e065899d002a)) (q (w 0x76c116c1030e39 0x111c27f429f83ca 0x1bbc2e581d70192 0x75415a86c90c4a) (w 0x13dc14f81f10a46 0x32c4ce80150512 0xd345a240c98426 0x32c10980c9037e))) (q (q (w 0x166428f40c989ee 0x76c555833909f6 0x13dc00a81e5053e 0xddc55c40cb933a) (w 0xbb42b68556837f 0xd5415384fd001a 0x13dc19b80351556 0x70c2cc871c806b)) (q (w 0xd427f84fb03b6 0x7bc0e7821b1366 0xa24291851f061a 0x3240df80cb002a) (w 0x181c2ab403589ee 0x86c2e581ef0076 0xa9c00689b3085e 0x13fc27e86ad06aa)))))))) (q (q (q (q (q (q (q (w 0xa240e7833903b6 0x13dc0df80cb002a 0x32401a837306de 0x6f40438b12802b) (w 0xd41b780150016 0x13dc06481bf0196 0x28ec3b1863c8017 0x3ec11640158512)) (q (w 0x443d2403581d6 0x189415a403b8f46 0x6343f440878b96 0x1cbc25240c98f0a) (w 0x6f60f882b28197 0x70e210849308fd 0x8240e7c28f0be1 0x6d404189370566))) (q (q (w 0x76e07783e68107 0x20a0f2ca450729 0x1244447408383d2 0x7be41384e509d2) (w 0x189a06dc0db0879 0x7c62ec85b1161e 0x84e598824915a9 0x5f214fc9a903f9)) (q (w 0x3fc13741418282 0x76e07c81da84df 0x8da153c52f0a61 0x69402b42378a4e) (w 0xad629383f280af 0xd2209dc3c90275 0x2e2c00a42cf8ba6 0xb462e78480802b)))) (q (q (q (w 0x152a0d9c06b0365 0x94405542ed954e 0x51a055c0bb0166 0x13c5f940b3839a) (w 0x6d40e6809f0106 0x14bc256404f8ffa 0xd64016820a8107 0x6d6006822c813f)) (q (w 0x13dc5c981d107bd 0xe7c262839c84a3 0x2632186cac70e6e 0x11dc2fe431b8422) (w 0xd3c27f43398bba 0xd3641184fe8693 0x86a1b7c1d306ae 0x1044c5837196da))) (q (q (w 0x171c147837086e7 0xab40f189ac86e3 0xdca1bac2891722 0x145a1b9c2af051e) (w 0x4b2122c2450492 0x1c140548077133e 0x1442e1829112ea 0x5fc02089471292)) (q (w 0x1e2a054c8ef0632 0x68c0d487d1017a 0x28e405488d70306 0x1c2054c8ef0c5a) (w 0x12038c4d10346 0x11a445688bd0a4e 0x7fc23788df0906 0x211c26d882911ca))))) (q (q (q (q (w 0x2f602f84631196 0x10d20bfc5c31291 0x25243f74377874a 0x151426c88ef06f3) (w 0xe1605e88d7080e 0x22b42398a410f61 0x21821cac8470a56 0xe5446f800b0822)) (q (w 0x168c179439590f2 0x1f4448b8197073b 0x2f446b80cf01e6 0xf260798a150753) (w 0x12643e880f30029 0x521efc0bd11ae 0x11d44bb83df0752 0xa2443c8437089e))) (q (q (w 0x28e425d85d5012e 0xea605e88d70afe 0xf7e23982bd0f61 0xadc43c88470752) (w 0x1fba1d4c84710f2 0x235c25884bd0152 0x1c3c1c243e7817a 0x21e41d488eb1202)) (q (w 0x23c425e8378870b 0x2f446b841f070a 0xe16005809686f3 0xfae46f85451159) (w 0x18d21f9c2b710c1 0xea405e842b8c1a 0x111e52187b0886b 0x187408c80a914bd)))) (q (q (q (w 0x9b41ca84490ab2 0x101c4778879108e 0xea447580bd11ae 0x2a621a844707ce) (w 0x211c1bc828907e5 0xde621a88ef10f2 0xe141bc80a911bd 0x211a054c37911be)) (q (w 0x2a4456887907be 0x2a447280048153 0x237c12780a886f3 0x11cc1bc88ad0a4e) (w 0x245c3e8424f8f62 0x2f446b80cf01ce 0xe163d885d1025a 0x1ec403f827f16ed))) (q (q (w 0xe145d880a911d6 0x1ec4054807f06a2 0x93c51c88eb10f2 0xe0c5d1830c86a3) (w 0x14dc37988f106ba 0x1c3c4a58901122a 0x107c20484e90e22 0xc3625d85d50ba2)) (q (w 0x5c446f816509d1 0x20a423981ff115a 0x2f446b841f089e 0x28e425d83510152) (w 0x93c3d880bd11ae 0x1bcc1c384e282cb 0x1bac4a589010e22 0x254437943518976)))))) (q (q (q (q (q (w 0xd4421d83830712 0x28d21a8c4bb083e 0x44c1864383849e 0x1e2c0b887ef0b0e) (w 0x1f440d681a310f2 0x239445683510932 0x174405e88d71132 0xe0c477837908e6)) (q (w 0x5963d8824f02ca 0x235c0b2819710f1 0x26940364171817a 0x5e427b803f0e0a) (w 0x1fbc31a88df0a76 0x67c0c785270f16 0x23944758879000a 0x2a43d88473115a))) (q (q (w 0x1b62002c0bd11ae 0x1fbc0548829039a 0x2f446b8165031e 0x1e2c03f827f0416) (w 0x235c05487b1033e 0x5c43e88005017a 0x1619a887902ca 0x237c27b803f04a1)) (q (w 0x59647588ad0a4e 0x167453981bb0081 0x25c0e8820b1052 0x2a520b8c0a9000a) (w 0xa3428182a10472 0x1f403a83290736 0x5940e8863502e2 0x7421b882911d6)))) (q (q (q (w 0x1404b80bd11ca 0xe7413341658152 0x1f420b8c4bb0baa 0x79c0b884990dfe) (w 0x235c47b82b105fa 0x59431588ef017a 0x1404b82890152 0x235c43c819d019e)) (q (w 0x594315863d017a 0x18f2054c005012e 0x2a43d889770792 0x12ec2ea88790512) (w 0x25c0b2862b11de 0x1605e88d7000a 0x52054c04d0565 0x3e431e416581f2))) (q (q (w 0x5c4306811482e3 0x77208ac0f9052a 0x10f421f84210846 0x22f400288b882e3) (w 0x84a08ac115049f 0x137c02a42138976 0x99e0ce8a2a84a3 0xc3624b846110a5)) (q (w 0x2fba194c7f903fd 0x7419488590a4e 0x11a4429805f105e 0x217a194c44f10b6) (w 0x2152194c3290c66 0xbca194c32908c6 0x25a19ac18f0986 0xc361948857061a))))) (q (q (q (q (w 0x2b3a19ac3030669 0x19cc21081c3026e 0xb5c170896f0dae 0x15c41798b4f0e22) (w 0x17342ed84e5090a 0x16cc34741378ba6 0x25fc58f874a8387 0x1de43ed87bd00da)) (q (w 0x60c0cf818f032e 0x26942ac861f160a 0x212c0bc84f70892 0x25c2368853092e) (w 0xca442b885f080e 0x1564119406d90a2 0x251c2e181df0c4e 0x12f43ed89490632))) (q (q (w 0x1dd42eb820f0962 0x9b4296806d10b2 0x2144425862b10be 0xca442b8097092e) (w 0x21542368853083e 0x8c072406d88ce 0x26dc488843b08aa 0x41c3b287671296)) (q (w 0xd843ed8143043a 0x2641b1835d0eea 0x12ec0638571066a 0x214442585db0baa) (w 0x25c24b85cd022e 0x214c20f832910ae 0x8e233885508da 0x149c42c81a710c5)))) (q (q (q (w 0x20bc00e862b10be 0x214c011886300da 0x216c233846d10aa 0x414190402390a2) (w 0x215c25d884b033a 0x7fc417406d8652 0x3963cc87f9057a 0x1a6c06541059096)) (q (w 0x18542d683010876 0x2454581855915aa 0x1c3c16b82e11296 0x2b1448584850e22) (w 0x215c0ce885b0132 0x214c2e6884b0652 0x1d2a04cc0970bb6 0x1b6459e827d07fe))) (q (q (w 0x1f6c16587f903d2 0xca442b81bf0986 0x1e64230830d0132 0xca42f988630c6a) (w 0x2660828851012e 0x13dc04c81a70595 0x10941cb40998046 0x6cc38740cb8966)) (q (w 0x9bc1b7874a820b 0x123424f87bd085a 0x2134417806112f2 0x101c21b884b012e) (w 0xc64293832910ae 0x10a2030c84b057a 0x67403087db021a 0x186425832910ae))))))) (q (q (q (q (q (q (w 0x184083c62b10bd 0x10b43de40618f32 0xbcc0f3849f0e96 0x2dc417e82b106ae) (w 0x2eec36c837306e2 0x176c19488570ff2 0xca442b84bb012e 0xcd424f81748287)) (q (w 0xb2c0a187db021a 0x218c2ed806d10be 0x175c23a843700c2 0x213442d844f0eea) (w 0x1e640ce8851012e 0x212c19488570046 0x27a030c09910b2 0x7345b8827d0276))) (q (q (w 0x1f6c31a8bbb0db2 0x218c2ed85d3066a 0xca442b85f30ff2 0xc3404c88591096) (w 0x25c030885508c2 0x269c059850280db 0x154c281409f8c56 0xcfc04f8147039a)) (q (w 0x1c4c02c89bd071a 0x101c293845d1382 0x1fe4036862b10be 0x67442880970be6) (w 0xca442b80230f32 0xc3404c88591096 0x8c087806110aa 0x205c504406d9096)))) (q (q (q (w 0x12d44c7875d0bf2 0x10041c0813701b6 0xd7c1b285cd033a 0x27e2e985db066a) (w 0x3444b783d91055 0xb844a5891502e2 0x2424388870f05ae 0x176c2e6819d04ce)) (q (w 0x101c04f40b38ba6 0x27e1af83650166 0x214c04f810710c5 0xca442b830d08c2) (w 0x216c42680971096 0x20ac2af8b04813f 0x177448484d7064e 0x2a6c5e380d1073e))) (q (q (w 0x252c48281710432 0x101c293845d0e22 0x1b41b2835f013e 0x118418688530b9a) (w 0x26442c806110aa 0x216c0118799033a 0x25c1948857109a 0x2d3a011c8511096)) (q (w 0x175c25d80c70a0e 0xfe01f874a80c3 0x25e402082910c56 0x17cc57984ed14aa) (w 0x175c299841f092e 0x740ce806110c6 0x11cc3cc82bd105e 0xca442b80971096))))) (q (q (q (q (w 0x119442a837f1256 0x2562036c85b0046 0x1cfc21f859301a2 0x1c4438a82e11296) (w 0x10142a087b706da 0x2660ce84970b9a 0xb8418f824b1065 0x16242c6809d0a32)) (q (w 0x1c443ae82670486 0x196437a894b131e 0x173404c839f0666 0x266259841f092e) (w 0x1d6c202847d0665 0x177c16b8a9b1212 0x67424b85cd0132 0x1b408385d70a66))) (q (q (w 0xda41b385090a0e 0x740308863109a 0x67442d82bd105e 0x119442a84730f32) (w 0x215c011837f1256 0x1b604b884b0652 0x74030862b10c5 0x67442d82bd105e)) (q (w 0x215442584730f32 0x8c1bf892b08ca 0x2661948857012e 0x252c38787b70665) (w 0x27625c86f91202 0x1044bc8291007d 0x27422b84ed14aa 0x1b41cb809910be)))) (q (q (q (w 0x175c299806110c6 0x107c24b85cd0be6 0xaf4417801d033a 0x25c42584730f32) (w 0xdfc495832910ae 0x216c011846510aa 0x212c23980e4807f 0xfc42c802308ca)) (q (w 0xfe24f87968047 0x18610d84cf13f1 0x1b622f851d0c4d 0x21d204bcaf708bd) (w 0xa9a04cc4010682 0xfc4029409d8442 0x27e0778aae80a7 0x22f2059c55b0231))) (q (q (w 0x160418e40d18932 0x125c21f83cd1296 0x396005802281b7 0xb9c03185b31211) (w 0x13ac388894b0b9a 0x1445e4107892e 0x125c21f410f9196 0x3f4076822c826f)) (q (w 0x50e2ed872281db 0x19f20bac4bb0279 0xb9416c8249008e 0x2bcc06a80e305e6) (w 0x194c2ed8167169e 0x174425d81750baa 0x1eca023c497083e 0x127c3e241798c56)))))) (q (q (q (q (q (w 0x1ad418441b3892e 0x11b412741ff8d22 0xe441b889368443 0x8ce27b8ab70b36) (w 0x1e8a121c2b90045 0x8cc208424b8066 0x2c01184f71606 0xabc30f8634849f)) (q (w 0xa4427b8b0309b6 0x88611087b084df 0x2c01181b70821 0xb2e2ab86b0854f) (w 0x21c311802f08bd 0x172c3cf83a10af6 0x8b4148843103aa 0xa9c2328461037e))) (q (q (w 0xbe12784f71606 0xd5459981d30821 0x21e0058023005e 0x11d44a3842f00d9) (w 0x134405d85eb0352 0x2694006857b0632 0x2c0c26d83f504be 0x106a036c00709ee)) (q (w 0x1b405a41d587d2 0x136c27b8b0303aa 0x2d615c87ae80db 0x2aac0168b3f0821) (w 0x93c27b8087139e 0x8c01780070012 0x69c0ab402f8016 0x1044043c1e91696)))) (q (q (q (w 0xbc317800b0046 0xa442188776805f 0x55e27b81bf1556 0x21b420f80650f25) (w 0x8541d2853d02ae 0x1ac419f803706b2 0x15642cc84fb09fa 0x13dc5b7887b1606)) (q (w 0x125c00580230ba2 0xde435862f10f2 0x8c01b846d02ed 0x13dc58182330016) (w 0x3745af4037805e 0x11ac43540658b9e 0x1d944a5806502af 0x21e4232886d0f26))) (q (q (w 0xdc239862f0f36 0x2c0118b6f10f6 0xbc27b8b030ab2 0x2c04383ca806f) (w 0x8c0db813e82ef 0x1dea09fc44f0016 0x14fc117806900da 0xcfc016803106aa)) (q (w 0x21dc0ec8b3309fa 0x13c418847310d2 0x9bc37284a9089e 0x4431a861f037a) (w 0x2c0c26d846d0066 0xb609f879b09ee 0xb4165837700c1 0x4431a826f0952))))) (q (q (q (q (w 0x1e6c2368033009e 0x2c27b844f027e 0x1e6a016c99d09b6 0xb4436846702ee) (w 0x1e4a016c02f006e 0xd54006402f922a 0xc605e88d6801b 0x21ba01bc00b0235)) (q (w 0xdc238883d056e 0x2e016800b0046 0x21a016c0111181 0x2e00580250466) (w 0x40a012c48708a5 0x75201bc17b04ee 0x36c017404f878a 0x174403280dd0dd6))) (q (q (w 0xbe2ed84bb083e 0x1e4a030c5cd035d 0x21ec4368b5f126a 0x220a034c2b901ba) (w 0x2d7a036c7c501f6 0x21e00880050b9a 0x36e24885dd04a5 0x8a016c02d1165)) (q (w 0x176c19a41038546 0x4fe17184588237 0x5de43682e30f8d 0x4e00b80130369) (w 0x21ba00bc56115b9 0x1194456417b942e 0x118445141a7821e 0x119445841af88d6)))) (q (q (q (w 0x13920d7c1af1142 0x11ac45641b58c2e 0x252c0b841a7834e 0x90c5d2837482e3) (w 0x47409f87e30f86 0x22bc450841f1012 0x228400880bd10d2 0x136c49984631146)) (q (w 0x2f6237862d08d2 0x6de20f84970875 0x6f600886f70009 0x15da0dfc1a5163d) (w 0xb3429e41d5845e 0x8564f3890e83d3 0x2ca2119c5b315a5 0x3fc011424389aa))) (q (q (w 0x32e24880ca81ff 0x8a079c0f30045 0x15041b6424f91ee 0x174c08d4253880a) (w 0x97e14680228237 0x9be2ee84910909 0x27aa13bc94b0a6d 0xa362e686f50ebe)) (q (w 0x128c146867b02a5 0xa8e178802282a7 0x8a0e4c1c90045 0xa9401142a18542) (w 0xa9e47a8022854b 0x8a07cc0f90045 0x3ac01140fb81f6 0x3a6074802281d7))))))))) (q (q (q (q (q (q (q (q (w 0x8a077c0ef0045 0x40401140f781ee 0xa2614480228203 0x8a145c28b0045) (w 0x74401142cb85d6 0x75e0eb802283a3 0x8a166c29505f1 0x15f401142d7941e)) (q (w 0xbae4d6802285c3 0x8a178c9c50045 0x291401142f994ca 0x31606280228613) (w 0x8a186c9d50045 0x2a54011431d8c7a 0xc865418022863f 0x8a194ca730045))) (q (q (w 0x2b2c011433394ea 0xd5632a802286a3 0x8a1aeca4f0045 0xf3c011436392d2) (w 0xdc61e8802286df 0x8a1b9cae70045 0xa5433343758dba 0xde6304802286ef)) (q (w 0x8a1c0cbad0045 0x256c01143839722 0xe1e5a98022870b 0x8a154c2a90045) (w 0xa540af43438686 0xe265d7802282bf 0x8a041c2950105 0x7940114015802a)))) (q (q (q (w 0x76e0ed802283cb 0x8a01ac0350045 0x4540114295965e 0x5960b28022822b) (w 0x8a1c6c3a30045 0x1b4011409f813e 0x1b600588b48047 0x4a1c8cbd90881)) (q (w 0x2b6a1cac4a70956 0xccc27f43a1883e 0xe8e2d489a08667 0x17f2129c49b04a5) (w 0x15c21d4c2e30b9a 0x121e2c5a70b66 0xb9c52b40058022 0x4bc0b143c98b9a))) (q (q (w 0x58e14f832c825f 0x228a14fc62b1191 0x287446643cb88e6 0x16b42db862915fa) (w 0x1cfc0a8806308f6 0xd0433d894b1326 0x1c4438787151196 0x13ac08384430e36)) (q (w 0x230c44284070a4e 0x65c24c85d10016 0xe3a031c0e105ba 0x9fc465820b038a) (w 0x38403188c90c5e 0xe3a16ec49905ba 0xb7c24b81c51686 0x18bc13f88cb0416))))) (q (q (q (q (w 0x1fc16e87c7035a 0x21b41e5811701be 0x8020e2c4711182 0x1cd40f382b10532) (w 0x1fc408812d01ce 0x63c2214201835a 0x2d240df833f0fce 0x80603f820101e2)) (q (w 0xac414784c70dd1 0x4b4073873503ce 0x204410081d30533 0xb743e381ad0ba2) (w 0x21b408b80df00fe 0x232423888c1080e 0x6b45a183cb038a 0x37c03f82dd0f8e))) (q (q (w 0x11c4460886d022e 0x106c05542018796 0x23c0a583ab074a 0x2400380f1037e) (w 0x8042468299035a 0xb743e381ad038a 0x11c4460881100fe 0x37c1e5837f10da)) (q (w 0xa0c3744007822e 0x25e415885c7040a 0x39c39a800983ce 0x22055c62f0252) (w 0x156c56e40098c5e 0xbf431488cd0cb6 0x2439a8291055e 0x2c461812d0346)))) (q (q (q (w 0xf2c3c18409033e 0x2ac436862f1192 0x45c06f84971196 0x2600384711182) (w 0xbbc314814502c1 0xa4415882af03c6 0x2ac00483c10256 0x204424684971196)) (q (w 0x45c06f84711182 0x8c43264009800e 0xdb40f5853f0e22 0x10240cf85d105be) (w 0x39e31488cc8157 0x149c1388b050ab6 0x2c461862f1192 0x1e0c204886d033e))) (q (q (w 0x11c446083cb000e 0x734055414b8012 0x24242ed88cd028e 0x240a588cb05be) (w 0x45c06f85d11022 0x1e0c204886d033e 0x11c446083cb000e 0x125c0e980aa8013)) (q (w 0x5ac0ae865a8157 0x149c31488cd0ab6 0x2ac465862f1192 0x37c00588c30012) (w 0x1c3c1886d022e 0x2623888c10796 0x232431781071195 0x102400487c700c6)))))) (q (q (q (q (q (w 0x37c0038783033e 0x21b423888c1022e 0x25c41c640078796 0x1e00380150512) (w 0xc0c13682290795 0x20ec29484c310da 0x2c461855b000e 0x2324004c4711182)) (q (w 0x18e46580e70c5e 0x1c6a055c00714b1 0xd542758177151a 0x228c17e86ef080e) (w 0x9b44088473049e 0x125c43680071076 0x59445884711182 0xa7c03181830156))) (q (q (w 0x255c33580de81cf 0x21b418188f90ed6 0x174c0b4865b022e 0x39c466800b1186) (w 0x18e03184711182 0x21b400384110611 0x93a073c0630fce 0x174c20884c105fa)) (q (w 0x2c46180e7119a 0x6a43c1826b0306 0x5dc43680071076 0x39e03187e70346) (w 0x22c417e85cd02c5 0x204420881e5049e 0x6a43c1826b0306 0x21b40bb80071076)))) (q (q (q (w 0x23040d187c7093e 0x41e03187e708e2 0x18ac5ae82590291 0x170c14782910c4e) (w 0x23344a48319128e 0x18c3f3800b020e 0xd2a073c0e70962 0x41e45882fd0932)) (q (w 0x18a40f2824f119a 0x231431788c90156 0x2c46188851022 0x21b40c184711182) (w 0x18c3f381a30f8e 0x18e1e580e71196 0x232a055c0070821 0x37a073c8c90c5e))) (q (q (w 0x11c44608117092e 0x40c58d82ea828f 0x46c3f380f31022 0x2c46180ab028e) (w 0x233414484711182 0x52607380ab053e 0x1e0a0a5c0ab0511 0x2a34131826b0162)) (q (w 0xa340a980510112 0x33c094838d01be 0x93c17e80c50562 0x18c003883b022e) (w 0x5dc05581470be6 0x5243e3819701ce 0x18e0a584711182 0x22c40cb8a8d0519))))) (q (q (q (q (w 0x3cc07c87c702ee 0x93c00a82fd019e 0x11c446080ab028e 0x1c41d806304da) (w 0x79408382ae800f 0x1f1c0cb80090fce 0x18a41b98289119a 0x230c4428811118a)) (q (w 0x2ac23888c10016 0x1c465898500c6 0x8ec01c400790da 0x140a004c1d90a02) (w 0xbc2031c54d03ae 0xc12055c127019e 0x1240f040c58986 0x39e25183a88093))) (q (q (w 0x163a083c4070731 0x8fc1d1412787f6 0x5262d58392828f 0x52e24e83770f45) (w 0x264c48a83a31301 0xe0c007415d8ab6 0x58e2ee82fa82c3 0x5ae0f78569096d)) (q (w 0x1f420bbc2c90599 0x2332068c1b301a2 0x21da0d6c8bf0022 0x74400741bf816a) (w 0x7661198ace838b 0x7860038a190f49 0x1842021c0070085 0xd740f041e58cee)))) (q (q (q (w 0x112c1cd835883df 0xca44f784ff05f2 0x7840f781d10686 0x786190830c83a3) (w 0x21b4021881103a2 0x7be105800e83a3 0x806074825f0549 0x11120dbc1b70009)) (q (w 0x81600285cd0366 0x2352039c073001d 0x127c28c423180be 0x81c007423385ce) (w 0x127c0c98908840f 0x96600588c28477 0xa2408182a3063d 0x2674306838701e6))) (q (q (w 0x97c18489b484bf 0x2a6412fc197031e 0xe041c2824e84d7 0x72416042838f1e) (w 0x1bc15686ef04f6 0x1dbc135828303ce 0xc243c88185031a 0x82a135c99d0512)) (q (w 0xc7c03f827b0392 0x281a105c26b133a 0x1f82141c18301ee 0x5214cc74d031a) (w 0xc24141829901d2 0x82e135820b0712 0x97c0c284710fd1 0x1f22141c26b0612))))))) (q (q (q (q (q (q (w 0x13409680f308e2 0xa0c190837503e6 0x60c12f826b0416 0x62418487b48417) (w 0x1f8212fc20b0322 0xe140f382a701d6 0x25244ce82b1063e 0xa2412f86c5049e)) (q (w 0x1fa212fc20b0312 0x6240ce825f0612 0x6243d3425f8416 0x62135c9b50fd2) (w 0x1ed200cc749032e 0x1e9a141c197031e 0x97a069c0d30866 0xb8c38b40e581ca))) (q (q (w 0x32214cc41f04bf 0x6543e440c996a2 0xc8415484150f0a 0x3dc09680770056) (w 0x1de238899d0306 0xc7207bc0f30029 0xa6408a419581ca 0x456459802d1182)) (q (w 0x65406780f908ce 0x39446c80f70f92 0xd8410240f788e2 0x119c23987c70ade) (w 0x1f4c00c8a770f96 0x3cc07c80e901ea 0x45c0728289019e 0xc740cb807708e2)))) (q (q (q (w 0xc3a00cc0e501ee 0x6743c2407786aa 0x67c3d340e98ede 0x1dc12740f58332) (w 0x6413580f7933a 0x3de07b84ae832b 0x93c0c680770f21 0x6407b899d0ede)) (q (w 0x3de0f386c480ef 0xa2418e82b10702 0x6540a6801901ca 0x156c39c8b36831b) (w 0x1fac3f687e7056a 0x118c0d587e30fe2 0x24c1fb8417061e 0x3c14080b10172))) (q (q (w 0x8b4026805103ce 0xbf400580e50306 0xbac16b80eb01f6 0x267415883210c66) (w 0x394144824f063a 0x6340c48077032a 0x34c07b82b0809b 0x14600c804d0512)) (q (w 0x2f400e86330089 0xc840ed81f30496 0x1eac144831d0562 0x118c3d2800b0f52) (w 0x13402880d301ca 0x11a43e240458032 0x18cc3e78527003a 0x1f343e386c5017a))))) (q (q (q (q (w 0x644231800b0f96 0x6402680d3008a 0x764ce83368033 0x21c2022c33904dd) (w 0xd44011404d8016 0x1461d080048047 0x1203bc0f501d1 0x14d404140b1818e)) (q (w 0x19603280048107 0x58a05ec1750009 0xeb400240c78b9a 0x3a622c800481cb) (w 0x1207ac13d0009 0x175410940f78a66 0xbe0178004827b 0x1209bc5cd026d))) (q (q (w 0x14bc106413f827e 0x5d633c800482c7 0xda0c4c52f1411 0x2c8c0024037834a) (w 0x6462e68218831b 0x1a20cac5a903e1 0x11c00240698b9e 0x6662eb8578808f)) (q (w 0x6ae144899d0ec5 0x107c00285cd087d 0x7c613d800e83b7 0x3a102c27d001d) (w 0x72400741cb8396 0x83613f800e8393 0x3a109c275001d 0x204007407f80fe)))) (q (q (q (w 0x1ee03d800e8103 0x3a03cc079001d 0x1d4007406f80de 0x78e0f1800e80eb) (w 0x3a0e6c1cd001d 0x1f400741d383a6 0x79e0f3800e80fb 0x3a101c203001d)) (q (w 0x7d40f9400f8412 0xcf42a484fa83e7 0x7d6382822d003a 0x13fa104c491110d) (w 0x1b9415c82bd038a 0x7419e84670e8e 0x2060408418803b 0x1cd210cc1e70dc9))) (q (q (w 0xae40e2401d803a 0x18ac386426b8dca 0x1b8437183610162 0x11cc23687350e92) (w 0x1d04116846708e2 0xf7413ac6e50016 0x9f6319822c84f7 0x59c06782d30205)) (q (w 0xa24315870d017a 0x7d424b85cd04f6 0x1d24372819d045a 0x9f613a874704fa) (w 0x85c16b81f304d5 0x186c29e81e9055a 0x70419d83af0b96 0x9f437182890c56)))))) (q (q (q (q (q (w 0x7d42f9833d045a 0x9ec00582750e8e 0xd840cc401d803a 0x7c403c80ba8333) (w 0x79c00e41c18122 0x1041598a5103d3 0x85e24b857483eb 0x2efa135c541068d)) (q (w 0xd3213ac1d3069e 0x49a015c02b0052 0x12c05b41278aba 0x74c523404b8176) (w 0x3cc08a87c88177 0x5dc4fa4115819e 0x23644f981451236 0xbf42f688d50c56))) (q (q (w 0xac415787c903c6 0x1e14064829102ea 0x4ac039807f0e92 0xb4452800b119e) (w 0x5416f85cd089e 0x22cc002886f0fd2 0xbf44bf407388da 0x98c0f3832d0e92)) (q (w 0x4b40f782070306 0x21bc00a82df00e6 0x1ce23688b3000a 0x132c0ee83910c99) (w 0x201c47880c70222 0x24044a589051712 0xb7c03986bd0d7e 0x21bc4688889002a)))) (q (q (q (w 0x229400588cf0bae 0x22cc00285cd083e 0x5d2039c7e908da 0x2e6c0b087c9030a) (w 0x81c02081e70376 0x1cc09486ad03de 0x21bc00588cf102a 0x1fa423688b3114a)) (q (w 0xac40e7800e80e7 0x78c10d40c98566 0x1bbc14782b30223 0x734039412b8ec6) (w 0x107c28688d90256 0xd8423688b3000a 0x2c46785d7114a 0x1ce40a87e910de))) (q (q (w 0x7a20a2c20503dd 0x5d64a489470522 0x1ca0c2c2050405 0x61431a41cf82ea) (w 0x98e29387b8830b 0x15343e483e109f9 0x51409482f101ca 0x25fc17e826311aa)) (q (w 0x6140ef81e70e92 0x175c0e788d90bb6 0x2c46788a506c2 0x22cc002844f005a) (w 0x7da094c07308da 0x1cc40a818583c6 0x20540948bcb0252 0x734187412980e6))))) (q (q (q (q (w 0x6120e7c8150566 0x1cc09481cf039a 0x4a60e98073902a 0x102c27981250a35) (w 0x7543c284fd067e 0x7bc0ef81f1045e 0x149c1b085d7040e 0x2c467814511aa)) (q (w 0x143446c812b024b 0x233c1b085d7102a 0x51620f80050016 0x1fa40928185040d) (w 0x22944378815028a 0x1cc03d846d1166 0x239a039c4730252 0x33c3e481bd05c6))) (q (q (w 0x93c00a835505fa 0x2c08b820b0356 0x142e6807304da 0xadc31588d510de) (w 0x11b4039886f1166 0x49407c831c824b 0x3e408a801481f3 0x49446c886f089e)) (q (w 0x1ce4378073056e 0x156c4c9899b059d 0x4560e282f081f3 0xdd2094c07f0259) (w 0xf6c22a412d83ce 0x1864452414588ae 0x1d9c45989b708d6 0x233c08e8a7f083e)))) (q (q (q (w 0x18ac46c85db0016 0x93a08ec0730f4e 0x61640a81c9061e 0x1f2407782991165) (w 0xc840f382eb003a 0x236414488150562 0xbc406782d70c56 0xaf408e87e9030a)) (q (w 0x72603987a70572 0x22cc0e7c2990f91 0x33c0e4810101f6 0x4743f4818505e2) (w 0xae415e862b11b2 0x11d207dc0730f4e 0x8e4281839b0896 0x93c0dd86ef03de))) (q (q (w 0x4540e281610c6a 0x113c40a85f301f6 0x1cc3d382b9057a 0x6140f082d681f7) (w 0x53c26687e9102a 0x11ac452862f11aa 0x235c314802d11b2 0xaf400588cf01f6)) (q (w 0x1cc3d3844f0572 0x24c0378ad8805b 0x6ec10140fb83e2 0xbbc3df4101855a) (w 0x47624684990c16 0x73404981f10479 0x15440e684fc830b 0x8bc11a81ee8393)))))))) (q (q (q (q (q (q (w 0x3240e581e883ab 0x7861e388a88193 0x23020f4c09307c9 0x9c1cf420b80e6) (w 0x5fe0bf84f0804f 0x2e404a80a30025 0x77c53d40138096 0x2562a881848097)) (q (w 0x31c51385410a31 0x28b409b40a395ae 0x2e624b894b120a 0xa82063c20b0f4d) (w 0x7c40f441378516 0xc5c5928656830b 0xfbc2e441e98422 0x8be0f482af0c4e))) (q (q (w 0x8ba02ec36500b9 0x62c3cd422f8b86 0xb645344235953e 0x1bc03c822c847b) (w 0x267411782ae845b 0x9ee24f845c845f 0x1a6213ec46b0f41 0x61c3ee427f85be)) (q (w 0x22fa0c3c2830f7e 0x2ecc0954281976e 0xa0e4ce848d0bca 0xa0c145c4670f65) (w 0x119c3d842838572 0x125c15c8283053f 0x87414781108507 0x8ba088c2af0566)))) (q (q (q (w 0xa864778aa91546 0x96a091c1231119 0x25bc4198ac30ac2 0x86c305821d0a7e) (w 0x170c14781e305de 0xbfc17e82af0566 0x5a10ec99d0602 0x77c3844017897e)) (q (w 0x3e40ae835b0547 0x174c2ad82410e72 0x24c09782c6854b 0x69402b876d05ee) (w 0x1dbc2f182870e52 0xa941388327004e 0x174c2ad8add0962 0x113c17a84670f52))) (q (q (w 0x5c00582b90372 0x1e4202bc99d080e 0x156c114409388ce 0x15c3d484dd0656) (w 0x123c246809308ce 0x15e00582b9092a 0xb6c16a8017023d 0x130c001818f15ba)) (q (w 0xbd424a848f00ae 0x101c15c81b9089e 0x15c192821c80af 0xbd424a848f091a) (w 0x101c15c81b9089e 0x119c3d740578506 0x15e15c80570127 0x1e8208fc23f0091))))) (q (q (q (q (w 0x15c15c846508ce 0xfe42b28adc80af 0x18bc02b412f897e 0x149c15c87a880af) (w 0x8a615c87a0843b 0x2c23380b5043a 0x15e23280570c5e 0x55210ec629117d)) (q (w 0x30c25f80170646 0x17844094017880e 0x5e2038017096a 0x57204bc2fd012d) (w 0xe9c1ad80970546 0x12c439c873d137a 0x5c1df825b0b1e 0x5e2038881116e))) (q (q (w 0x30e227819d01bd 0x5342f980171141 0x87453588bb00da 0x15c061862f0016) (w 0x6ba00bc46108ca 0x113c03688bb0a4e 0x1ea429387a080db 0x5c230806c82ab)) (q (w 0x1e3a00bc0570c5e 0x92c24c84670572 0x5e23082b9002e 0x92a02bc2b9053d) (w 0x8ba10ec4970572 0x872117c00b0632 0x5e00b805708c2 0x267417e811112dd)))) (q (q (q (w 0x4464ce81f680af 0x2ca00bc2b7002d 0x2ce295826d080e 0x2520fbc2b90f45) (w 0x119c4b9409585ee 0x74c1a44017802e 0x5e2318016843b 0xacc0e481e30221)) (q (w 0x1bc00e42838082 0x21bc24b887880df 0x18bc14fc86b050f 0xaca151c01708c2) (w 0xc3c08882a583c6 0x272153c99d0fba 0x96c08c85e3060e 0x156c0c5873115ba))) (q (q (w 0x7242df811c813b 0xa0c15383150aa2 0x27208cc99d02d2 0x84c5cb409d8986) (w 0x27408c87dc823b 0x125443885f30576 0x21a4203800b058a 0x1e6c437887708ca)) (q (w 0x156c0f2411990d6 0x118408c41698ba6 0x22ea08cc2a3002e 0x22d20e4c8eb092e) (w 0x10aa0f2c8df092e 0x24f208cc2a30232 0xaa600b82a38be6 0x5c1548461053d)))))) (q (q (q (q (q (w 0x250c2a740178232 0x118c00b411987f2 0xaa61be87a2802f 0x60200bc467002d) (w 0xd040c441819296 0x10fc21e85f90842 0x9d2156c94b120a 0x267410d407d80fa)) (q (w 0x9d64ce82ea8437 0xc3a159c99d0619 0x267418942b5933a 0x6ee4ce81ba8583) (w 0x4aa080c99d0201 0x26740f4412b933a 0xa144bb85ae83d3 0x153c4a08538850b))) (q (q (w 0x159c13b8832858f 0xb5409785b30e22 0x225c27281b505b6 0x130c0018303066a) (w 0xe2e885d3031e 0x1c5425f84b50775 0x1aec27581d90682 0x116c2e8855b0ba6)) (q (w 0x21c443b87bf080e 0x1e6c435887b058a 0x52c432817b10d2 0x17cc230800b089e) (w 0x130c0c581d8825f 0x66c19f884e836b 0x7343bd850300ce 0x101c15380950aa2)))) (q (q (q (w 0x21c42ad85d3036a 0x21dc06e85d10016 0x21a43cd886b058a 0x249c09784610016) (w 0x203a097c5f3127a 0x1ea40aa855b15fa 0x16b42db84210572 0x252c4c9873f087e)) (q (w 0xd04388870f0e2a 0x101c091844309d6 0x8a405a81d98ba2 0x34c4b9814b03ee) (w 0x25c0ae40d38ce2 0x3e4258835b0092 0x264c48a87290aaa 0x2c14387826504d2))) (q (q (w 0x30c40085d3080e 0x29ac45d88a100da 0x5c3d188b5116e 0x762024c4610016) (w 0xa0a036c0dd033a 0x1dbc04ac095056a 0x156c2038b0504e2 0x25e3c8800b0f52)) (q (w 0x118c04b809500ed 0x2c3d480030f22 0x48c03681550f56 0x8a42f9800b080e) (w 0x12600b8049016a 0x19c4024846312e5 0x5c2f9812f01a6 0x12623184610016))))) (q (q (q (w 0x1b62e782e70475 0x242438882e50559 0x18d204ac5d11456 0x1812024c04908c6) (w 0x16e1b2810b00b6 0x12204bc2b70f35 0xae443540498ec2 0x34e31480488187)) (q (w 0x140c26f853f123d 0xcfc1a085b30842 0x4aa07cc43d087e 0xb9407c810b839a) (w 0x252c48280b9047a 0x21e4162845d0e22 0x2c00b886510e2 0x3e615c84070ba2))) (q (q (w 0x62c11a822f0fb9 0x30c30682b901f2 0x6fc06984610092 0x34c06e80c281a7) (w 0x134c11740c388c2 0x143a069c79b136a 0x16a42d883a3023e 0x150c484804509be)) (q (w 0x64411e857505be 0x24144c9873f0f36 0x1c4438787151296 0x5c31487b109d6) (w 0x1ea429387ab0372 0x17443d784070016 0x113c06180df01a6 0x458092))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,172881056756109266926883819886846964834335),(2,8322211925),(3,14362550358),(4,8338811121961370976389),(5,231),(6,119860593467525),(7,96768164429864),(8,16979255381),(9,4868318109604165922084120947654791),(10,1212468),(11,14429167669),(12,4362502177),(14,9798992004),(17,671110017394835484),(18,29319919527919614054105110),(19,2292174755704676234238833057022001),(21,990909029164327045),(22,123151745474625),(23,38387564173822132971020313),(24,16912449632),(25,14228332628),(26,1080950232232017972),(27,544757999522153730336105742449),(29,1139528367697231896),(31,12987070831176628543513),(32,1859774),(33,117653516066869),(34,594276205999169048228114374696),(35,314468810091766587698415312928),(37,886415545135228242131799433289),(38,835648),(39,8855513638850856026253),(40,1531271707766267929),(41,126457260597391),(42,108202919607636519910301769),(43,14905541226988472623144),(45,2109625638609076273486720625967111),(46,99136086636484343516962823),(47,1843241),(48,38388006967742993730805780),(49,132504305901620),(50,12544222867120810532889),(52,628938222100504030028019179545),(54,37783433305404294717218841),(55,657605269384101928),(56,9408825870374541697177),(57,123155570753623),(58,110510113611816),(59,1008889889078911009),(60,79723788017704),(61,84121834528808),(62,9298239987571034726440),(63,84122371432488),(64,8892235975917911023656),(65,208915598762037),(67,1531277205459083284),(70,15089778950056423038980),(73,131955824656408),(74,11419342039567408552699402694987982248174288109588),(75,83566440816664),(76,812120101421570639296444309529),(77,129755862302857),(78,21104009731682277039752601360442581017),(79,9298118361792853803060),(81,8032775075259019681438149892390972),(82,42207532655818064223487422742966444168),(84,12751806599),(85,84630858139284993449574408),(86,124825649627337670324174870),(88,4685909891720541683777),(89,2576145825246059586588930526748704),(90,1080947480969355317),(92,126035128903314407644692500),(93,124259109216296),(94,4685909891720541372436),(96,126454105686088),(98,14093884494344469569567),(99,123159664394264),(100,779213455043395624),(101,37783285731457754636795936),(102,309520072839514945129158246432),(104,1135023664799686749),(109,37783211944483109334548540),(114,549486988999696413),(115,14020088513048594620445),(116,4685864854623078293529),(117,86321663205428),(118,1080981019094589574),(119,117107988783156),(121,86321931657268),(122,3579091736499086163988),(123,4353868498393769435161),(125,52291945372594961009139752),(127,117108525670452),(128,851278197249310760),(129,103366039601204),(130,7159948112750666827519011227639817),(131,106390084321065885277790281),(132,287231409033736142291944996884),(133,17114112040),(135,138552828133500),(136,11678351519),(138,9932537896),(140,314473646016451016044577366048),(141,38388006922706997792481311),(142,52896408282395678191190056),(144,19608465954859358163311341174744358932),(146,1148541060550230103),(147,111225344855152483705151561),(148,720660062952103976),(149,17114169384),(150,9060122664),(155,103366643712052),(157,76775681912113108056670382),(158,14093884498192760496175),(159,4685864854623413837849),(160,67102393593621030745907342),(161,314474553264303625318252920892),(162,12618104419007622406166),(163,7464813136390581461053062255345711),(164,6653358290175870820489749969829927),(167,4685981958111276752969),(169,37782068079683264107937804),(170,8486403077402335715352),(171,13489569856),(173,1080990367828746281),(175,623988277066311086771828523061),(176,12616892456),(177,4132561606655657492524),(178,14295441460),(179,314474553190431071833931874336),(180,314473646385435442613838282814),(181,3925101313739088668212658934113614508121653279),(184,8458052038851789578555870249385990),(185,37783470270965980770877486),(186,140198403932200),(187,1135012122142801973),(188,132501352726552),(189,6443155520),(191,9408920467961176916127),(192,567611759361705387738036258646578765545476),(194,62568294459168825069862952),(195,86871888371745),(196,33853944744784538091667500),(198,255044968012293737145826770982),(202,886442145340542829720847048774),(204,1022627332334852472087108984872),(211,16912449608),(213,17114169396),(214,1144053407936053374),(215,5772050504),(217,954848891298914397),(218,21103888044654108532788317133199319060),(219,12544308441011423191108),(220,548888),(221,12819341489),(222,12544308435513730375700),(223,131951596798005),(224,7674624745369370665000),(225,15385147571205036466236),(226,11073388584),(227,1315075283132653572),(228,9298239993615932465245),(229,95118829854760),(230,11611185192),(231,4543646026898238104786255187812372),(232,16980295766),(233,11074052136),(234,130303738839080),(235,11611185204),(237,1531274456680013844),(238,262470492295739760873408970758),(240,13577884612119143186529),(241,11745419304),(242,9298194957618987671645),(243,11208286248),(244,140204511576239),(245,12986944727637813633041),(246,6567608391626700038167),(247,96768030212136),(248,97318390079528),(249,1035923583015108649),(250,1126017017582747688),(253,954848893111279751),(254,14020097521899197399100),(255,32038895686787773401235486),(256,90170222338100),(257,96768164659240),(258,132503030833192),(259,91270472073256),(260,12987070831177366765599),(261,123159664861280),(262,132503030603816),(263,279805582297442758076450619465),(265,97318524297256),(266,314474553079777631738687881296),(267,114852565035850290759737397),(268,752181410978594856),(269,12483674284),(270,124258303909928),(271,131948912214040),(272,16912449560),(278,1080944184649654312),(280,131948912312361),(281,14020088505352818434077),(283,108203546837467422681391177),(285,309521886338924833163572387865),(286,14020088509750529450037),(287,13577312602188096593959),(288,111225344864159682557190192),(289,9408965491310919418015),(290,108203214755541697383882799),(293,14227767320),(295,1556532),(296,3991987215448883082576913226881419789734461484),(297,37783212016542351700230176),(299,2353039319605706712966174352154692),(300,14362132566),(301,279807698323500492044639010848),(302,37783433305411993446514748),(303,38388006841633956350369812),(305,2576175540341064595613143198580774),(307,106390084249001693230407705),(309,97927603583770076648087556),(311,37783211944483109334384672),(313,35062427847049946270531604),(314,103915527053364),(316,42207877481547381159018757183136473224),(317,106390084321065883868069917),(318,117108189495320),(319,85770296074293),(320,9371900838335818244189),(322,210015244501043),(323,1135030257641496640),(324,1466420),(325,139652406165528),(326,15938549880221713530900),(329,1720513054888607838),(330,117109934825524),(332,38388006850642804872552468),(335,1135030265627516992),(336,76171182108823138843197470),(337,16979574848),(338,12752117800),(339,94562295283742),(340,7822122132365992763416),(341,2109625643747527731878833028382751),(345,139100905914420),(346,12819202207),(352,140200551743647),(353,14093884494344268259387),(354,1080990367828746304),(355,38387896242242555535286345),(357,103916399468596),(360,37783433305411991298613273),(363,12617809972),(368,10671521844),(372,14020088508101261893661),(374,519972560685220440430326427030716512968734),(377,314473646569853338256736239648),(378,876630),(388,17114062900),(389,1432213955031851038),(392,139653077254168),(397,138551150108828),(400,1433652),(404,124807187562548),(407,462804790492092631454458246583918480490502),(409,107763146588212),(426,11611119668),(433,97867072053300),(437,8486204919017993150497),(438,309520072655047512638869700640),(439,689132665597231156),(440,10268745780),(441,139098758258740),(442,1359924),(444,9408524072568282841111),(445,1035942826683719814),(448,5608481308422950846488),(453,279805582297442755326731616278),(455,37782326446705681499455508),(458,1080985420899664029),(459,292183169190877664491053039648),(462,314472437607140235480142430240),(463,15053020595190753755202),(467,12101532537847171063878),(472,124826276812127629019258942),(473,1148527860974518302),(474,15237758272249611034727),(481,83567179112489),(482,4612122919273859915805),(484,14020088513048594522141),(489,10268246080),(490,12987070831176427577376),(497,1148538315798208669),(498,7637744768020833730696),(501,623991300413729154540505931863),(502,4686035998006323879967),(519,15100526656),(521,13489405976),(526,13023964331421091987516),(533,138554573062271),(534,117108659953811),(540,38388006895683748143300637),(546,314471832406338143370275766292),(550,139648178307125),(557,85768416796697),(558,12987016787981905764384),(574,3449173),(578,309521886338924840862301519904),(580,14020088513049064284205),(581,279805582297411222429939998742),(608,2576175540340363448195508410384416),(623,279808000370424893023302664236),(627,14647043593583743614985),(631,309520979644560129890420490272),(632,77078245453459833968918687),(634,15053034108739421585474),(636,14093884498193834369086),(646,314474553264173006633797427231),(652,1711436585126035516),(653,99136086636478846428848196),(658,14020088513050473570349),(674,4685981958111478079561),(675,12987079838376688607257),(689,14020088513050138124341),(695,7379368705414207340568),(698,14020088505352482988085),(706,119687567288493311217205314),(734,14020097521897922011165),(736,15385147560759206117436),(755,15385147574503101579341),(759,3514697),(763,35666890761360860283920409),(769,262470492369558262365773406226),(770,2109568691251538281200733216997384),(780,103367843513964111937658905),(795,309519165997544756919495245870),(796,1751936540138848260),(797,1769950938648330244),(806,15385147558010427047996),(809,38386973855493775927328800),(813,1144031963700273247),(821,106390084249006641368277023),(822,14294892568),(823,12618144951404268347417),(826,3350811),(829,3547421),(832,3350817),(833,3252517),(835,3252519),(843,126941712344346214680379418),(852,12986944727638753157151),(853,954875284611965077),(854,1017930077441392789),(855,3252537),(857,14942340130748496445506),(860,3350847),(883,2271892346101135253292025345753104),(889,12618144956902162473030),(914,3481959),(927,3481969),(930,124826092412252981700476978),(944,10200981545),(969,14093884498193632993367),(982,314473646385412919117069566022),(1004,12544222866020157857817),(1017,12618036865012607426579),(1024,106389641527147772022104089),(1027,12618036865013211799574),(1049,262470492037476332793191841836),(1057,1639371844329504817),(1087,123314603042287727034376258),(1097,314474553264218049228617269280),(1103,2576153251072795879983591515750420),(1129,15089828501747556081668),(1144,12618036868861838114889),(1145,12618036870511105556559),(1152,3383639),(1154,3416445),(1155,3121505),(1156,309521886338924839761984585760),(1157,38388006945224996063715360),(1159,14093884498193834369118),(1161,12544348966810663755796),(1162,3383679),(1164,14056991008397483294782),(1166,3121521),(1174,10268344392),(1175,5637734424),(1177,6443040792),(1181,17113776192),(1186,12987070831177568067609),(1188,17114218655),(1189,3416405),(1191,801728155047936024),(1202,16174252096),(1203,725166955476254736),(1207,14905541226988472623148),(1213,1873550777474744352),(1217,108203546823956623799140390),(1219,1535780805421957152),(1223,3514709),(1225,3383655),(1244,3137879),(1246,3449161),(1247,257520848090832965900827885576),(1248,257520848017045989606123896840),(1249,257520848090832965900962103304),(1262,14020592917858611003452),(1270,3514711),(1282,954875284611965065),(1286,109955995050009),(1298,97864991113246),(1299,14610298737421724516418),(1305,279807093712985204193264795680),(1307,17113776240),(1312,138546786934809),(1318,29319919505397767626555414),(1326,1711436585663029340),(1329,29319661241973535297241117),(1334,1035945576267300947),(1335,8855401035659521876039),(1340,125732639166975970152038438),(1344,886434585716887172540965371971),(1360,7261830582517546880698291272876055),(1374,125732639139953822296227878),(1376,314474553190431071832119705631),(1378,12987070831177568526368),(1383,287231409033736142291944603668),(1387,119688268305299409180672066),(1394,12987016787982040137801),(1396,12986944728737324933137),(1400,12618126954048994861078),(1404,6442975273),(1405,37782510954692559136620573),(1406,108203214796074095909396553),(1410,279807698175895011507852148768),(1411,20771581045703950444968154482511970326),(1420,29319661241973536102719517),(1421,11946811551),(1434,111225344864159680946511889),(1436,60450460408816211336028227),(1447,314474553264276597673174933536),(1456,279805884528888644087987830792),(1468,111225344864159681416372293),(1479,725163654659670032),(1487,725165861937610782),(1488,39881687938962269401209586782764736658),(1503,76171181955672715442585733),(1508,32039854985043498058162180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x114024ca0d0f41 0x1e9c15c817a808b 0x1d84231844f008a 0x30e15c8876808b) (w 0x112069c0b90e21 0x2812022c46508ce 0x7340f785030276 0x37e10882050a9a)) (q (w 0xb942b3840102c5 0x6d404a890b05b2 0xa9c0c58ac10986 0x176c06e82c701be) (w 0x118443c886b0b9e 0x2194434857f0c5e 0x2c438887b0ba6 0x5c231879b10de))) (q (q (w 0xf0c022862b008a 0x44415a82a4812b 0x1e8c001879101be 0x1e843d987a708c2) (w 0xae40dc87ab0f52 0x5c15b84630016 0x1143158095008a 0xed2001c46708ca)) (q (w 0x5e2ad89930096 0x1161b384c90f59 0x133433789b9121d 0x2de428d404b883e) (w 0x1c9c4c985ef0e72 0x100c0b440958806 0x176c41981ff0c6e 0x16f44838ae481f3)))) (q (q (q (w 0x2bc42fe411f893e 0x1c4438789051202 0x13bc583412395ca 0x48c20e84e0825f) (w 0x1fc0524123880e 0x83c0e1871080ff 0x12c4052c40709c2 0x14ac4e1414b89e2)) (q (w 0xc5413c415d86c2 0xe41a9841a82d3 0x70404881cb07ca 0xf141cb403983e2) (w 0x9aa048c197093e 0x193431c82170d8e 0x3540718113120a 0x19ac07a812f0e22))) (q (q (w 0xb7c24b85d1031e 0x15144774113800a 0x232c47581a711be 0x127c484412f8016) (w 0x1f0a0bdc5cf05ce 0x1f3c3e587d30a8a 0x1ebc2a287a08323 0x1f1c08f88a2833b)) (q (w 0x21a208fc8c9119a 0x6d643b88710a8a 0x6d415c819d0f51 0xc0e8844d0016) (w 0x706016886e833b 0x67600181d1033a 0x238447680a5115d 0x644173849f0872))))) (q (q (q (q (w 0x173c0058003023e 0x228c203817a8387 0x12ec2ed88c90f8e 0x7060e088c08397) (w 0x233446581cb023d 0x70c1f588ea823f 0xc08f800b0976 0x87c2a288b48387)) (q (w 0x45c005846d125a 0x11b40d641cb8022 0x1e940c9811e835b 0x16c4082411f8f8e) (w 0x8ec22e810596c2 0x127c1b084070a4e 0x23b445785cf05ce 0x4bc3d988e1113a))) (q (q (w 0x67408f81910386 0x1eca097c00b0006 0xdac3d787a10a8a 0x47c0c8812f0326) (w 0x7040ce800b0006 0x72c003411f8006 0x4be00181ad0006 0x18d20c8c1b510f5)) (q (w 0x47c0038073025e 0x65c3cd411f8006 0x18a408f412f8326 0xfc082806c833b) (w 0x149c1b084070326 0x137c0a3406d893e 0x264c39f8afd0c6e 0x16c42ee85df0a86)))) (q (q (q (w 0x33438787150b52 0x127c275817b06da 0x149c0c985cf05ce 0x230c3d288cb080e) (w 0xc4648007110a 0xae402640cd8016 0x1b2082c00b0f52 0x1b615c887910ca)) (q (w 0x264c39f823f0a21 0x1c5425c863709be 0x177c2a185410e1e 0xdb427580a50b62) (w 0xb9c24f817b0196 0x1b40dc87b10b9e 0x4142eb83610a4e 0x3340df812f080e))) (q (q (w 0x11b4019406d833a 0x101c0268b19020b 0x101c5318104825f 0x416036819d019a) (w 0xb9c24f85c30295 0x61c43c89490b9e 0x4bc0828183032e 0x1b4066811f0016)) (q (w 0x7a45d04105833a 0x170c14782910c4e 0x1fb4097c9490632 0x175c04884b1097a) (w 0x23744758a6f10ee 0xc066806d020a 0x1b60ce811f0016 0x1ed2066c2b90f7d)))))) (q (q (q (q (q (w 0x2c25884bd025e 0x29423680d0820b 0x3343c7827f020a 0x1f3c3e587d10b9e) (w 0x2c001806d0f8e 0x1f8a036c19d023e 0x2c25884bd025e 0x65c57d892c820b)) (q (w 0xc451810510d2 0x1b445687c30092 0x702024c19d023e 0x10a024c0490006) (w 0x10e001886d0006 0x55a036c46d0f65 0x24ba08fc2b9000a 0x1408f812f86fe))) (q (q (w 0x51e23987b2823f 0x47e021811f0091 0x21fc01082230119 0x54c1c7840d080a) (w 0x173c0708a6304e6 0x2a02010c49f05ce 0x16c42c485810662 0xf2411980210b52)) (q (w 0x263c390875d14ba 0x173c0328a630172 0x55c06b849f05ce 0x19615c800b10ee) (w 0x844c7875d0105 0x6e409780e1010e 0x8423987ae8043 0x47c021804900ca)))) (q (q (q (w 0x64c0cb84128043 0x1e3a010c0490042 0x8402480cd08e6 0x21b2010c0030382) (w 0x18c401840438006 0x3a4207404989b6 0x124173846910d6 0x1e92032c0210086)) (q (w 0x11b43cd408d800e 0x35e238879a819b 0xae4032c02100ca 0x2c23887a8823f) (w 0x15d41238636825f 0x1d7402a851515fa 0x16c42ee85df1326 0x6f407286eb131e))) (q (q (w 0x11a412580e10946 0x4bc2eb83610a4e 0x173c001808d0372 0x8402484db1266) (w 0x1eba02ac11f00ca 0x47c02a806588e2 0x4fc47040558042 0x11c43c740e1916a)) (q (w 0x15401087bf0572 0x1560e888ca8043 0x154005819110dd 0x140ab80031276) (w 0x1ea2072c00300aa 0x2c15c811f88da 0x4c02782608297 0x50410d8213023a))))) (q (q (q (q (w 0x3ec05081a50582 0x2bc0a04013834a 0x23c01c815e809f 0x392050c0fd011f) (w 0x18a403640af8572 0x1449740fb8a8a 0x55e00180af00aa 0x146c213801f0c75)) (q (w 0x6644de88f10d0a 0xf438787131202 0x149c1b089c309d2 0x3ec0ab401f880e) (w 0x2bc06380550296 0x1ec2072c0e50006 0x39605780e508da 0xc02a80050065))) (q (q (w 0x15400288bd0076 0xee07280af0006 0x1401d80af043d 0xee024800300aa) (w 0x74c1ab802b177d 0x2c0c8402b81fa 0x11ac021886f0c1a 0x86c027815e8093)) (q (w 0x7c4076803702ee 0xf8c00780130426 0xa5c34b84de801f 0x66c30280ad0536) (w 0x19c1c989bd0d9e 0x6c0ba401386c2 0x4e4292801311a6 0x19d43f981950616)))) (q (q (q (w 0x241448089930d72 0x126c36886cf073e 0x66c03389c10726 0xc6401d8021029a) (w 0x3b4047401386c2 0x3c11681e70432 0x472007c42d045a 0x5f40a0821b02b2)) (q (w 0x3c1ca80a7030a 0x4c3bd8967045a 0x21a43ee8319085a 0x21944398191058a) (w 0x1342f9814d0016 0x12c4010803b0092 0x10c25e84b90966 0x3c2038868801f))) (q (q (w 0x4e00f838a801f 0x4ac0ba80fd0071 0x1f743bd842d045a 0x4c0c1818b0336) (w 0x2ce4005819110d2 0x84021804d001e 0x782007c86f08d6 0x28200fc083123a)) (q (w 0x6942168175045a 0xde01d85f30042 0x3e06182b9001d 0xe624d84011381) (w 0x47a007c2bb001d 0x1dc4e040498016 0x2efc246805900f2 0x3f40e983570056))))))) (q (q (q (q (q (q (w 0x33401d85f302ea 0x1ecc3c8800b02aa 0x1241b084bb08da 0x101c010808d097a) (w 0x3c0638437125e 0x63c009402b8006 0xdc03b40498372 0x123402487910026)) (q (w 0x1ecc3cd82df014a 0x11b449787a90a8a 0x6e421b85cf0016 0x3c063803b011a) (w 0x4e235802b0006 0x4c007846d012d 0x4c21b821e8027 0x11d2007c469001e))) (q (q (w 0x4e0078003022e 0x1e6c3ee8b9f02fd 0x83c43d84b1097a 0x13424b8545083e) (w 0x31c04688690496 0x8400580030026 0xae4009c00f0076 0x1fac0d1817e8057)) (q (w 0xde00584b1097a 0x1704480860308a1 0x1c4438785a9017e 0x97409180db0212) (w 0x10ac4708037020e 0x29b43d488a7080e 0x2c46d81e5116a 0x3c2e785f30042)))) (q (q (q (w 0x31c01d801305be 0xde001802b011a 0x71c3ae8543042d 0xb7c043838f131e) (w 0x16c41284049892e 0x85c2fe823d0a86 0x1be437e89050e4a 0x95c1a0852705be)) (q (w 0x83c25985cf080e 0x2a82027c497083e 0x24144c985fd0b62 0xf41c986d10d9e) (w 0x124000804f100e 0x16141cf86830d0e 0xd041a284b30972 0x107c24b8257041e))) (q (q (w 0xd84203801f0496 0x6e416f85cf0a4e 0x3400440018bae 0x1c4121807b01e2) (w 0x5d42e185c70256 0x1f8c0d189490632 0x1e8431a81050226 0x17cc01080011142)) (q (w 0x6e401d8013001e 0xc015808d018e 0x600982b7006e 0xc64020821d02e9) (w 0xbc07b887b0fba 0x3c02685d710d6 0x21bc15d80430002 0x10141b481808013))))) (q (q (q (q (w 0x38c10a87ad0eca 0x12ec022879301aa 0x107c2ed855b00c2 0x24209400d892e) (w 0x4e15c80098002 0x1ea200fc00f0495 0x1e42015c00b08e6 0x11cc00987b302ea)) (q (w 0x28c34180490036 0x1c443ae88f30d52 0x21c05c898f0df2 0x125c20f82df0b9e) (w 0x2400f802b001a 0x6e400180c7011a 0xec000837f0026 0x1e4403e81748037))) (q (q (w 0xdfc00685f30f66 0xec015801b019e 0xc063808d003e 0x11cc00080130372) (w 0x12f4089400d8002 0xae23987aa8037 0x23400f801b001a 0x4c0dc8003018e)) (q (w 0xadc000837f0012 0x2643b80018012 0x1fb45c785d909e1 0x1aa40f585fd0962) (w 0x1be4388875d11e2 0x173c04380b9131e 0x3616f841f11ba 0x7ac3c48b8f0251)))) (q (q (q (w 0x140a009c7110d52 0x85c19f853f0216 0x33c00989050b82 0x22ac05888ed001a) (w 0x2374010814d14de 0x232445d81c90016 0x2405a82df0006 0x3c01d85f311aa)) (q (w 0x2405a84730002 0x600482b70002 0x3e2004c00f10d5 0x16e4122829d05b2) (w 0x1c943b5823709f2 0x234c40386fd13da 0x1a0c2928345038e 0xe7c3aa86a50242))) (q (q (w 0x176c022801715ae 0x107c2e7862d10f6 0x3741b085270bae 0x3624984a110ca) (w 0x21ea007c04b081d 0x76c375862d002e 0x4e06e85270bae 0x3c00988730019)) (q (w 0x40048043009a 0x35c00040098076 0x2004c8690012 0x2004c00908de) (w 0xae4004c00900be 0xc00387a5001b 0x3e006801e800f 0xcb4132858b0291)))))) (q (q (q (q (q (w 0x1a1c359896f04c6 0x68404185270146 0xe9c59a84f50d02 0x1ce40fe85630a4a) (w 0x5c35e87550d9e 0x53c2868045098a 0x173c0a6852706c2 0x107c0dc82df09b6)) (q (w 0x24cc2ad85db0bae 0x34007812f09b6 0xec0008009000e 0x18b418840078042) (w 0x17c0038001001a 0x19406180078002 0x462000c001000e 0xae40214007897e))) (q (q (w 0x364b280008013 0x7bc0b480c90221 0x1e4037400f841a 0x1dec4b3800f801e) (w 0x2ea009c7bf085a 0xa4c17e81f50082 0x2ba438789150762 0x2c43885d70976)) (q (w 0x167c17289dc8037 0x4f4062855902d6 0x2414387876b0f26 0x24044f683f70802) (w 0x62c30c8a4d0df2 0x4c10687dd021a 0xc1b0801b0ef6 0x21cc43285cf0002)))) (q (q (q (w 0xb4400588710bae 0x2443d84bb0bb6 0x11ac434401390de 0x18ac43580130037) (w 0x4319800d0002 0x24541428744801b 0x12ec03486eb0a16 0x176c2ea843f088a)) (q (w 0x21ec143886f10e2 0x107c06e862b0c66 0x342e88011000a 0x24000800b0006) (w 0x9ba004c2bb0572 0x11b445a400d8966 0x4e004800b0f52 0x431780090441))) (q (q (w 0x60c0078076803f 0x1e441f687b0801f 0x11b4004879a8043 0x1302017c0090496) (w 0x1cb402b81431086 0x59c003849b0d66 0x1e3c216800f0196 0x173c0dc857f0f56)) (q (w 0x12ec04885db05be 0x136c00085d7003e 0xc004808d06c2 0x92c036801308da) (w 0x82007c009005e 0x18bc036800f08da 0x24000802f0496 0x4315802f056e))))) (q (q (q (q (w 0x3c236827c801f 0x3e004824b0012 0xc0048469018d 0x17c0634013801e) (w 0x2423887a2803f 0x2400780c70026 0x4f40b1400f8006 0x1dac11e84890bf2)) (q (w 0x1be44f689050bce 0x18ac43d86f30bb6 0x107c2e880010afe 0x240468005092e) (w 0x1341b0800f0006 0x4e0018009011a 0x44415a820d00fd 0x60c0cf87eb0f0e))) (q (q (w 0x37c470804707da 0x1421b81b90c56 0xdfc001808d001e 0x236c009800109b6) (w 0x86004800b0f52 0xad40ef865b0319 0x13ec2e382af0562 0x19342ba833f0a7e)) (q (w 0x1416f8497120a 0xdfc21b800b01be 0x2404680210002 0xbe00780130006) (w 0xad410681a900fd 0x7ac32d878d0222 0xbc37c871111e2 0x125c20f800b01be)))) (q (q (q (w 0xd8405880050002 0x11d4009808d0042 0x10dc26d837f0012 0x43158003001e) (w 0x8415b80128043 0x4c31980c68027 0x4e00080030012 0x20423e833f036d)) (q (w 0x7f41ad80770eb6 0x31c24b80b1008e 0x1e843d585d10372 0x4009879b05be) (w 0x24046800f000a 0x5e400086330006 0x1e6c15b80090002 0x4c1e940218012))) (q (q (w 0x2c060402f8042 0x246201bc0210026 0x12ec02381fd064a 0x125c2e881b90bb6) (w 0x234007800505be 0x22ba007c0030012 0xac454403b828e 0x175c315803b001e)) (q (w 0x240468001006e 0x1cc01780130006 0xc004808d0042 0x423880208003) (w 0x16441fd80268003 0x40b240038b1e 0xa54077801c8013 0x4144812d022a)))))))) (q (q (q (q (q (q (q (w 0x4e227866c801f 0x45408081e7013d 0x40e2828902c2 0xae2a2892e8043) (w 0x31c3d9862f0f5e 0x1ea421b86310c52 0x10dc015402f8016 0x402015c00b0f52)) (q (w 0x58412782b304aa 0xde00081c50512 0x243d88a410041 0x4c01780548043) (w 0x21ba009c0210012 0xdc010402f836a 0x18bc235802e8077 0x118402a86310016))) (q (q (w 0x8401d8013057a 0x4c01d82bd0546 0xca427e40138042 0x81c0dd80a88043) (w 0xbb2017c1e70406 0x1c3c0868485122a 0xe44a280250b4e 0x12ec32980070196)) (q (w 0x127c0c983610bb6 0x960008308800f 0x1e3c01cc0ff0029 0x18ac03684bb0122) (w 0x31c21b892f06c2 0x175c009846100be 0x19b400580090f52 0xee000800f057a)))) (q (q (q (w 0x12f415581f902b9 0x101c3d980250f22 0x14ac01d87af0056 0x19b4063892f0f52) (w 0x2c21b8019057a 0x3c230805f0012 0xee066802b8002 0xf6015846110d9)) (q (w 0x175c00380390f7d 0x21c443d852b00d6 0x11ac315886910ca 0xac007800b0026) (w 0x1e000803b007a 0x1f72009c02b10ee 0x6441bc80250916 0x4c000800b10e2))) (q (q (w 0xf4003846b0036 0x21bc01580090076 0x1e007805f0056 0x7bc11581d50041) (w 0x4da004c001038a 0xcca007c0010596 0x71403a839b006a 0x93410d40138002)) (q (w 0x4c0f78009040e 0x3e00081c5001e 0x34a009c00500a9 0x1efc434845d01b2) (w 0x6e24b85cd08b6 0x40a010c629050d 0x415f402b8002 0xee00082888073))))) (q (q (q (q (w 0xb5a01ec00103ad 0x412740418002 0x11600082e08087 0xaca023c00104e9) (w 0x419040498002 0x13e0008354809b 0xdc202ac00106c5 0x41b940578002)) (q (w 0x18600083b280b3 0xe02032c00106e9 0x42b740678002 0x56000801480d3) (w 0x3aa011c0010045 0x41b7406d8002 0x1c600080f280df 0x2aa01ac0010069))) (q (q (w 0x403140738002 0x1d600081c480c7 0x6aa00cc0010031 0x410040778002) (w 0x1ee000816080f3 0x4b203ec0010229 0x1c23a40018002 0x1c23788a080ff)) (q (w 0x1e8c017806e8103 0x1f403d8075000e 0x1240f1810080df 0x1d401d8007117a) (w 0xb24021408380f6 0x23ac047c0df0436 0x40451b81e30092 0x2c01d800708ca)))) (q (q (q (w 0x20c009807b00ea 0x15c03c801c8107 0x1194047405780ea 0x53418d80798c56) (w 0x402b87af00ce 0x1f403d800b000e 0x11d2047c0830be6 0x18cc315825f028e)) (q (w 0xbc02b87af00ce 0x1bc047808d083e 0x33c03d8075000e 0x1f92037c08300fa) (w 0x22fc0d9811b0222 0x119431588b301be 0x2c00388b508c6 0xbc011814d0636))) (q (q (w 0x17cc03d807d00ea 0x24617e8042811f 0x22fc0d984bb1126 0x175c319862b1166) (w 0x8c0a6808f1162 0x1c45d88b5005e 0x1ec03e80750016 0x1e2047c0830032)) (q (w 0xec003810103c6 0x25e03d80750016 0x4c451384e700e5 0x5443f6847902da) (w 0x2b144a483d507f2 0x18d4455867b007e 0x1f3c14686650e22 0xd40e480b908ca)))))) (q (q (q (q (q (w 0x1c04b88d5112a 0x1ec16980750076 0x17cc00c807d019e 0x20c04785cd00de) (w 0x118c22782f50002 0x1f640458bc8807f 0x1d6c1dc847d0dce 0x7f41eb84b502a6)) (q (w 0x121417a88850f8e 0xb4c05e84971212 0x6403e80cf00f6 0xfc04785cd00de) (w 0x2302039c0830bb6 0x1f40678073039e 0x11c08b807f06fe 0x23c01f810103c6))) (q (q (w 0xec03a808300de 0x89c0c4407380f6 0x1d741dc85190117 0x1c444c784b904ce) (w 0x21c00680f502a6 0x233414087d30172 0x11c039889d11b2 0x1c315810103c6)) (q (w 0x1ec16980750076 0x173400c807d019e 0x1bc047803f0106 0x54c1db808a808f) (w 0x99c3ae87cf0a32 0x1c444c7800f0972 0x21c006807f01ea 0x225446481c90172)))) (q (q (q (w 0xb4c003804711aa 0x6403e80cf00f6 0x173403781170be6 0x3601f8083011e) (w 0xec02a806d0039 0x97c3e7400f80fa 0x23244768035083e 0x34319862d005e)) (q (w 0x1d4041808f007e 0x3603e80cf00f6 0x3400ec00710d5 0x2c0038078806b) (w 0x3c43b85f30636 0x20c006807b0002 0x18ac05e887a807f 0x21b4437879b08b6))) (q (q (w 0x1d40178057001e 0x3403e80cf00f6 0x3443b803f006a 0x3600688770c66) (w 0x904289835f004d 0x4d4099854109be 0x1cfc0a882e90a32 0x1f9433d89051326)) (q (w 0x1c6c388870f0e2a 0x34431a827b1292 0x78c2798049117a 0x404356852703be) (w 0x8c4598465035e 0xec0038881116a 0x1ec16980750016 0x342bf807d019e))))) (q (q (q (q (w 0x3c22782f50032 0x14fc09340238002 0x4c419f81dd0a06 0x1cfc0a887d9026a) (w 0x1c4438a867b1296 0x149c400805b0e36 0x1f441508499080e 0x88401881a711be)) (q (w 0x1f406782d30016 0x3c22782f50032 0x18d430680230002 0x1d408081e30092) (w 0x342bf807b0076 0x2e4203897a8063 0x17343d382a90f42 0x5bc013832c806b))) (q (q (w 0x1f8c0a882090266 0x11741fe887d0f86 0x1c4433d8267158a 0x2e4129828d0d7e) (w 0x39a013c5cd092e 0x252c48289130b66 0x14c1bd80b6807f 0x2422f8029010a)) (q (w 0x10c03b81bb0c42 0x402b807b0016 0x1f423286ad0b8a 0x54c0448075000e) (w 0xc401a80270f92 0x12431a89490362 0x8c232810103c6 0xb4c03a803b000e)))) (q (q (q (w 0x15fc03e80cf00f6 0x113c17a8019001a 0x118c000800f00ae 0x2411c809a8047) (w 0x26095807b00ea 0x15fc01984750c6a 0x1c01b8023001a 0x25431b8002804f)) (q (w 0x1324262830105fe 0x156c13189830e72 0x5c0a781df09e6 0x1ab445f852706c2) (w 0x11bc31680810202 0x175c01b88bd004e 0x22dc44088b51162 0x1d4005803b000e))) (q (q (w 0x8c006807d00f6 0xc01180128007 0x18d4004807e8027 0x17cc011800d0afe) (w 0x1d401780570026 0xa643d9400980f6 0x1f4067808d00ce 0x15c00980030046)) (q (w 0x18b403a807b005e 0x149c53c40178012 0x228c2ad85d3007e 0x98a013c8cd0f8e) (w 0x4fc3e183610122 0xd8455e40298bae 0x1f4c457803f0a4e 0x9e01385d70052))))))) (q (q (q (q (q (q (w 0x9c12c80e10f95 0x18b435684f3002e 0x3c0ef800908de 0xc009802f0202) (w 0x2c01d80070046 0x1f4067807b00ea 0x6c4374003801a 0x12443c846308ca)) (q (w 0x3c3cd886b009a 0xb4c003800100ae 0x6001800d00f6 0xe2004c0030039) (w 0x1d740a280a30d5e 0x1bac4c781ed1202 0x1e6c3df805101d2 0x15c00785d7083e))) (q (q (w 0x2194439887110da 0xdc0878009005e 0xb4c00680030002 0xec003807500f6) (w 0xaf412540018016 0x52001c0070002 0x17c000400980e2 0x3e3178092801b)) (q (w 0x1ea43d384970235 0x2c31584670f66 0x3c11080930006 0x7ec02782b4801f) (w 0x7cc23380070f22 0x10c00a8065009a 0x4005800f0027 0x7cc02781fa801f)))) (q (q (q (w 0x10c032804d056a 0x40058007008a 0x415e800e802f 0x18a4145400d801a) (w 0x1ea402c87ca801f 0x400580690166 0x3400a84650032 0x227c2d0839c8037)) (q (w 0x64261801b0932 0xc0c00a80cf0006 0x6c23387a68037 0x174197400f801e) (w 0x1c4c484894b137a 0x157c2ae81730e22 0x101c5828a3309d6 0x1ea43d387a1092e))) (q (q (w 0x3c11085cd08ce 0x9b400180190372 0x1194005800102b6 0x342bf8015019e) (w 0x2006c001057a 0xaf4006800b0026 0x36000805f0002 0x125c56780cf0029)) (q (w 0x92c002841f0b9a 0x6400380c7097a 0x402f800d011a 0x33c169802a801f) (w 0x415e800e8027 0x415e808c801f 0x4c242401b801a 0xec25d80bd092e))))) (q (q (q (q (w 0xb4009c0050bb6 0x142e680190c66 0x4a00ec01b0006 0x8c4011c0050b9a) (w 0xc00c8001003a 0x6ec09d401d8036 0xf403180410d56 0xabc58d82b5008a)) (q (w 0x2c01d8007028e 0x18ac3f882bd0c56 0x9e00e800f0002 0x9c47680250fd9) (w 0x7a00ec00f003a 0xc0118001001a 0x415e80190036 0x33c4c3843e803f))) (q (q (w 0x18400a8497080e 0x1fc42398471024a 0x107c00780190f22 0x6c00285cd003a) (w 0x1c42007c01f0006 0x33c27587d3007e 0xad40228407009e 0x11cc1578025115e)) (q (w 0x7c00e80190076 0x6c0018005092e 0x7c01d894e8007 0xc1054019801e) (w 0x34007801908e2 0x58a001c001057a 0xb0c11282490132 0x242c1798915137a)))) (q (q (q (w 0x1c3c3898ac1169e 0x176c2a3818b0986 0xa7c437879b0b9a 0x18bc231846710f2) (w 0x14ac003886b10ee 0x174c000846510d2 0x36005800310e2 0x3e00184670f35)) (q (w 0x2d3c12d83bd0139 0x3c035818b137e 0x1c43584c3080e 0x423288690a56) (w 0x21c4006855b0ba6 0x21b457c800b0006 0x5a006c0030002 0x21b400687dd08ce))) (q (q (w 0x5c4388400d8006 0x2704275805b06be 0x101c035818b019e 0x1e6c43b80150fba) (w 0x252401085cd10de 0x21e423184670c56 0x14ac00682a310f6 0xec436846510d2)) (q (w 0x21cc003886b0002 0x36005800310e2 0x4c3cd8009030d 0x175c319886f01ee) (w 0x142e6800b10e2 0x1f74003886b001a 0xf4c3cd40098006 0x21dc025814f001f)))))) (q (q (q (w 0x21c43ee84cd0012 0x21ac00680050016 0x1112004c0070006 0x21a40228361019e) (w 0x1734005887108e6 0xa7c4378009000a 0x1c435800d0022 0x2431980170006)) (q (w 0x340088634800b 0x1834003800310d6 0x16000805f000a 0x12f42fb820f001d) (w 0x107c008886f053e 0x342eb800710d6 0x18ac43b800b10e2 0x17c001800510f6))) (q (w 0xec0028a250002 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h75 h91 h96 h114 h116 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2613234 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1036 u92 92),Z2022,(R Z3184 u64 64)⟩,⟨⟨Z186,Z4081,Z186,Z186⟩,(R Z1230 u96 96),(R u101 Z2304 101),Z3475⟩,⟨Z505,Z1562,(R (R u114 Z2592 114) u122 122),Z3724⟩,⟨(R Z776 u75 75),Z1819,Z2862,Z3907⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R u128 Z3247 128)⟩,⟨⟨Z331,Z4103,Z331,Z331⟩,(R (R Z1336 u92 92) u122 122),Z2346,Z3546⟩,⟨(R u28 Z573 28),Z1609,(R (R Z2642 u116 116) u123 123),Z3786⟩,⟨Z799,(R u101 Z1889 101),(R u57 Z2914 57),Z3928⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1132 21),(R Z2141 u44 44),Z3322⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1447,Z2391,Z3618⟩,⟨Z647,Z1723,Z2767,Z3830⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R u121 Z2940 121),Z3948⟩⟩,⟨⟨⟨Z156,Z4048,Z156,Z156⟩,Z1180,(R u124 (R u108 Z2252 108) 124),Z3430⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1515,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z720,Z1773,Z2814,Z3880⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),(R u57 Z3117 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1040 u92 92) u116 116),Z2029,(R u128 Z3199 128)⟩,⟨⟨Z247,Z4085,Z247,Z247⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2320 101),Z3505⟩,⟨Z516,(R Z1574 u27 27),Z2604,Z3742⟩,⟨Z783,Z1830,Z2871,Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4014,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u121 Z2093 121),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z349 u69 69),Z4108,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2365,Z3566⟩,⟨(R u108 Z606 108),(R u28 Z1618 28),Z2654,Z3810⟩,⟨Z808,(R u101 Z1894 101),(R u57 Z2919 57),Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u108 Z2156 108),Z3328⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1475 85),Z2399,Z3633⟩,⟨(R Z669 u69 69),(R Z1737 u50 50),(R u114 Z2790 114),Z3837⟩,⟨Z920,(R u101 Z1937 101),(R u121 Z2944 121),Z3952⟩⟩,⟨⟨⟨Z160,(R Z4067 u96 96),Z160,Z160⟩,Z1197,(R u124 (R u108 Z2261 108) 124),Z3439⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,Z1520,(R (R Z2460 u44 44) u64 64),Z3690⟩,⟨Z724,Z1785,Z2829,Z3884⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u121 Z3138 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z2034,(R Z3233 u64 64)⟩,⟨⟨Z285,Z4092,Z285,Z285⟩,(R u121 (R u91 Z1277 91) 121),Z2332,Z3517⟩,⟨Z525,(R u91 Z1592 91),Z2616,Z3759⟩,⟨Z789,(R Z1842 u44 44),(R Z2881 u64 64),Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4019 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u121 Z2106 121),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2382,Z3593⟩,⟨Z619,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨(R Z826 u96 96),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1158 85),(R Z2191 u44 44),Z3339⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,Z1496,Z2424,Z3653⟩,⟨Z694,(R u114 Z1755 114),(R u114 Z2797 114),Z3866⟩,⟨(R u114 Z924 114),Z1957,(R u57 Z2956 57),Z3959⟩⟩,⟨⟨⟨Z174,(R Z4072 u96 96),Z174,Z174⟩,Z1202,(R u124 (R u108 Z2268 108) 124),Z3446⟩,⟨Z496,Z1543,(R u128 (R u108 Z2480 108) 128),Z3712⟩,⟨Z747,Z1801,Z2849,Z3896⟩,⟨(R u91 Z982 91),(R u101 Z1997 101),Z3155,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2056,Z3237⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1294,Z2342,Z3524⟩,⟨Z566,(R u91 Z1598 91),Z2620,Z3763⟩,⟨Z794,(R u108 Z1853 108),(R u128 Z2887 128),Z3923⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,(R u85 Z1111 85),Z2135,Z3318⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,(R u28 Z1406 28),Z2387,Z3612⟩,⟨(R Z640 u5 5),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1909 37),(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u85 Z1168 85),(R Z2195 u44 44),Z3390⟩,⟨⟨Z472,Z4140,Z472,Z472⟩,Z1507,Z2433,Z3661⟩,⟨Z706,Z1760,Z2806,Z3875⟩,⟨(R u114 Z928 114),(R u37 Z1961 37),Z3105,Z3963⟩⟩,⟨⟨⟨Z179,(R Z4077 u96 96),Z179,Z179⟩,Z1218,(R u37 Z2291 37),Z3454⟩,⟨Z501,(R Z1548 u96 96),(R u114 Z2586 114),Z3718⟩,⟨(R Z772 u75 75),Z1813,Z2855,Z3901⟩,⟨(R u28 Z997 28),Z2016,(R Z3179 u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1037 u92 92) u116 116),Z2023,(R u128 Z3186 128)⟩,⟨⟨Z187,Z4082,Z187,Z187⟩,(R Z1232 u96 96),(R u101 Z2311 101),Z3491⟩,⟨Z507,Z1563,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3733⟩,⟨Z777,Z1821,Z2865,Z3908⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),(R u57 Z2074 57),Z3251⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,(R (R Z1337 u92 92) u122 122),Z2348,Z3551⟩,⟨(R u28 Z577 28),(R u28 Z1611 28),(R (R Z2644 u116 116) u123 123),Z3787⟩,⟨Z804,(R u101 Z1890 101),(R u57 Z2915 57),Z3929⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4029,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R Z2143 u44 44),Z3323⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1449 21),Z2392,Z3619⟩,⟨Z648,Z1725,Z2768,Z3831⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R u121 Z2941 121),Z3949⟩⟩,⟨⟨⟨Z157,Z4049,Z157,Z157⟩,Z1182,(R u124 (R u108 Z2255 108) 124),Z3432⟩,⟨⟨Z479,Z4154,Z479,Z479⟩,Z1516,(R Z2457 u44 44),Z3670⟩,⟨Z721,Z1774,Z2815,Z3881⟩,⟨(R u91 Z967 91),Z1983,(R u57 Z3118 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1041 u92 92) u116 116),Z2030,(R Z3209 u122 122)⟩,⟨⟨Z258,Z4086,Z258,Z258⟩,(R u121 Z1268 121),Z2325,Z3508⟩,⟨Z517,(R Z1576 u27 27),Z2606,Z3746⟩,⟨Z784,Z1831,Z2875,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u121 Z2096 121),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R Z352 u69 69),Z4110,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1378 91),Z2373,Z3569⟩,⟨(R u108 Z609 108),(R u28 Z1623 28),Z2657,Z3811⟩,⟨Z810,(R u101 Z1895 101),(R u57 Z2920 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4035 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1154,(R u108 Z2158 108),Z3331⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2400,Z3635⟩,⟨(R Z670 u69 69),(R u114 Z1750 114),(R u114 Z2791 114),Z3840⟩,⟨Z921,(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3954⟩⟩,⟨⟨⟨Z161,(R Z4068 u96 96),Z161,Z161⟩,Z1199,(R u124 (R u108 Z2263 108) 124),Z3441⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,Z1532,(R (R Z2461 u44 44) u64 64),Z3707⟩,⟨Z730,Z1788,Z2837,Z3885⟩,⟨Z972,(R u101 Z1988 101),(R u121 Z3143 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),Z2044,(R Z3234 u64 64)⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,(R u121 Z1280 121),Z2335,Z3519⟩,⟨Z530,Z1595,Z2617,Z3760⟩,⟨Z790,(R Z1843 u44 44),(R Z2883 u64 64),Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u121 Z2109 121),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2383,Z3596⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨Z830,Z1905,(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R Z2192 u44 44),Z3341⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,Z1500,Z2427,Z3654⟩,⟨Z697,Z1756,(R u114 Z2798 114),Z3868⟩,⟨(R u114 Z925 114),Z1958,(R u57 Z3010 57),Z3960⟩⟩,⟨⟨⟨Z175,(R Z4073 u96 96),Z175,Z175⟩,Z1205,(R u124 (R u108 Z2269 108) 124),Z3447⟩,⟨Z497,Z1544,Z2488,Z3713⟩,⟨Z748,Z1808,Z2850,Z3897⟩,⟨Z985,(R u101 Z1998 101),Z3158,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4005,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2058,(R u128 Z3241 128)⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,(R u28 Z1300 28),Z2343,Z3525⟩,⟨Z567,Z1599,Z2636,Z3764⟩,⟨Z795,(R u108 Z1859 108),(R u128 Z2894 128),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u85 Z1112 85),(R Z2138 u44 44),Z3319⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,(R u28 Z1408 28),Z2388,Z3613⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,(R u85 Z1169 85),(R u108 Z2198 108),Z3412⟩,⟨⟨Z474,Z4148,Z474,Z474⟩,Z1511,Z2435,Z3663⟩,⟨Z708,Z1765,Z2811,Z3876⟩,⟨(R u114 Z929 114),(R u37 Z1969 37),(R u57 Z3106 57),Z3964⟩⟩,⟨⟨⟨Z181,(R Z4078 u96 96),Z181,Z181⟩,Z1220,(R u37 Z2294 37),Z3458⟩,⟨Z502,(R Z1550 u96 96),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3719⟩,⟨(R Z773 u75 75),Z1814,Z2856,(R Z3903 u96 96)⟩,⟨(R u28 Z1007 28),Z2017,(R Z3180 u64 64),(R Z3987 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u116 116),Z2025,(R u128 Z3188 128)⟩,⟨⟨Z189,Z4083,Z189,Z189⟩,Z1235,(R u101 Z2313 101),Z3500⟩,⟨Z509,Z1569,Z2594,Z3735⟩,⟨Z780,Z1822,Z2866,Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3252⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R (R Z1338 u92 92) u122 122),Z2354,Z3563⟩,⟨(R u28 Z579 28),(R u28 Z1612 28),(R (R Z2645 u116 116) u123 123),Z3789⟩,⟨Z805,(R u101 Z1891 101),(R u57 Z2916 57),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u108 Z2145 108),Z3325⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1467 21),Z2394,Z3620⟩,⟨Z650,Z1727,(R Z2776 u50 50),Z3833⟩,⟨Z883,(R u101 Z1935 101),(R u121 Z2942 121),Z3950⟩⟩,⟨⟨⟨Z158,(R Z4065 u96 96),Z158,Z158⟩,Z1191,(R u124 (R u108 Z2257 108) 124),Z3433⟩,⟨⟨Z480,Z4158,Z480,Z480⟩,Z1518,(R (R Z2458 u44 44) u64 64),Z3680⟩,⟨Z722,Z1775,Z2823,Z3882⟩,⟨Z969,(R u101 Z1985 101),(R u121 Z3132 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),Z2031,Z3211⟩,⟨⟨(R Z270 u5 5),Z4089,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2329,Z3509⟩,⟨Z519,(R Z1578 u27 27),Z2607,Z3756⟩,⟨Z785,(R Z1839 u44 44),Z2878,Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),(R u121 Z2100 121),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z359,Z4112,Z359,Z359⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2375,Z3570⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1630 u64 64),Z2666,Z3816⟩,⟨Z814,(R u101 Z1896 101),(R u57 Z2921 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3333⟩,⟨⟨(R Z455 u75 75),Z4132,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1482 85),Z2401,Z3644⟩,⟨Z671,(R u114 Z1752 114),(R u114 Z2792 114),Z3854⟩,⟨(R u114 Z922 114),(R u101 Z1940 101),(R u57 Z2952 57),Z3955⟩⟩,⟨⟨⟨Z172,(R Z4069 u96 96),Z172,Z172⟩,Z1200,(R u124 (R u108 Z2265 108) 124),Z3443⟩,⟨⟨Z492,Z4164,Z492,Z492⟩,Z1533,(R u128 (R u108 Z2467 108) 128),Z3708⟩,⟨Z737,Z1797,Z2838,Z3886⟩,⟨(R u91 Z979 91),(R u101 Z1995 101),(R u121 Z3144 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2050,(R Z3235 u64 64)⟩,⟨⟨Z288,Z4095,Z288,Z288⟩,Z1288,Z2340,Z3521⟩,⟨(R Z533 u27 27),(R u91 Z1596 91),Z2618,Z3761⟩,⟨Z791,(R Z1844 u44 44),(R Z2884 u64 64),Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),Z2112,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2385,Z3608⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R Z2193 u44 44),Z3380⟩,⟨⟨Z469,Z4137,Z469,Z469⟩,Z1501,Z2428,Z3656⟩,⟨Z699,(R u114 Z1757 114),Z2799,Z3873⟩,⟨Z926,(R u37 Z1959 37),(R u57 Z3011 57),Z3961⟩⟩,⟨⟨⟨Z177,(R Z4074 u96 96),Z177,Z177⟩,Z1214,(R u108 Z2271 108),Z3449⟩,⟨Z498,Z1545,(R Z2511 u50 50),Z3715⟩,⟨Z749,Z1810,Z2851,Z3899⟩,⟨Z989,(R u101 Z2000 101),Z3176,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2064,(R u128 Z3245 128)⟩,⟨⟨(R Z322 u5 5),Z4101,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1313,Z2344,Z3540⟩,⟨(R u28 Z568 28),(R Z1603 u96 96),Z2639,Z3773⟩,⟨Z796,(R Z1867 u116 116),(R u128 Z2900 128),Z3926⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1128,(R Z2139 u44 44),Z3320⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,(R u28 Z1411 28),Z2389,Z3614⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),(R u57 Z2929 57),Z3944⟩⟩,⟨⟨⟨Z151,Z4045,Z151,Z151⟩,(R u85 Z1170 85),(R u108 Z2201 108),Z3424⟩,⟨⟨Z475,Z4150,Z475,Z475⟩,Z1512,Z2439,Z3665⟩,⟨Z718,Z1770,Z2812,Z3878⟩,⟨Z930,(R u37 Z1970 37),(R u57 Z3111 57),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z183,Z4079,Z183,Z183⟩,Z1221,(R u37 Z2296 37),Z3460⟩,⟨Z503,Z1553,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3721⟩,⟨Z774,Z1815,Z2858,Z3905⟩,⟨(R u28 Z1009 28),Z2019,(R Z3181 u64 64),(R Z3988 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3993,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1039 u92 92) u116 116),Z2028,Z3193⟩,⟨⟨Z191,Z4084,Z191,Z191⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3501⟩,⟨Z511,Z1573,Z2600,Z3737⟩,⟨Z781,Z1824,Z2869,Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4013,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1086 21),(R u57 Z2080 57),(R Z3263 u123 123)⟩,⟨⟨Z335,Z4107,Z335,Z335⟩,(R Z1339 u122 122),Z2362,Z3564⟩,⟨(R Z587 u44 44),(R u28 Z1617 28),Z2653,Z3791⟩,⟨Z807,(R u101 Z1892 101),(R u57 Z2917 57),Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z2152,Z3327⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1470,Z2395,Z3632⟩,⟨Z651,(R Z1735 u50 50),(R Z2778 u50 50),Z3835⟩,⟨(R Z906 u50 50),(R u101 Z1936 101),(R u121 Z2943 121),Z3951⟩⟩,⟨⟨⟨Z159,(R Z4066 u96 96),Z159,Z159⟩,Z1196,(R u124 (R u108 Z2259 108) 124),Z3436⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1519,(R Z2459 u64 64),Z3689⟩,⟨Z723,Z1782,Z2824,Z3883⟩,⟨(R u91 Z970 91),(R u101 Z1986 101),(R u121 Z3137 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2033,(R Z3232 u64 64)⟩,⟨⟨Z284,Z4090,Z284,Z284⟩,(R u121 (R u91 Z1274 91) 121),Z2330,Z3510⟩,⟨Z521,(R u91 Z1591 91),Z2615,Z3758⟩,⟨Z787,(R Z1840 u44 44),(R Z2880 u64 64),Z3918⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u121 Z2102 121),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z382,Z4113,Z382,Z382⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2376,Z3583⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3817⟩,⟨Z816,(R u101 Z1898 101),(R u57 Z2922 57),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2170,Z3337⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u85 Z1488 85),Z2421,Z3652⟩,⟨Z678,(R u114 Z1754 114),(R u114 Z2796 114),Z3861⟩,⟨Z923,(R u101 Z1941 101),(R u57 Z2953 57),Z3957⟩⟩,⟨⟨⟨Z173,(R Z4070 u96 96),Z173,Z173⟩,Z1201,(R u124 (R u108 Z2266 108) 124),Z3445⟩,⟨⟨Z495,Z4167,Z495,Z495⟩,Z1536,(R u128 (R u108 Z2473 108) 128),Z3710⟩,⟨Z740,Z1799,Z2839,Z3895⟩,⟨(R u91 Z980 91),(R u101 Z1996 101),(R u121 Z3150 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z2055,(R Z3236 u64 64)⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,(R u28 Z1291 28),Z2341,Z3522⟩,⟨Z565,(R u91 Z1597 91),Z2619,Z3762⟩,⟨Z793,(R u108 Z1846 108),(R Z2885 u64 64),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),Z2117,Z3317⟩,⟨⟨Z403,Z4118,Z403,Z403⟩,(R u28 Z1405 28),Z2386,Z3611⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4041,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1167 85),(R Z2194 u44 44),Z3385⟩,⟨⟨Z471,Z4139,Z471,Z471⟩,Z1504,Z2429,Z3658⟩,⟨Z702,(R u114 Z1758 114),Z2803,Z3874⟩,⟨(R u114 Z927 114),(R u37 Z1960 37),(R u57 Z3013 57),Z3962⟩⟩,⟨⟨⟨Z178,(R Z4075 u96 96),Z178,Z178⟩,Z1215,(R u37 Z2278 37),Z3452⟩,⟨Z499,Z1546,(R u121 (R u114 Z2516 114) 121),Z3716⟩,⟨(R Z771 u75 75),Z1811,Z2854,Z3900⟩,⟨(R u28 Z994 28),Z2011,Z3178,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u57 Z2067 57),(R u128 Z3246 128)⟩,⟨⟨(R Z323 u5 5),Z4102,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1331,Z2345,Z3543⟩,⟨(R u28 Z571 28),(R u28 Z1607 28),(R (R Z2641 u116 116) u123 123),Z3784⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),(R Z2908 u116 116),Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R Z2140 u44 44),Z3321⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2390,Z3615⟩,⟨Z645,Z1712,Z2753,Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),(R u121 Z2939 121),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,(R u85 Z1171 85),(R (R Z2222 u75 75) u123 123),Z3427⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,Z1513,Z2450,Z3666⟩,⟨Z719,Z1771,Z2813,Z3879⟩,⟨Z936,(R u37 Z1971 37),(R u57 Z3112 57),Z3967⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,Z1227,Z2299,Z3467⟩,⟨Z504,Z1557,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3722⟩,⟨(R Z775 u75 75),Z1818,Z2859,Z3906⟩,⟨Z1012,Z2020,(R Z3182 u64 64),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
