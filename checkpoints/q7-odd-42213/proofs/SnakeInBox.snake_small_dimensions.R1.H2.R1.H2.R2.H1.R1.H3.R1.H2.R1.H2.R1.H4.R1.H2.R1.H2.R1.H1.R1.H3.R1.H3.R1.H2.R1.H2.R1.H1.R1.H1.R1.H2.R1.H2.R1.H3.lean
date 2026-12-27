import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2613219 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 14832803997) (lf 138548666662936)) (node (lf 7674566190327676371080) (lf 35738221977629) (lf 16712016041) (lf 14362001475)) (node (lf 720660063086346376) (lf 13490495621) (lf 16577650871) (lf 720660063086346376)) (node (lf 810742502202318980) (lf 16040714383) (lf 3424565) (lf 810742502202318980))) (node (node (lf 13221666949) (lf 93091568025198314593222676) (lf 1827023) (lf 14227767331)) (node (lf 46731190509573) (lf 139100905906333) (lf 16040911055) (lf 117661971955796)) (node (lf 88521223397525) (lf 127007083520135) (lf 139105000063196) (lf 88521223397525)) (node (lf 1035927981531652230) (lf 14698602707) (lf 3539273) (lf 1035927981531652230))) (node (node (lf 40134926082057) (lf 855784546461073558) (lf 13060772241828601151522) (lf 138549740404776)) (node (lf 117110136283269) (lf 12953575599) (lf 111830139851395718072385586) (lf 16912449648)) (node (lf 35736342732825) (lf 936859236700815496) (lf 3252619) (lf 35736342732825)) (node (lf 1532077) (lf 1108007568553951430) (lf 3228003) (lf 1532077))) (node (node (lf 15944059559941) (lf 35737953542185) (lf 9076870068535266394310) (lf 15772074038)) (node (lf 100615582834823) (lf 106115624206496) (lf 7852433461) (lf 100615582834823)) (node (lf 7084274890716363292816) (lf 14832771277) (lf 3391773) (lf 7084274890716363292816)) (node (lf 12819243183) (lf 104576584825608357357961242) (lf 9663963152) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 139103053717709) (lf 116558702215196)) (node (lf 82814444134824463330082835) (lf 106115557187741) (lf 909419) (lf 1925315)) (node (lf 87971199090824) (lf 7822338331541218279556) (lf 2040040) (lf 87971199090824)) (node (lf 30239321546759) (lf 14027448465) (lf 3408183) (lf 30239321546759))) (node (node (lf 11208302727) (lf 99517749035156) (lf 14967070879) (lf 917539)) (node (lf 99516339626131) (lf 9298010295745849426076) (lf 7584211053) (lf 136353669906516)) (node (lf 86441664369572614550798358) (lf 7896134315035445444742) (lf 137455464202462) (lf 86441664369572614550798358)) (node (lf 89464347790445215167578120) (lf 121510330785941) (lf 3342667) (lf 89464347790445215167578120))) (node (node (lf 110511187370119) (lf 1107989974220062870) (lf 129757943185604) (lf 116560312827956)) (node (lf 1237015) (lf 12819325087) (lf 2023603) (lf 1237015)) (node (lf 106113677910169) (lf 1044949476249731208) (lf 3514795) (lf 106113677910169)) (node (lf 11879686309) (lf 1108007568553853078) (lf 3506535) (lf 11879686309))) (node (node (lf 112709673787525) (lf 66524279119913) (lf 9076870068535266164902) (lf 12885450816)) (node (lf 118209782145171) (lf 581699) (lf 7986798679) (lf 118209782145171)) (node (lf 811043) (lf 14832738445) (lf 3490079) (lf 811043)) (node (lf 11745419407) (lf 14698569883) (lf 92369177608216) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 9298154428528259072156) (lf 10603749406)) (node (lf 10403111059) (lf 106115557138605) (lf 2056427) (lf 16644595832)) (node (lf 120407194820755) (lf 56629748359175) (lf 2072827) (lf 120407194820755)) (node (lf 100617059377319) (lf 941365585509941392) (lf 3375425) (lf 100617059377319))) (node (node (lf 11208417415) (lf 93694038668630720082395158) (lf 14967087265) (lf 100066832859176)) (node (lf 99516339658901) (lf 34638576148511) (lf 7584194609) (lf 136353804124246)) (node (lf 8191210140627843104910) (lf 99135754491495030974873608) (lf 135255903944894) (lf 8191210140627843104910)) (node (lf 128104984289445) (lf 117112082825364) (lf 3359063) (lf 128104984289445))) (node (node (lf 92919001325701) (lf 31339772813337) (lf 1892455) (lf 136351522422836)) (node (lf 47832447049751) (lf 7084410014100092207262) (lf 1859795) (lf 47832447049751)) (node (lf 106113677893785) (lf 1794253) (lf 3522833) (lf 106113677893785)) (node (lf 12684992677) (lf 5839167513) (lf 3252619) (lf 12684992677))) (node (node (lf 43432789811215) (lf 66524816023577) (lf 62129454243881) (lf 117660629778496)) (node (lf 6715326495144419672198) (lf 1630403) (lf 16712130791) (lf 6715326495144419672198)) (node (lf 10773096719422698307588) (lf 100949364644900102929432590) (lf 3408169) (lf 10773096719422698307588)) (node (lf 1450033) (lf 68725718556701) (lf 10201096216) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 93089501971846011145191444) (lf 1827035) (lf 12214255651)) (node (lf 29139004497941) (lf 139101174472877) (lf 16980484269) (lf 117661166649416)) (node (lf 981886983818403986) (lf 127007486189767) (lf 2056379) (lf 981886983818403986)) (node (lf 127005875364007) (lf 5839151123) (lf 3178821) (lf 127005875364007))) (node (node (lf 1122313) (lf 93696104730989123407757334) (lf 14899970208) (lf 117659019165736)) (node (lf 117110136316053) (lf 12953575611) (lf 1007715) (lf 16643981419)) (node (lf 18144022470673) (lf 114912455614601) (lf 8389533761) (lf 18144022470673)) (node (lf 1044931881915957384) (lf 6376054867) (lf 3391835) (lf 1044931881915957384))) (node (node (lf 110511187435657) (lf 66524816023607) (lf 108203214782563847118569510) (lf 13087719478)) (node (lf 118207768879251) (lf 106115691421857) (lf 8121131093) (lf 118207768879251)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 3408153) (lf 106113677861009)) (node (lf 15906349229) (lf 8120868937) (lf 3416479) (lf 15906349229))) (node (node (lf 927837191354310790) (lf 16845873339) (lf 15638257865) (lf 138551351017536)) (node (lf 84626873552489231146975240) (lf 117111747322053) (lf 2023639) (lf 84626873552489231146975240)) (node (lf 12148088997) (lf 14027448463) (lf 3244331) (lf 12148088997)) (node (lf 62126769446929) (lf 139103053766869) (lf 117657945423896) (lf 62126769446929))))) (node (node (node (node (lf 1106053) (lf 797232803100295312) (lf 16980353229) (lf 86871887822876)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 15638012073) (lf 14362894422)) (node (lf 87971199107220) (lf 14295867589) (lf 2039929) (lf 87971199107220)) (node (lf 1368103) (lf 1712209) (lf 3473717) (lf 1368103))) (node (node (lf 13221798021) (lf 103915996881045) (lf 14966972575) (lf 14362001443)) (node (lf 46732801187861) (lf 7084401006900703232156) (lf 16040911023) (lf 126458065109076)) (node (lf 103914654638235) (lf 127008023109831) (lf 139105000063164) (lf 103914654638235)) (node (lf 1384489) (lf 14430134419) (lf 3162443) (lf 1384489))) (node (node (lf 84122371432583) (lf 1107989974220161190) (lf 1892579) (lf 100067638165556)) (node (lf 6641530511650192507012) (lf 12953575583) (lf 2056439) (lf 138555109113976)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 3293443) (lf 35736342700049)) (node (lf 1532079) (lf 999917328870719638) (lf 3309923) (lf 1532079))) (node (node (lf 24740957921293) (lf 35737953542169) (lf 9076870068535266394278) (lf 12214730806)) (node (lf 118207768879239) (lf 106115489988768) (lf 2023543) (lf 118207768879239)) (node (lf 303139) (lf 15906513101) (lf 3440925) (lf 303139)) (node (lf 11879702671) (lf 14967087323) (lf 116557896908816) (lf 11879702671)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 121510330736797) (lf 117658213859356)) (node (lf 10134659219) (lf 139101174472891) (lf 876643) (lf 917571)) (node (lf 17044376608787) (lf 1630279) (lf 2056315) (lf 17044376608787)) (node (lf 56628540153895) (lf 14027432137) (lf 3473719) (lf 56628540153895))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 14967038159) (lf 16643981347)) (node (lf 117108525670547) (lf 9298023808193998979228) (lf 7584210993) (lf 138552693194836)) (node (lf 86441664369572614550765582) (lf 8486430125394151096454) (lf 137455464202430) (lf 86441664369572614550765582)) (node (lf 89464347826474012186542088) (lf 121510330671253) (lf 3490127) (lf 89464347826474012186542088))) (node (node (lf 110512261111943) (lf 9076653868811560468630) (lf 129757943185572) (lf 117659824472116)) (node (lf 30238650343447) (lf 12819292335) (lf 2056419) (lf 30238650343447)) (node (lf 10805829785) (lf 12175328519692063703106) (lf 3547567) (lf 10805829785)) (node (lf 12685025453) (lf 9076798001593970114710) (lf 3539303) (lf 12685025453))) (node (node (lf 918828892453707908) (lf 66524279119897) (lf 9076870067985174806694) (lf 13087801408)) (node (lf 100615985488007) (lf 680003) (lf 7986798647) (lf 100615985488007)) (node (lf 1351717) (lf 15906480269) (lf 3522847) (lf 1351717)) (node (lf 16040452263) (lf 16846119067) (lf 98966247473176) (lf 16040452263)))) (node (node (node (lf 1409392645) (lf 12550856883) (lf 1826911) (lf 136350046027806)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 68727060930637) (lf 16912449603)) (node (lf 120409073901723) (lf 56630687948871) (lf 16980599003) (lf 120409073901723)) (node (lf 100616656707719) (lf 1728595) (lf 3408193) (lf 100616656707719))) (node (node (lf 13355901063) (lf 93696104730989123407855654) (lf 14832771233) (lf 105564391079976)) (node (lf 117108525703317) (lf 34638307647519) (lf 958515) (lf 138552827412566)) (node (lf 8191210140627843072142) (lf 114912455614661) (lf 1126035162746568894) (lf 8191210140627843072142)) (node (lf 792726454291169416) (lf 990909030104334484) (lf 3473751) (lf 792726454291169416))) (node (node (lf 110511187370117) (lf 66524279136309) (lf 108203214782563847118798918) (lf 138550545711156)) (node (lf 47832446984199) (lf 1581121) (lf 1859763) (lf 47832446984199)) (node (lf 10805813401) (lf 1695939) (lf 3358995) (lf 10805813401)) (node (lf 11611185293) (lf 8120885321) (lf 3449251) (lf 11611185293))) (node (node (lf 96216999387271) (lf 66524279021593) (lf 66528037642313) (lf 15772155968)) (node (lf 7895918115861830975622) (lf 1728707) (lf 16712130775) (lf 7895918115861830975622)) (node (lf 99517413531813) (lf 14027448519) (lf 3424553) (lf 99517413531813)) (node (lf 35737416572945) (lf 14832853205) (lf 13087473688) (lf 35737416572945)))) (node (node (node (lf 10000375941) (lf 93091568025198314593337380) (lf 14967038159) (lf 12885426211)) (node (lf 46731190542357) (lf 139101174472861) (lf 1135037413930401964) (lf 13422690376)) (node (lf 981886983952621714) (lf 113812943986823) (lf 2072701) (lf 981886983952621714)) (node (lf 127005875298439) (lf 14430150867) (lf 3375433) (lf 127005875298439))) (node (node (lf 22541666230281) (lf 93696104730988573316399126) (lf 122060556337312) (lf 15771959336)) (node (lf 99516339626117) (lf 106115691372719) (lf 1007699) (lf 16644923512)) (node (lf 35736342749213) (lf 128107132035269) (lf 8121098305) (lf 35736342749213)) (node (lf 1044931881915941000) (lf 5839151175) (lf 3440987) (lf 1044931881915941000))) (node (node (lf 110512261243017) (lf 31339772715033) (lf 131407277777095) (lf 109963377180726)) (node (lf 87421443301511) (lf 106115624304816) (lf 8121131061) (lf 87421443301511)) (node (lf 10805780625) (lf 1679437) (lf 3473689) (lf 10805780625)) (node (lf 15906218125) (lf 5704851481) (lf 3441021) (lf 15906218125))) (node (node (lf 1187857) (lf 12819325083) (lf 15638257833) (lf 13422362691)) (node (lf 88520954929301) (lf 13758963909) (lf 2023607) (lf 88520954929301)) (node (lf 11342749829) (lf 14966972615) (lf 3309867) (lf 11342749829)) (node (lf 106114751783081) (lf 121510733455517) (lf 15771828248) (lf 106114751783081))))) (node (node (node (node (lf 1204357) (lf 864788446912544912) (lf 14832738461) (lf 10469269532)) (node (lf 7674638256168252833928) (lf 68723570810909) (lf 1117020816129196200) (lf 15436636262)) (node (lf 84122707067016) (lf 117111747289221) (lf 16712122600) (lf 84122707067016)) (node (lf 30239724216359) (lf 62127843385361) (lf 3506485) (lf 30239724216359))) (node (node (lf 7231862348606289805445) (lf 103366241173668) (lf 1826975) (lf 15435874339)) (node (lf 99516071190675) (lf 9298023808194401697948) (lf 16040714415) (lf 15772319828)) (node (lf 121506572230805) (lf 118211393151111) (lf 139104999932092) (lf 121506572230805)) (node (lf 89462576903014139050622984) (lf 1744981) (lf 3244363) (lf 89462576903014139050622984))) (node (node (lf 110510650499207) (lf 1107989974220161174) (lf 15906709701) (lf 105565196386356)) (node (lf 7822122132367603810436) (lf 105015911309471) (lf 2023651) (lf 7822122132367603810436)) (node (lf 106113677910173) (lf 1044945627757707400) (lf 3326211) (lf 106113677910173)) (node (lf 128655344124076) (lf 1108007568553951382) (lf 3359079) (lf 128655344124076))) (node (node (lf 42333143965709) (lf 66524816023605) (lf 8781695141208057757862) (lf 136351656640566)) (node (lf 118209782161559) (lf 1597507) (lf 8121147479) (lf 118209782161559)) (node (lf 319523) (lf 14832738501) (lf 3490077) (lf 319523)) (node (lf 16040468655) (lf 14832853147) (lf 136349106503696) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 12282405043) (lf 139103053717661) (lf 136349911810076)) (node (lf 10403094675) (lf 139100906021045) (lf 1941739) (lf 1597552)) (node (lf 32437673631771) (lf 47834058006599) (lf 8389615707) (lf 32437673631771)) (node (lf 56627600613383) (lf 14027432081) (lf 3506487) (lf 56627600613383))) (node (node (lf 10134610055) (lf 103366241058964) (lf 14967038111) (lf 16912449571)) (node (lf 117110136283283) (lf 1564735) (lf 7584194665) (lf 15772336214)) (node (lf 88521357615255) (lf 8486466157489704943750) (lf 137455464071358) (lf 88521357615255)) (node (lf 89464347826477860678582280) (lf 120960574963908) (lf 3391829) (lf 89464347826477860678582280))) (node (node (lf 84122371432581) (lf 35737953558581) (lf 127558517031076) (lf 15772057652)) (node (lf 47832447000599) (lf 12819292319) (lf 2056403) (lf 47832447000599)) (node (lf 10805829777) (lf 1695949) (lf 3383707) (lf 10805829777)) (node (lf 11879686285) (lf 5839167561) (lf 3482023) (lf 11879686285))) (node (node (lf 17043571204103) (lf 35737953443865) (lf 1908841) (lf 109964048269376)) (node (lf 118208171532423) (lf 811075) (lf 7986667575) (lf 118208171532423)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 3227941) (lf 29140078370853)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 100065759117336) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 52232909938719) (lf 11274616867)) (node (lf 1220629) (lf 139101174472885) (lf 68727060930605) (lf 16913031292)) (node (lf 837756402579759250) (lf 56630687883271) (lf 16980598971) (lf 837756402579759250)) (node (lf 127005875314855) (lf 5839167571) (lf 3440961) (lf 127005875314855))) (node (node (lf 13356032135) (lf 93696104730989123407855638) (lf 14899970256) (lf 13087604776)) (node (lf 99516071190661) (lf 106115691405495) (lf 1007735) (lf 136354877866086)) (node (lf 1318945) (lf 110514274869385) (lf 8389599345) (lf 1318945)) (node (lf 1044931881915957412) (lf 120960574849172) (lf 3539287) (lf 1044931881915957412))) (node (node (lf 110512261111941) (lf 35737953558569) (lf 108203214782563847118798886) (lf 105565330604086)) (node (lf 87421443301523) (lf 96716463925156082222497824) (lf 1728691) (lf 87421443301523)) (node (lf 10805813393) (lf 1794255) (lf 3490067) (lf 10805813393)) (node (lf 15906218149) (lf 5839069209) (lf 3375485) (lf 15906218149))) (node (node (lf 113809185431687) (lf 12819341499) (lf 62129453998121) (lf 12885819456)) (node (lf 7896026205551422750854) (lf 1613893) (lf 16712130743) (lf 7896026205551422750854)) (node (lf 95119098552453) (lf 14966989007) (lf 3457321) (lf 95119098552453)) (node (lf 62126769446953) (lf 16980353243) (lf 109961363914776) (lf 62126769446953)))) (node (node (node (lf 11074117765) (lf 93091568025198314593337364) (lf 1827031) (lf 1597475)) (node (lf 46732801155093) (lf 139100905971885) (lf 62129856897103) (lf 136352864600136)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 8389615677) (lf 85837127663781805736280084)) (node (lf 819750800968704134) (lf 14698586323) (lf 3408201) (lf 819750800968704134))) (node (node (lf 40133852274697) (lf 105015642742935) (lf 14899871904) (lf 11275206696)) (node (lf 117108525670533) (lf 12953575607) (lf 1007667) (lf 16913358972)) (node (lf 18144022437905) (lf 128107132035209) (lf 3187075) (lf 18144022437905)) (node (lf 10994736881380318609442) (lf 6376054855) (lf 3318163) (lf 10994736881380318609442))) (node (node (lf 6198790635083801870468) (lf 66524279136297) (lf 131407277777063) (lf 116560447045686)) (node (lf 100615985504407) (lf 106115624304800) (lf 8389566549) (lf 100615985504407)) (node (lf 12953329817) (lf 5167947789) (lf 3490073) (lf 12953329817)) (node (lf 1433647) (lf 8120868889) (lf 3539325) (lf 1433647))) (node (node (lf 82209907429036952849055752) (lf 16845889723) (lf 128108608430249) (lf 14227767363)) (node (lf 84122774184073) (lf 14295834821) (lf 16577781975) (lf 84122774184073)) (node (lf 12148121765) (lf 16040714439) (lf 3375413) (lf 12148121765)) (node (lf 106114751783057) (lf 14832804045) (lf 10201464856) (lf 106114751783057))))) (node (node (node (node (lf 1597573) (lf 3691421747) (lf 16980353181) (lf 10469531676)) (node (lf 1204243) (lf 106115557187765) (lf 893035) (lf 1925187)) (node (lf 87971199107208) (lf 14295801989) (lf 2040054) (lf 87971199107208)) (node (lf 56628003282983) (lf 14027448521) (lf 3359031) (lf 56628003282983))) (node (node (lf 10134560903) (lf 103366241173652) (lf 14967070935) (lf 1925155)) (node (lf 117108257235091) (lf 9298023808194401632412) (lf 1076488969238724782) (lf 14227996756)) (node (lf 121506572181645) (lf 127008023044231) (lf 139104060407996) (lf 121506572181645)) (node (lf 89464347826477860678582308) (lf 102762974726246480931749908) (lf 3293515) (lf 89464347826477860678582308))) (node (node (lf 92919001325703) (lf 1107986125593821334) (lf 15906414757) (lf 12080144436)) (node (lf 7822230220957683957892) (lf 12819325111) (lf 2023635) (lf 7822230220957683957892)) (node (lf 10805829789) (lf 1044949476249747592) (lf 3350935) (lf 10805829789)) (node (lf 1417261) (lf 1108003719927611542) (lf 3457383) (lf 1417261))) (node (node (lf 95117487743109) (lf 31339638497305) (lf 9076843046387410583718) (lf 138550679928886)) (node (lf 100615985488019) (lf 565315) (lf 8121147447) (lf 100615985488019)) (node (lf 417827) (lf 15906611405) (lf 3522845) (lf 417827)) (node (lf 12819226791) (lf 14967070875) (lf 10200834072) (lf 12819226791)))) (node (node (node (lf 106662426886276) (lf 12550840499) (lf 139103053652125) (lf 10603487262)) (node (lf 14161191059) (lf 139100906021021) (lf 1958123) (lf 16643981379)) (node (lf 50029859676187) (lf 56630687899719) (lf 8389615675) (lf 50029859676187)) (node (lf 56628540137479) (lf 14027399313) (lf 3522871) (lf 56628540137479))) (node (node (lf 13355835527) (lf 1499191) (lf 14967087313) (lf 98967321215016)) (node (lf 86321931657349) (lf 35738356211743) (lf 7584194641) (lf 14362214486)) (node (lf 105014166282391) (lf 1646665) (lf 137454927200446) (lf 105014166282391)) (node (lf 89464347826477860678565896) (lf 120960574963860) (lf 3490133) (lf 89464347826477860678565896))) (node (node (lf 110510650499205) (lf 31339772813353) (lf 129757540286628) (lf 12080513076)) (node (lf 47830836371475) (lf 12819226783) (lf 2056371) (lf 47830836371475)) (node (lf 12953329823) (lf 1679555) (lf 3440913) (lf 12953329823)) (node (lf 15906250925) (lf 8120885333) (lf 3391859) (lf 15906250925))) (node (node (lf 25840603766799) (lf 66524816023593) (lf 62129454243913) (lf 116561118134336)) (node (lf 118209782145159) (lf 1614019) (lf 2040055) (lf 118209782145159)) (node (lf 29139809902597) (lf 1695823) (lf 3375401) (lf 29139809902597)) (node (lf 16040452239) (lf 1810525) (lf 105563317338136) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 14967070935) (lf 12080021539)) (node (lf 29139004465171) (lf 106115557073053) (lf 16980484301) (lf 116561655005256)) (node (lf 981871590655615122) (lf 118211393167559) (lf 2056411) (lf 981871590655615122)) (node (lf 100617059360903) (lf 6107619411) (lf 3547567) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 93696104703966975552176150) (lf 122060556337312) (lf 116559507521576)) (node (lf 117108257235077) (lf 106115691405471) (lf 974899) (lf 1925232)) (node (lf 18144022470681) (lf 128107132035271) (lf 8389599297) (lf 18144022470681)) (node (lf 1044928033423917192) (lf 1761367) (lf 3359067) (lf 1044928033423917192))) (node (node (lf 92919001391241) (lf 35737953558553) (lf 108203214755541699262988326) (lf 12214362166)) (node (lf 100615582834835) (lf 106115691421873) (lf 1126035161941164210) (lf 100615582834835)) (node (lf 12953329821) (lf 1794243) (lf 3375385) (lf 12953329821)) (node (lf 12684992653) (lf 8120885273) (lf 3391869) (lf 12684992653))) (node (node (lf 96217938911367) (lf 12685107355) (lf 16712016103) (lf 136352327729216)) (node (lf 1253401) (lf 11953832472922519257092) (lf 2023655) (lf 1253401)) (node (lf 99517145063557) (lf 16040730831) (lf 3522857) (lf 99517145063557)) (node (lf 62125695639569) (lf 14832853149) (lf 116558433779736) (lf 62125695639569)))) (node (node (node (lf 11074183301) (lf 93091568007182266614972436) (lf 14967038111) (lf 13422362659)) (node (lf 29139004465157) (lf 139100905971869) (lf 62129856897071) (lf 138551887888456)) (node (lf 85837127663781805736230924) (lf 118210990497927) (lf 114852565098911132447113276) (lf 85837127663781805736230924)) (node (lf 1035923583082487942) (lf 14295916691) (lf 3457353) (lf 1035923583082487942))) (node (node (lf 40134926016521) (lf 135801968320663) (lf 14765654176) (lf 136350717116456)) (node (lf 117110136348821) (lf 106115691307167) (lf 811059) (lf 16643981424)) (node (lf 18143888220177) (lf 1044949476249747652) (lf 3227907) (lf 18143888220177)) (node (lf 1433773) (lf 103367511432038389123694614) (lf 3514795) (lf 1433773))) (node (node (lf 7379454313395251101828) (lf 66524279136281) (lf 131407143297191) (lf 117659958689846)) (node (lf 118208171548823) (lf 869299194305052832) (lf 8389566517) (lf 118208171548823)) (node (lf 12953329809) (lf 14027432133) (lf 3375389) (lf 12953329809)) (node (lf 11879702695) (lf 8120770585) (lf 3383707) (lf 11879702695))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 16712016073) (lf 14228676692)) (node (lf 88520954912905) (lf 117111478853765) (lf 16577781943) (lf 88520954912905)) (node (lf 12148056197) (lf 16040845519) (lf 3391797) (lf 12148056197)) (node (lf 106114751766697) (lf 16980353237) (lf 136349643374616) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1613782590c61 0x1b1e021804d001d 0x90612084c90491 0x712124c20d0489) (w 0x3a15cc2b90582 0x89a364c04900a6 0x10ac1e046cb8526 0x16c2367c4f90d9b)) (q (w 0x177c2c345b18bbe 0x175e2ec85d68da3 0x1b4e26384cd0a51 0x486090808d0229) (w 0x1b56210841906b1 0x1b5e29084cd075d 0x1b6606882070469 0xf1236dc5110a41))) (q (q (w 0x2d400746dd89f2 0x36c00746df814a 0x131c1e440d581aa 0x106c18b80db8786) (w 0x30417f83b08787 0xadc15f81c48793 0xafe0bc81b6856f 0x14922b0c5d90ac1)) (q (w 0x2e41d746e18a22 0x1b962ec85928dc7 0x1602373c2950dc1 0xc7c01b45818ba6) (w 0x1ba6368857c806f 0x17642d646eb8466 0x1bb6129821e8b5b 0x15fa377c31d08cd)))) (q (q (q (w 0x864372c2d50dca 0x1bce18e83c68de3 0x148a37ac2f90759 0xc7c06d46f78a22) (w 0xe9a37dc41d0df3 0x1b442c846fd89b2 0x16542c082208dff 0x160637882d50966)) (q (w 0x7122cac4c9044d 0x13bc28246f183fe 0xbe617c83b48e03 0x862376c2070dd9) (w 0x1aa210cc2210966 0x1592110c6510172 0x7540e244b38a92 0x193c05c86a68a93))) (q (q (w 0x15ec2de85a68acb 0x141a381c1bd0696 0x13d428344f389e6 0x1c1e056800e8e0b) (w 0xb82384c2950a49 0x1bb2385c1490586 0xeba375c2530dd6 0x139c375470d8736)) (q (w 0x13ec12246eb840e 0xa7e14f85248e1f 0xeba388c5150389 0x7240e24713881a) (w 0x1c5e2ec857e8e2b 0x161238cc691001d 0x7122d7c5af0b7e 0x574322471b858e))))) (q (q (q (q (w 0x1c7e0ae86708e3b 0x10e2390c4170df1 0x1712391c14b07fe 0x144c1f647258bbe) (w 0x15ee2bd81bc8e4f 0x1b82394c4ef0a0d 0xf9421c472b87fe 0xa7e203829e8e5b)) (q (w 0xd62102c1c90409 0x812397c3e306ca 0x9040dc81b70596 0x14b40f684a6840b) (w 0xd6436a85170a52 0x17f2398c3870716 0x36400747338a76 0x2c4084473581c6))) (q (q (w 0x35c007473782a2 0x304383473981c2 0x1cee17e83b08e0f 0x1cbe1d8872f075d) (w 0x15c239ec3030759 0x16d22bfc57f0bb2 0x1cfe2c783bf0a96 0x14a23a0c2fd0899)) (q (w 0x174429f47438a22 0x1d1e00085790e8b 0x112422681d50935 0xa3414e81c48e93) (w 0x43a285a48e97 0x1d3610682288e8b 0x8923a7c4970891 0xa840e2475182fa)))) (q (q (q (w 0x151c2a2428f851e 0x151610984d68543 0x168c29e859905ed 0x13b436c42f78696) (w 0x151e28c81c48a7b 0xb8c1708297056d 0x14fc0004599828a 0x77c16d45418a82)) (q (w 0x83411245a383ce 0x15de2a585768db3 0x3a2a5c54b0b1d 0x1d1c0de458f8422) (w 0x1d4e0be86d88e8f 0xd2a0dec5790379 0xa1c0e245798b4a 0x1d5e00f82268eab))) (q (q (w 0x87a3acc1d1044d 0x167a10fc4e1013a 0x1264225459f8b9a 0x1d762e685748eb7) (w 0x12442a3475f8ab6 0x58c0b3821e8a8f 0x19541368630843f 0x95c12d86328ec3)) (q (w 0xabc11c42578ec2 0x1444295476189da 0x8e425b82308ec7 0x8e6183844c8463) (w 0x12de2a68587046d 0xeb22a6c3070769 0x134040458785fa 0x1d9e2ef856e8ecb)))))) (q (q (q (q (q (w 0x4223b4c39b0789 0xa443aa476b80b6 0x1db60bf82288eab 0xa9615281c10555) (w 0x1e2155c6e90439 0x7c00741e983d2 0x1d5436c82270116 0xd41788199041a)) (q (w 0x1dc623f85088edf 0x1d543b9c7530389 0xb740fe87548eeb 0x126415c477785c2) (w 0x144414a852305ba 0xb8c10082b88ef3 0x134c227477b85ba 0xae40be81cf044a))) (q (q (w 0x8923bec2dd05c6 0x73c29184cf0392 0x13cc1ea865e8eff 0x96c3b887050cb6) (w 0x8343ab86d88cb7 0x1e0627d82428eaf 0x1c0a3c1c7550576 0x7123c2c10d021e)) (q (w 0xad415d878782fa 0x96c33286d90d76 0x1e2613982670ca2 0x96c332820d0f02) (w 0x1e0c13982670ca2 0x194410686770d76 0x9cc32d866504ce 0x128c0e2465b84b6)))) (q (q (q (w 0x7940e582028f07 0x1dd23c5c2e105ba 0x1dd612481e7056a 0x914074817f0e31) (w 0x89c3aa819703ce 0x140410686bb0452 0xe8420b83c08f1b 0xe1c1c583590f1f)) (q (w 0x1aa41ed869d0682 0x1aec06080150042 0x19443c685010d22 0x3a41d183c68f1b) (w 0x1aec3ba47918a02 0x3a438c47758a02 0x1e343ba80310f27 0x72411647758ca2))) (q (q (w 0x1074296478d85c6 0x1ac23cac501057a 0x99c38286770eea 0x1e223bac65b04e6) (w 0x99c32881e70eaa 0x1cba3c4c2730d76 0x3cc1cf85310842 0x1aec1db80f7029e)) (q (w 0x1c623cbc6770d22 0x1e5c1704799873e 0x89c3aa81eb03be 0xc41e886a90e0e) (w 0x19dc34886bb048a 0x19443c484fb041a 0x196c13982670cee 0x11dc282465b8eea))))) (q (q (q (q (w 0xa2414b81c48eeb 0xa5e212852c8513 0x1dd232dc7050cb5 0x1ca433244f189e2) (w 0x96c139865b0eeb 0x96c13987748cb7 0xdec20e832c8f13 0xc40f581990a62)) (q (w 0x13ec15e82490486 0xa1c38286bb038a 0xbc4139820d0522 0x1c1432847978f12) (w 0x99c3c487970f37 0x1e6a3c4c65b04e6 0x67a3cbc27304ce 0x90c01881df0ede))) (q (q (w 0x13ec15e824905b6 0x1e5c10687050d76 0x1e2432d82730346 0x196e12d82730eea) (w 0x1dbe0198035048d 0x1e623c4c4110869 0xbf411483b102fe 0x1c1412b47078e0e)) (q (w 0x9cc32d867704af 0x79c0cf465b8346 0x1e6601481068f2f 0x91c122876f0f2d) (w 0x8a23b7c0e5078e 0x1e5e05a8109002e 0x147a3cdc4cf0a55 0xe2c21f44a98952)))) (q (q (q (w 0xf823cfc4030f3b 0x177c2af47a1821e 0x43c3d0811d0b6e 0x17342e34397872e) (w 0x16de20d843c8abf 0x171e20b83f70871 0x1e122e2c7670b89 0x1bc3a3476780de)) (q (w 0x4ac086810b00da 0xe9a036c1390252 0x5402f406f8b5e 0x41c08182470052) (w 0x41c00a8102821b 0x40c05286c68f47 0xb82363c15b020e 0x80417147a583be))) (q (q (w 0x1ddc16082b90eaa 0x66412147a782be 0x1cbc1e785f68333 0x107407985f90116) (w 0x14c42668421084a 0x90c0f581970a56 0x1d5415d84fb0492 0x17b410685fb0be6)) (q (w 0x17fc13485eb04ba 0xaec2d18780832f 0x17ac12e85ed041a 0x101c062472f84d2) (w 0xc004852507fe 0x1e0615a81c4818b 0x1ea627d82bd0485 0x1ea23b9c2b50ee5))))))) (q (q (q (q (q (q (w 0x9742f687ab841a 0x17b23d6c2690bd6 0x1cbc2fd825d0ee6 0x17fc0cb82690bd6) (w 0x5400b822c8ee7 0x13fc04582488f5f 0x9223d8c19f001e 0x1ec401887b389f6)) (q (w 0x1dcc36c8227003e 0x8340cb872f0f5a 0x9a412e85eb0bda 0x68c2f985ef0bfe) (w 0xb720cbc7290cb6 0x1ecc330465b82ba 0x77c3aa86bb04ba 0x1d52397c15d05c2))) (q (q (w 0x1b7c34487738f4a 0x196c0ae872f0062 0x1cbe0ae81028d13 0x1d542a3848f0a55) (w 0x57411f82e103be 0x1dca11fc72f0522 0x57412e823f0cc2 0x8fc35d8772847f)) (q (w 0x8fe0ae865b0d12 0x40410680290339 0x1e6436f4101844e 0x1a440ae81a30202) (w 0x4060f386bb0eaa 0x8f432dc0310339 0x14d4331468983ce 0x198c3bc86668cc7)))) (q (q (q (w 0x97415e815d0cc2 0x68c11f86890202 0x198211fc7ab0203 0x1c52330c6bb04ba) (w 0x83c171871583c2 0x119a397c227045a 0xa443c647738056 0x4ca3d5c2b90f1b)) (q (w 0x574170407780ee 0x1eb614a86668267 0x2023d8c0b90761 0x1ac01682030712) (w 0x73c07e86df06b2 0x1cbc20183f503c2 0x149429182e305ba 0xb60ae8295053e))) (q (q (w 0x9f401686c70405 0x2d40f0877f038a 0xa5416e872f05c6 0x57432c8667005b) (w 0x1a4401686c284fb 0x5740d1827d04ba 0x163a016c7290cc2 0x9c13ec2270f5e)) (q (w 0x163e14980b10e6e 0x13dc23584cb0a55 0x199e26982248cb3 0xbec19d86d50879) (w 0x113c26287308e6f 0x132c29747318682 0xbec39b86d50896 0xd9c21f47318e62))))) (q (q (q (q (w 0x1964398849b0716 0x88c15c82e103ca 0x112a111c2910eaa 0x1cdc0be81cf0cce) (w 0xb74171877d0572 0xf3434e42238446 0x1a4428d82230cb3 0x1cd401880330d62)) (q (w 0x42405a82210dbe 0x1a440ae8217020e 0x8a2111c7290cc2 0xe6c3d8473189a6) (w 0x1df60f2852a8e6f 0xd9c3d7c363087d 0x64398844f0936 0xa840004731802e))) (q (q (w 0x47400987448543 0xc543c2807d0696 0xefc24a84af0626 0x16ec2d9851f0f42) (w 0x17342ed854f0ac6 0x6a42b985750ba6 0x112423c86b50316 0xe2c17d843f06ce)) (q (w 0x142c20986d506b6 0x1a4435c852b0a62 0x4e4276862b0d1e 0x47c03187848027) (w 0x1e822a7c139023a 0x17442d2834b0a1a 0x153c05080010a7e 0x16cc1df8313062a)))) (q (q (q (w 0x174c2e685630b76 0xd6c0d485730aea 0x1ad420986d50316 0x1ae426184f70a5e) (w 0x13b4315868f0d22 0x4a050c39507e2 0xe54050852b0996 0x118a009c4dd07e2)) (q (w 0x11c435a844309ee 0xb840f2801308da 0x179435482b903ba 0x1a440ae80590e0e) (w 0x1e9c02f40138072 0x8a40b586bf0026 0x184c35880870422 0x1cc406a8735001e))) (q (q (w 0x1e34306827f0eaa 0x9c080858f04fa 0x5740d180c901fa 0x1994348851b0cc2) (w 0x36a009c2230e52 0xf3435840a1883a 0x1b24015869d0142 0x40c05282210dbe)) (q (w 0x1a440ae82170026 0xb72009c2230e52 0x198a06ac27f055a 0x4e016801304ba) (w 0xb615d87a50485 0x4c07ec729047d 0x4060cd82468027 0x1aea0cdc2bd05c1)))))) (q (q (q (q (q (w 0xa4417082b90e52 0x4c0f8815d05c6 0xb8c33187ac8353 0x6a412e81f102ba) (w 0x1c6a009c01301fa 0x14e435f40fd8596 0x1db20d4c0130cee 0x77607087390dbe)) (q (w 0x14ac111c1eb0485 0x8fe27d85110596 0x83412481e7048d 0xa3411f81c484fb) (w 0x83435d8315853a 0x4c33b82550cca 0x15221adc1a90d86 0x8fc1248523058e))) (q (q (w 0x89407d84fb0a22 0x83435d835b044e 0x4c33b82550cca 0x43207dc1a90d86) (w 0x1b1c05286c909f6 0x1e5c39c8103020e 0x83434881a301f6 0x4c33b82550cca)) (q (w 0x43627f819881f7 0x1954106866b03b9 0x4c07d826f04ba 0x6a63ac82288333) (w 0xa7433c85350ce9 0x92407e820d0ea2 0x1b720eec67309f6 0x77432a42c7883a)))) (q (q (q (w 0x4c07d826f04ba 0xc07a40138332 0x7dc33a40f5800a 0x4e394801281f7) (w 0x9020ccc0b50ed9 0x3f412441dd83be 0x1a40f4876486b7 0x90c29686d50842)) (q (w 0x13ec1ad406989f6 0xd6e15e87b283d3 0xc520cbc013032d 0x7dc3534315841a) (w 0xb143c3453f8bc6 0xf5434e42c58492 0x17fc12d866487ab 0x3cc01882428a93))) (q (q (w 0xc5429c860081e7 0x9542f685fb0bfa 0x158e009819704da 0x7a407e808b01e5) (w 0xedc2fd817d041a 0x83411386d909ea 0x17fc12a85ed0ac6 0x4c0cb826f04da)) (q (w 0x39c075800e81e7 0x39c13e82c481cf 0x158c3ab86d901e6 0x17fc27a85fb0be6) (w 0x4c12a85ed04de 0x17e2073c19704da 0x9b42ff80e709e6 0x4e009819704de))))) (q (q (q (q (w 0x1d8a073c3ff075d 0xb840f280eb89f6 0xa6414581c50576 0x1934137871d0c8a) (w 0x151a079c01304d2 0x14d4327419783ca 0x9a400980f30ca6 0xa6414581c481e7)) (q (w 0x9b615e82dc84ab 0x9a4137871d0c8a 0xaa2079c0f30026 0x1d8a137c1bf0386) (w 0x1e6a162c25503ca 0xaf4170802d03ca 0x14b41c686d48ac7 0x151c101821300d2))) (q (q (w 0xb840e58563038a 0x1aec0d182bd05ba 0x1944130867702ba 0x1ce407080dd0026) (w 0xb82034c0f30d22 0xaa206ec2bb03ba 0xa2412a81cb0426 0xaf416e82e1048a)) (q (w 0x19dc0ae86bb01ba 0x3cc009865104c2 0xc3c35a406980d2 0x1a627d806881e7) (w 0x1f20eec0190761 0x1c14034426180ca 0x158e2cb856a80d3 0x976328825d0c85)))) (q (q (q (w 0x974134824f0cc9 0x1a600980690e52 0x9762f582730ca1 0x99e13482670bfd) (w 0x1a4009872904ba 0x1a629d86c08027 0x111c114425d8a6e 0x1b8c1da86d709aa)) (q (w 0x113a134c0b907fe 0x14b2139c5210996 0xb262a381c50592 0x1cbc267848d0a45) (w 0x111e14a82dd044e 0x14be29784c30a61 0x14c63bf87110a49 0x129a196c2f10659))) (q (q (w 0xbc419544a7891e 0xca617883288657 0x126a184c2ef0611 0x13d4282449b891a) (w 0x15ae05886ca89eb 0x5c2220c48b0881 0x136c376417182c6 0x15d626d86ea8ae7)) (q (w 0x1dfa2c7c0d10ec1 0x10541cb45a5853a 0x62a18000872f 0x2222a1c5530111) (w 0x169c1a540898aaa 0xd2e2d4834a8aa7 0xf821b8c5ab06e1 0x170422043e18b72)))))))) (q (q (q (q (q (q (q (w 0x11062e184408aab 0x150a260c5cf0981 0x17641f045438bbe 0x13062ec84c087c3) (w 0x15a22aec5bf0ab9 0x16fc04445698b7e 0xdc62df83708113 0x15422b3c5970acd)) (q (w 0x17442b645518b2e 0x15562e885548adb 0x154a000c5bd0001 0xd4c00745538b7a) (w 0xbce179800e86a7 0x3a177c2ef001d 0xb9400745978c3a 0xbc6178800e85cb))) (q (q (w 0x3a1a7c34f001d 0x18d4007435786ae 0x16a633f800e8b4f 0x3a2d5c66b001d) (w 0x1a3400745b98d2a 0x16f6341800e8b77 0xd62007c685001d 0x1c1ac400d801a)) (q (w 0x2e0058358800f 0x15521acc1690881 0xb5c162444182d2 0xb5e280876e858b) (w 0xabc29e86ff05a9 0x2c00687188aab 0x1c622dfc6bb000e 0x2a2e0c0e101ae)))) (q (q (q (w 0x1c3a2e1c4190842 0xf4c34b45cd81fa 0x7b416845cf879e 0x174628887430a5a) (w 0x150a2e9c1770451 0x4aa2a1c20b0216 0x4ac03881290ece 0xa0412685548253)) (q (w 0x81c155853c8257 0x1766157824d0aab 0x176e07080d70b4d 0x65e29781cb032d) (w 0xb0c17082dd0a5a 0xb822efc4f9085a 0x95416285eb8582 0x7f41008780858b))) (q (q (w 0xb822f9c2e305ba 0x9540fe85fb8576 0xb1416e45f38be6 0x187600f8224858b) (w 0x149c29281cf0e21 0x61c0c687468c6b 0x636288852c830f 0x7f610081fd0389)) (q (w 0x190e0b28163034d 0x10b627c842d0319 0x16fa326c4f90319 0x62c22b4655884e) (w 0x2b406082e48cc3 0x19ae18d83408cc7 0xeba33fc3670a49 0x342d546838182))))) (q (q (q (q (w 0x8da2d5c0070016 0x3b437c46858312 0x1a4607787928d1b 0x89a34ac3250015) (w 0xb340c646c1841a 0x1b1e14a86c0859b 0x1492364c2950db1 0x8ae14a822b099e)) (q (w 0x6b2365c31d08c1 0x16aa36ac55b0eba 0x13541e245ab8ce6 0x1b5e06582368ce7) (w 0x16f236fc00d05e1 0x1ab400680070016 0x1bb615d82da8dd7 0x1a4628086910789))) (q (q (w 0xf1a37cc0ad0e75 0xf1e280831f01de 0x14ca2aec55d01f1 0x133c11446ff86fa) (w 0xc5c18f86de8e0f 0x198627586608dbf 0x1adc006800b0b75 0x1c6e05682f08e23)) (q (w 0x6721e4c39b0791 0x1c76233846103d6 0x1cbe1a38019067d 0xec207dc1f301f5) (w 0x187411340ad815a 0x1cc60f684a68c3b 0x1bda326c64d0e86 0x9c1a0467f8cfe)))) (q (q (q (w 0xc7c07780da8e6b 0x1d161d182f28e73 0xbc23a3c1910485 0xff41f9808b000e) (w 0x1d5e01983ad0762 0x108c3acc3870879 0xda4093806a8847 0x20404181cd0036)) (q (w 0x20e1bd832c8037 0xb8c0f085a50405 0xc743c84127852a 0x14c05a8108839b) (w 0x1d9621885248ec3 0x8342e681d50ded 0xc5631d83150db2 0x83418a81990bb5))) (q (q (w 0x31c004805e862b 0x176e3d18103020e 0xb1615e84fb0589 0x994319815d0c76) (w 0xc5431787050c7e 0x1d41c4801a862b 0x169c093800b0086 0xa5405280b505ba)) (q (w 0x100c1fa863b088e 0x1d6394863e8037 0x18c400d862f04a6 0x784298401b862a) (w 0x18bc14a82dd05c6 0x6c394863f04a6 0x6e18a86310c76 0x49e31986c500e9)))))) (q (q (q (q (q (w 0x49a00dc3150036 0x6e18a801b02ba 0x18fa080c4ff0201 0x6c32087290a6a) (w 0x1c14318401b8c7a 0xc560148772824f 0x14c612380290209 0x422362c4990a45)) (q (w 0x12417946d9809a 0x40c01381088ecf 0x1dce262844c8edf 0x88a3bfc4430891) (w 0xbf41da422383da 0x11741bf84a68f03 0xaf43b1818d047e 0x67a11fc7a909f6))) (q (q (w 0x1034370445d8062 0xc42d347858536 0x1e1e12282430116 0x151a3c6c39b0759) (w 0x3f4297852d0446 0x1e4e14887508447 0x83430e87870d81 0x10741eb86388c3b)) (q (w 0x83414884fb0446 0x6c2f4825f0c62 0x187231dc0750c76 0x1d230ec2bd09f6) (w 0x17a430e863104be 0x149a03ac63b0036 0x944093425f87fe 0x1d4317826b0c7e)))) (q (q (q (w 0x17ca03ac01b0bd2 0x95c31f412782be 0x17a403a863304e2 0x1cd41e1401b8036) (w 0xeac1fe800b070e 0x10d203ac31f07e6 0x59c1194257870e 0x841d7423382ca)) (q (w 0x57421c4271875a 0x2dc04682e48757 0xf941f383aa8be7 0x18be29a868a8c3b) (w 0x24407846318d26 0xfa421c82c7029e 0x1a021f4c3e507ce 0x17c41f4863b87ae))) (q (q (w 0xfa6394868f0c3a 0x187605e82ff0769 0x1a2a360c2fd0cf5 0x1ca434787358a76) (w 0xfa61f486690f0f 0x13dc250831908c1 0x10dc1c580068633 0x10de06f841f0786)) (q (w 0x14ba230c7350cd1 0x1c17247978842 0x16bc37e479b801a 0x81c0518281043a) (w 0x136412c82e705d6 0x16be180834084b3 0x46413b827b05b9 0x574046812504f7))))) (q (q (q (q (w 0x9ee0ae827a824b 0x9ee13d84070c61 0xf6434083c30cf5 0x28c10e46fd879e) (w 0x9ec04881028f43 0x45a092c15d024a 0x118213dc1510292 0x602092c3e9024a)) (q (w 0xffc31847a783aa 0xf4c38686808f5b 0x17cc1da86c10be6 0x9ec02981088be7) (w 0xf6433d427b85ca 0x9ee081809104f6 0x10e2360c4fd0de5 0x9ec33e46f3883a))) (q (q (w 0xfa409285f302ba 0x10dc08b427b88c2 0xf6405786810cf6 0x9ec04682e5079e) (w 0x1a1c2f9867d02ba 0x236092846107d2 0x19ea057c3cf0cf9 0xf741ef867d0e76)) (q (w 0x19f41cd8680824b 0x4961ee83d7024a 0x126428882990a45 0x107429682b904f7) (w 0x14d4349851109f2 0x17c431d86870d16 0x144414f408d811a 0x2360468460853f)))) (q (q (q (w 0x10f21f4c4990ded 0xdf43a144378712 0x28c037821c8a47 0x1be17382eb09c2) (w 0x17ce1d783650761 0x34429e84ed0e7d 0x10743088681055e 0x104c17582e9084a)) (q (w 0xbae394868e85d3 0xff41da408d811a 0xf0401983c48c23 0x3b419280da8e1b) (w 0x101c20181170016 0x1cc429643258012 0x1cfe27787318a52 0x712396c3e70e59))) (q (q (w 0x1de34382b700ee 0x1ece28a83eb0231 0x10e23dac0b30e25 0x46408a83e7029e) (w 0x1e1c334852504ee 0x23400487b307fe 0x1e1e394868f015e 0x1b823dbc4cd0a49)) (q (w 0x101c39a86690536 0x1cd6394868f0f0e 0x10ec1e583630d29 0xfac08d841f01da) (w 0x2426184cd0a2a 0x55c14d85270a4a 0x45a08dc687080e 0x149208bc3e7083e))))))) (q (q (q (q (q (q (w 0x1ecc08c83e784ee 0x1dc14c85248233 0x1de076814f0226 0x46403b83e70229) (w 0x1de00481170f66 0x45c03b83e50649 0x118400486870236 0x1ca434787350d02)) (q (w 0x13343864077811a 0x1ebc293408d8986 0x45e20f868c81db 0x18c208cc2070439) (w 0x1de394868f00ee 0x46e1c582fb0681 0x24a192c0b90f01 0x36405282110746))) (q (q (w 0xf0c390800a8127 0xf9e1cf83ae87cb 0xfae343800b0f35 0x38c18f811b07c9) (w 0xf3c340411b8092 0xf96343811b063f 0xbf41f583870cd5 0x19f419283f307fa)) (q (w 0x126a1f2c04907ca 0x9422781db83b6 0x13441cf82f302fe 0xbf405c83ff0f62) (w 0xc7a192c32507fa 0x11861c38341062e 0x18c433483f50455 0xb9405a817f0a76)))) (q (q (q (w 0x1dc1e786810126 0xc9433e846107d6 0x1a4a115c68b07ca 0xda41b5853504e6) (w 0xb9405a817f004a 0xd2423c832d0126 0x1184115838b0682 0xf94192867d00ee)) (q (w 0x24c18f422b8d16 0x19f4115830105ca 0x8ae1f28077064a 0x2bc18fc39f0e75) (w 0xb9405280930d02 0x1dc1f2822b00a6 0x22c04782c68127 0x24c1ee85f0811f))) (q (q (w 0xe6c03a83ac815f 0x49434386630c76 0x17c4057867d05fa 0x105c39340758126) (w 0x1d41ef867a8127 0x19a40ae8446815f 0x1a2c31786930a76 0x19f2057c0af0be2)) (q (w 0xf7c1ec85f10172 0x1d603a867b015e 0x2be20b841b07d5 0x49620c851707d9) (w 0x8ae1ba83770a5d 0x19a2192c70d05e1 0x54c0ae860704b2 0x1be142806e84b3))))) (q (q (q (q (w 0x100c20286930c0e 0x14c2d743e587de 0xc5c07180d905ca 0x181c1fb83eb0dfa) (w 0xf6433d869300de 0xf742f883cf0d02 0x1eb433e83e507de 0xfaa230c20704a6)) (q (w 0xf9423083f50b6e 0xf7434085f104b2 0x81c3d6867d079e 0x19ea12cc3ef04a6) (w 0x19f41f583d9070e 0xf961b083ff07ea 0x181c1c383f707d5 0xfbc1ec806f0cf6))) (q (q (w 0x1be1f2869306c2 0x96403787ad0cf9 0xb92037c253040e 0x36c07180d904e2) (w 0xf4c2f886810736 0xe1c1b9867b07be 0x191c037843506ea 0x5743ce42598842)) (q (w 0xba420c866907d6 0xf4c1eb867b0be2 0x964323806f04a6 0xfaa172c65700ea) (w 0x1a041cd84170e7a 0x964323806f05ca 0x1482172c65700ea 0xd8c174c3ad099a)))) (q (q (q (w 0xe7439343e586be 0x10d431883e507d6 0x1bc03b825905ca 0x96632b80750c8e) (w 0x1bc03b83a10249 0x1a0432b80750c8e 0x1de12c867d079e 0x1bc03b825707d5)) (q (w 0x19ec32b80750c8e 0x2bc12c867d07b2 0x96433e83cf0d02 0xf3c20e868080ef) (w 0xe2c21a82590cfa 0x19f41ec867b00ee 0x1d4323806f04b2 0x126a037c2eb0cae))) (q (q (w 0xe84386407583b2 0x2be1d186c080ef 0x1e3212cc32b0781 0xe841e242e585fa) (w 0xfae288879485d7 0x134422687a70891 0x149e1c3834888c3 0xb122dbc195036d)) (q (w 0x14d4334869302ba 0x181e03786870a76 0x41a317c0a7063d 0x38429846318092) (w 0x18ee382806e8a63 0x181e34786070d15 0xeb2323c2bd0481 0xffc36d465787fe)))))) (q (q (q (q (q (w 0x181e31d86068cc7 0x14a231dc05b020d 0x74c0c04669883a 0x19ee0bc874c83a7) (w 0x19f633b85390d85 0x342d446818d7e 0x16a6352800b000e 0x36c1e283270e89)) (q (w 0x83c112432789fa 0x7ec378468782f2 0xdf4015832c8d17 0x1512346c33f0692) (w 0x53c2ef44ff89fe 0xfd41d080928a8b 0xe1c1c5800a8127 0x3ae07e80ea8bbf))) (q (q (w 0x14840ec82750389 0x1c38846938a4a 0x13e43c746958d6e 0x1bc61fe86f48d83) (w 0x15b4069868502e1 0x62bd81bd0002 0x34e0f78381094d 0x7d422b85c50c85)) (q (w 0x11dc3128629061e 0x5c60b4816508da 0x165a0f7c4810c29 0x83407080d70332) (w 0x13a4187845683eb 0x174a0b4c16902ca 0x14dc30d44578182 0x15b629a86288a6f)))) (q (q (q (w 0x1716382857b8c56 0x190a2e9c1790d91 0x83411f468583ee 0x18a211fc5c50c5a) (w 0x1c1431585c58a76 0xafa11fc23f0c36 0x2d42cb8193008e 0xafe33d823f014a)) (q (w 0x1bd605280b50b2d 0x1bf610682750449 0xa743aa85370c59 0x5e437e81c5044a) (w 0x834124827d0c4e 0x6da124c7050c56 0x3f20bbc177002a 0x165c01381b702e6))) (q (q (w 0x8fc313823d02ee 0xf7431041738116 0xc42cb845702ef 0x92404581730486) (w 0x179c382862b041a 0x5ce33d84fb057e 0x3bc07483c90b2d 0xf7430f86230c42)) (q (w 0x1c1431583df07ae 0x9f40fa85e7047b 0xf1c02e41f589f6 0xf7431083c90736) (w 0x5cc382862b0bce 0x165c0e6819e8493 0x3940298049048e 0x7d40b9820d0492))))) (q (q (q (q (w 0x10bc1a441738a02 0xe6c3b482fd0b0e 0x18ac1ee823d0c42 0x736280823f0e0a) (w 0x394082811b0de9 0x73631381cd0bce 0xf7419a80ad0c41 0x165c2f383a30f22)) (q (w 0x5cc022804f00b2 0x5ce382862b039a 0x1b8c1e284310205 0x1884072839b0172) (w 0x187c1ef83d90bce 0x1c14315850102e6 0x14c293800682e7 0x131c1cf85310b2e))) (q (q (w 0xbf41f983fd0f62 0x188430f80b90f02 0xf5c1e783d30bce 0x83431381730c46) (w 0x5ce11f87050c56 0x165a0e6c56d0c59 0x7d62e1800d000e 0x41c02380430405)) (q (w 0x1bd42d281e101c6 0x57422382e305ba 0x13cc315423d852a 0x13e420e818c847f) (w 0x8f42e2861a8493 0x1354114423d847e 0x9a41e78620847f 0x1ca4315823d0c46)))) (q (q (q (w 0x9a62128722847b 0x1c005800d0b2d 0x1c242668586853b 0x5dc2e2861b07fe) (w 0x187a0bbc23d0bce 0x8f42f3817707be 0x18ac236870082ef 0x1c0431542bf82ee)) (q (w 0x11fc315433582ee 0x8da1e3c33502ee 0x188c27683c9819a 0x6ac2b786d109e6) (w 0x96c1e3861f0082 0x18640b1816702ca 0x18ac11e85e702e6 0xcd40f782bf02ee))) (q (q (w 0x1c020b9c1770c56 0xe6c39d41778902 0x183c156842c8357 0x59c0b286d70466) (w 0xafe27b8762847b 0x73219ac4430d95 0x5ce394862b02e6 0x1a1a0e6c39f0df1)) (q (w 0xbf41d94287850e 0x10b60ab843e878f 0xf22218c7290af5 0x185c0b3816504a2) (w 0x11fc27a43c982e6 0x186431382c488af 0x185c132861b04a6 0x99430d815d02e6))))))))) (q (q (q (q (q (q (q (q (w 0x9ac2f381730c2e 0x9961e7862a84a7 0x9920b8c1710c3d 0x11fc0b842658e52) (w 0x93c0f741718e02 0xb820f7c1730c2e 0xab40f885e102b2 0x8cc32186850bce)) (q (w 0x172c2a585770792 0x189430f861b02d2 0x11dc23f81710c52 0x18640f781770c2a) (w 0x5a6380846d0e0a 0x18b20b8c40d0a49 0x994310843104d2 0x59411b80d10c1e))) (q (q (w 0x39a0f7c5e702ce 0x25413f83ff0f6e 0x162438b85730436 0x18840b1816703de) (w 0x136c218862d04ca 0x5cc30b81690c56 0x7c61ba843e83df 0x7d2119c15d0756)) (q (w 0xdfc24b84190c4e 0x76407e80eb031a 0x189c27d86e10db6 0x10c431680eb87fe) (w 0x7bc30c82650c42 0xf24075861883df 0x9fc10d857d0da2 0x58c0b383ff0dc2)))) (q (q (q (w 0x10c431682650c42 0x185c0b4862b09b6 0x18ac12981ef02e6 0x185c218862d02d2) (w 0x11dc31540eb82e6 0x3ac274862509ca 0x139431584e30a0a 0x13cc31140eb81d6)) (q (w 0x189c14e416981d6 0x2be06c80ae83df 0xfd4201837703dd 0x5741d58529087a) (w 0x186c27c8511083a 0x18ac07586230a76 0x18820f7c62902d2 0x86c10f827f02e2))) (q (q (w 0x9ac26d816302ce 0x5cc30b81690c56 0x14ec3ca861a82cf 0x5a431580eb0c46) (w 0x7d628881718c52 0x144411e86e902cd 0x188c0fa861909ce 0x7bc2f3826b01d6)) (q (w 0x5cc30b81690c56 0x15d40b8861882cf 0x59420e818d055a 0x179c0b386050132) (w 0x185c0b4862b03de 0x188c27c816302e6 0x3b2075c51101d6 0xe6c07340ed8806))))) (q (q (q (q (w 0x15b4075862c82c7 0x17c2075c1690c56 0xbb41ac41658c0e 0x5a6176844082cf) (w 0xf920b8c36b03b5 0x25c2a1417386c2 0x4ae09d812a812f 0x193209dc5110cfd)) (q (w 0x13ec11141db89f2 0x1194262846883df 0x18fc025871883eb 0x88e1c7843e843f) (w 0x114a11ec4fb0599 0xc0634253861e 0x30438d42658012 0xa7605a86d884d3))) (q (q (w 0xb3606c80a50205 0x197a1acc15d0211 0x1ac21b5c4e509ce 0xdae1b5866509da) (w 0x13dc235848f0f05 0x7c60f8843886eb 0x36a14bc2c3052d 0x36a1e4c031006a)) (q (w 0x1e3a1f2c0270056 0x1a218c4fd063a 0x1482220c38d0712 0x3ac03644538932) (w 0x1196075854e80db 0xa820c3c0eb030d 0x3ac2a042a181d6 0x4a6075812888d3)))) (q (q (q (w 0x1c0a0dec0eb0379 0x3ac000447781d6 0x3ae23c83348003 0x1c9411b84bf08a9) (w 0x3a41e243358a96 0x180a1e2c3a30a02 0x1aa209fc13d027e 0x10fa240c3df07b6)) (q (w 0xf9401b44e382ba 0x1fa01bc0e30792 0xf2602681fd00ce 0x13960df81c30545) (w 0x139e29d85350cf1 0x173c34c83d90d41 0x64010810889eb 0x541a040198612))) (q (q (w 0x8d2010c2ff076a 0x81c2768251019a 0x1aec29a86b6846b 0x5a60b485788613) (w 0x1416083808b0211 0x91224ac49508ed 0xd6222ec24308ba 0x15fc10d4527816e)) (q (w 0x14c601d81ac8437 0x1e6200dc0130035 0x124429045378062 0xe6c32b448d891a) (w 0xffc1cd82708a83 0x124427c86688a87 0x82c0c3448f891e 0x132411241878412)))))) (q (q (q (q (q (w 0x82e24f84768413 0xc9a23bc0b30205 0x37e0a580df0f46 0x11a2248c01f0301) (w 0x3aa0c4c1bd0312 0xffc24640eb89fa 0x1ca41e786ba837b 0x123605e854c88d3)) (q (w 0x1a92184c7290611 0x1af20dec1bd08d2 0x1ab20dec1bd0612 0x11520dec1bd091e) (w 0x54423b43098972 0x8f6212823c88d3 0x7a223bc4f70e85 0xaf412241e9837a))) (q (q (w 0xad415d81c4891f 0x123a2a7c1bd048a 0xc3c0b4448f89f6 0x6f407e4169861a) (w 0x113c00e81d281fb 0x13ec15e818c803b 0x13ec15e852c83a7 0x42c0678088861b)) (q (w 0x5743d582dc8113 0x128434a40cf837a 0xae2085c4f70e86 0x6f40e242b9837a) (w 0xade0de82b6838b 0xa3a2b6c1bd0b31 0x6f43a4428f837a 0x15d60de87548ae7)))) (q (q (q (w 0x1de2144c1bd0511 0x6f438a4577837a 0x9560de82548af3 0xb222bdc1bd0e95) (w 0x6f43bb42c9837a 0x165e0de85cc8aff 0x1dea003c1bd000d 0x6f431a4599837a)) (q (w 0x7f60de81fc8b4b 0x32005c1bd0015 0x6f42e1400d837a 0x17160de87aa8b87) (w 0xb122e5c1bd0ead 0x6f436f42c5837a 0x7be0de81ee8b9b 0x49a08dc1bd0235))) (q (q (w 0x6f43494127837a 0x17860de868a8b9f 0x11022efc1bd0bbd 0x6f41e44441837a) (w 0xf2623c8572837b 0x33c17081e50ae9 0x110c1e440cf82ba 0xaf4016845c8793)) (q (w 0x17f2016c20d09f6 0x342dc445d8a6a 0x34005800e8bcf 0x132c294400f800e) (w 0xa4614882b88be3 0xb72301c2e105c6 0x7ec0ff85750572 0x117430046038c06))))) (q (q (q (q (w 0xb8c0ff82b888bb 0x342d3460585ba 0x178417045a7800e 0x181414c828b0572) (w 0xad42f0429982ba 0x17ea302c2e305ba 0x181414582550bc2 0x132410785d08bf7)) (q (w 0x1c00585e68c0b 0x181e167818c8bcf 0x1b82307c53b0c79 0x1ccc2f7428f851e) (w 0x185e02d81048c2b 0xcb41bd837d0a51 0xf8628683e08c33 0x169a162c15d0589))) (q (q (w 0xad40e245a78016 0x7142f086ec856b 0x17840dd45158a2a 0xa1e0bc82870906) (w 0xbda15ac2bb0569 0x26c2ff42e785ce 0x17040f4409b8c1a 0x1786069813085ef)) (q (w 0x16fa30dc3f70b7d 0x16fa30fc389071a 0x1d6c0e244298852 0x77c2bd86870cce) (w 0x16c24181b70376 0x1324303462182f2 0x181e11682290af6 0xf342ff86210d39)))) (q (q (q (w 0x181c2e8462387a2 0x1324116828d052a 0x124c24a428d8452 0xfdc202800c892b) (w 0xf3c16986808ba3 0xf442ff46078a36 0x181c33b860302ba 0x128423b4607879e)) (q (w 0xf3c31186c288ef 0x101430d46078c0e 0x106421085be8c37 0x181e0bb86068c47) (w 0x181c1e781770ca1 0xd241b9832c8c0f 0xe2c2df4625868a 0xc042db86248c4f))) (q (q (w 0x120c2e080e102f6 0x77c0d0417b80b6 0xa5c27b85e08343 0x8ac2df85170e5a) (w 0x53c21c843d06c2 0x77e16184250a5e 0xb8a2f0c4190b7d 0x16fa314c1510512)) (q (w 0x16fa315c3f50806 0x1e7c21c842307ea 0x1e7c34e462d8d3a 0x108e21184288c6b) (w 0x18b2147c407051d 0x114a214c5ff0296 0x18d4211462d8a22 0x17fc0a5869d0852))))))) (q (q (q (q (q (q (w 0xb740f085a48847 0x9ec15c41e185c6 0x632214c52d04f7 0x1696288852b06fe) (w 0xb3c2bd83e90591 0x13a412942c9831a 0xc040bf844c84a7 0xfa60188466859f)) (q (w 0x9ec12a84a3057d 0x119e2518462857f 0x19608f806508c9 0x1d8a232c2fb0e9d) (w 0x1dc434d4643894e 0x125c20785208c9b 0x190e2d28642881f 0x113a334c2750545))) (q (q (w 0x1274105467b83a2 0xd2422d83408417 0x1d8c20c85bf0716 0x63627b818d0b4a) (w 0x178222dc5e10871 0x125c2e7852d0b4a 0x1444370852109ca 0x19fe02187188bc3)) (q (w 0x2220ccc20d0331 0x107c06f40898732 0x5a6176816881bf 0x1252176c20d0c09) (w 0x12241054399890e 0x4a609c81288417 0x1422000c4ed0001 0x148426383ad088a)))) (q (q (q (w 0x107e28384c307fe 0x5a20dec1590379 0x109416441698916 0x130c267824a8593) (w 0x636011818c8497 0x1a243c619068d 0x1d42244c38b070e 0x13ec13e81e90af6)) (q (w 0x12dc2ab41e9841a 0x7a40cc85c084fb 0x116e0f8845a83d3 0x18ac245c4210eb1) (w 0x116e34e863508b6 0xe9c1ae810f05cd 0x15842d6811f023a 0x160416a816f0b26))) (q (q (w 0x18ac1b785a5055a 0x199427d85e107de 0x194427082810256 0x184c00d86b9072a) (w 0x54c30681350846 0x19dc0ad85e503e6 0x17fc1e6845b02ba 0x476394863f07a2)) (q (w 0x1d740d3816b0449 0x62c238858f0b16 0xbb431584770d6a 0x14443b286e10d7e) (w 0x56c2f281f30c26 0x7a4332815d0cee 0x110c23c846685cf 0x60c0c586b509ee))))) (q (q (q (q (w 0xb542c886d10b1e 0xb9c13f857b05ab 0x4740f48665055e 0x5742f2867703e6) (w 0x184c22d813502b6 0x17fc31f801b0846 0x1ca41e6869d07a2 0x170407e818c823b)) (q (w 0x16dc0dc82050392 0x63602d847d032a 0x185c2198265090d 0x634241817b0bc2) (w 0xa042ec866509f6 0xe941db865109c2 0x144434e811d00b6 0x1834211861302b6))) (q (q (w 0x116c0ae867702a6 0x1ca41e885ff079a 0x17fc34e811d0c42 0x47639483d1079a) (w 0x8340cc81a905ed 0x190c13a82d082f7 0xa7c328418d89ca 0x4742ff809b013a)) (q (w 0xf3421141998e52 0x7260cc80f70e52 0x18340a983cd08b5 0x66408e86510146) (w 0xabc16a41e98e52 0x19dc13f857b01f6 0x56c0ae82e70bca 0x5ec22d8665026a)))) (q (q (q (w 0x7a41e6869d0c26 0x47404a81990392 0x3ee394863f0036 0x1884328417b82ee) (w 0x1dac0a9860d0146 0xf441e685ff0d3a 0x47404a80fb02f6 0x1314269824481f7)) (q (w 0x5ee20c8694823b 0x16fa07dc3cf01f5 0x10242d34199873a 0xe7c38941c987f2) (w 0xaf42d241e98156 0x81615f86e083e7 0x16a2122c01f0769 0xf52132c3f50806))) (q (q (w 0x34177429f87ae 0xabe18383030016 0x98e13582630ced 0x2135c3ff0f01) (w 0x8bc037820702da 0x1be13b82a28003 0x2a039c07300fd 0x195a03fc35f06ee)) (q (w 0x1c00682f305de 0x7ce27d81f2857f 0x1a72168c27b0b49 0xeca01ec5e5007a) (w 0x1c00582f30186 0xb5624b82af001a 0xb9e22784910765 0x17d217bc2c10f2d)))))) (q (q (q (q (q (w 0xafa1d9c3d707a6 0xffc1d584190b86 0xeca15fc663092e 0xb541ce83d58b0e) (w 0xffc3c286e7057e 0x1ed403743f98cc6 0x1b841ce81250dc6 0x14ec2d5406f87fe)) (q (w 0x1bc1ea44098d2a 0x125c1fc8409073a 0xf561ff86630c5a 0x10e1ab804300e5) (w 0xbda039c3d70bf9 0x1b8412a82f7894a 0x1b8c33443f987fe 0x54c1bb822b0da6))) (q (q (w 0x102621081f1086a 0x1b8431683f900e6 0xf5c2f7407387fe 0xfe420480730a76) (w 0xf541ff86e10c5a 0xe742c3829e80e7 0xafc2ff866305aa 0x1b9c370825505ee)) (q (w 0xafe039878507fe 0x16fa1eac08b0185 0x18b4370806f0812 0x95c0cc406f87fe) (w 0xffc311829f0b0e 0x198c24b806f0bfe 0x10d2037c073057e 0xaac11a40738716)))) (q (q (q (w 0xabc16a82e88333 0x2c179423587fe 0x7a424684cd081e 0xffc15782350cae) (w 0x1be20f806e83d3 0x16a211ac42108ed 0x99420c8521092e 0x1aa212bc1f303a6)) (q (w 0x1bc1db80fb09ea 0xafe29d86a68557 0x1a8a155c7290555 0x10642d442d589e2) (w 0x9940ae879f0756 0x17da174c15d0916 0x3ec15582e907ae 0x1dc435442e980de))) (q (q (w 0x3ec15582e907f3 0x144412b42e980de 0xfe2204c65d04af 0x3ec174866f057e) (w 0x113a037c2ab00de 0x120c1a442ab89a2 0xbca15fc2fd00b6 0x19ec17342e9800e)) (q (w 0x95416c874685cf 0x5ea1fcc4d5098e 0xdf4253417b8842 0x92c1e581eb08be) (w 0x13ec296852f099a 0x92e20e83c083d7 0xf2e2808795099a 0x622207c39b0781))))) (q (q (q (q (w 0x79c3d24189830a 0x108e262857283cf 0x24413b81230229 0x10ce2928091825a) (w 0x45c19b82cf0e31 0xd441aa839088bf 0x11de1fa858708cf 0x1494229845f0545)) (q (w 0x44c17580db098a 0x144c04984330222 0x10d421c814f028e 0xe7423b445387ea) (w 0xe4223bc6a908bf 0x11dc07d86b108a6 0x53421a835106aa 0x119a229c3f50872))) (q (q (w 0x53421a84530ee2 0x1aba229c3f50872 0x5fc1ab44678a76 0xccc19b82eb0ee6) (w 0x19c208bc11701b6 0x1bc08b833388ce 0x4b4088843508a6 0x53c0a381130546)) (q (w 0x149429081d90872 0xd541c8851307ea 0x10d421c814d06a2 0x24c199411187ea) (w 0x53c229806f0222 0x119a088c3f50872 0x144c29281230126 0x10d41c7816101f6)))) (q (q (q (w 0x4441fa843905a6 0x9dc09081048227 0x10cc06d83390a4a 0x10d408885130126) (w 0x119c08bc3f50872 0x1c7a089c0fb0226 0x45e1fa8439022e 0x48e07d83dd0bf1)) (q (w 0x48c096c43103b5 0x3ec1aa8113022e 0x36c004832a8227 0x149413b8091022a) (w 0xf741ec85f4822b 0x48e07d8332822f 0x45427e843305d5 0x5540918093022b))) (q (q (w 0xd54089839102be 0x10e421a851306a2 0x452089c11107ea 0xfd421c851306aa) (w 0xe42049c0930222 0xd441aa809302aa 0x24e1fa84350872 0x24c35884f10e7d)) (q (w 0x44c07d851306aa 0x1dc409686b0822b 0x44c07d8355022a 0x45603786a08227) (w 0x39c1f682770241 0x4541fa8513073a 0x10e428980930a4a 0x24e089811107ea)))))))) (q (q (q (q (q (q (q (w 0x24403782c70d41 0xe3c22f843907da 0x149421a80930226 0x452048c51307ea) (w 0xe3c22f80910742 0x44c1fa84350126 0x24e20c830c8123 0x3142de41118a26)) (q (w 0x90426185010116 0xb6c10185a30486 0x83414a817d056a 0x49c36386c9003e) (w 0xc5c1e040c580de 0x4861f586a08227 0x150c348841b03d1 0xc92091c6b10736))) (q (q (w 0x7a420d840f078a 0x49e280839b0a86 0x97c26584cd05cd 0xabc37584970a42) (w 0x95c1ff812703e6 0x3160378111018a 0x161c096c3df0d31 0x51e1ff85fb07f2)) (q (w 0x97c29284990a29 0x48c09385f9028e 0x31403781110ba6 0x1bc090841f07fe) (w 0x1ac422b8698818b 0x17e407d83dd07b6 0x31606280fb07d6 0x1d62088c41b0225)))) (q (q (q (w 0xb1406241138836 0x1bac07d85a8818b 0x31c02f81088243 0x49e0f3865a8247) (w 0x13f41e084d108d5 0x1dcc26883c0828f 0x13e43a1414d889a 0x121400f814c829f)) (q (w 0x42400b814c803f 0x49c0a38485003e 0x106c21e837306ee 0x38c06c8123000e) (w 0x31427980190bb6 0xfd4203840302ba 0x6bc26d821a8033 0x9cc279816b0d52))) (q (q (w 0x9fc353853f08ea 0xd8c1af803f040e 0x178c324865d01da 0x31434b85a90c6e) (w 0x105c0f884e30036 0x1bca00fc15d0872 0x1bca00cc15d0032 0x13e41e040ed82ba)) (q (w 0x2c00682f105e6 0x100c1c4842f0882 0x107421e412387ea 0x620a6c15d024f) (w 0x53407683a50246 0x106c21b801881db 0x3b40ae83ff04ca 0x3417785408033))))) (q (q (q (q (w 0xe3422085a90016 0x7c0b983908247 0x10e40f884170246 0x574076801909c6) (w 0x7e20d84368033 0xa640ae85770031 0x3b620b80908033 0x1734091c4f90495)) (q (w 0x1c005800d05e6 0x6408980ed0f3e 0xc078401982ba 0xabc1fe83ac83b3) (w 0xbc417983c083cf 0x55c14482dc83e7 0x66610381988437 0x53a121c06f0c95))) (q (q (w 0xc4422c414f883a 0x1e720c7c4eb031e 0x10041da424b87fa 0x97e20e876884af) (w 0x9ce20b83f30871 0xa6617982f10245 0x16e429a87290b7d 0xd4c14c86eb00de)) (q (w 0x15ca14cc357069e 0x105c38642a388fe 0x3ec26e86c2858b 0xc3603786c285cf) (w 0x9d40df82c1054d 0xa9e037868084eb 0xd8c0c080170685 0x6062b9844903aa)))) (q (q (q (w 0x1ea2160c0b70761 0xc46106835b0062 0xc9634a80070531 0xcde1c585df001a) (w 0x712011c0230489 0x36a122c54f0426 0x1c7219cc37d06fe 0xc8c366434387d2)) (q (w 0xe7c056432389fa 0xbae20b82ea815b 0x95a160c2ff0581 0xa5403a40b38166) (w 0x173418b800680eb 0x95e04581aa800f 0x14aa17fc3030c21 0x13cc12143038f16))) (q (q (w 0x4bc21e434f8ca6 0xd4600180c2825f 0x17521abc3610721 0x10f219ac5dd066a) (w 0x17ac314435b8456 0x7dc298415182a2 0xf6e1b0841086ff 0xcaa1f4c7290ca1)) (q (w 0x1b3a03bc6c100ee 0xcae1bb83730da6 0x1cec17e84d10545 0xb4627c82d08547) (w 0x76a1f5c4f90851 0x14c3b343ed883a 0x1ae0eb806a87f3 0x140410a80e9048d)))))) (q (q (q (q (q (w 0xe7c05583c683af 0x77605b81dc878f 0x1cc21a8c00906a1 0x7b43a144178a2e) (w 0x10a6288852d0b9e 0x3c2217c4810bed 0x10741e080a10746 0x741b640f189f2)) (q (w 0xca41bd86fe803b 0x55420082228653 0x113411c82ee82ab 0x8e614c85ba8447) (w 0x1a7a111c22302fe 0x14d432042ef8a6a 0x10ce29c867686db 0xa7c35883b30259))) (q (q (w 0xece15386b0825b 0xad615a85750ea5 0x19d2080c0e10201 0x1ac212ec4e704ba) (w 0x128c2e743338666 0x53c31582490a22 0x9743404437846a 0x2a405d82388883)) (q (w 0x17dc07d85f88153 0x1abc29a86b28177 0x114e1578448889b 0x115e35480fb0d61) (w 0xec41d683fb06a1 0xff42d34459873a 0x84c2bc445f87e6 0x7e0af801e88cf)))) (q (q (q (w 0x5fc11382110531 0x13e412f446b845a 0xfcc1fe85be84bf 0xb9e26c82e688ef) (w 0x242132c3ff04c9 0x3dc09640918832 0x6f60e081bc825b 0x24a039c3fd00e5)) (q (w 0xe8416240938a2e 0xb16215832a8383 0x66215ac2bb0569 0x13ac19a419984a2) (w 0x6360c682a48657 0x2032c13900c9 0x78c03c4001849e 0x4c20f1c0850102))) (q (q (w 0x11e4377413184ee 0x1c32127c4fd0886 0xf9a13bc4f9083a 0x15742c242a58156) (w 0xe86162843c866b 0x161a1f3c4010871 0x1b0a242c39d07e6 0x16e2243c729079e)) (q (w 0x16e2248c0b5014a 0x10fa24ac0e301b2 0xfcc37144998802 0x2e417f44a5873a) (w 0x12de3948440894f 0x12dc0ae85c506b5 0x129c2f380b90842 0x5c11f44a5894a))))) (q (q (q (q (w 0x18c20eec0b903ba 0xb342dc44a781c6 0x121c3598761094e 0xd5a25bc4a50d56) (w 0x53414e85c50456 0x1254248825d0756 0x121c359841d01c6 0xa7625286ab096e)) (q (w 0xeac0a6856b07b5 0xb1c26a8441083a 0x140c27c829d05d6 0x129435584870d66) (w 0xbae27986c2853b 0x1aac24386b3053a 0xbac359429d894a 0x1a425286ab090e))) (q (q (w 0x1a614e815d0cf2 0xfa214ec31b068d 0xc141da43578a6a 0xd5e1ab864e860b) (w 0x5c3a0434f869e 0x194a1edc4d108c2 0x13fa121c24306ae 0x19121f4c1c50a8e)) (q (w 0xd5420b44618a76 0xfae20e83ea882f 0xd5c32985110486 0xd3c328864f08c2) (w 0x1bac0b9844c8487 0x11321a7c43f0466 0x4921a7c34f07fe 0xd3c1f9839d0e5a)))) (q (q (q (w 0x4821a7c4f5024b 0x4863cf80910916 0x49435785350d66 0x4962818333069e) (w 0x1e7c1ff81f10dd5 0x1abc29a86b30122 0x17e409683dd0d42 0x1baa092c503024a)) (q (w 0x10fc0f883630122 0xeaa1a7c3ff0cc6 0x15d412143578832 0x1cac1ee86a088c3) (w 0x1a8404881e88917 0xa5412a82f707ba 0x494169871f0bf2 0x49438f85f90916))) (q (q (w 0x1136226812585a6 0x81c14086e50439 0xfd420186ea8503 0x140c22683328917) (w 0xa5614a82428667 0x124620c84210dd5 0x14b224ac7290d85 0x12de27b84a58a2e)) (q (w 0x195213cc2790389 0xff418244c38856 0x1acc24386aa860b 0x5ec3ac869489b3) (w 0x1396213841689b7 0x172a09ec13d01f1 0x1da417e840f0222 0xf74353841d0736))))))) (q (q (q (q (q (q (w 0x1afc1eb86af09f2 0xfae28883ea8223 0x44632681110d35 0x1a521f3c15707cd) (w 0x53427c838b09ca 0xeaa18bc31d062e 0x5ec26d84e787e6 0x1abc1e786a70496)) (q (w 0x1aba0bdc15d062e 0x121435383cf0d82 0x5341c584da862f 0xc5c0ae83cf0d5e) (w 0x136a275c5fd02f6 0xc5c27586a70496 0x4442fe815d02f6 0x44634d864d0d7e))) (q (q (w 0xb5a0bdc3fd05f1 0x8e410a80af0746 0x394253863b0f46 0xd4014834085af) (w 0xbe60198340806b 0x3a607780e90471 0x3be30083dd0d55 0xc5e30583cf0c11)) (q (w 0x129e01480270481 0xd4a092c06f0249 0x106425b4353802a 0x18741528298896f) (w 0x43615d810c854b 0xd140fa807f068d 0x7d6071823880ff 0xc9a15dc4a10f2d)))) (q (q (q (w 0x36419341f583ea 0xa442bf41f583ea 0x122439742918b32 0xe1c2ef82e8864f) (w 0xc541a243478716 0xc403f43158642 0x8c11f4031804e 0xc92011c6830182)) (q (w 0x17441fb807f8016 0x3403f423f880a 0x1284215874280ff 0xba600582e8864b) (w 0x4ec29283e300fd 0x125c248413b8a22 0x1fa1a2c6db0852 0xa140cc43e38832))) (q (q (w 0x4bc19c43f78132 0x10741f6814f058a 0xd341bb8788825f 0x122620b87310a52) (w 0x10d421e81530821 0xd1a26dc355069a 0x12142c38349073e 0x177c14e44eb85fa)) (q (w 0x13e420b429d80fe 0xa4e1498242882f 0x1b3a010c6190041 0x13b627c842b0a46) (w 0x10a41d68427055d 0x13e41cd84ed0392 0x10fa0e4c06f0c72 0xdb222fc42108be))))) (q (q (q (q (w 0x18fc22f843b07fe 0x49c31c445f8e52 0x18fc22f8637079e 0xfd41b641278e52) (w 0x49c1b082c50b4e 0x1ca431f83cf0c72 0xf3c31c841d0872 0xdb2093c7290c7e)) (q (w 0x49c31b81c98392 0x18fa093c7290c7e 0x5742f4872907ba 0x72431f4127824e) (w 0x18f409386370e52 0x2fe05f8242824f 0x18fa08cc4df0231 0x18ca0e4c7290c1e))) (q (q (w 0x90a093c1c9024e 0x109c03b40b18162 0x844121407786aa 0x84605b83048393) (w 0x90a182c2c50299 0x8a41214225844a 0x89e11382428453 0x90a05cc0b90485)) (q (w 0x85c061422d845a 0x31e10b80c68187 0x90a052c0a50485 0x30412140b5816a) (w 0x83610682428183 0x90a154c2170551 0x5e4121420f841e 0x5f60be824282f3)))) (q (q (q (w 0x90a0bfc17f0485 0x6a4121436d8e6e 0x109e2bd82428353 0x90a22fc76d0485) (w 0x85c13744f58cce 0x111e223824284df 0x90a0e6c1cd0485 0x171412144ff8dce)) (q (w 0xb3616682428a27 0x90a134c2690485 0x82412145158ec2 0x33e06782428413) (w 0x90a176c2ed0485 0xa1c121402d805a 0x14863018242850f 0x90a291c5950485))) (q (q (w 0xb24121428d851a 0xb3e16782428593 0x7a20c6c2170319 0x85c1ea41e9842e) (w 0x60610b818087ab 0x90a03ac0750485 0xc4412140ad815a 0xad615a82428623)) (q (w 0x72111c2230485 0x85c22c401d842e 0x2a6054824288b3 0x90a1a8c21706a1) (w 0x1a4121446b88d6 0x14ae383824280d3 0x90a10bc21707b5 0xa4412141dd83ba)))))) (q (q (q (q (q (w 0x8e01182428523 0x1ac2121c7930485 0xb5435443db8666 0x14c610387a085ab) (w 0x1fa0b6c16d0431 0x14b210cc3fb0816 0x144413d85a50276 0x1694245413b89de)) (q (w 0xd6a13dc27b068a 0x17fa1a2c421057a 0x634213435b8ee2 0xd0422282d10dee) (w 0x107407883e5053a 0xe1c1a6812f01da 0x13e414783ed06fa 0x3c6124814f03da))) (q (q (w 0x13e0b0804f0b5d 0xa3c07880e903a6 0xe1c089837d0786 0x7b421b83ed025e) (w 0x115c124841d029e 0x4be3b886c304d6 0x19940d484df07ed 0xab422082bd0572)) (q (w 0x6ac358835b0a5a 0x188c26a84cd098e 0x1cec3c084010c1a 0x5ec097851b0546) (w 0x5861c38336825f 0x137405182850aa9 0x5842188416831b 0x10fa0e9c41d087a)))) (q (q (q (w 0x44c30d85c70c4e 0xcfc19082228227 0x7b6056844308f2 0x9a411184d10e75) (w 0x2b419f83490056 0xec40b882aa8447 0x1c640bf80c1004a 0x12d41844025815a)) (q (w 0x22c38681f28183 0x13e41cd854301ce 0x14ca0b8c25f083a 0x128423e81470d12) (w 0x134426680db0632 0x51e18e84fd0782 0xd0a0bfc15d0a29 0x15320f9c44309ee))) (q (q (w 0x54178426b816e 0xe7c1a3833f06a2 0x161c17e84eb0f02 0x95c1e1428f890a) (w 0xb941fe83f3001a 0xd041f28352801b 0x95e1cd82fd0e76 0x95a088c1110ce9)) (q (w 0x1fc0b080070836 0x3417283fd07e6 0xfd42018006801b 0x95e25f8660800f) (w 0x8a214ec0fb090d 0x10741d042a38992 0xbc61c384da8557 0x123a184c3170c19))))) (q (q (q (q (w 0x3741224317842a 0x9b40e5819a81bb 0x574072850101ba 0x3761e686650d62) (w 0xd341aa841103e1 0x5341b083aa8337 0x1df416d4245883a 0x141a136c2b9038a)) (q (w 0x1ca435842db8546 0x3d607a87a28633 0xb6c00b847f00bd 0xb6e28481090ede) (w 0xc0e29582a30605 0x186219bc3330631 0xd041a484790636 0xe6c31783f905fa))) (q (q (w 0x4121a1c4c7099a 0xd0c19680330172 0xd041a484790736 0xd4e31783f905fa) (w 0x11021aac3a90209 0xcc1aa436185a6 0xd2423c839b065a 0xd0c1fc82fd0682)) (q (w 0x138c22043558c5e 0xd4c1aa801d092e 0xd2423f834305d2 0xe7426882fd057e) (w 0x126a15fc62f07f2 0xd1c15f434386c6 0xc6215fc62f073a 0x19ac03f434780de)))) (q (q (q (w 0xbf424283fd0bbe 0x18bc11c80490b0e 0xba215fc2bf0582 0x1792160c39f073a) (w 0x5040a1860d02aa 0x50615f85ff0cee 0x12140b081350931 0x184c0ef81408287)) (q (w 0x17fc0a1860d026e 0x2ac18f4137857e 0x50620081f08157 0x50e0a082190f01) (w 0xbf423281810e81 0x55419e843e82ab 0x2f438c804b0056 0x2fc0a08219078e))) (q (q (w 0x116403f402b8286 0x2fc15f82fd0056 0xf1c0a180bd0e32 0x161a015c1410432) (w 0x50410c802b09a2 0x2f620684408057 0x81c0c5827d01f1 0xdac33286b5019a)) (q (w 0x87c10b824708f2 0x254013804b0052 0x123435884c709aa 0xb941d683b5054a) (w 0x1afc17e80ab017a 0x17fc1318039026e 0x6ac1d940ab857e 0xaa055c0ab017e)))))))))) (q (q (w 0x3e2015c0ab02ae 0x2ae066818b0daa 0xa9c05ec2b50481 0x17940fb80ab0cca) (w 0x9c01486b508da 0x8e40f68223008a 0x25400a80c3043e 0xafc2ff86bf05fa)) (w 0x5840158039026e 0x4bc00686b1090a 0x15857e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(3,1139532216189657287),(5,119860593524871),(6,14430150857),(7,1035947774888738918),(9,466985),(10,74961260034386207745966136),(12,139102650900633),(13,1376313),(14,584376010969011970168549867573),(15,118211393101969),(16,41543364910560036226687837346800386181),(17,120960574332980),(18,623996741059843521261008257076),(21,9150544437792023322744),(22,8486371569251065790516),(24,70126220915305778919956615),(26,936859236566360199),(27,8191322753158112985223),(30,9150485859658302169097),(33,4442283510989952532075843041722500),(39,4219238909304252516866398226677893),(50,386578382959305066761281567924922548912145),(52,138548733771828),(53,918838238302544004),(54,389300641935207681905832873525591345864708),(55,2072663),(57,122060086550729),(58,1067465274826399796),(59,1108011966868938952),(63,14631420108),(65,1035950524204638342),(68,129660504112334830194294803),(70,138003609215111),(71,14429626515),(72,2072795),(73,14698422455),(75,124824616379946375282081811),(77,9150287705672744869909),(80,14430027926),(82,84122639949876),(84,86321663098932),(86,117111142899764),(87,1040449724912705683),(88,86321931657268),(89,117111142981785),(90,84122639835188),(92,117108257234996),(93,1139528367697231896),(94,869295344537747508),(96,13208422760010325221414),(98,16980123831),(99,7822122130718134927413),(103,8818412966425121685556),(105,16040902799),(106,106113610014781),(109,122060220711062),(110,74960521948436180108910646),(111,127008022716569),(115,139102516822164),(116,118209782145156),(117,130857387614409),(118,16980336855),(119,1135023664531472505),(120,9335088447422318690456),(121,9150620954450769551431),(122,7896026206651404198021),(125,16979255381),(126,12819292332),(128,1040432131183157383),(133,9335092954871377789040),(134,1040437629077045423),(136,7516782656),(137,9150553444991479554168),(138,139102583947348),(139,109961364316245),(140,93091900066591641499508756),(141,118210990121095),(142,124807321936022),(144,1139528367697633440),(145,14430126278),(146,139102583791737),(147,1376296),(148,389300641935232441916208542080267184160785),(149,26296534901074886576562205),(150,136353804779545),(152,67102393602643073474748558),(153,106115624206489),(157,139104932602044),(158,693263348105098293408602136584),(159,711654505246302225),(163,1040453574143369417),(166,118211460210841),(167,16980492503),(168,106114684526745),(176,14631444681),(177,139102651064468),(178,548888),(179,27112816739),(180,3652860698394811244615),(182,93089501971846010809688084),(184,16980304085),(185,139102516814029),(187,2039977),(188,11342749748),(189,117111747322004),(190,11611185204),(191,905329638242295860),(195,2150190453584401461496005454520324),(196,2150098843603716459575852614696964),(198,2535516627715255774469068064808989),(199,108202919607636518232317959),(203,1130525565012910257),(204,287228385538451353318900047892),(205,1135023668222754972),(208,1035927981732978822),(212,97868145918004),(222,7121222419309793493125),(224,135254628819079),(226,12483674284),(228,12013690932),(230,117111478444084),(233,14430052512),(235,118209782268051),(236,6715326495144419672197),(237,1139537164461859022),(238,959350842464444468),(239,136352395157624),(240,1139531664957341856),(241,515045321926098099812703469702),(243,981901830849675469),(244,9335034403127613915189),(245,999917327528419478),(246,8523355143137142538292),(247,122058073063596),(248,14765645984),(249,8560329690579020873879),(250,1040453574142926980),(254,106115355779217),(258,139103724863681),(260,135802303840308),(261,279808000370424893023302664236),(262,12282388532),(263,12550823988),(264,117111746928773),(269,106115624190109),(271,74960817064825511073480744),(272,9150274193224595308596),(273,8560248631284561641524),(274,103366039732276),(275,103366039601204),(276,97867541938228),(277,14027448510),(278,103365100077108),(280,11437260579666835849238),(281,120960172171417),(282,16980435151),(284,9798992004),(286,16980041887),(287,14832746653),(288,104465886920854),(289,106114818875444),(290,118211258884249),(292,16980304062),(293,117111747322016),(295,127008023060646),(297,108202919607636519910301769),(298,139101174472878),(299,108202698242185890940477481),(300,609136020754357694537387278470),(302,16913006713),(303,14430150806),(304,673463562728653939856134774792),(305,1116998264529788953),(306,139103053660244),(307,1116976274297233449),(308,959376132037197876),(309,120960574496901),(310,9224480028478599020716),(311,1135011021691519029),(312,120960574963845),(313,120410953392288),(314,1135012122142826652),(315,14430126215),(316,138001394286764),(317,1139545960017829974),(320,19275124449027009377925083120063979540),(323,905329639316062260),(324,106115557081245),(326,9335052400480874561588),(327,70125815064418156354404405),(328,106113610686516),(329,106115556941876),(330,139101174472756),(331,137455463833759),(332,80273342496881),(334,8322211925),(335,136352864329753),(336,1842008532686258180),(337,135800693096500),(339,136352327729239),(340,9298010295745312423989),(341,14430101664),(343,119861063303365),(347,106115691282591),(348,12953575596),(349,15503843518),(351,14295834777),(352,117112150016204),(354,14430118095),(355,14430126230),(356,139104730996788),(358,968361891083739188),(359,1044959371853865012),(360,139102651015361),(362,116556286443604),(363,968384433085481113),(365,75261831097679495486898228),(371,136347294294101),(373,138552894521464),(374,9335052405979439415348),(375,1135017065381240904),(376,9298158928829015990425),(377,116008275722372),(379,13893116079),(380,7674750865950549016711),(383,14295867540),(385,477902285339433168073022111796),(386,118211393101977),(388,1117010369560412188),(390,136347764326487),(392,106115154108468),(394,74357498236005667703390343),(395,106115154231443),(396,14362280022),(399,117111478452371),(401,127008023134415),(402,1139545961158861007),(403,1044954973807886469),(404,75566940487878873294815366),(405,943343559232885840658659852310),(406,1035945575865442438),(409,14362288214),(410,93391585744695292663595016),(411,1753174),(412,131406069620886),(417,138554371612844),(418,113812406984864),(419,16980295800),(421,15053020595190753755202),(423,1139528367764406358),(424,702645114753835061),(427,120960977477785),(428,106113140949128),(429,110511120121880),(432,16913465409),(437,136353804632183),(438,968391031027605556),(440,129661352860747545828704270),(442,8523413684433733386406),(447,732894659248524227467725185041),(459,2474681780119004701627357191184404),(460,309519165997544756919495245870),(469,122060556214425),(473,136353804714104),(482,122060220588179),(484,1135034113382228164),(485,118210789122231),(490,5756068781163868618805),(493,16644751446),(496,126035128804232467466305562),(497,14966964428),(498,122060220211335),(499,122060086452381),(500,8523413691030601842860),(501,16980304065),(502,139103657713870),(508,950370032562618505),(516,1139527266909978678),(519,1108007568553976006),(527,16980582613),(529,1135042911354323140),(531,139100905914420),(532,139104731513052),(534,120960239280285),(535,1117009266021662793),(536,127008291610825),(537,1116998269093740657),(544,16913465536),(547,1139516819335446580),(550,117660697174102),(553,8707908162163903733966),(555,1139547059529613432),(557,1139547055904981064),(558,138548666638360),(559,97866468073524),(560,106115557081140),(563,860288146155643045),(564,959372834039341206),(565,846758102799622196),(571,1117014217918627960),(576,136353669521433),(578,14698586313),(580,76171551115770459852538012),(584,122609909465174),(586,16912449656),(594,135254830178494),(595,104465886683271),(596,940872213290279999756806357052),(601,3514653),(603,15503941822),(608,126035018231867610875183154),(609,1117015317564457080),(620,138552828133500),(625,120960239280281),(626,135255367049431),(627,999919528095260825),(630,139102651039951),(632,2040039),(633,2040023),(634,124807187562548),(639,139102986444852),(642,87971199082632),(649,869299742181589044),(656,106114214789172),(657,135802303709236),(659,959372833770766469),(661,137999716352052),(663,15973728446),(664,762606126184779812882210005021),(667,91819959591047),(670,93694961032856553415680031),(672,139102651064516),(673,139102651064453),(674,14429986975),(676,9150404799263056273449),(677,3547447),(680,3547409),(681,14942340130748496445506),(682,2352974934330993490893130210467860),(687,3481959),(688,3416349),(689,3547423),(690,689132664120836148),(691,3547421),(692,3514655),(694,106114684543133),(697,1135034664614461636),(707,120960574963913),(715,100617260728470),(719,3481929),(722,139104731390142),(726,3416405),(727,936859236700323973),(728,3383639),(735,1117012568181407864),(737,14966947975),(747,3416445),(760,135255903985886),(761,117112082899092),(771,92914571714612),(778,105563317805080),(783,1117012568382251128),(785,136354408792184),(786,70126184003803232857030790),(803,106115154362518),(811,139102516822212),(812,1117002666804437077),(825,1108007568553697430),(830,1135043458425094257),(831,74959046177398833338679416),(838,72241878047169870420320452),(864,14698602694),(866,139104999669933),(872,3383607),(873,15973728467),(878,122060220809366),(888,117112082899145),(893,118210990096519),(898,2039991),(901,106114684543129),(903,104465887019158),(907,3416373),(908,1116972980930379896),(911,963858841211682880),(914,3383655),(916,249),(917,16980287676),(920,1126035162209697998),(924,999917328266616967),(930,118211661054084),(942,3481897),(943,2433305),(949,905316444572688532),(951,87971199090823),(952,2040009),(954,12214796342),(959,129757943226564),(960,120960574890132),(962,139102516682909),(967,135254628819142),(970,137453383458999),(975,139101979877536),(980,106115154460838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613219,get4 s2613219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc21180830be1 0x174241868d067e 0x34242816100f6 0xafc3788009000a) (w 0xbf400a839f0cae 0x188c21e400988a2 0x14e433b815f004f 0x58435f80090bca)) (q (w 0x195c36186f1090a 0x2617e8015073e 0x195c00483c90d69 0xbf400a839f0de2) (w 0x15cc15e811c8013 0x22c33283fd07fe 0x98c128828f063e 0x120c02a8223043e))) (q (q (w 0x12140b0801b0026 0xac15f85ff05fa 0x31401240098012 0x2f42428161006a) (w 0x9200ac00905fa 0x12140b080c505f2 0x5600a800905fa 0x92014c47903e5)) (q (w 0xd041ff84770636 0x2417e848502c2 0x157c12b8236804b 0xefc2da85b30a96) (w 0xc6c00580730826 0x161c011839305e6 0xc2c35a818b004a 0xd040f680cd08da)))) (q (q (q (w 0x2b4358836b0446 0x1524242800d02c2 0xa1c31f80150cca 0x2415f85ff05fa) (w 0x2c00683b28017 0xd8421686768017 0x7424b832d06a2 0xdec21a4015869a)) (q (w 0x1e0426880150582 0x3400582bf0b0e 0xd2424184790682 0xbf4004848502c2) (w 0xaf40cc8664802b 0x14e433b852f055a 0xdf404c84df050a 0x11dc30686c306f6))) (q (q (w 0x1ac400a840107fe 0x121400681610682 0xafc2ff86bf05fa 0x10d2004c00b0012) (w 0x5620e809102c2 0x3c420184a100fd 0x760768015029e 0xbca011c0f7045e)) (q (w 0xd44263839f0042 0x16fc0b9817b0de2 0x81412a809105ee 0xffc395878509fe) (w 0x3dc3b8851108ae 0x9607d844c8043 0x8601181250041 0x8e2fb815d0241))))) (q (q (q (q (w 0x1bc2fc871f069d 0x8e16980250046 0xd6a00ec0190039 0x1dc422d402b8046) (w 0x74011802b02ba 0x761178021065e 0x8607d80250631 0x9ea002c00503b1)) (q (w 0x4b2011c06f09de 0x106c015c01d083e 0x1161ea80da806b 0x10d41b9802b0a86) (w 0x7c40ab8233006a 0xb642d2402b87fe 0xebc26384cd0a4a 0xae1ff81f10056))) (q (q (w 0x10d41d783730089 0x106c2a1839b07ce 0x8cc015806f0bf2 0x64092402b87fe) (w 0xd416880ba806b 0x13cc2ff40358056 0x11601a802b0176 0xd40228019068d)) (q (w 0xac0118456806b 0xf7c01a402385a2 0xb4401240358046 0xac01180350d2e) (w 0x3b40f44023803a 0x16fc278800e8057 0x140c1ec842e801f 0xd408b8696806b)))) (q (q (q (w 0x494011802a806b 0x1bc20f86b0808b 0xae011802b008a 0x11608a83eb0041) (w 0x782015c02b07d6 0x64010826502ba 0x11202ac0230056 0x10a022c02b0032)) (q (w 0xb040fe80e7014e 0x5cc1c8806b00fe 0x954022843f04d6 0x99402a828b0536) (w 0xac00c815d0042 0x452011c01d0046 0x57401084470172 0x1a5a00cc0230032))) (q (q (w 0x13cc00c85f70902 0x1caa00ec01d022a 0x7600e8023052a 0x100c1fa82d100fd) (w 0x4ea010c02309fe 0x8c0128457052a 0x76010801d074a 0x86227833b0895)) (q (w 0x8e32e83cf0cbd 0x49a012c31d0245 0x6ec093402b82f2 0x1074289852c8087) (w 0x42400b852b0546 0x5e19b80b502ba 0x1160ae82cd0471 0x11202ac4f90949)))))) (q (q (q (q (q (w 0xf9200bc337002e 0x38c0ae8107083a 0x8a200bc337002e 0x1c62022c0a50392) (w 0x89a02ec0d901c6 0x5f4136406b899e 0x1ac2918227041e 0x1dfc35a4073845a)) (q (w 0x6940d7818b08da 0x12fc254845480f7 0x11b40c58237097a 0xc2c014833f0d6a) (w 0x1b442d88725077e 0x1ec2b8856f0bae 0x58417d843f06ce 0x104c20c862302d6))) (q (q (w 0x9d4067852f0606 0xe5417383f103ee 0x14d433286a90bca 0x5c1db836b0612) (w 0xa54034829304fe 0x16401c801b024e 0xcbc08880c90212 0x8e40e6846105a6)) (q (w 0x1dbc0bf80730206 0x16416d815d0ed6 0x1ee0ae876b0212 0x1a9a041c15d0521) (w 0x1a4354808b8a6a 0x2ae3948073052a 0xd640ee876f00bd 0xf3c32c405f82ba)))) (q (q (q (w 0x5c39480ab015b 0x148403d808300be 0x1484016405f82ba 0x834230810d005b) (w 0x17e039805f02ba 0xb60ae84510059 0x197400c808b00d1 0x17c05c83cf005a)) (q (w 0x1ca41104019802e 0x8c406a8064805b 0x152c2b3849f093a 0x82a032c5dd0656) (w 0xe9c060835d00c6 0x15842d6855f023e 0x147411b85890b16 0x137425e850d0a1e))) (q (q (w 0x1d4010407387e2 0x145c39884c50412 0xd041c581610b86 0xe9c0d382f502d6) (w 0x16242c585ad0eba 0x1722010c01b024e 0x104c038831306e2 0x14bc257839908aa)) (q (w 0x7941cb851f0952 0xb74170827f08c2 0xab415982b1097e 0x1cc0108231046e) (w 0x124083803300ca 0x34409c83cd0d3a 0x62c1f881f70c26 0xc2435c85e503be))))) (q (q (q (q (w 0xedc0b287290cca 0x642748451012a 0xc4414e84dd072a 0xa4405a80a50532) (w 0x148409384710036 0x2c40ae819b01ee 0x5c07d805f0172 0x6e02f8019005a)) (q (w 0x6c010c7290d7d 0x11c09340198032 0xa601481068037 0x5a016c20d0201) (w 0x5740144033815a 0xc84024802d0c0e 0x29405a87190066 0x5c1e786b500be))) (q (q (w 0x14d403440298032 0x6400b82d500de 0x159402f80b90052 0x5e394805f0052) (w 0x1e200cc177024d 0x8040de808506f2 0xa60268159037e 0x49a016c1e7001d)) (q (w 0x11cc35a4033836e 0xfcc1ab404788de 0x19620e849080bf 0xc92034c4f909c9) (w 0x10ac0a3407189ee 0x1d6270853080e7 0xa203bc4f900ed 0x63414e40038006)))) (q (q (q (w 0x15615c80548053 0x203cc24d0501 0x9e4035400182de 0x49a035c4cf0352) (w 0x5d4093407b83fe 0x2160fd81268107 0x49a052c47b024d 0x11f409340ab8906)) (q (w 0x2c60d88126815b 0x49a02bc057024d 0x144093405b80b6 0x12e025812680a3) (w 0x49a05dc191024d 0x64c09340bd832a 0x3060da8126817f 0x49a061c1b3024d))) (q (q (w 0x68c0ce40cd8372 0x3560d1819e819f 0x10a06cc1a30405 0x2fc11c40db81fe) (w 0x39e05e87a881c7 0x149a07cc2d30765 0x38411c40ff80a2 0x8e2080c505020e)) (q (w 0x30a080c101094e 0xb2c06a410d8106 0x2bc10a81d70e1e 0x14c02d80490472) (w 0xdb2024c0e5020a 0x2fc3234053860e 0x2d422f40af81c2 0x10c0d08032817f))))))) (q (q (q (q (q (q (w 0x91c23380cc8067 0x2ec0e240cd8482 0x165c07e82130482 0x35604281c48177) (w 0x432001c0670005 0xfa411c807b00a2 0x2f426984d5042a 0xca2033c0e7015e)) (q (w 0x134c1ba8463015a 0x6fc0e184a3099e 0x19c07380af017a 0xc5a033c2bd09ee) (w 0x16bc11c40bd81ae 0xde1d1803707f2 0x48c01b83dd0c29 0xdf41bb83d90d36))) (q (q (w 0xfd4085807f01a6 0x107416984290806 0xccc29d814f09f2 0x35e29d86a700de) (w 0x38620183f500fd 0x185415e801d0bd9 0x19bc1ec866c820b 0xccc1f680d7060a)) (q (w 0x102201ac03500de 0x10a2085c66f003a 0x1c6038810d81c2 0xd208ac41d09f2) (w 0xccc27c841d00e2 0xb1401b403580de 0x53c070838109da 0xde00a8007083a)))) (q (q (q (w 0xd401b83dd0209 0xccc12480d70216 0x13b41f6403580de 0x35e19182ae80e3) (w 0xccc01a839b00e1 0x150407680d700de 0x1bc19980350736 0x107413b8258806b)) (q (w 0xd412e406f89f2 0xd4177811080e3 0x1fa06bc07105a6 0x22a070c069048a) (w 0xd419984d9079e 0xe4400180548117 0x91406f81f500fe 0xe20e8305029a))) (q (q (w 0x1464251807b0389 0x156296852f05be 0x38206fc03508b9 0xf4c19940e1860a) (w 0x35c03880e101db 0x4161ef80de81c3 0x14a2070c0d701c2 0xdf413482f700d6)) (q (w 0xe6c207806f04ee 0x1ba035c41d09f2 0xe6c207852f06fa 0x2f4080406f883a) (w 0x3fe15e815d01fe 0xd14080821100fd 0x24c15e815d017a 0x38400181048127))))) (q (q (q (q (w 0xb8a070c0d700e2 0x384076410182ba 0x12dc03f40d781ae 0x9c407440e18576) (w 0x1fa074c39b04be 0x1de122830500ee 0x58203ac28500e9 0x3b621e843907e6)) (q (w 0x92c076842107c5 0x35c0e9808b01db 0x44429a80ee8117 0x35c19782d3006a) (w 0xd6038808b02ba 0x22c0ae83d701bd 0x35c006833300e2 0x14411c4035806a))) (q (q (w 0x754021401b8036 0x20c0714071839e 0xddc21d4083819a 0x10741f6814f080e) (w 0xe341c4807e8117 0xd94055844880ff 0x122420883670996 0x74c0b08157086a)) (q (w 0x1ec06d406980d2 0xb5c02480bb0106 0x13ec02d80bd01ca 0x8e418086248093) (w 0x16c05e80af0092 0x21410d40498156 0xbca041c15705c2 0x28419383a30062)))) (q (q (q (w 0x96218831d004a 0xc607384cf0f29 0x432012c0ad0049 0x65c02a40a1883a) (w 0x109416182970e16 0x3d4063405589ee 0xfb2056c5050212 0x74c00140af8556)) (q (w 0x2a4235400382ba 0x19421e40a98526 0x196048879f02c2 0x13e40a783390141) (w 0x101c003804e8177 0x244032801502c2 0x1ce411c83b7047a 0x33a003c41d078a))) (q (q (w 0x11e422183150946 0x13e417d80eb049e 0x13e05b8238802b 0x1961cd80b90be5) (w 0x25405181630d51 0x2de141816c8123 0x7600e80c50cc9 0x9cc23b861f087d)) (q (w 0x1ba00fc15f003e 0x462018c031057a 0xa1404c8251066a 0x26401886648133) (w 0x97c0ef813f0192 0x7c2f2803d09f2 0x183400e86c30bfe 0xc634e85ff0902)))))) (q (q (q (q (q (w 0xc420e83e70901 0xc634e86770bfe 0x3a403783fd01c1 0x4fc04c8665057a) (w 0x97c1f380c90c1a 0x179427c841d0a8a 0x10400e86c3003e 0xc424085ff0d3a)) (q (w 0x7e33b85ff0d3a 0x13e420e802500d1 0x7c0068677003a 0xf601d813c8063) (w 0x6b2020c0cb0131 0x1d7410e80b7030e 0x11c42ac855b0e2e 0x32435a8011007a))) (q (q (w 0xf140f5831d0472 0x199415e83cb0e72 0xa140fb803b0082 0x55c0af860d0bca) (w 0x15140e98613026a 0x2740188267083a 0x1afc00f800d0d52 0x137c2ff868f0d72)) (q (w 0x3633b801d0d86 0x1202008c1570225 0x110434e85ff02e2 0x3c200fc00d05a6) (w 0x13e400380a1046a 0x3400f836105a6 0xc006c077000f 0x1e200fc0070cee)))) (q (q (q (w 0x1aa42f284e103f2 0x5c4156813502b6 0x76c2d28091015e 0x1c27c841d0882) (w 0x1afc306801f05a6 0x39405d84408063 0xb4c00380310cca 0x4542204031803e)) (q (w 0x7c018803b85a6 0x19dc0ae81d2803f 0xdc2204031800e 0x7c01882d3000e) (w 0x18c0308188803f 0xde15b82dc8063 0x7c0a9808b0881 0x44a006c00d000e))) (q (q (w 0x1c00f800d02a6 0x19da00fc03b001b 0x7c003800d0006 0x51403d80368007) (w 0x1ca400140078ada 0x3618686b08007 0x7e2ff80030259 0x1aa201bc3cd0d51)) (q (w 0x2400f403b87a2 0x17fc00186b10076 0x7e1e886b08013 0xa2201dc00301f1) (w 0x1e2b68007010a 0x34c03d81310551 0x14bc385800705ba 0x122003c2c30292))))) (q (q (q (q (w 0x614000404180ce 0xfc0fb81af035a 0x29c027400188ea 0x136026867e8093) (w 0x12400d85370185 0x2c42294049814e 0x13e1d684d1089e 0x40402481d10571)) (q (w 0x1a024c15d0266 0x1e0ae8055084a 0x544041807b0571 0x105408783e080ab) (w 0x63c03082a080c7 0x166c2a8872500fa 0x5a40b383310b42 0x12c424985530696))) (q (q (w 0x130428f84a9095a 0x18609c85d700c6 0x11b405280f30661 0x167411d81830182) (w 0x98410540678b12 0x154439282530956 0xc3c19885a10b36 0x14a427b86b5008e)) (q (w 0x18428584b90a1e 0x4e435c868f00c6 0x4a42b185a0808f 0x147c25684930662) (w 0x11c25d83bb0772 0xfbc17a80670bae 0xe0c1bb836f0762 0x21c1cf85e50756)))) (q (q (q (w 0x15c31180270b7e 0x71c02f80390036 0xae40e8835905fe 0x4cc0808049055a) (w 0x81c1b586b90d1e 0x199406884df02ba 0x184c14280030d62 0x1b0c35f8009000e)) (q (w 0x13a00dc677003a 0xd5c0f88343055e 0xe603d815d09c6 0x11dc1fe822b004d) (w 0x6c03d82b90072 0x19dc00e800902ba 0x1ac434e80370d3a 0x2b200dc60d0006))) (q (q (w 0xc00d805b01da 0x19dc00e800702ba 0x19dc00480550012 0x10fc1af8622800f) (w 0xc1d9401b8872 0x1e01d80068073 0x2435480ff0071 0x8bc06e4047800e)) (q (w 0x11c34e8009000e 0x22023c0030766 0xc02380070082 0xe3427140078072) (w 0x14bc1bb84768083 0x11e0ae83ab087a 0x1b2020c3fd0081 0x2ca024c331077a)))))))) (q (q (q (q (q (q (w 0x6e30684010036 0x1b443ae80890001 0x15f42c185850bca 0x155408c804d0562) (w 0x25405384df050a 0x40c36186130c1a 0x740ef8469020e 0xc35886b902ba)) (q (w 0x1afc10380070026 0x1a7433283b30012 0x1964354404d8006 0x13600186b1009a) (w 0x431180410bc9 0x1b443ae8089008e 0x160c2c282ad0562 0x1ae408c85550afa))) (q (q (w 0x4c00480030d62 0xa1426f8207000e 0x122000c01d0d86 0x162c2c6859f0ad2) (w 0xec429e81c705ea 0x11c36982ad0572 0x9c311839106ee 0x179401f838505fe)) (q (w 0xc35886b90d1e 0x57400384750026 0x184c000809f012a 0x1a7435f800903be) (w 0x188c273807e8003 0xfe0ae8041004e 0x57401f80010035 0xc35880370012)))) (q (q (q (w 0x13406486650d3a 0xeca000c0030766 0x1aa400080090126 0x374220401b8006) (w 0x4117869d0012 0xc358801b01f6 0x6e15f84568003 0x52c0ef845b0cf9)) (q (w 0x1afc0048001065e 0x8dc018811e806f 0xac436880970966 0x1d4014857d0b0a) (w 0x1aa41ca80a307e2 0x7436180ed050a 0x344095867702ba 0x1a3c332836b040e))) (q (q (w 0x2400186b10d72 0x4e400080070026 0x9bc0e580d88027 0x57415e82e105ba) (w 0x4c00d803b0cee 0x17940fb80370c26 0x400380090006 0xd02001c60d0d7e)) (q (w 0xd940f18081005e 0x138c013819b06d2 0x56c02c838f007e 0x116c36180370866) (w 0xcbc004800302b6 0x8fa001c6bf0002 0x54c07683ab05e2 0xe2c20284e2800f))))) (q (q (q (q (w 0x116c01c80070c46 0x240018153065e 0x601a87290002 0xe0b8803505d5) (w 0x1ca400180350019 0x1e01a85fe8007 0x19da004c4f50895 0x17436e400d806a)) (q (w 0xe6c03280530986 0xd415380010632 0x4e0038001002e 0x19da00dc0350d7d) (w 0x114435f853900d6 0xd4358800b0006 0x9a43c740038002 0x11dc01683af0382))) (q (q (w 0xc35a84fd0646 0x401a86b10736 0x4c01a800b053e 0xca001c7290002) (w 0x3a005c23900a2 0x1cc00a831d0d82 0x1c4004400f8d6a 0x401580430396)) (q (w 0x12c107804301aa 0xac14980a9044a 0x135a004c0010156 0x4e00082cf0e8a) (w 0x2d200ac0350d51 0x4106401d8002 0xa60008426804f 0xa32016c00105d9)))) (q (q (q (w 0x4164402f8002 0xce000852a8063 0xaa01bc0010485 0x400b402b8002) (w 0xe60008044802f 0x2a000c001017d 0xac01c80ab0236 0x8601a80208017)) (q (w 0x1a742ff80250015 0x4a005c337006a 0xb1c33984cd09a2 0x107427c80ab0df6) (w 0x3c429c84948027 0xe601280f70042 0xcc046808f0471 0x240ef8489000a))) (q (q (w 0x3c400980390cee 0x1a7401284f9083a 0xc0158021006a 0x161ed800b01ee) (w 0x17fc004c017054d 0x54002803507a2 0x7402e40058006 0x110420e80bb005e)) (q (w 0x1ac401585ff002e 0x14e4010400b806a 0xc240800a8027 0xd4004400b800a) (w 0x4c14e40098016 0x17fa009c003002a 0x2c01a8009053e 0x1600c8005065e)))))) (q (q (q (w 0x2ec016800100b9 0x110420e84f90062 0x341ed803505a6 0xeca000c007002e) (w 0x5c00083b7006a 0x1d7c01e4001800e 0x57c04d85e506fe 0x110407b81d30022)) (q (w 0x1102003c25b0196 0x3c4003861303be 0x3c228818b08e2 0x3dc00a80350d3a) (w 0xc01080050002 0x1600180010902 0x40028035003d 0x163948003002a))) (q (q (w 0x1401a84f30cc9 0x1c0118774800f 0x1b12002c0050006 0x92416580fd0052) (w 0x1401a86c30a22 0x1e279801b0a72 0x1ca40038013066d 0xdc20e81ee800f)) (q (w 0x1401383db001a 0xc00a83d1000e 0x287050002 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h81 h92 h112 h114 h120 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613219 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,(R u112 Z2368 112),Z3938⟩,⟨Z401,Z1512,(R u114 Z2688 114),Z4083⟩,⟨(R Z612 u92 92),(R u114 Z1754 114),(R u121 Z3041 121),(R Z612 u92 92)⟩,⟨(R Z930 u81 81),(R u101 Z2000 101),Z3566,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1314,(R u127 (R u112 Z2416 112) 127),Z3995⟩,⟨Z477,Z1546,(R u127 Z2849 127),Z4114⟩,⟨Z698,Z1801,(R (R Z3205 u122 122) u128 128),Z698⟩,⟨(R Z988 u81 81),(R u121 Z2102 121),Z3660,(R Z988 u81 81)⟩⟩,⟨⟨Z161,(R Z1388 u92 92),(R Z2511 u50 50),Z4032⟩,⟨Z505,(R u127 Z1588 127),(R u57 Z2929 57),(R Z4163 u120 120)⟩,⟨Z789,(R Z1866 u108 108),Z3322,Z789⟩,⟨(R u85 Z1062 85),(R Z2217 u108 108),Z3769,(R u85 Z1062 85)⟩⟩,⟨⟨Z258,Z1405,Z2641,Z4060⟩,⟨Z546,(R (R Z1657 u92 92) u128 128),(R u57 Z2956 57),Z546⟩,⟨Z824,(R u101 Z1933 101),Z3452,Z824⟩,⟨(R u85 Z1157 85),Z2299,Z3898,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),Z2372,Z3950⟩,⟨Z429,Z1529,(R u37 (R u21 Z2716 21) 37),Z4094⟩,⟨(R (R Z617 u92 92) u108 108),Z1760,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R (R Z617 u92 92) u108 108)⟩,⟨Z944,(R u112 Z2046 112),Z3574,Z944⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1338 u92 92) u122 122),(R u127 Z2424 127),(R Z4009 u120 120)⟩,⟨Z491,Z1551,(R u64 Z2861 64),Z4121⟩,⟨Z747,Z1813,(R (R u127 Z3258 127) u128 128),Z747⟩,⟨Z1012,Z2150,Z3670,Z1012⟩⟩,⟨⟨Z176,(R Z1392 u92 92),(R (R u114 Z2588 114) u122 122),Z4039⟩,⟨Z512,(R u127 Z1595 127),(R u121 Z2938 121),Z512⟩,⟨Z809,(R Z1870 u108 108),Z3337,Z809⟩,⟨(R u85 Z1103 85),(R Z2221 u108 108),Z3791,(R u85 Z1103 85)⟩⟩,⟨⟨Z286,Z1409,Z2645,Z4065⟩,⟨Z554,(R u37 (R u1 Z1672 1) 37),(R u57 Z3013 57),Z554⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),Z3465,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3922,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),Z2380,Z3967⟩,⟨(R u65 Z443 65),Z1537,(R u101 (R u85 Z2746 85) 101),Z4098⟩,⟨Z657,Z1775,(R u127 (R u121 Z3132 121) 127),Z657⟩,⟨Z967,(R Z2060 u120 120),Z3614,Z967⟩⟩,⟨⟨(R u65 Z128 65),Z1362,(R u112 Z2465 112),Z4018⟩,⟨Z497,Z1565,(R u64 Z2874 64),Z4130⟩,⟨Z774,Z1841,(R (R u127 Z3262 127) u128 128),Z774⟩,⟨Z1028,(R (R Z2167 u108 108) u122 122),Z3716,Z1028⟩⟩,⟨⟨Z181,Z1397,Z2594,Z4047⟩,⟨Z531,Z1600,(R u121 Z2942 121),Z531⟩,⟨Z815,(R u101 Z1891 101),Z3399,Z815⟩,⟨(R u85 Z1107 85),(R u44 Z2227 44),Z3854,(R u85 Z1107 85)⟩⟩,⟨⟨Z309,Z1413,Z2654,Z4069⟩,⟨Z559,(R u101 (R u65 Z1698 65) 101),(R u121 Z3027 121),Z559⟩,⟨(R Z906 u50 50),Z1983,Z3509,(R Z906 u50 50)⟩,⟨Z1182,Z2348,Z3926,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1309,(R u127 (R u112 Z2411 112) 127),Z3985⟩,⟨Z471,Z1541,(R u114 Z2797 114),Z4104⟩,⟨(R Z669 u69 69),Z1797,(R u127 (R u121 Z3144 121) 127),(R Z669 u69 69)⟩,⟨Z980,(R u57 Z2080 57),Z3632,Z980⟩⟩,⟨⟨Z141,Z1366,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z4024⟩,⟨Z501,(R u127 Z1583 127),(R u57 Z2923 57),Z4156⟩,⟨Z779,Z1851,(R u64 Z3279 64),Z779⟩,⟨(R Z1040 u92 92),(R u44 Z2171 44),Z3735,(R Z1040 u92 92)⟩⟩,⟨⟨Z185,Z1401,Z2619,Z4052⟩,⟨Z542,Z1635,(R u57 Z2949 57),Z542⟩,⟨Z820,(R u101 (R Z1904 u69 69) 101),Z3433,Z820⟩,⟨(R u85 Z1111 85),(R u44 Z2237 44),Z3875,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1482 85),(R u114 Z2676 114),Z4077⟩,⟨Z586,Z1749,(R u127 (R u121 Z3037 121) 127),Z586⟩,⟨(R u114 Z924 114),(R u101 Z1988 101),Z3521,(R u114 Z924 114)⟩,⟨Z1202,Z2361,Z3930,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1231 u120 120),(R u112 Z2369 112),Z3940⟩,⟨Z404,Z1518,(R u114 Z2689 114),Z4084⟩,⟨(R (R Z614 u92 92) u108 108),(R u114 Z1755 114),Z3052,(R (R Z614 u92 92) u108 108)⟩,⟨Z936,Z2011,Z3568,Z936⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R u112 Z2417 112),Z3997⟩,⟨Z478,Z1547,(R u127 Z2850 127),Z4117⟩,⟨Z700,Z1808,(R (R Z3206 u122 122) u128 128),Z700⟩,⟨Z989,(R u121 Z2106 121),Z3661,Z989⟩⟩,⟨⟨Z172,(R Z1389 u92 92),(R u121 (R u114 Z2516 114) 121),Z4034⟩,⟨Z506,(R u127 Z1589 127),(R u121 Z2935 121),Z4165⟩,⟨Z794,Z1867,Z3325,Z794⟩,⟨(R u85 Z1066 85),(R Z2218 u108 108),Z3773,(R u85 Z1066 85)⟩⟩,⟨⟨Z261,Z1406,Z2642,(R Z4061 u120 120)⟩,⟨Z547,(R (R Z1658 u92 92) u128 128),Z2999,Z547⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z3454,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1158 85),(R u101 Z2304 101),Z3907,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),Z2373,Z3951⟩,⟨(R u65 Z434 65),Z1530,(R u37 (R u21 Z2719 21) 37),(R Z4095 u120 120)⟩,⟨Z619,Z1765,Z3105,Z619⟩,⟨Z945,(R u112 Z2048 112),Z3577,Z945⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),(R u127 Z2425 127),Z4011⟩,⟨Z492,Z1552,(R u64 Z2868 64),Z4122⟩,⟨Z749,Z1814,(R (R u127 Z3259 127) u128 128),Z749⟩,⟨Z1013,Z2161,Z3686,Z1013⟩⟩,⟨⟨Z177,Z1393,(R (R u114 Z2589 114) u122 122),Z4040⟩,⟨Z518,(R u127 Z1597 127),(R u121 Z2939 121),Z518⟩,⟨(R u112 Z810 112),(R u37 (R Z1888 u5 5) 37),Z3339,(R u112 Z810 112)⟩,⟨(R u85 Z1104 85),Z2222,Z3792,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1410,Z2646,Z4066⟩,⟨Z555,(R u37 (R u1 Z1677 1) 37),(R u57 Z3014 57),Z555⟩,⟨Z883,(R u101 Z1941 101),Z3467,Z883⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3923,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1274 121),Z2382,Z3978⟩,⟨Z455,Z1538,Z2767,Z4099⟩,⟨Z660,Z1782,(R u121 Z3137 121),Z660⟩,⟨Z970,Z2064,Z3615,Z970⟩⟩,⟨⟨(R u65 Z129 65),Z1363,(R u112 Z2476 112),Z4019⟩,⟨Z498,Z1570,(R u57 Z2918 57),Z4131⟩,⟨Z775,Z1845,(R u127 Z3263 127),Z775⟩,⟨(R Z1036 u92 92),(R Z2168 u122 122),Z3721,(R Z1036 u92 92)⟩⟩,⟨⟨Z182,Z1398,Z2615,Z4048⟩,⟨Z532,Z1606,(R u121 Z2943 121),Z532⟩,⟨(R u112 Z816 112),(R u101 Z1894 101),Z3401,(R u112 Z816 112)⟩,⟨(R u85 Z1108 85),(R u44 Z2231 44),Z3861,(R u85 Z1108 85)⟩⟩,⟨⟨Z332,Z1414,Z2664,Z4074⟩,⟨Z560,(R u101 (R u65 Z1703 65) 101),(R u121 Z3028 121),Z560⟩,⟨Z920,(R u101 Z1985 101),Z3510,Z920⟩,⟨Z1199,(R u112 Z2356 112),Z3927,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1310,(R u112 Z2413 112),Z3987⟩,⟨Z472,Z1542,(R Z2803 u120 120),(R Z4110 u120 120)⟩,⟨(R Z670 u69 69),Z1798,Z3158,(R Z670 u69 69)⟩,⟨Z982,(R u121 Z2093 121),Z3652,Z982⟩⟩,⟨⟨Z158,Z1367,(R (R u112 Z2485 112) u128 128),Z4029⟩,⟨Z502,Z1584,(R u57 Z2924 57),Z4157⟩,⟨Z780,Z1856,(R u64 Z3282 64),Z780⟩,⟨(R Z1041 u92 92),(R u44 Z2172 44),Z3737,(R Z1041 u92 92)⟩⟩,⟨⟨Z187,Z1402,Z2626,Z4053⟩,⟨Z543,(R (R Z1654 u92 92) u128 128),(R u57 Z2950 57),Z543⟩,⟨(R u112 Z821 112),Z1905,Z3436,(R u112 Z821 112)⟩,⟨(R u85 Z1112 85),(R u44 Z2238 44),Z3876,(R u85 Z1112 85)⟩⟩,⟨⟨Z353,(R u85 Z1487 85),(R u114 Z2677 114),Z4079⟩,⟨Z592,(R u114 Z1750 114),(R u127 (R u121 Z3038 121) 127),Z592⟩,⟨(R u114 Z925 114),(R u101 Z1995 101),Z3524,(R u114 Z925 114)⟩,⟨Z1213,Z2362,Z3935,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1232 u120 120),(R u112 Z2370 112),Z3941⟩,⟨Z405,Z1519,(R Z2698 u120 120),Z4090⟩,⟨(R (R Z615 u92 92) u108 108),Z1756,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R Z615 u92 92) u108 108)⟩,⟨Z941,Z2030,Z3569,Z941⟩⟩,⟨⟨Z87,(R (R Z1336 u92 92) u122 122),(R u127 (R u112 Z2418 112) 127),Z4003⟩,⟨Z488,Z1549,(R u127 Z2852 127),Z4119⟩,⟨Z704,Z1809,(R (R Z3207 u122 122) u128 128),Z704⟩,⟨Z1010,Z2117,Z3665,Z1010⟩⟩,⟨⟨Z174,(R Z1390 u92 92),(R u114 Z2579 114),Z4035⟩,⟨Z507,Z1591,(R u121 Z2936 121),Z507⟩,⟨Z806,(R Z1868 u108 108),Z3327,Z806⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2219 u108 108),Z3784,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z262,Z1407,Z2643,Z4062⟩,⟨Z548,Z1659,(R u57 Z3002 57),Z548⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z3456,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3915,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1265 121),Z2374,Z3958⟩,⟨(R u65 Z437 65),Z1533,(R u101 (R u85 Z2736 85) 101),(R Z4096 u120 120)⟩,⟨Z621,Z1770,(R u57 Z3111 57),Z621⟩,⟨Z946,(R u112 Z2052 112),Z3578,Z946⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1340 u92 92) u122 122),(R u127 Z2427 127),Z4013⟩,⟨Z495,Z1553,(R u64 Z2870 64),Z4128⟩,⟨Z751,Z1817,(R (R u127 Z3260 127) u128 128),Z751⟩,⟨Z1014,(R (R Z2164 u108 108) u122 122),Z3708,Z1014⟩⟩,⟨⟨Z178,Z1395,(R (R u114 Z2591 114) u122 122),Z4045⟩,⟨Z522,(R u127 Z1598 127),(R u121 Z2940 121),Z522⟩,⟨(R u112 Z812 112),(R u101 Z1889 101),Z3341,(R u112 Z812 112)⟩,⟨(R u85 Z1105 85),(R u44 Z2225 44),Z3830,(R u85 Z1105 85)⟩⟩,⟨⟨Z305,Z1411,Z2647,Z4067⟩,⟨Z556,(R u37 (R u1 Z1678 1) 37),(R u57 Z3015 57),Z556⟩,⟨Z894,Z1957,Z3491,Z894⟩,⟨(R u85 Z1170 85),Z2325,Z3924,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),Z2395,Z3981⟩,⟨Z459,Z1539,Z2768,Z4100⟩,⟨(R Z665 u69 69),Z1785,(R u121 Z3138 121),(R Z665 u69 69)⟩,⟨Z971,(R u57 Z2067 57),Z3616,Z971⟩⟩,⟨⟨(R u65 Z130 65),Z1364,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z4021⟩,⟨Z499,Z1580,(R u57 Z2919 57),Z4151⟩,⟨Z777,Z1848,(R u64 Z3275 64),Z777⟩,⟨(R Z1037 u92 92),(R (R Z2169 u108 108) u122 122),Z3724,(R Z1037 u92 92)⟩⟩,⟨⟨Z183,Z1399,Z2616,Z4050⟩,⟨Z539,Z1627,(R u121 Z2944 121),Z539⟩,⟨(R u112 Z818 112),(R u101 Z1895 101),Z3408,(R u112 Z818 112)⟩,⟨(R u85 Z1109 85),(R u44 Z2232 44),Z3873,(R u85 Z1109 85)⟩⟩,⟨⟨Z333,(R u85 Z1475 85),Z2666,(R Z4075 u120 120)⟩,⟨Z564,Z1712,(R u121 Z3029 121),Z564⟩,⟨Z921,(R u101 Z1986 101),Z3512,Z921⟩,⟨Z1200,(R u112 Z2358 112),Z3928,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1311,(R u127 (R u112 Z2414 112) 127),Z3990⟩,⟨Z475,Z1544,Z2812,Z4111⟩,⟨Z694,Z1799,(R u64 Z3162 64),Z694⟩,⟨(R Z983 u81 81),(R u121 Z2096 121),Z3653,(R Z983 u81 81)⟩⟩,⟨⟨Z159,Z1384,(R (R u112 (R Z2486 u108 108) 112) u128 128),(R Z4030 u120 120)⟩,⟨Z503,(R u127 Z1586 127),(R u57 Z2925 57),Z4159⟩,⟨Z782,Z1863,Z3318,Z782⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2175 44),Z3756,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z188,Z1403,Z2627,Z4054⟩,⟨Z544,(R (R Z1655 u92 92) u128 128),(R u57 Z2952 57),Z544⟩,⟨(R u112 Z822 112),(R u37 Z1912 37),Z3437,(R u112 Z822 112)⟩,⟨Z1129,(R u44 Z2239 44),Z3879,Z1129⟩⟩,⟨⟨Z379,(R u85 Z1488 85),Z2683,Z4081⟩,⟨Z593,(R u114 Z1752 114),(R u121 Z3039 121),Z593⟩,⟨(R u114 Z927 114),(R u101 Z1996 101),Z3563,(R u114 Z927 114)⟩,⟨Z1216,(R u112 Z2366 112),(R Z3936 u120 120),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1239 57),(R u112 Z2371 112),Z3947⟩,⟨Z406,Z1527,(R u37 (R u21 Z2710 21) 37),Z4092⟩,⟨(R (R Z616 u92 92) u108 108),(R u114 Z1758 114),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),(R (R Z616 u92 92) u108 108)⟩,⟨Z943,(R u112 Z2042 112),Z3572,Z943⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1337 u92 92) u122 122),(R u127 Z2420 127),Z4006⟩,⟨Z489,Z1550,(R Z2855 u120 120),(R Z4120 u120 120)⟩,⟨Z715,Z1811,(R (R Z3210 u122 122) u128 128),Z715⟩,⟨Z1011,Z2142,Z3668,Z1011⟩⟩,⟨⟨Z175,(R Z1391 u92 92),(R u114 Z2586 114),Z4036⟩,⟨Z510,(R u127 Z1592 127),(R u121 Z2937 121),Z510⟩,⟨(R u112 Z807 112),(R Z1869 u108 108),Z3328,(R u112 Z807 112)⟩,⟨Z1076,(R Z2220 u108 108),Z3789,Z1076⟩⟩,⟨⟨Z285,Z1408,Z2644,Z4063⟩,⟨Z550,(R u37 (R u1 Z1666 1) 37),(R u57 Z3003 57),Z550⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),Z3458,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3920,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z1268 121),Z2375,Z3961⟩,⟨(R u65 Z441 65),Z1536,(R u101 (R u85 Z2742 85) 101),Z4097⟩,⟨Z622,Z1773,(R u57 Z3112 57),Z622⟩,⟨Z956,(R u112 Z2055 112),Z3579,Z956⟩⟩,⟨⟨(R u65 Z127 65),Z1341,(R u112 Z2463 112),Z4017⟩,⟨Z496,Z1559,(R u64 Z2873 64),(R Z4129 u120 120)⟩,⟨Z756,Z1818,(R (R u127 Z3261 127) u128 128),Z756⟩,⟨Z1015,(R (R Z2166 u108 108) u122 122),Z3713,Z1015⟩⟩,⟨⟨Z180,Z1396,(R (R u114 Z2592 114) u122 122),(R Z4046 u120 120)⟩,⟨Z525,(R u127 Z1599 127),(R u121 Z2941 121),Z525⟩,⟨(R u112 Z813 112),(R u101 Z1890 101),Z3394,(R u112 Z813 112)⟩,⟨(R u85 Z1106 85),(R u44 Z2226 44),Z3835,(R u85 Z1106 85)⟩⟩,⟨⟨Z308,Z1412,Z2653,Z4068⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),(R u127 (R u121 Z3026 121) 127),Z558⟩,⟨Z897,Z1958,Z3508,Z897⟩,⟨(R u85 Z1171 85),Z2329,Z3925,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R u112 Z2409 112),Z3983⟩,⟨Z465,Z1540,(R u114 Z2796 114),Z4103⟩,⟨(R Z666 u69 69),Z1796,(R u127 (R u121 Z3143 121) 127),(R Z666 u69 69)⟩,⟨Z979,(R u57 Z2076 57),Z3620,Z979⟩⟩,⟨⟨Z139,Z1365,(R u112 (R Z2483 u108 108) 112),Z4023⟩,⟨Z500,Z1582,(R u57 Z2922 57),(R Z4155 u120 120)⟩,⟨Z778,Z1850,(R u64 Z3277 64),Z778⟩,⟨(R Z1039 u92 92),Z2170,Z3733,(R Z1039 u92 92)⟩⟩,⟨⟨Z184,Z1400,Z2618,Z4051⟩,⟨Z541,Z1634,(R (R u121 Z2945 121) u122 122),Z541⟩,⟨(R u112 Z819 112),(R u101 Z1898 101),Z3432,(R u112 Z819 112)⟩,⟨(R u85 Z1110 85),(R u44 Z2233 44),Z3874,(R u85 Z1110 85)⟩⟩,⟨⟨Z343,(R u85 Z1481 85),(R u114 Z2675 114),Z4076⟩,⟨Z565,(R Z1735 u50 50),(R u127 (R u121 Z3036 121) 127),Z565⟩,⟨Z923,(R u101 Z1987 101),Z3515,Z923⟩,⟨Z1201,(R u112 Z2359 112),Z3929,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1312,(R u112 Z2415 112),Z3993⟩,⟨Z476,Z1545,Z2813,Z4112⟩,⟨Z697,Z1800,Z3183,Z697⟩,⟨(R Z985 u81 81),(R u121 Z2100 121),Z3656,(R Z985 u81 81)⟩⟩,⟨⟨Z160,Z1387,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z4031⟩,⟨Z504,Z1587,(R u57 Z2927 57),(R Z4162 u120 120)⟩,⟨Z788,(R Z1865 u108 108),Z3321,Z788⟩,⟨(R u85 Z1060 85),Z2196,Z3763,(R u85 Z1060 85)⟩⟩,⟨⟨Z190,Z1404,Z2639,Z4055⟩,⟨Z545,(R Z1656 u128 128),(R u57 Z2953 57),Z545⟩,⟨(R u112 Z823 112),(R u101 Z1932 101),Z3451,(R u112 Z823 112)⟩,⟨(R u85 Z1156 85),(R u44 Z2243 44),Z3881,(R u85 Z1156 85)⟩⟩,⟨⟨Z400,Z1500,(R u114 Z2687 114),Z4082⟩,⟨Z602,Z1753,(R u121 Z3040 121),Z602⟩,⟨(R u114 Z929 114),(R u101 Z1998 101),Z3564,(R u114 Z929 114)⟩,⟨Z1219,(R u112 Z2367 112),Z3937,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
