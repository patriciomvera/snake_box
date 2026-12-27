import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849849) (lf 57349) (lf 57349)) (node (lf 8191210140627843072142) (lf 136351522422836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691405471) (lf 6376087579)) (node (node (lf 110510650499205) (lf 3244331) (lf 110510650499205) (lf 110510650499205)) (node (lf 100616656707719) (lf 17046683755) (lf 100616656707719) (lf 100616656707719)) (lf 118211393167559) (lf 1892579)) (node (node (lf 46732801155093) (lf 3539297) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 15906513101) (lf 1941677)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730989123407757334) (lf 990909030104334484) (lf 7852433461))) (node (node (node (lf 4630618117) (lf 3326211) (lf 4630618117) (lf 4630618117)) (node (lf 4362346521) (lf 109964048269376) (lf 4362346521) (lf 4362346521)) (lf 9371806279240076607646) (lf 6241820701)) (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (lf 89464347826477860678582280) (lf 40136939708425) (lf 108203214782563847118569510)) (node (node (lf 117108257235077) (lf 3359091) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783057) (lf 16040730831) (lf 17114718383)) (node (node (lf 972861642219094152) (lf 138548935098396) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023607) (lf 135804653068487) (lf 17114783975))) (node (node (node (lf 2617434119) (lf 3277079) (lf 2617434119) (lf 2617434119)) (node (lf 319523) (lf 15436636262) (lf 319523) (lf 319523)) (lf 811075) (lf 1135028616360984732)) (node (node (lf 44531361882121) (lf 3293509) (lf 44531361882121) (lf 44531361882121)) (lf 876603) (lf 128106595147913) (lf 1908967)) (node (node (lf 47830433718279) (lf 3416479) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 14027432137) (lf 130857723101360)) (node (node (lf 981886983952629915) (lf 12214255651) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124083) (lf 66526426882121) (lf 8255135803))) (node (node (node (lf 13745036271621) (lf 3244321) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148056197) (lf 15772319828) (lf 12148056197) (lf 12148056197)) (lf 14295867589) (lf 140202699579551)) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (lf 1062946280693858444) (lf 1679555) (lf 16712016073)) (node (node (lf 100615985504407) (lf 126453501706256) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025198314593222676) (lf 1744981) (lf 2056439)) (node (node (lf 990878240020267148) (lf 116559507521576) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570810925) (lf 119311441666201) (lf 16980476124)))) (node (node (node (node (lf 1106053) (lf 8523817025) (lf 1106053) (lf 1106053)) (node (lf 2214846493) (lf 12214362166) (lf 2214846493) (lf 2214846493)) (lf 140200686117047) (lf 14832853203)) (node (node (lf 92919001391241) (lf 3178801) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338427527) (lf 139654889193596) (lf 127005338427527) (lf 127005338427527)) (lf 118210990497927) (lf 15906414757)) (node (node (lf 46732801122309) (lf 3309923) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715618958) (lf 15906611405) (lf 16980484269)) (node (node (lf 84628054252200188107210760) (lf 10469269532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855784546461073558) (lf 52232641372183) (lf 8121147479))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 12885778496) (lf 106113677910173) (lf 106113677910173)) (lf 4362477601) (lf 68725718556701)) (node (node (lf 17043571204103) (lf 3211577) (lf 17043571204103) (lf 17043571204103)) (lf 97318121824393) (lf 57729796874309) (lf 131407143297191)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542185) (lf 9076798002144061571222) (lf 16577781943))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (lf 1859779) (lf 6376087583)) (node (node (lf 82209907429036952849072136) (lf 3342663) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925293) (lf 8560262142083443769540) (lf 16712016103)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 1728595) (lf 958563)) (node (node (lf 85837127537679366701088780) (lf 14362001443) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8254873627) (lf 8120901717) (lf 16980598971))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 7822338331541218279556) (lf 1144036915530023070)) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 1794255) (lf 893035)) (node (node (lf 118209782161559) (lf 10200834072) (lf 118209782161559) (lf 118209782161559)) (lf 99517749035156) (lf 102762974726248130400632852) (lf 2056419)) (node (node (lf 52231030448159) (lf 15771959336) (lf 52231030448159) (lf 52231030448159)) (lf 35738356244535) (lf 136903762026649) (lf 8523604031)))) (node (node (node (node (lf 1597575) (lf 991297) (lf 1597575) (lf 1597575)) (node (lf 4362346527) (lf 117659958689846) (lf 4362346527) (lf 4362346527)) (lf 105015911309471) (lf 14967070875)) (node (node (lf 6198790635083801870468) (lf 3375413) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1035923583082487942) (lf 127008023044231) (lf 129757540286628)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622097) (lf 1695823) (lf 69826438291503)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220062870) (lf 103367511405016791359471638) (lf 8523800631))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 88521223381137) (lf 139650862661696) (lf 88521223381137) (lf 88521223381137)) (lf 12953567408) (lf 139103053717709)) (node (node (lf 9961593105864873598982) (lf 3211583) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1044931881915957412) (lf 99135164195684672269221896) (lf 9076843046387410583718)) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460905) (lf 1712209) (lf 16040927441)) (node (node (lf 10404369013426501148690) (lf 117658348077086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119913) (lf 1777753) (lf 136905775456473))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 11953832472922519257092) (lf 8523604047)) (node (node (lf 7674638256168252850316) (lf 3457353) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 47832446984199) (lf 92368640737296) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 6107619411) (lf 974931)) (node (node (lf 88521223397525) (lf 16912449571) (lf 88521223397525) (lf 88521223397525)) (lf 1126004372998078618) (lf 8120901705) (lf 2072701))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 15435915366) (lf 56628540203047) (lf 56628540203047)) (lf 43435608825863) (lf 778321)) (node (node (lf 46730922074131) (lf 3539287) (lf 46730922074131) (lf 46730922074131)) (lf 4228243471) (lf 1679437) (lf 1941739)) (node (node (lf 100615985488007) (lf 105563317338136) (lf 100615985488007) (lf 100615985488007)) (lf 34638441930803) (lf 119311307530389) (lf 1859763)) (node (node (lf 52231030431759) (lf 100067638165556) (lf 52231030431759) (lf 52231030431759)) (lf 34638576148511) (lf 1117012018962530456) (lf 140204310257855)))) (node (node (node (node (lf 872488965) (lf 3227907) (lf 872488965) (lf 872488965)) (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (lf 140200551833775) (lf 8389369947)) (node (node (lf 42333143965709) (lf 3506485) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 8486466157489704943750) (lf 56631493189671)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681343016) (lf 7449731143) (lf 17114718439)) (node (node (lf 119307817394313) (lf 117658213859356) (lf 119307817394313) (lf 119307817394313)) (lf 31339772813337) (lf 122610110881943) (lf 17114800375))) (node (node (node (lf 1105927) (lf 3457297) (lf 1105927) (lf 1105927)) (node (lf 725166411895472272) (lf 14228676692) (lf 725166411895472272) (lf 725166411895472272)) (lf 12953452704) (lf 1135028616763703500)) (node (node (lf 113810124972175) (lf 3350935) (lf 113810124972175) (lf 113810124972175)) (lf 1044931881915941000) (lf 114912455614661) (lf 66527500755017)) (node (node (lf 47830433718291) (lf 3309947) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 5436448785) (lf 15906513073)) (node (node (lf 102814874558611) (lf 138549069316126) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 48934106603545) (lf 136905708339416))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148088997) (lf 138551887888456) (lf 12148088997) (lf 12148088997)) (lf 112713432342661) (lf 122610245099679)) (node (node (lf 3422724115) (lf 3293515) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 876621) (lf 1908905)) (node (node (lf 87421443301523) (lf 9664225296) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337380) (lf 14295916691) (lf 811091)) (node (node (lf 720662262378037388) (lf 105564391079976) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738221977645) (lf 119311441764553) (lf 139105000063196))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 16643981419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687948871) (lf 663585)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 5167947789) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93694038668630720082395158) (lf 121510330671253) (lf 8121131093)) (node (node (lf 88521357615255) (lf 109963242962996) (lf 88521357615255) (lf 88521357615255)) (lf 69823216672815) (lf 6376104027) (lf 1148555360443547838))))) (node (node (node (node (node (lf 155653) (lf 1040509) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200686117051) (lf 6107586587)) (node (node (lf 92919001325701) (lf 3260715) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 17047576702) (lf 127005875314855) (lf 127005875314855)) (lf 127007486189767) (lf 15906660517)) (node (node (lf 29139004465157) (lf 3162467) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 14027432077) (lf 16980484301)) (node (node (lf 84628054144109948558278664) (lf 138548666662936) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730988573316399126) (lf 990910679573102740) (lf 2023543))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 87045020344130017658339344) (lf 116561118134336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 8389369933)) (node (node (lf 95118293049477) (lf 3473719) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 57729796874311) (lf 108203214782563297027211302)) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 14966972615) (lf 16040714415)) (node (node (lf 972865490711134344) (lf 139648446742556) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339772715033) (lf 122609976533143) (lf 17114783959))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (node (lf 417827) (lf 16643981379) (lf 417827) (lf 417827)) (lf 1614019) (lf 1826911)) (node (node (lf 26940249612297) (lf 3342661) (lf 26940249612297) (lf 26940249612297)) (lf 10994736881380318609442) (lf 119311039013061) (lf 16712016103)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 14027432081) (lf 130857454665904)) (node (node (lf 981886983818403986) (lf 12885426211) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254890043) (lf 48934106505241) (lf 114248139091603012690067514))) (node (node (node (lf 22541666164741) (lf 3178789) (lf 22541666164741) (lf 22541666164741)) (node (lf 810742502202318980) (lf 136353669906516) (lf 810742502202318980) (lf 810742502202318980)) (lf 117111747289221) (lf 140202699514015)) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 1794253) (lf 16712016041)) (node (node (lf 118208171548823) (lf 136349106503696) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 51132995510293) (lf 2023651)) (node (node (lf 990879889489035404) (lf 117659019165736) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723570810909) (lf 136903762043033) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 1040449) (lf 1204357) (lf 1204357)) (node (lf 18144022437905) (lf 13087719478) (lf 18144022437905) (lf 18144022437905)) (lf 106115691307167) (lf 16846135515)) (node (node (lf 110511187435657) (lf 3211569) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298439) (lf 127007083520135) (lf 129757943185604)) (node (node (lf 83417800140907063963435012) (lf 3342691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 14832738445) (lf 15906480301)) (node (node (lf 84628054252200188107194376) (lf 92369446043676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107989974220161190) (lf 103367511432038939215151174) (lf 8121147447))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 88521357598865) (lf 15772155968) (lf 88521357598865) (lf 88521357598865)) (lf 96716463925156082222497824) (lf 139103053766869)) (node (node (lf 25840603766799) (lf 3359035) (lf 25840603766799) (lf 25840603766799)) (lf 128104984289447) (lf 44535120437257) (lf 9076870068535266394310)) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (lf 12953460909) (lf 14966972559) (lf 16040960233)) (node (node (lf 32437673631771) (lf 100066161770526) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 9076770979996205891734) (lf 16577650871))) (node (node (node (lf 11208302727) (lf 3522841) (lf 11208302727) (lf 11208302727)) (node (lf 29139809902597) (lf 17046683715) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 6376054863)) (node (node (lf 114909770817673) (lf 3375433) (lf 114909770817673) (lf 114909770817673)) (lf 128655344124076) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 30238650327047) (lf 83572547584016) (lf 30238650327047) (lf 30238650327047)) (lf 12550856883) (lf 5839167571) (lf 958547)) (node (node (lf 85837127663781805736280084) (lf 15435874339) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665754) (lf 5973385241) (lf 17114816731))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546759) (lf 136353804124246) (lf 30239321546759) (lf 30239321546759)) (lf 1630279) (lf 1144036915261587614)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 1925327) (lf 909419)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 99517749035156) (lf 102762974708232082422267924) (lf 2056403)) (node (node (lf 34636696870935) (lf 136350717116456) (lf 34636696870935) (lf 34636696870935)) (lf 35738356211759) (lf 136903761928345) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 18143888220177) (lf 126456051843126) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866551) (lf 9224371956933029675162)) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1035927981531652230) (lf 7896134315035445444742) (lf 129757942939812)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 5436465223) (lf 69826438094895)) (node (node (lf 119307817394327) (lf 13087506460) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 103367511432038939215052822) (lf 7986798679))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893785) (lf 13422362691) (lf 106113677893785) (lf 106113677893785)) (lf 12953567392) (lf 121510330736797)) (node (node (lf 87420906365063) (lf 3277119) (lf 87420906365063) (lf 87420906365063)) (lf 8560081976655523119240) (lf 99135754527523827993837576) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 5436465225) (lf 16040927409)) (node (node (lf 87421711769747) (lf 126454441230366) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119897) (lf 5973401685) (lf 136905708339416))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 11953868503918561476612) (lf 8523603999)) (node (node (lf 7674638256168252850312) (lf 3490121) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 84022336846697872777953286) (lf 98965710602256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 5839151123) (lf 974899)) (node (node (lf 121506840682651) (lf 17046683683) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026805) (lf 5973286937) (lf 8389369917))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628540137479) (lf 136354877866086) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 778273)) (node (node (lf 29139004465171) (lf 3318163) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 5436448837) (lf 1958123)) (node (node (lf 118208171532423) (lf 10201096216) (lf 118208171532423) (lf 118208171532423)) (lf 34638307680295) (lf 121510599237829) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 1117012018962432152) (lf 140203773386943)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 4362346525) (lf 139650191573046) (lf 4362346525) (lf 4362346525)) (lf 140200551833759) (lf 68725718605909)) (node (node (lf 9887797121270329483268) (lf 3522869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89462576903014139050622984) (lf 1646665) (lf 108203214782563847118798918)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 11215908654132681342992) (lf 5302181903) (lf 16040911055)) (node (node (lf 720660063086346376) (lf 126454307012636) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136309) (lf 135804250415303) (lf 16712130791))) (node (node (node (lf 1543577607) (lf 3522833) (lf 1543577607) (lf 1543577607)) (node (lf 864779649745649816) (lf 14362001475) (lf 864779649745649816) (lf 864779649745649816)) (lf 565315) (lf 995415378645057692)) (node (node (lf 113810124955783) (lf 3408193) (lf 113810124955783) (lf 113810124955783)) (lf 385069) (lf 119311039013063) (lf 66527500754985)) (node (node (lf 30238650343447) (lf 3342715) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 5436416017) (lf 130857723298000)) (node (node (lf 120407060603027) (lf 139648580960286) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 5973401673) (lf 16712007896))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 11342749829) (lf 139651399532616) (lf 11342749829) (lf 11342749829)) (lf 14295834821) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 745551) (lf 16712016073)) (node (node (lf 100615582834835) (lf 109960827043856) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 14698602707) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 11274838056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 136903762043093) (lf 16980590828))) (node (node (node (lf 110511187370119) (lf 3522857) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 16644923512) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883271) (lf 12986931216839938277408)) (node (node (lf 46731190542357) (lf 3473761) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 7315496973) (lf 1639370194860736556)) (node (node (lf 7896026205551422750854) (lf 117657945423896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730989123407855654) (lf 990910679573217476) (lf 8121131061)) (node (node (lf 7010483411371519295630) (lf 117659824472116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823216672799) (lf 8255152219) (lf 1148555359906676926))))) (node (node (node (node (node (lf 155655) (lf 8523849793) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 8255135771)) (node (node (lf 110511187370117) (lf 3309867) (lf 110511187370117) (lf 110511187370117)) (node (lf 127004935774343) (lf 138555109113976) (lf 127004935774343) (lf 127004935774343)) (lf 113812943986823) (lf 15906709669)) (node (node (lf 46731190509573) (lf 3195235) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 14832738501) (lf 16980484269)) (node (node (lf 84628054252200188107210772) (lf 139648178307096) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015642841255) (lf 1761367) (lf 8523817079))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (lf 35738356260897) (lf 8389369885)) (node (node (lf 918828892453732493) (lf 3506487) (lf 918828892453732493) (lf 918828892453732493)) (lf 92919941079177) (lf 44535120453641) (lf 131407277777063)) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 16040714439) (lf 140203773452495)) (node (node (lf 972865490711117960) (lf 10603487262) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524279136297) (lf 9076798002144061571270) (lf 17114783927))) (node (node (node (lf 4765048839) (lf 3408153) (lf 4765048839) (lf 4765048839)) (node (lf 811043) (lf 16644595832) (lf 811043) (lf 811043)) (lf 1630403) (lf 6376087639)) (node (node (lf 82209907356971112272592904) (lf 3211591) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1433773) (lf 119310502109321) (lf 15638257865)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 14027399313) (lf 129757943038128)) (node (node (lf 981886983952621714) (lf 13422362659) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 66526426882073) (lf 17114833147))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 13758931077) (lf 1004422578034032798)) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 1925325) (lf 15638012073)) (node (node (lf 100615582834823) (lf 138548129792016) (lf 100615582834823) (lf 100615582834823)) (lf 12148162724) (lf 102762974726248130400632900) (lf 2023635)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 136903762026697) (lf 8523833439)))) (node (node (node (node (lf 1597573) (lf 1024121) (lf 1597573) (lf 1597573)) (node (lf 2214846489) (lf 109963377180726) (lf 2214846489) (lf 2214846489)) (lf 140200686117039) (lf 14832853147)) (node (node (lf 110512261177481) (lf 3277107) (lf 110512261177481) (lf 110512261177481)) (lf 819750800968704134) (lf 127008023109831) (lf 129757943185572)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 15906480269) (lf 1957999)) (node (node (lf 88520954929301) (lf 98966515908636) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220161174) (lf 103366625961301253300994070) (lf 8523800679))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 136352327729216) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 121510733455517)) (node (node (lf 43432789811215) (lf 3277117) (lf 43432789811215) (lf 43432789811215)) (lf 128104447385737) (lf 57729259970569) (lf 9076870068535266394278)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686289) (lf 16040714383) (lf 16040960209)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 9076798002144061472918) (lf 2039929))) (node (node (node (lf 13355786375) (lf 3244315) (lf 13355786375) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 17047249022) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 46734412161093) (lf 8523604055)) (node (node (lf 6493974569610265067656) (lf 3408201) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 47830836371463) (lf 85771570872336) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 6107603027) (lf 958515)) (node (node (lf 85837127663781805736280076) (lf 1925155) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325083) (lf 48933972287513) (lf 17114816699))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 138552827412566) (lf 56628540153895) (lf 56628540153895)) (lf 47834058006599) (lf 778333)) (node (node (lf 15944596496403) (lf 3473751) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 1794243) (lf 876643)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 12148048020) (lf 102762974726246480931749908) (lf 2056371)) (node (node (lf 52228882915351) (lf 138549740404776) (lf 52228882915351) (lf 52228882915351)) (lf 35738356211743) (lf 1117012018962530504) (lf 140204578824415)))) (node (node (node (node (lf 106662426886276) (lf 3187075) (lf 106662426886276) (lf 106662426886276)) (node (lf 35736342732825) (lf 12214689846) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866527) (lf 1810525)) (node (node (lf 15944059559941) (lf 3424565) (lf 15944059559941) (lf 15944059559941)) (lf 1384489) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 117108525670547) (lf 3539303) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 6376005711) (lf 13503516619794991923246)) (node (node (lf 88520954912905) (lf 109961632350236) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558581) (lf 122610110882003) (lf 7986798647))) (node (node (node (lf 13221798021) (lf 3211535) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893777) (lf 13423370312) (lf 106113677893777) (lf 106113677893777)) (lf 106115624206496) (lf 139103053717661)) (node (node (lf 113809185431687) (lf 3309887) (lf 113809185431687) (lf 113809185431687)) (lf 1044928033423917192) (lf 99135754527527676485877768) (lf 9076870067985174806694)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 12953460881) (lf 5436465169) (lf 16040730801)) (node (node (lf 102815008792731) (lf 10604077086) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 48934106603593) (lf 16712122600))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 11611218085) (lf 13422649416) (lf 11611218085) (lf 11611218085)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 7674638256168252833928) (lf 3162443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234829) (lf 647245) (lf 2040041)) (node (node (lf 84023517438318590189256710) (lf 100065222246416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 14430150867) (lf 1007699)) (node (node (lf 121506840682645) (lf 98967321215016) (lf 121506840682645) (lf 121506840682645)) (lf 33539064504349) (lf 8120901657) (lf 114852565098911132447113276))) (node (node (node (lf 92918464454791) (lf 3375401) (lf 92918464454791) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 47833655336967) (lf 761937)) (node (node (lf 46732801122323) (lf 3375457) (lf 46732801122323) (lf 46732801122323)) (lf 7449468943) (lf 5436448781) (lf 1925347)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 30239992635415) (lf 121510599237781) (lf 1126035161941164210)) (node (node (lf 86441664369572614550798350) (lf 12080144436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 69823216705567) (lf 1117012018828214424) (lf 1148555360443678942)))) (node (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 35736342700049) (lf 12885450816) (lf 35736342700049) (lf 35736342700049)) (lf 140200551768223) (lf 6241820749)) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826477860678582308) (lf 44535120453701) (lf 108203214782563847118798886)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 14027448519) (lf 16040911023)) (node (node (lf 7969714099905612644488) (lf 10469859356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 119311441649815) (lf 16712130775))) (node (node (node (lf 4764803079) (lf 3178773) (lf 4764803079) (lf 4764803079)) (node (lf 864779649745649808) (lf 14362894422) (lf 864779649745649808) (lf 864779649745649808)) (lf 581699) (lf 1135028616763703452)) (node (node (lf 927837190414786694) (lf 3547567) (lf 927837190414786694) (lf 927837190414786694)) (lf 483373) (lf 114912455614601) (lf 57731273269289)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 14027448521) (lf 130857723297968)) (node (node (lf 120409073901723) (lf 11274616867) (lf 120409073901723) (lf 120409073901723)) (lf 94298575369917379513745432) (lf 8120901719) (lf 2056315))) (node (node (node (lf 22541666164743) (lf 3522847) (lf 22541666164743) (lf 22541666164743)) (node (lf 12148121765) (lf 117661971955796) (lf 12148121765) (lf 12148121765)) (lf 117111478853765) (lf 140202699579599)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 118207768879251) (lf 116557896908816) (lf 118207768879251) (lf 118207768879251)) (lf 93091568007182266614972436) (lf 14430134419) (lf 679987)) (node (node (lf 990879889489084564) (lf 13087604776) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723839311901) (lf 119311441764505) (lf 16980590812))) (node (node (node (lf 110512261111943) (lf 3162411) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 16912449643) (lf 96218610196615) (lf 96218610196615)) (lf 98530627489893313900199942) (lf 1859683)) (node (node (lf 29138736029701) (lf 3490145) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 14027432133) (lf 2072813)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 93696104730989123407855638) (lf 990910679573217428) (lf 8389566549)) (node (node (lf 8191075032088930599054) (lf 126455917625396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 96114251527134608856825886) (lf 6241869851) (lf 1148553160883421374))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1040505) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022470681) (lf 105565330604086) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 14967087323)) (node (node (lf 110512261111941) (lf 3326251) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875364007) (lf 139654620758136) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 15637979301)) (node (node (lf 46732801187861) (lf 3228003) (lf 46732801187861) (lf 46732801187861)) (lf 16040452239) (lf 15906480325) (lf 15906480301)) (node (node (lf 84628054252196339615170568) (lf 86871887822876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015642742935) (lf 52232641470535) (lf 8121147495))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 88521357631633) (lf 126456722931776) (lf 88521357631633) (lf 88521357631633)) (lf 4362575921) (lf 68725718556749)) (node (node (lf 918828892453707908) (lf 3522871) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447402149) (lf 57729259986953) (lf 135805324288167)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 11879686313) (lf 13893165199) (lf 140203773452463)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 8191327264458147414166) (lf 16577781975))) (node (node (node (lf 9597689991) (lf 3473689) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 8523604059)) (node (node (lf 82209907429036952849072140) (lf 3227975) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532077) (lf 119311039013001) (lf 15638257833)) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 941365585509941392) (lf 974965)) (node (node (lf 1286173) (lf 14227767331) (lf 1286173) (lf 1286173)) (lf 8254906427) (lf 5973385289) (lf 16980599003))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 14295801989) (lf 1144036915530088606)) (node (node (lf 12013723795) (lf 3539285) (lf 12013723795) (lf 12013723795)) (lf 3288719375) (lf 1695939) (lf 136904835670185)) (node (node (lf 118207768879239) (lf 139647641436176) (lf 118207768879239) (lf 118207768879239)) (lf 12148162708) (lf 102762089264516544363790356) (lf 2023603)) (node (node (lf 34636831121431) (lf 11275165736) (lf 34636831121431) (lf 34636831121431)) (lf 1564735) (lf 119311307448473) (lf 8523735103)))) (node (node (node (node (lf 1204359) (lf 1024065) (lf 1204359) (lf 1204359)) (node (lf 2214846481) (lf 116560447045686) (lf 2214846481) (lf 2214846481)) (lf 140200686117023) (lf 16846151899)) (node (node (lf 110512261243017) (lf 3309875) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531660455) (lf 118211393151111) (lf 127558517031076)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 100066027552796) (lf 119307280507029) (lf 119307280507029)) (lf 1107986125593821334) (lf 103367511432038939215151126) (lf 8523800663))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910161) (lf 138551351017536) (lf 106113677910161) (lf 106113677910161)) (lf 106115624206496) (lf 139103053766813)) (node (node (lf 9961593105863934074886) (lf 3326269) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 792726454291169416) (lf 99135754527527676485877828) (lf 8781695141208057757862)) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 8781650092566125265038) (lf 16040960177)) (node (node (lf 10404369013426366930962) (lf 116558836432926) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 31339638497305) (lf 9076798001593970114710) (lf 113643491687329514818043960))) (node (node (node (lf 11208351879) (lf 3277083) (lf 11208351879) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 116561655005256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 46734143692805) (lf 6376054815)) (node (node (lf 7674638247921714299016) (lf 3424585) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703013) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 5704933395) (lf 1007735)) (node (node (lf 85837127663781805736230924) (lf 16643981347) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845889723) (lf 66526426865689) (lf 16846119099))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613383) (lf 139652339056726) (lf 56627600613383) (lf 56627600613383)) (lf 56630151028807) (lf 6376103969)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 1053962173398220994) (lf 1007723)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 102762974726248130400518164) (lf 1859795)) (node (node (lf 52231030431767) (lf 139649252048936) (lf 52231030431767) (lf 52231030431767)) (lf 69823350956087) (lf 977398781112287384) (lf 140204578693311)))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (lf 105015642808479) (lf 6241869909)) (node (node (lf 24740957921293) (lf 3473717) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 8486466154191170060422) (lf 57731273252903)) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (lf 35737416572945) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 119307817394325) (lf 116558702215196) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813353) (lf 122610110881991) (lf 7986667575))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677861009) (lf 14227767363) (lf 106113677861009) (lf 106113677861009)) (lf 106115624206496) (lf 139103053652125)) (node (node (lf 96217938927759) (lf 3326271) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957384) (lf 99135754527527676485861384) (lf 1908841)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 5436448841) (lf 15906709681)) (node (node (lf 120407194837147) (lf 136350046027806) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 66526426882133) (lf 16712122584))) (node (node (node (lf 13356032135) (lf 3490077) (lf 13356032135) (lf 13356032135)) (node (lf 99517145063557) (lf 136352864600136) (lf 99517145063557) (lf 99517145063557)) (lf 13758963909) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 745549) (lf 1908937)) (node (node (lf 84023517546408279781031942) (lf 105562780467216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93089501971846011145191444) (lf 14698586323) (lf 1007667)) (node (node (lf 121506840682637) (lf 100066832859176) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860085) (lf 66526426767385) (lf 139105067180253))) (node (node (node (lf 110510650499207) (lf 3408169) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811084653856798556166) (lf 139653412798566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56629748359175) (lf 761889)) (node (node (lf 15944596496389) (lf 3408225) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 6241755205) (lf 2056427)) (node (node (lf 118209782145159) (lf 109961363914776) (lf 118209782145159) (lf 118209782145159)) (lf 34638307581975) (lf 119311307415701) (lf 8389599349)) (node (node (lf 86441664369572614550765582) (lf 13087703092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 34638307647519) (lf 1794139) (lf 1148555360443678910)))) (node (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 13087801408) (lf 2214797329) (lf 2214797329)) (lf 9371810785588751483038) (lf 8389369941)) (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826474012186542088) (lf 57729259987013) (lf 108203214755541699262988326)) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (lf 11879702697) (lf 14966989007) (lf 17114718415)) (node (node (lf 972865490711134356) (lf 136349911810076) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953558553) (lf 135804250415255) (lf 16712130743))) (node (node (node (lf 4764852231) (lf 3211543) (lf 4764852231) (lf 4764852231)) (node (lf 303139) (lf 15435874371) (lf 303139) (lf 303139)) (lf 680003) (lf 1135028616763637916)) (node (node (lf 927837191354318991) (lf 3178821) (lf 927837191354318991) (lf 927837191354318991)) (lf 483375) (lf 119310502125705) (lf 66527500509225)) (node (node (lf 30238247673863) (lf 3391869) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 14027448465) (lf 1071986469257216176)) (node (node (lf 981871590655615122) (lf 12080021539) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 5973401625) (lf 8523849851))) (node (node (node (lf 40133852209159) (lf 3211553) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611185285) (lf 126458065109076) (lf 11611185285) (lf 11611185285)) (lf 13490495621) (lf 122609976598687)) (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 1695949) (lf 15638012073)) (node (node (lf 87421443301511) (lf 117657408552976) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025196665124454420) (lf 14698569875) (lf 111830139851395718072385586)) (node (node (lf 990879889489084556) (lf 109962437656616) (lf 990879889489084556) (lf 990879889489084556)) (lf 33538661785629) (lf 136903762043081) (lf 139105000063196))) (node (node (node (lf 92918464454789) (lf 3195179) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 16913358972) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 13060772241828601151522)) (node (node (lf 46730922074117) (lf 3514795) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 14832771277) (lf 1941709)) (node (node (lf 18143619768341) (lf 10201423896) (lf 18143619768341) (lf 18143619768341)) (lf 93696104703966975552176150) (lf 972894631594852500) (lf 8389566517)) (node (node (lf 8191210140627843104918) (lf 12080472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 6376087635) (lf 9408965512754617893054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a3e1c6ef0f85 0x162a545c4730b76 0xe42546c4790c96 0xe321c4c3890ece) (w 0x95c1b64391868a 0x152c2c74a8f824a 0x100c20682ca9523 0x164c3a8858c9527)) (q (w 0x210c41688e90b1b 0x16fc54ac1890b27 0x16fc2c64a978c9e 0x4041ad4a998c9e) (w 0x2a7619c87811537 0x2a7e3d1865d0b49 0x232c550c94511d1 0x1af4259858d1547))) (q (q (w 0x1d6c1bf4aa588e6 0x24444528aa78d3e 0x23b447788271052 0x11cc35e826d0b1a) (w 0x251444e48278f2e 0xdf4555c8431553 0x404556c339030a 0x24fe4a0893e955f)) (q (w 0xb0c1fc826706f5 0x206c4318881049a 0x1c4098819102a 0xaa42174ab18f22) (w 0x2f618380bc8553 0xc1e3b387710d59 0x2ace0a185b90309 0x13bc05380b5019d)))) (q (q (q (w 0x1d943b587f4816b 0x2ade37e87d8956b 0x2a844214ab98f8e 0x163a55ec58f1577) (w 0x15f255fc7530eba 0xdf2560c7d90ed6 0x1f62561c14f0672 0x16d42b44ac58f8a)) (q (w 0x1e8c2d44ac78a96 0x250e4a289429593 0x169e2d387650b59 0x16b6095845d0afd) (w 0xf6c565c0f906b5 0x2b363ae874b0756 0x280a54cc13d1531 0x1d843ec4acf8dfa))) (q (q (w 0x100420582ca95a3 0x2b5611681a295a7 0x28b451085e51445 0x17a42f58a4e95af) (w 0x295c2f38a6295b3 0x17944bc4adb95b2 0x2b7656d898112ee 0x1f72429c94110a5)) (q (w 0x48c2be4adf8f8a 0x23a44a288dc95c3 0x2254496885495c7 0x2b9e3708a5a95cb) (w 0x2ba63db87bb0f32 0x2bae5178adf1461 0x15aa576c94511e9 0x1de42db858b15c6))))) (q (q (q (q (w 0x24843af4aef8a96 0x1b9c3dd4921905a 0x2256496889495e3 0x1fe2579c48900b1) (w 0x2bde3308af5881e 0x2be6488891f11d9 0x1fda57dcaa91121 0x1ea43e284090e32)) (q (w 0x26ac4d989b91376 0x2bfe20d838895fb 0x2c063d2841b0719 0x23dc581c94111bd) (w 0x276436e8a2c960b 0x2c2647a867a960f 0x23a2585c6df0d15 0xd72474c67b15da))) (q (q (w 0x2b941af4aed8736 0x23fc47e4b0d839e 0x18141e481b091fb 0x28c45808a068c0b) (w 0x2094449835c961f 0x2c4624385aa904b 0x2154470c92d11c1 0x15b60e7856d1627)) (q (w 0x15ea582cb050cf5 0x16cc2b34b1588aa 0x1f143ed4b178a96 0x2c6e24485a69633) (w 0x261a577c78915dd 0x20fc0a94b1d8466 0x20fe37087ba82a7 0x17f630085fd0cf5)))) (q (q (q (w 0xb2a58fc76706cd 0x1e643da4b21864a 0x29845498a669647 0x2c9622a858294c3) (w 0xdea593c3310871 0xce45764b29913a 0xd843a6835695db 0x1e643ce8a6e86af)) (q (w 0x278409189d486c3 0x28040918a629657 0x2cbe37e87e0965b 0x215a598c76d0fb5) (w 0x48c53348299052 0x96415c4857940a 0x221447988d89667 0xb2a59ac2c309ba))) (q (q (w 0xe3a59bc6f30e42 0x1e7c3db4b398502 0x2cf61a483669677 0xcc42184b3f822e) (w 0x2d0e24480149683 0x159e2b3874b0add 0x8b42b7c40f086d 0xb0c4118886968b)) (q (w 0x8cc08d89f2910f 0x224c4a0892a968f 0x2d2e2aa857c9693 0x2d1c4d08adf1345) (w 0x2d363d2838c968f 0x101c5a7c2810711 0x944549843096a3 0x2d563c78a8696a7)))))) (q (q (q (q (q (w 0x15f25abc7c90595 0xb5c1654b598c6a 0x2d764a0889296b7 0x1f82522ca450029) (w 0x22625afc6370e06 0x2d8e4728b6191fe 0x29aa5b2c56b06ba 0x29425b3c5e10bd6)) (q (w 0x2d9e5b38a570bc6 0xb2a5b4c27b0711 0x1e643d94b6b8826 0x239647f88e496db) (w 0x2d0a5b7c78116c9 0xcc415c4b43888a 0x2dce581892a96e3 0x102c20082d90595))) (q (q (w 0x2dde4a2890c96eb 0xe3a5bcc6fd0e75 0x1cf25bdc7650ee6 0x1e941c74b7d8dfa) (w 0x221644282c296ff 0x1ca25c0c7990f6d 0x6ec3094b838a4a 0xc9c15c41bb8abe)) (q (w 0xc9412882b8970b 0x2e261988436970f 0x2e2e38283270e89 0x2e36119811b0349) (w 0xd9a5c7c7ab071d 0x16f42c64b91868a 0x1b9419882b69727 0x2e5e1198438972b)))) (q (q (q (w 0x15fa592c6331649 0x1e6c3d94b9988b6 0x13f4280868a9737 0x2e7e230857a973b) (w 0x6925d0c80f1445 0x116c3474ba38232 0x2e9e3e78774974b 0x1eca5d4c75d06b5)) (q (w 0x18c45cf4bab8bca 0x233e49688ce973f 0x2ebe25a8bad91f2 0x22825d8c7c50fe9) (w 0x1ac4a548a1925a 0x252e4938818925b 0x235a5d9c0071102 0x252e26e80071296))) (q (q (w 0x162a5dac33906b1 0x2ee63c78bb78c9a 0x233646f89411199 0xe5446fc33906f5) (w 0x2ef612e83649777 0x20825ddc7911775 0xd2c3ba48219046 0x2efe47f88ee9047)) (q (w 0x22fc2284bc1914a 0x137446a88bf902a 0x2cf60898b3c9787 0x2eea5e2c34b0595) (w 0x41c2b44bbb87de 0x1ed25e3c7810c42 0xffc2194bc98f36 0x2f364078a069797))))) (q (q (q (q (w 0x162a5e7c6ff0d15 0x13ba5e8c54b0f2e 0x1d0c39e851d0e0e 0x152c2b44bd3888a) (w 0x2f5e2ed87b297ab 0x2b0a5eccbc10b19 0x2f6e1cc8ac38f2e 0xdfa5eec7cd0595)) (q (w 0xce42c68bdf9782 0x14743a14be18286 0x2a5e09e8a9697c7 0x28c2469c8ff11a5) (w 0x20ac4254be5901e 0x2f9e11484389097 0x286a5f4c0fb1319 0x8a42194beb9006))) (q (q (w 0x206c40c800697db 0x206e4168b289033 0x23362b388cd0961 0x1e3c2b48ae3176d) (w 0xbdc2184b298a96 0x1d742b44bb785fa 0x14c43a14bef86ba 0x2fce40189ee97e3)) (q (w 0x2e9a5fac0670311 0x245c37d4bf78ab6 0x2fe626e88d5102a 0x2fee1438bc50719) (w 0x21ea5fec34506c9 0x20ac453487b9056 0x2ffe13f82ca914f 0xd720efc1b503bd)))) (q (q (q (w 0x300608083990672 0xb0a415c82b1135 0x9745fe489b9766 0x220644082c29767) (w 0x12ca601c75b06f5 0x235c26e4c0580da 0x6de0db861291af 0x1a32603c7cb0cb6)) (q (w 0x25044224c098dfa 0xc41b348939126 0xeac1cf89f09817 0x281c1cc89f2981b) (w 0x4041ae4c0d981a 0xfec5574c0f8f02 0x2342608c7910276 0x304e42388d1923e))) (q (q (w 0xdaa5f4c10117d1 0x1c243464c15866e 0x1e4409d8380982f 0x88410b89909833) (w 0x307658188449837 0x1a60fc61d0ac9 0x306240ac8151026 0x18842b44c1987f6)) (q (w 0x21e2611c9a11843 0x30964238879923e 0x204e00388bf1025 0xce445fcbdf0b21) (w 0x2f72613c7970286 0x30740c24bdd8dee 0x30742b44c298ad2 0x8fc1218c0e9857))))))) (q (q (q (q (q (q (w 0x30be2258564985b 0x2a5a618c13f0311 0xd2c1e84a97841a 0xa6e123829a9867) (w 0x2ee261ac7c50fed 0x1d4c1bc4c378a96 0x4f44d543798702 0x30e619c837e8703)) (q (w 0x1a3a5f0c79717c1 0x1d742c84c3b88ce 0x30fe20d87fe987b 0xdfa620c0fd0315) (w 0x342416c82d113a 0x2d841ad489d813e 0x304c0c44b619092 0x310e23385829827))) (q (q (w 0x27ba622c45b09a5 0x3a2623c9e30c9a 0x1ffa624c1150366 0x25144654c4b882a) (w 0x1e043108b28989b 0x17ac3d94c4f820e 0x22fe3cb88be98a3 0x66a629c5550b51)) (q (w 0x1f346254c5580b6 0xe0c5e085909897 0x9841b44c578f2e 0x316e57d835a98b3) (w 0x15fa5f0c39917c1 0x19842d44c5d8aaa 0xfec0a78c5698bf 0x1d0c280873c98c3)))) (q (q (q (w 0x3196612818a98c7 0x1e7c633c6d50f69 0x11cc32a858c98d3 0x1d6434d4c6b8b86) (w 0x1c24549469b8b22 0x31b63e287db0866 0xd92637c79918cd 0xb643ed876d05ae)) (q (w 0x31ce314856898e3 0x1e6c63ac6c90f69 0x1b0c34086b098ef 0x1c9c1654c798f36) (w 0xd146058bfc98f7 0x5bc2ae85aa9817 0x5bc5224c7d8f56 0x2a44571856898ff))) (q (q (w 0x1b4033895a9903 0x320e195843892b7 0x26b2615cc2b0305 0x3216099813d161e) (w 0x10cc21c832b1525 0x15402b838e990f 0x37c0188a449913 0x322e1a2836717fa)) (q (w 0x1ab2646c7590d3d 0xbf41484c8f8d02 0x16ac1c7838d1912 0x2b8c2c84c9182d2) (w 0x1e4c23985b5158e 0xac1b44ae38a96 0x1eea649c11f034a 0x244c34f4c958daa))))) (q (q (q (q (w 0x23be477875b11fe 0xcac1918bcb0595 0x23bc62b4bcb8872 0x2b4a477c7930b22) (w 0x315e21984390656 0x293a488c91f1221 0xe5c5024c978dc2 0x1a1c2bf4c999436)) (q (w 0x994099838e9937 0x327e36187ba993b 0x2b4a650c6150b05 0x328e21984390652) (w 0x1f74652c76d06cd 0x15942b5861501d6 0x32a66468590994f 0x1634655caa11251))) (q (q (w 0x32be1ff82ca995b 0xe2a658c1b507a1 0xdb2659c7a50812 0xe4265ac0290056) (w 0x15a265bc7a901be 0x1aec5294b7396e6 0x1bf43ed4cb98d7e 0x1cf265ec3cf1977)) (q (w 0x32f41654cbf8d82 0x330621c82f918e2 0x10e45adc2f916b5 0xd9c1b68cc3868e) (w 0x46c639899e998b 0x1ac2663c77d01d6 0x48c2bf4cc9809a 0x33363b883649997)))) (q (q (q (w 0x12da667c7690ff5 0x1c6435a4cd18896 0xda2669c7a10d02 0x15546654cd58ee2) (w 0xbee17d87f699af 0x1a053c50d014d 0x9b453948219042 0x336e182874099b3)) (q (w 0x1a0436087a70d61 0x337e03584b699bb 0x2daa477c47311dd 0xc041c544198832) (w 0xe4417e838e96d7 0x1d843e482cb068a 0x338e37f874099c3 0x281a672c801145d))) (q (q (w 0x285a673ca2d074a 0x339e67383b7073a 0xe42674c2f70711 0x14ba675c4090f4a) (w 0x2f743fb4ced8172 0x33c62e18a5699df 0x33ce4c083a3142d 0x24364868c4d0965)) (q (w 0x4be0078009025d 0x2a42626c0530715 0x152c6394cf58b6a 0x31ca3bbc7770b6e) (w 0x1fda67bc781020e 0x1a043554cf98eda 0x1014674843699f7 0x32062a58c8099d3)))))) (q (q (q (q (q (w 0x15fa551caa30969 0x11cc2c54cfd805a 0x3406203838899ff 0x27c242ec8bd10b9) (w 0x285a681ca01074a 0x340c682c3b1072e 0x25b41dd8a009a07 0xec41d789809a0f)) (q (w 0x2d52683cd071a13 0x1c845ee4b558f12 0x2c02685c7fd0ff2 0x2862686c34502c2) (w 0x1a42687c9b9029e 0x10543fc4d118ed2 0x1f6a689cbdd0596 0xd9c662876d0de2))) (q (q (w 0x1d843fe4cc58866 0xd240bd47fb8ff6 0x14b405e417b868a 0x14b63798728817b) (w 0x125224cc4450931 0x11142494495888a 0x11a622184688927 0x2e0a24bc445092d)) (q (w 0x1e7c1c847298de6 0x2e0e3ce8bd68ffb 0x335a5ebc79f0f69 0x46c1b34cd78bba) (w 0x1bee37486fa9a2b 0x9e213ac24104e9 0x90413b42798482 0xd0e121834284ef)))) (q (q (q (w 0x1142229c43b08a5 0x10f423e44518876 0x11fe21e847e88fb 0x1c5238bc6eb0e2d) (w 0x1bb433f47158dd6 0x93611f824c8cff 0x2a72127c23f049d 0x1dec5764a9d8732)) (q (w 0x2d460b88b5095db 0x30da600c7811801 0x1e4c5454c378b66 0x2a363c98a8c9517) (w 0x31ca635c13d18d5 0x16cc5944c738efa 0x30461cc8c109653 0x2fea613c399184d))) (q (q (w 0xb245e94bfb8f52 0x2f4e0a18c848593 0x2aba642c22f1945 0x4405a4aaf8732) (w 0x2ac611f8ab0816b 0x1a40fc81f000d 0x20740034817902e 0x207643e82c2800f)) (q (w 0xb0a43ec87f0585 0x22341a142c39106 0xd0e447834290ff 0x13721e5c8ab0795) (w 0x236426e488391aa 0x137646d84dc911b 0x19fa447c9070cfd 0x241433f48ab9216))))) (q (q (q (q (w 0x2366484867e91ab 0x1d7a33fc9030cfd 0x24943af48db9246 0x240e49d87c28ebf) (w 0xf2a3e1c9390f85 0x250446d43cb928a 0x20e648f883891b7 0x216a424c8ff1091)) (q (w 0x22f442c485b91fe 0x20ee45e883a90b3 0x220a40ec9351039 0x24d433f4883926a) (w 0x219649b88648cff 0x21f240bc937102d 0x24dc46a487d926e 0x219e4938866917b))) (q (q (w 0x231a437c92710dd 0x249c44748c7924e 0x1e48d8006911f 0x20da161c91b0585) (w 0x23cc460483791e6 0x207e479881e9183 0x22da446c8f31119 0x22e443548b79172)) (q (w 0x21ce45c887290d7 0x52457c8b9115d 0x111c00a44e789ce 0x110e2218014888f) (w 0x52222c4450029 0x138400a44498892 0x13b6276801489c3 0x5245cc9dd0029)))) (q (q (q (w 0x28e400a48d5946a 0x23fe50f801491e7 0x52482ca490029 0x28f400a4907949a) (w 0x242e50580149213 0x5248dca410029 0x27dc00a491f92ea 0x564c980149247)) (q (w 0x13ba009c01309dd 0x44277400d801a 0x13be12288aa8023 0x19fa455c24511b1) (w 0x91445e467f848a 0x223e122888e917b 0x313a46ccbfb0711 0x1eac64849258b66))) (q (q (w 0x2d600480b4924f 0x24d60b2815b11fd 0x24de19e833b1135 0x291249cc6d71889) (w 0x29ec00680110026 0x5940ad8a449277 0xfb40a7837c9283 0x25d63d486b0928b)) (q (w 0x229c1be49938506 0x27de12c836c93bb 0x282e12c834906d1 0x1cf250fc4191699) (w 0x206251ac6cd0e32 0x163c2c6855308ea 0x1e242db8a909473 0xe2c2098b5a947b)))))))) (q (q (q (q (q (q (q (w 0x1b3418382b7056a 0x104e14187a50e32 0x1ab4380827f17b9 0x1e8438c8a350fee) (w 0x1ab2520c6d90d02 0x1b6434087190506 0xca46574a498f4a 0x293621c84330642)) (q (w 0xd925fdc5cb14c5 0x15344a54c458062 0x30742b34c4f8a9e 0x188407d8c918316) (w 0x1f7416c8b569947 0x176c3db42d98fc2 0x9bc44d4b578f3a 0x1f143fc426f84d2))) (q (q (w 0xca419082ca9137 0xca609b88188643 0x32c2657c76b0b55 0x8fc14e4d17868e) (w 0x1c4204d198482 0xd041be415782ae 0x347643c892e9a37 0x26aa68fc7a31135)) (q (w 0x26ea690ca1b081e 0x348669084070812 0x4d607881350309 0x24ea691c40f136d) (w 0x347c2948d258cae 0xdf2693c7a3186a 0x2aa42b4875d0ea2 0x61442288431606)))) (q (q (q (w 0x1d741be4d298276 0x34b63e487dc9a57 0x2a7a697c26d0d3d 0x18ac49d4d318902) (w 0x1f1458c87dd0a12 0x2c563188b149a67 0x197e32f86591275 0x23fa69ac0ed103d)) (q (w 0x34de00680110026 0x241a69cc26b06fd 0x34ee541800d0022 0xca269ec407085d) (w 0x1b40c44329827e 0x8d4114894e9a7f 0x350e0bb89069a83 0x22ca6a2c13b06f9))) (q (q (w 0x22ce1df83fd0586 0x29126a3c3e70869 0x31fa6a4c16d02e6 0x10ec2b24c7f82ee) (w 0x1c1458c4d4b887e 0x15ba6a7ca931a9b 0x20744444d518452 0x121c2d24d538636)) (q (w 0x17642d44d558f4e 0x106c44d4d578aaa 0x30561238c149ab3 0x1a7a6adc4090861) (w 0xb8c1bc4d5d8eb6 0x8bc2b74d5f85ca 0x358e021869e9ac3 0x359603180ff0315))))) (q (q (q (q (w 0x1eba6b1c0411ac5 0x212c4994d678ea2 0x35ae3d781891ad3 0x106c3d186610ff1) (w 0x19844dc4d6d8f8a 0xf1c1fe4d6f9512 0x35ce38c87429ae3 0x1aaa6bac7190ff5)) (q (w 0x35de38c86cb090e 0x12d26bcc5550b01 0x14cc25a4d7b80da 0x35fe01a84429afb) (w 0x12da6c0c06d0315 0x17461844b78a76 0x360e38c87fe9863 0x36162aa85d91621))) (q (q (w 0xa8a6c3c12b1209 0x7126c4c18b184a 0x28ac69b4d8b8452 0x36364068a2e9a6f) (w 0x35bc57a4d8f9022 0x259a57aca891372 0x4ec1bf4d91866a 0x15fc282863e9b27)) (q (w 0x365e00984449b2b 0x342c6ccc32b0869 0x13426cdc40f0452 0xc4c4424d9d8a62) (w 0xa1c356430d861a 0xcac68543138e3a 0x356e3d284091ab6 0x10c26cfc4050861)))) (q (q (q (w 0x45c5cc4da1880e 0x12240bb85aa9b47 0x11542654da58f56 0x195c024893b0a82) (w 0x1e8c69885a50b56 0x16ba6d3c4890aaa 0x18bc49d4da98aaa 0x20d40574dab8c6e)) (q (w 0x36b642d81f6815f 0x33ba6d7ca931a15 0x33be19583231526 0x2e426d8c40f0ff5) (w 0x9b414f4db38252 0x36de3e3893a9b6b 0x36e619a822f0869 0x33bc365871918c5))) (q (q (w 0x15546aa4dbb8e32 0x2aac60c4d558bb2 0xc041654c198312 0x1da43e486b10d56) (w 0x36f63f087dd0e0a 0x19ea6dfc71b1275 0x4ec60c4dc18a62 0x14f42a0893a9833)) (q (w 0x37163e487da9b87 0x347c5d883051a25 0x309414f4d1f9a9a 0xb2c38287da9b8f) (w 0x372e0088d7e9b93 0x342a6e6c8a71229 0x2aac1bc4dcf883a 0x191c46b4dd18312)))))) (q (q (q (q (q (w 0x4c69d46478ca2 0x23ec33d46519506 0xa8461281889a77 0x374e29287fe984b) (w 0x375619583230595 0x16aa6ebc2350871 0xcd421c4dd98922 0x12042448d969bb7)) (q (w 0x37763ca8d2e9b2f 0xa326efc1170889 0x378635886ab0602 0x378e268802d0991) (w 0xd9a6f2c1170afd 0x15742234c45988a 0x37a605081e29bcf 0x2b126f5c7210fed))) (q (q (w 0x1fda6f6c7030c62 0x371a6f7c721083a 0x15e41b54dc784ca 0x37ce09d89b09be3) (w 0x31ca25bc069096d 0x174c52b4df581f6 0x9c41bd4df78baa 0xdfa6fcc79507d6)) (q (w 0x207c1948dfb84e6 0x1c5a6fec8851102 0x1c6439f4dff9232 0x380632b85a48e7f) (w 0xde26bbc7a31aed 0x37f2701c13b07da 0x1de46404dfd8f2a 0x381e29284949c0b)))) (q (q (q (w 0x38263ce85e30f6d 0x18f632084e30c79 0x20fa320c8fd1261 0x4cc1c44e0b8bca) (w 0x148c24c4e0d84ca 0x33064f48cc09c1f 0x3846042811f0349 0xd1450f82dd1631)) (q (w 0x10242194e1397fa 0x330666084329c2b 0x385e3d0871919dd 0x332270cc04d0929) (w 0x1bfc3a24cc98096 0x3876415835e9c37 0x27ac70fc80713dd 0xe3c02581a09c43))) (q (q (w 0x387e3d28e1e9c47 0x27b2712c1690b51 0x1cbc58c4e27901a 0x1024714cc350862) (w 0x27bc4f68e1f1c57 0x1f8270fc807101a 0x1aa41484e2d8e12 0x27aa717c0570602)) (q (w 0x1b243dc4e31900e 0x5a45bd85aa9c67 0x10cc5ba87da96f7 0x1e743db4b7597ce) (w 0x38de03d84469c6b 0x125271cc6db0f71 0x38f62d48e3b8a46 0x15a271fc15f0345))))) (q (q (q (q (w 0x1bf458c4e418ea2 0x20344f789ed1c87 0x391e4f58e45900e 0x53c51e4e49992a) (w 0x277c35c89e49c97 0x67c02481a493cb 0x393e66a868e9c9b 0x391a05ec0bd0ffd)) (q (w 0x1a3a723ce490bd6 0x2c0c5e34e518ec6 0x38ae3d28e2a9ca7 0x27aa72ac5570b01) (w 0x1db405e4e1f9c3e 0x32366468a8a817b 0xdb270fcc691c3d 0x10e40cb8e5784ba))) (q (q (w 0x36bc1cd832b13aa 0x27a42f187a313d6 0x396670f89d71c92 0x193c4d3822d18ad) (w 0x190c4f48e5913c6 0x1c0412e868c9cb3 0x311c2f18e309cb7 0x39667248e5913de)) (q (w 0x320272ec14f1901 0x39863108e5f820e 0x278c4f0814f0f02 0xe6c4f585e30bd2) (w 0x387c4eb8e490b62 0x269c119898b1cb2 0x178c4f14e63845a 0x39963c5879713d6)))) (q (q (q (w 0x3914733cc6f13d5 0x376a735cbf31cd3 0x254629d8951046e 0x23d40a78aa119e9) (w 0x814116867b134e 0x278473589ed1982 0x16c42f185e913c6 0x387c4eb8e651cb2)) (q (w 0x391c4ef89511c92 0x254673489ef1c62 0x1dcc3ef86890b01 0x33061b683670eda) (w 0x33d61a989e11656 0x1db43108d151315 0x33d630a87dd19ea 0xdb41b38cc30865))) (q (q (w 0x187c4c58b2b0466 0x254467a89ed0c4a 0x27ba4a8c9e906a6 0x398c4f48803190e) (w 0x275c4a889d51cca 0x3752595ce491c3e 0x10cc21c8cbd13d2 0x27547318b2b13da)) (q (w 0x387c4eb8e6512a2 0x202c4f749519c92 0x276465d87c513d3 0x1e644f44b2b92a2) (w 0x1a324f4c6d50f6a 0x2a842c74cbd8d02 0x2cac40789ec9987 0x2daa4a8c95113b2))))))) (q (q (q (q (q (q (w 0x4ac62c4b2b860a 0x33d62aa85aa96d7 0x2a42089c1131171 0x116c2c14ddb8f26) (w 0x1e7c62687fc9c3f 0x319c4f547fd868a 0x38a2626c7a51c8a 0x11cc2c64e299a9e)) (q (w 0x275c1d38e669c63 0x25464a8896b189a 0xa42626ccf91965 0x18d456f4cf980a6) (w 0x38864a88e209c8f 0x28e409c81411041 0x319a51cc8d709ba 0x1a7a724c6fd15a2))) (q (q (w 0x319c7104af995f2 0x39663b08cba9c43 0x27bc40189ed1c42 0x15542bd495192a2) (w 0x398e3c78c809c43 0x399636d85df0f71 0x1a6a733c7991135 0xa4234dcaa116ee)) (q (w 0x232c25a4e6985ee 0x39b60bb8cf49cd7 0x15a2089c1250225 0xdea092c5f90bfe) (w 0x16422fcc2410486 0x2aa449445ff8286 0x39c634087749cdf 0x39ce2bd80330af9)))) (q (q (q (w 0x2e8a651c2171945 0xcbc4ac4ba38106 0x256602d8069056e 0x352e30f877d1a95) (w 0xdb41b383491afd 0x39de07c81849ceb 0x8840c24e79842e 0x18842b34e7b873e)) (q (w 0x34bc4ed4e7d81f6 0x1adc36486e3147e 0x39fe4888441087a 0x1fea740cb6306b5) (w 0x11742c14e838e42 0x1e846c14e85824e 0x3a1e24186aa9b07 0x1fd2744c7a10e4a))) (q (q (w 0xd6a745c7a10e32 0x8b40df4e8d820e 0x1e9c2d54e8f8466 0x3a4e16e82629d23) (w 0x2d1274ac331172d 0x1e9c5884e978662 0x110421e8d2e9623 0x1c7c33187fa9a5f)) (q (w 0x27764ee88f09d33 0x28ec46e8aa1186d 0x10f42d885e30aca 0x1eea74dc43b087e) (w 0x148c2d54e9d8dba 0x176c2d44e9f8b52 0x1b845b64ea18f3a 0x16ac29186689d47))))) (q (q (q (q (w 0x3a9e1cc837c9d4b 0x1eda754c3390276 0x2240cd4eab8bd2 0x172c73e422b8456) (w 0x15f4282857e9cfb 0x36566ca857c9d5b 0x34ba757c48d153d 0x1fea697c7950d7a)) (q (w 0x15042694eb18e3e 0x169402a85a89d67 0x3ade24785a69d6b 0x1ed275cc78113e9) (w 0x176c75a4ebb8f3a 0x229275ec79d0aaa 0x1e743dc4ebf90b6 0x3b0e3ce8c669d83))) (q (q (w 0x16aa6a5c5c71a95 0x18d45974ec580a6 0x1e04080856a9d8f 0x622764c43b087e) (w 0x16fc2ff4ecb80d2 0x3b363cb843f087a 0x2c52767c079056d 0x2d62768c5550bb2)) (q (w 0x3b4e2aa85dd023a 0x3b3a76ac53d09a5 0x1afc3d74ed78662 0x3b6e03c819a9db3) (w 0x133a76ec7631749 0x1e8c68f4edf8916 0x1d843b58eb49a3f 0x7cc75f837c9dc3)))) (q (q (q (w 0x3b8e19c835a9d7f 0x1bf4772c3310e89 0x387e0918e1e9dcf 0x3712774c5590af9) (w 0x59c75b4dc58dfa 0x1de42db87ae9d6f 0x3bb62ac8b989dd7 0x1fea777c6810d1d)) (q (w 0x1322778c51f0a42 0x1dac3ec4ef388b6 0x3bd627e85010af6 0x1b245198d2f147d) (w 0x156c75a4ef78dc2 0x39963ce8e649df3 0x2e62588c55d1621 0x1b843da4efb8eca))) (q (q (w 0x292a77fc7991dfb 0x2c5a77fceff1006 0x1f741b3861501d6 0x1d9c51b8ec913ea) (w 0x20fc77e85e50ec2 0x23ac5818eff148e 0x282421d8ecd0b7e 0x1eea58bce651476)) (q (w 0x2c5c4b98ec98bd6 0x96475c4b178dc2 0x1bf430a868d1d36 0x34bc52389db1c92) (w 0x23b458189111a96 0x292c51f8bb911d6 0x1d8c3cc879b0f62 0x17a451d8a3718ce)))))) (q (q (q (q (q (w 0x10f464a85b10bc6 0x2c5c5198a09087e 0x2ee62f787ba8f63 0x15dc1b44d4b8ac2) (w 0x1eec2bbc2590d1e 0x3a6e3da87630ece 0x256421b82051529 0x19344058a1d0662)) (q (w 0x9943da87991496 0xf9c21e843f184e 0x23c4453833906fa 0x28dc74d89f50732) (w 0x23b473f85851a96 0x2c5c51985d31d9a 0x25cc50481430f2e 0x28406a49598f62))) (q (q (w 0x31dc51f4a1d8a86 0x24444ac89db1a5e 0x25cc5048ecd11da 0x256658b8a330f62) (w 0x28de4ac8ebb1475 0x28dc35b890d1ded 0x282421d843d00da 0x28cc3d889730ba6)) (q (w 0x1b8c3da47b1962e 0x256451d879d121b 0x1d0a3d8c7b113b6 0x148439e49598a7a) (w 0x1b5c77949738e8a 0x291a504c4810a7a 0x201c4068a4b1c86 0x1ec63d88a43146f)))) (q (q (q (w 0x2d2a51dc5e71c3d 0x388251fc1230bba 0x9941504b1788b6 0x309e2ad85a89697) (w 0xe3a697c76f0d15 0x3a4c3454d4b869a 0x38863b78e1f8d1e 0x68a73fc1111dd9)) (q (w 0x5947114e9380f6 0x1ebc65585909c47 0x3a6e3c4843f087a 0x106c580876d0ff1) (w 0x290c63487b09d73 0x10241c44a37946e 0x3bce141838e9d9b 0x2dea77bc12306d1))) (q (q (w 0x2dee3d5804b009a 0x314a77fc4e30cd1 0x48c5c84c538f56 0x3c0e1a283689e03) (w 0x3c1612c810f06d1 0xe4a61fc7a5187d 0x35da783c7a50836 0x4045594f098d02)) (q (w 0x3c3655f837e9e17 0x379a68bc4151a2d 0x1e9c2d385a90922 0x9641a383649bcf) (w 0x2c8618e8b209e1f 0x3c4613f831f056d 0x3612789c7a10d55 0x1ea44114d858f4e))))) (q (q (q (q (w 0x1c643d086b29047 0x3c5e01a82629e2b 0xdf278cc6811325 0x208278dc74d0e8e) (w 0x70a78ec0f50212 0x1dec3d743cd879a 0x2afc1be4f1f8766 0x2a8455481430f2e)) (q (w 0xdb40ea8438957f 0x3c8e1038e769e43 0x3c960188029055d 0x380249bc93706b5) (w 0x7f2700c7a30ab6 0x22c2f643cd879a 0x1a42793c19b033e 0x1b1c78c470b8e16))) (q (q (w 0xdfc02285909e33 0x24cc49488a71542 0x202c4e94f2982a2 0x8942194f2b8f32) (w 0x2a2c38c89ca9e5b 0x274c3fc87f70c86 0x3cb44e18f2b1776 0x41c4c4810112d2)) (q (w 0x17e41f382410a96 0x2a422fcc7bd0f2e 0x1e3c326875f177e 0x914121854b0b66) (w 0x6146b487ae8ebf 0x3cae235858c9777 0x2712796c79f1219 0x11cc54b4f2f8db6)))) (q (q (q (w 0x200c4e94f3180da 0x1e4c239869e9e67 0x16aa79ac2450482 0x1a1c6654f3782d2) (w 0x5dc59c4ef79dee 0x3ce612c8bfc9673 0x2da279dcd690315 0x3940bc4f3d880a)) (q (w 0xa1c6474f3f8502 0x3d0640689d0991f 0x201c7a1ce4313a5 0x31a47a3c9cf1e8b) (w 0x3d2e033818a9e93 0x31a44e78f491e81 0x3d3640689ce9e93 0x1a727a7c7031631))) (q (q (w 0xda27a8c8a31222 0x39bc1bf4f538ee6 0x3d5e0a1837e9eab 0x1ed43b182591811) (w 0x25a27adc6dd1eb3 0x16344e381430bd2 0x3cd44898bbf186e 0x19342d886bd08e6)) (q (w 0x50c5ef8a909ebb 0x17944b489c70746 0x19347ae89c50bd6 0x1e6c4e989c91396) (w 0x16c43c187990f3a 0x90c12087bb0f6a 0x3bee77d87b29ebb 0x27027afc25d182d))))))))) (q (q (q (q (q (q (q (q (w 0x3d6c4de8f491eba 0x3d8611684329eb7 0x273a7adc6d51eb5 0x2e627adcf5b100e) (w 0x3d0a7b1c5550bb2 0x1d2c2c74f5b9eb6 0x1c643d08c349ecb 0x3da609189f69ecf)) (q (w 0x1e544e5878318e9 0x11a263acf491382 0x152c46d4f6b8a0e 0x3db612282430efa) (w 0x1df43df81430ebd 0x17ac4e389d312d2 0x1ed43dd8e0b0f32 0x3d6c4e88f491382))) (q (q (w 0x1d7e36a8ec31392 0x1d7c0be85770bdd 0x1d9c3b187bb1d86 0x1b547ae89bd0f6a) (w 0x2f422bbcf491382 0x17a44e38f6d11d6 0x1934239857712d2 0x1e6c4e989cb0f7e)) (q (w 0x27043da87bb0f32 0x31d47ad89d11e92 0x1d7c4e285bb0daa 0x2f522bbcec31392) (w 0x3d6c7a0475f8c3e 0x368a2bbc577139e 0x84c0c547bf8ab2 0x2f562f38b9897a3)))) (q (q (q (w 0x3b6a63ac5e91929 0x116c2c04da382ca 0x3cce3cc8f329db7 0xae24acc71f12b1) (w 0xe647ab4f4184b6 0x15dc4df82430482 0x3d5e2f487ba9e93 0x3d3436a8f330f69)) (q (w 0x3d361cd87ae9e67 0x2bec7a44f5b8b6e 0x15dc4df823f1802 0x3d7636e8b229e93) (w 0x18543de8ab713a1 0x16dc79981010ad2 0x1e0412282431242 0x3db62a58577137e))) (q (q (w 0x1f643458615185d 0x1aec4e586fd0d02 0x15dc4df87810d6e 0x270c5cb8988985f) (w 0xd741858427020e 0x21ec4158d1906b2 0xec46178eeb1266 0x16dc79989d1047e)) (q (w 0x91412189210f7a 0x152c2bb89bf0f02 0x2f2a213cf6d12d2 0x270c1cd89c1139a) (w 0x34662bb89bf075a 0x34641198bc71311 0x15dc4df83ad1386 0x2f1c74a89889a33))))) (q (q (q (q (w 0x270a7b7c577137e 0x109c4de8f6f1022 0x3db44b4854b0b6e 0x66c04785ec884f) (w 0x109c4e74f6d833e 0xecc68c8968884f 0x30ba68cc577137e 0x3dbc4e989bd0f8a)) (q (w 0x20247a14c2f900e 0x3d0c61789c29e87 0x346461687af12d2 0x274421388911252) (w 0x26fc3c0854b1e66 0x109e4e785b70aee 0x32ea616c4091681 0x109c46e89210f7a))) (q (q (w 0x3ccc4e882450486 0x15dc4df87810a96 0x26942fc835c884f 0x229c41588db177e) (w 0x24544878913029e 0x11cc79a8397117e 0x1b0c36e89cb137a 0x91411f82430482)) (q (w 0x15dc4df87810a96 0x109c79786b7084e 0x26241168b74847f 0x11cc6308925134a) (w 0x274c4e585eb138a 0x1eec3b087990f36 0x90c120823f0f6a 0x152c2bb89bf139a)))) (q (q (q (w 0x25a479989d1084e 0x31bc4e9423f9e92 0x109c11f89c31016 0x31a44e0423f8b66) (w 0x2f8211fc427047e 0x27144b4864d08e6 0x17a44e089d31396 0x1e643cd85b10bca)) (q (w 0x9043da87bb0f3e 0x8fc4e38577137e 0x3d144e8423f8daa 0x8fe11f89cf1e66) (w 0x273a120c7a9191d 0x1e4c4e587890d86 0x273c3c187b5047e 0x15a211fc23f0f12))) (q (q (w 0x3aec4e4424396c6 0x2c4211fc6d5047e 0x1484296424582ba 0x3d1a213c73d0e8a) (w 0xd4234423f847e 0x17e611984348aef 0x2742361c3e71135 0x4846ca423f847e)) (q (w 0x8fe799823e91b7 0x22aa489c82d1121 0x110444748ab8882 0x13be22084ee911f) (w 0x22f233fc4410cfd 0x155475044418882 0x24562ec8b16917b 0x9124b4c5e71cfd)))))) (q (q (q (q (q (w 0xcd46b042458bc2 0x26961cf8e029313 0x3bd24dec7891dd5 0x1e643fc49bf89fe) (w 0x270e3d58e6c9383 0x3c424e2c7ab1671 0x176450449c78d9a 0x272e3158ab89393)) (q (w 0x25124e6c5cb1945 0xe8c61849458f2e 0x12de2e984b6939f 0x3c2a2ffc7970bfd) (w 0x1e846dd49d18732 0x28262ec8da693a7 0x1a6a55cc7891c09 0x8cc70a469b8f26))) (q (q (w 0x2c5e3cb8f289623 0x19aa59cc7971e19 0x1aca333c66709d2 0x2542335c6af0ec6) (w 0xd2478243b7876e 0x1ace27289d28d5f 0x29124e9c5b71571 0x2ff255cc9eb00fa)) (q (w 0x187426e4b7584a2 0x3dc69a4c2f8c2e 0x18d466040f7847e 0x4c6e54c318252) (w 0x279665c89e4991f 0x24b64ad892d12ed 0x1d12409c23f1025 0x256e382832d865a)))) (q (q (q (w 0x3bda651c5070fc1 0x17a43db87650ece 0x2aa45508b389973 0x330608b8a0a9673) (w 0x15da68ccabb0bfd 0x1e946ac4d358a0a 0x61455d8a909ab3 0x35860a18ae29577)) (q (w 0xefe1df83c106f5 0xba41728c030d39 0x1e243c98a7285d3 0x300e0a181868783) (w 0x1dd26d3c7c51b05 0x34344dc4dbb8f4a 0x280c4c18a191512 0x1e414082b49b97))) (q (q (w 0x59c0ae89069c07 0x4e423c894a9c0b 0x252e11f8ddb0b16 0x39b63c984730b21) (w 0x16ba6efc12b1bbd 0x159273fc7a30ab6 0x208440984dd0c36 0xd041bf4ea1847e)) (q (w 0x20f40854eeb8292 0x93a085c23f102a 0x32ac4de483d859e 0x193c5374cab947a) (w 0x19344dd4ef58ca6 0x286a77acef51362 0x2a2277bc7850f16 0x1e2c5084f05900e))))) (q (q (q (q (w 0x1e5c5354f0b8f12 0x261a785cf0b142e 0x25324a7c94f0432 0x253e4a78209041e) (w 0x1e8435a86f318f5 0x12402685a698f7 0xfec0a783789e1b 0x3ca6464847e9e23)) (q (w 0x160254dc33b1535 0x8fc13745818ede 0x205611f881484df 0x205a003c23f000d) (w 0x8fc6274817847e 0x208611f8820989f 0x207a40cc23f1031 0x8fc442481f847e))) (q (q (w 0x221e11f8886910b 0x2072440c23f1101 0x8fc43e481d847e 0xb0e11f82c290fb) (w 0x2cd20abc23f02ad 0x8fc1864b35847e 0x354e11f8d52861b 0xca2459c23f1165)) (q (w 0x8fc6fe4329847e 0x28e611f8a389bfb 0x3c7249bc23f126d 0x181c332423f847e) (w 0x26042ee8a6a9e3b 0x176c2f4897a9e5f 0xa0415b4f2f9e5e 0x4645224f3380f2)))) (q (q (q (w 0x21c413b4f35821a 0x181c3344871903e 0x296429d89649e87 0x20be40a882e9e8b) (w 0x207c434407180e2 0x1e6450d4f47849a 0x9d27a4cbd70f6a 0x29da13ac88110de)) (q (w 0x2aea7b7c7990f36 0x13727b8c7970286 0xec476c4f739042 0x3dd611a84349db3) (w 0x2ddc1bf875b0d39 0x3dde4998929114e 0x16a27bcce6f0f5d 0x3dee2ae87ab02de))) (q (q (w 0x328a7bec6fd0e89 0x1f1c31d4ca38a0a 0x3d327bfc7db0fc2 0xac1584f4d8f16) (w 0x341c4a84f81856e 0x175c2e68a629a0f 0x1e143c38a769f07 0x3e1e16f81e29f0b)) (q (w 0x1dcc3b281690719 0x314e0b48c529f13 0x1a4a7c5c5b91521 0x8fc2774f8d84be) (w 0x54a7c7c47308ea 0x12443584153902e 0x42a7c8c7a7050a 0x191446b4f9381ae))))))) (q (q (q (q (q (q (w 0x9ec5e24f958c96 0x1ffa50fc389143e 0xb7c0524bc58832 0x1e041ed8e8c814b) (w 0x3e662268f729f2f 0xf42779c7a91de5 0xdf27cdc7690ee2 0xce43cb83990286)) (q (w 0x20ac5818bee9f3b 0x1ad25f7c9331256 0x1bdc3ed4f9f851a 0x15dc34646f78de2) (w 0x203453f45778d16 0x13424946f78dee 0x3e8636086ac94ff 0x231e46b88c708fd))) (q (q (w 0xa82447c88f11ad 0xd7268ec7af1a3a 0x9b446f4afb95f6 0x9b409d83789f47) (w 0x1a2c26185469f4b 0xcd436a873b0f76 0x139437986f714f6 0x139637a86f109d6)) (q (w 0x61a275c6f714f5 0x212c0c346f58202 0xe9413682a08def 0xe2c67c838c9f4f) (w 0x3ea64248f2299f3 0x2ce27d5c7a10fed 0x50c2c64fad8286 0x3ca64108f289f5f)))) (q (q (q (w 0x1a2a7d8c03308d1 0x67a78bc68d1e2e 0x4440d04fb38222 0x204453d4fb582ba) (w 0x50c69585fe9f6f 0x24a45508933114e 0x13944088a2a9a57 0x3ee45918a7a9f73)) (q (w 0x13944058a2a94f7 0x134253dca7b1506 0xcf41374a838116 0x17845414fb98676) (w 0x3eee12582a29507 0x1ba646c4731919 0x544654406f905e 0x1b5453d482f88f6))) (q (q (w 0x13962728a2b1f6e 0xdea515c14f104d 0x5a41c44a7b9aba 0x35763b383649953) (w 0x3ede2d58e190339 0x3232762c0571d89 0x12527decaa116ee 0x1bcc39e4fbf80ae)) (q (w 0x139636a84e50de2 0x68a378c11d033d 0x112c650407380e6 0x1252650c0eb0de7) (w 0xca44404fc180a2 0x3ebe3268fae9f87 0x31227e2c8c308a5 0x31262ac834d02d6))))) (q (q (q (q (w 0x3f1e440826b1031 0x3f2609c81411041 0x9de13b887d10d9 0x12d2621c1271885) (w 0x13942754fcb80d6 0x13ae0a8881889cb 0x6827e6c273105d 0x1b6415c4fcf8242)) (q (w 0x237c14b83589fa3 0x1bc611986f0852f 0x20627e9c05103f9 0x5040c34fd58212) (w 0x1141504fd780ba 0x3f6e23f803d1fb3 0x32ac2c580431f25 0x2a842db854b0f12))) (q (q (w 0x3e4e51b89bd1252 0x1bbc160887f1241 0x164402e8fd88583 0xb0243fcfc91042) (w 0xc2c5a542c18dda 0x26e469e84070712 0x26425a5ca19145e 0x3f664d1898f19d6)) (q (w 0x26e44d082291695 0xb8c13c4b4b945e 0x30ba7eec29f0546 0x19bc3258bbb1f92) (w 0x16dc3bc85690f12 0x26f44958b030a96 0x3f86022829e9fbf 0x3f8e0a0805d0b22)))) (q (q (q (w 0x369a7f2c7dd13d9 0x201c5184da7881e 0xa7c1328f071fcf 0x11cc409801f004e) (w 0x4e4099893310f6 0x1e242c5843d0282 0x15ac27b89291542 0x152c2db87790ad2)) (q (w 0x281c4de892b1606 0x32ac09e89ad0286 0xaf41a14f078776 0x17ec7ee8921049e) (w 0x11b451c886d10d2 0x205c40f84ef00da 0x4e40a18fc91026 0x2a842c5843d0282))) (q (q (w 0x994358434389ee 0x9c510829f0d8a 0x1a041a1844f003e 0x162c2358a270f52) (w 0x281c5148aa10a96 0xd147834fe98286 0x15ac7f48143140e 0x24ac581854b0ad2)) (q (w 0x24a4499887b1956 0x16dc1a983bb137a 0x286a783c7790f12 0x10a41514fe99c86) (w 0x10a600f80271aca 0x3fae21e84731026 0x50c00382c10685 0x162c21e81410272)))))) (q (q (q (q (q (w 0x13dc7f543439542 0x3fac21483429fd7 0x1de42b4856b1e0e 0x24cc43d884b06a6) (w 0x16dc2c5892b1606 0x24a4550854b0f12 0x32ac0a08139137a 0x185459744298776)) (q (w 0x3fae279867a9e0f 0x3c1c7f6c5651026 0x91c7ee84731fdf 0x2c0c499887b06da) (w 0x21b449888fd1256 0x16dc2c5843d102e 0x152c4de89291542 0x15927f8c7790f12))) (q (q (w 0x11e475086271fd6 0x24ac581877908e6 0x162c21e893111fa 0x2a842a587890b6e) (w 0xaec13c4ff39252 0x3f7441e824f0542 0x3fc47f98a2e8577 0xaec3bc80070582)) (q (w 0x205c436881f10d2 0x1e242db858b087a 0x21ec4948aa10a96 0x20441a989bd1266) (w 0x3ac07f817f0302 0x50409c81430852 0x15a2214c3bb1956 0x152c2db87791e0e)))) (q (q (q (w 0xeec4de892b1606 0xd0c23988129fe3 0x162c21e81410272 0x10d21a1c4f71542) (w 0x108c5a588011a42 0x286468089b89fe7 0x3fd43bb8ff29feb 0xa8c10282650616)) (q (w 0x7c0138d65053e 0x15a42b58ff10686 0x21ec42583530ef2 0x4cc4958b031266) (w 0x16dc655813d0286 0x26f4494854b0f12 0x2c0c7f747778776 0x1de449888fd1256))) (q (q (w 0x207c43482bb08e6 0x21ec21e881710da 0x16dc2c583531266 0x24a4550854b0f12) (w 0x91c1b64fef937a 0x3146a084349fe3 0xa8c171830b0162 0x3f646908ff1053e)) (q (w 0x159427984f91002 0x3fbc5a58ea10c4e 0xb0415d847308f2 0x1c41a886d10d2) (w 0x5fc0c08817103e 0x1ddc07580fb01fe 0x4f421e84290846 0x4cc0a181390282))))) (q (q (q (q (w 0x1e243bc8cab0b16 0x21ec1a985b70a96 0x24ac58189331076 0xeec4de89291542) (w 0x35ec28a84dc8853 0x3f2400388130582 0x162409c81430876 0xb043378d648583)) (q (w 0x15ac0928fd709ee 0xd4c494893111a6 0x15a4499884b0f12 0x2c0c2a585b70ef2) (w 0x10a41dd89bd1256 0xb043378bba8583 0x152c3c487790ad2 0x26f44958b030b6e))) (q (q (w 0x3e52160c4290776 0x356451845159032 0x20446c78a07135a 0x50c21486430c9a) (w 0x2e447f44777827a 0x108c326880d1696 0x26f4499887b0eee 0x3ec07584290776)) (q (w 0x60409e81430266 0x20f47f147778582 0x21ae435887f1042 0x248243fc66d0851) (w 0x21a415d47c38f86 0x2d2e40b881f10da 0x133a6a0c6730311 0xa7a750c05b0dae)))) (q (q (q (w 0x21a41368fa7107a 0x35027f7c81f1e52 0x13742268a211d42 0x145c235884b1452) (w 0x1ddc74d886b0b22 0x2a8416080ff01e2 0xd4c499887b1252 0x21fc2b2844b0f12)) (q (w 0xeec4de892b1606 0x19142db87790a96 0x1eb42c285f10852 0x21ae408817d0ac2) (w 0x21ec58b8c151fc5 0x21fe4948aa11266 0x305650c8adf1435 0x20f614f883d0541))) (q (q (w 0x3a865c88fe91431 0xcfc34e82f307f9 0x9b41bc837f0eb6 0x21fc40b8f291162) (w 0x24cc45383bb1d42 0x24a4550859116ee 0x3ac40684230f12 0x350243fc3bb1d36)) (q (w 0x1934327887f00da 0x1ddc2c8851710d6 0x10a416080ff01e2 0x24cc494884b1542) (w 0x1e243bc83bb137a 0x204a160c5b70a96 0x62a214c01f0942 0x4e40a084290442)))))))) (q (q (q (q (q (q (q (w 0x276c3c48cab0b16 0x24a455089331096 0x1de42b4856b09ee 0x24ac581854b0b6e) (w 0x1dde1608951137a 0x145c00f84a11785 0x62a435c591030e 0x212c7ef866f003e)) (q (w 0x152c2b585691266 0x16dc4de892b1606 0x276c3bb887f8ef2 0x1dde160895113ce) (w 0x13c16581b503f5 0xe245d9811305ee 0x269c5c884071a7a 0x4cc0a1813d13ae))) (q (q (w 0x494435411389ca 0x15a42b584f71f16 0x8a4089486b8a96 0x3f92089c13d134e) (w 0x262c1c88c730ec2 0x275c4d38113080e 0x21ac0998143027a 0x15a430a877713b2)) (q (w 0x16dc2a587890ef2 0x24cc42589e713b6 0x24a4550892b1606 0x1dde1608951137a) (w 0x262c089881113b1 0x44e160877701f6 0x311c3bbce431c4d 0x24a455081131f16)))) (q (q (q (w 0x16141608951137a 0xb0c45641138f12 0x21ec1a142c187ca 0x32ac49487891266) (w 0x16dc3bc85690ad6 0x26f44958b030a96 0xd0c33b8d648687 0x24cc42587790ad2)) (q (w 0x152c2db892b1606 0x30bc7f64343937a 0x21a415d847308f2 0x3f2440b881f10da) (w 0xd0c07f817f0302 0x24cc43d877913fe 0x24c447e892b1606 0x32ac0a081390286))) (q (q (w 0x1e242db858b087a 0x26f44948aa10a96 0x204c23684dc82ff 0x10f40a081391f92) (w 0x10a433b818a8303 0x15a42b5861d0687 0x50421e817f0202 0x1de4655858b0272)) (q (w 0x212c2db854b0f12 0x2a844958b031266 0x2fb20bfc9bd1252 0x203450148ad881e) (w 0x204445689f29163 0x26a4502887f17d2 0x193432789f513fe 0x1eb40be8d0702fe))))) (q (q (q (q (w 0xcdc58048ad8226 0x2eec4908a150266 0x1bb44da8a8113a2 0x15a443f866f0dde) (w 0x19344568a370202 0x1e243bc817f0c9e 0x212c49485b70a96 0x26f44958b031266)) (q (w 0x1eb40be81131a0e 0x4e40a0834282ff 0x13dc43f8cab0b16 0x279c08085690ad6) (w 0x2a840bf89d513b6 0x24ac494884b1606 0x44c68389bd1266 0x1e243bc87ad02fa))) (q (q (w 0x2412089c5b70a96 0x21bc15d434380f6 0x19be44188d710c6 0x20f2441c11b1721) (w 0xaea456c92106ea 0x19fc277886310e6 0x24842fd866e8577 0xaee5a580dd0576)) (q (w 0x13bc43485fb1159 0x19fe56f8a048cdf 0x1b1478a48ad9406 0x204c013829e93b7) (w 0x27d6214847304da 0x2fa6227846d1ee5 0x2fa4410881f0cdd 0x27d4214854b089e)))) (q (q (q (w 0x19be27b80430292 0x311e4c88883140d 0x34f623c82691669 0x35064d188831435) (w 0xaea6b2c3c31241 0x113c23684a10cde 0x13dc550854b1516 0x276c53a42bb8086)) (q (w 0x2044575466f94b2 0x2bae30f8615100e 0x3a6e4c18e431309 0x3052750c4090719) (w 0x3c562118fd91106 0x31411982371299 0xa8c18586770872 0x9c01085130a36))) (q (q (w 0x27d42148813118e 0x4cc51b8f150292 0x1854499883b10f6 0x2a842c5804309ee) (w 0x1e242db89bd1252 0x187c30b8cab0a96 0x201c74d88ad0c42 0x28dc3bc8aeb0576)) (q (w 0x24cc43d8cab0226 0x26f44948aa10b16 0x18542a587890b6e 0x10a414f40218c3e) (w 0x28541b58375048e 0x220c08d833701ba 0x25fc4ff899d1242 0x188401086ef0dda)))))) (q (q (q (q (q (w 0x15ac2c584f70086 0x21ec5818aa10ad2 0x32ac499892b1252 0x152c3c48779137a) (w 0x860898a370b6e 0x28c206ecc4712e1 0x13946738a2f1c26 0x2a246758a188577)) (q (w 0x220e2728ce08a27 0x524cec28b0d61 0x3454622810f02ca 0x30541a28b911e2a) (w 0x44c06e88071d36 0xe94310861f0c2a 0xb2a00ac021076e 0x13941c683ff080a))) (q (q (w 0x2b7c4038a0493ff 0x185430f80151406 0x9744418cba802b 0xaec2898fe917fa) (w 0x340c7158a048577 0xaec4f98a031107 0x274c40688070266 0x841db83a5002a)) (q (w 0xd145bf40158f5a 0x1bbc37689208043 0x1bb630a8ade8577 0x3e1c0da868118f5) (w 0x26b4513822503ba 0x1f14725826d0fbe 0x28c451780dd1322 0x162c23580eb12e2)))) (q (q (q (w 0x9942a587890b6e 0x1bbe6a0898483bb 0x3392575cb911431 0xc3c44048099012) (w 0x9241ec8356861f 0x924168835696ff 0x305637e874085a3 0x2d2a623c71d0d69)) (q (w 0x31c0374b4b804a 0x37606e89f2818f 0x220469e886f1fb9 0x2a2c5e1486f853e) (w 0x2bac5014c7b951a 0x1c643408f1295d7 0x1e947504ce18d82 0x11b4239888e99cb))) (q (q (w 0x223c44687c2911f 0x334c53a47c388da 0x339e3d2839299a7 0xc3a20cc4e50831) (w 0x1b5c349430f862a 0x1bc7ee43158dfa 0x11cc2508b4a9a7b 0x27cc0108a069697)) (q (w 0xbac17681f48043 0xb9c17281f485db 0x217443d82ed053a 0x28dc06382a085cb) (w 0x13744398278818f 0x204a173c46d08e6 0xbb62b4856b09ee 0x17ee2fd83c31205))))) (q (q (q (q (w 0x21ce084824b15d9 0x2a22058c2f10161 0x32ec66942f1956e 0xf1c4904cd388d6) (w 0x732709c37b1a83 0xcfc1df837b078a 0x9b403780c3061e 0x135427c8f291fde)) (q (w 0x20641d285631026 0xafc3e143bf946e 0x152c5f482e7067a 0x1e8475042bf889a) (w 0x28a45388a15066e 0x152c15f8a810576 0xaec5f442bf946e 0x152c15f83390292))) (q (q (w 0x11340218133146e 0xb9e56f8a2e857f 0x1ef40cf8cbb1305 0xd5410283c59242) (w 0x15a433d80eb1f1e 0xa8415182bf0c2e 0x28dc3bc84a1093a 0x23f4499887b0266)) (q (w 0x162c4958b031262 0x2a2c65587890b6e 0xec44de89291542 0x161424d85ed0a96) (w 0xafe40885610f5a 0x3c565408adf14f9 0x15ac30a823f185e 0x28dc3bc82bf0aca)))) (q (q (q (w 0x32ac021892b1606 0x24a4550858b08da 0x1e242db83b1137a 0x35941ad42bf8a96) (w 0x223c5f4833d0f86 0x3a8450a4d658a96 0x29c419b83390f42 0x3e1e54082bb1452)) (q (w 0x30bc11f8d650ad5 0x11b42a586170c3a 0x3f741aa83c49fbf 0x205c43680eb0266) (w 0xf161028a3701ae 0x248411187c1061d 0x217c1e28339029e 0x2fa440b88190cf6))) (q (q (w 0x3e3c250849d089a 0x15a42b280d70212 0xafc4088f871fbe 0x21ec0998a370ef2) (w 0x24c447e89331056 0x10c4958b03178e 0x32ac3c485b70b16 0x26f44948aa11516)) (q (w 0x126c2f6854b0762 0x20342b087ad0b0a 0x204c2148fba857f 0x248463d88aa878b) (w 0x22bc1f283c30576 0xd7446188c10492 0xc19e845106b6 0x102467340039542))))))) (q (q (q (q (q (q (w 0x21bc5408a29142a 0xcdc19d826505c6 0x21cc168835d053e 0x204c21483c50496) (w 0x1de42b188110006 0x20ac43d8133146e 0x24ac5818bc71266 0x24a4550858b0086)) (q (w 0x152c3c485b7137a 0x185c15f83b11956 0xb9413c40038c3a 0xcec1aa81af053a) (w 0xf1c0fa41af90f6 0x6bc49089030792 0x21340a9867710ba 0x35c40b886d1032))) (q (q (w 0x2adc33741af946e 0xf1c46f826505e2 0xce449087bd1206 0x2a3428d88ab035e) (w 0x185423588a70762 0x162c02180d7103e 0x6be51b87891542 0xcec1aa830f1a79)) (q (w 0x28dc40b886d1032 0xf1c33b81f484f3 0x9e449089030792 0x35c40f88ab02a6) (w 0xf1c14b41f5946e 0xce449089030bf6 0x146c0d788ab03ea 0x207c78a8c2f151a)))) (q (q (q (w 0x15ac06b8109047e 0x1de430a86170006 0x217443d88a7146e 0x2c0c5e389331056) (w 0x2a842c580431256 0x1e242db89bd1252 0xafc1d88cab0a96 0x260c79389648007)) (q (w 0x6be09985850f5a 0xd5449087bd1976 0x1bc15082a30d32 0x1de42b08153041e) (w 0x21ec4948a370f12 0x152c1d889bd1266 0x42406b80eb0086 0xc5452d41f5840a))) (q (q (w 0x4448242799c86 0x1fec32d800d0026 0x1a4c266872d0a7a 0x2a246878a590dae) (w 0xa741f3824704f2 0x3e9c1368fa300b6 0x21ec45381f506de 0x13c4225846b1266)) (q (w 0x13cc33d84d51e52 0x162c02181091026 0xafc3c489291542 0x28dc655856901ae) (w 0x152c4958b030aca 0x24c447e85b70ef2 0x201c00183b1137a 0x28c20fac4e50226))))) (q (q (q (q (w 0x83c0d78e430872 0x204451b856102a6 0x1a3a0d7c30b040a 0x91c13c8a590dae) (w 0x30c34e829f0cfa 0x9b417482230e2e 0x20440fa81af029e 0x13542798f290cf6)) (q (w 0x2064409891d10c2 0x35c084823f0896 0xc2b4856501d6 0x21ec4538a370ef2) (w 0x24c447e8b771266 0x10c4958b03178e 0x26f44948aa10b16 0x32ac2a587890b6e))) (q (q (w 0x44c40382bf0762 0x2b7c3774003901a 0x329c11989a08187 0x22b40ee8e9b0872) (w 0x2c0c2db854b0ef2 0xa7c4948aa11256 0x21ec01182a30616 0x3e4c00d89bd1266)) (q (w 0xc00a85630226 0x188430f86151022 0x30c33f4023900e 0x188401183a515d6) (w 0x201c08986150c3e 0x8e001801501d6 0x54c40982091fd5 0x9406b8a371696)))) (q (q (q (w 0x331451840c38086 0x54e0758cd3140a 0x1ef40a9819f1305 0x9941ba82051242) (w 0x17b4277883d0cf6 0x126c54584a1093a 0x201c2c285610f5a 0x2084099881101d6)) (q (w 0x28dc06b881f10d2 0x947c980c30086 0x1e244948aa10b16 0x152c4958b030aca) (w 0x21ec49888fd0ef2 0x8c65589bd1266 0x16dc0898003002a 0x19ec10c806e82a7))) (q (q (w 0x204c26a84f31fde 0x20340a941af946e 0x10c7c980c3035e 0x23f42b2858b004a) (w 0x35c43d8b031542 0x24cc49589291262 0x1e243bc89bd1956 0x5408985b70a96)) (q (w 0x2632011c0230006 0x390c51740c39fb2 0x2e4450d41539462 0x77672181af940a) (w 0x5940ad82611209 0x280c50c85131e06 0x7760a98e9b03ba 0x204401183a5101a)))))) (q (q (q (q (q (w 0x44c001801501d6 0x8cc5e54003900e 0x13944c289a31436 0x8e23a8d64802b) (w 0x1c64673804f0521 0x1fe43fd876d0e42 0x11d45f4404f8f4a 0x13c10041f5889a)) (q (w 0x1942027c1610836 0xf47f042238f8e 0x10401d829e84f3 0x13a020c2790b22) (w 0x260c50c89b9045a 0x193c5978a89145e 0x190c2a585690c2a 0xa5e00a8a3084f3))) (q (q (w 0x26844dc8233009d 0x390c51789831432 0x9e408382970c9e 0x1de4408864d0c86) (w 0x2c0c00181130b6e 0x13e1d889bd1256 0xcf419d826f0d39 0x281c6ac89ac84f3)) (q (w 0x9241ef8356852f 0x8c0a48590857f 0x19347ca8bc31032 0x15ac09284f70c96) (w 0x2a844958b030ad2 0xaec499882b10e6 0x2c5c3bc87891252 0x152c2db89bd0672)))) (q (q (q (w 0x9b479440238762 0xbcc38b412586fe 0xb461368fa30d42 0x3eaa092c5890249) (w 0x29d420782e38e32 0x32ec5448a2f1a1e 0xdbc27789210f7a 0x4942c882d10672)) (q (w 0x30bc2b2844d1022 0x2474325864d1f2a 0x8c07a823f1032 0x2c0c4538003146e) (w 0x21cc5bb8aa11256 0x24a415d89331056 0xce458b87790f12 0xec42a585b7137a))) (q (q (w 0x187c2b44023809e 0x1a0438c8fa0809f 0x10243fc41258f42 0x203401142d18f4a) (w 0xb9630f85648047 0x15a2178c26d0d41 0x24ac581833b8cda 0x16dc2a58779137a)) (q (w 0x3bd467589aa86ab 0x220c219822d031a 0x54c0ee8e9b1a42 0x19346e58355076e) (w 0x44c2c287ad0c9e 0x24120a9c0230006 0x1da434541dd82ca 0x27c46ac89a886ab))))) (q (q (q (q (w 0x19343278643140a 0x28c468689ac876f 0x34847b043c592e2 0x2e444b789ab140e) (w 0x193c07583b71022 0x193c3268dcb0c9a 0x8c001811302a6 0xede360868a82a7)) (q (w 0xa7a1e3c1491a35 0x3bac4108027003e 0x940fa8f288793 0x9b40928a7487cb) (w 0xf441e442984ca 0x164224ec26b08a3 0x205c0a8826b08a2 0x1c24131445190ca))) (q (q (w 0xede34083b68943 0xb2a2fdc4e51525 0x139405a42cb89ca 0x19be2728ad2816b) (w 0x236233fc4e516a5 0x1394636469989ca 0x1f062728c568ddf 0x2d6a42fc4e51795)) (q (w 0x1394642486189ca 0x21a62728d1290cb 0x32209c4e50825 0x1394526400d89ca) (w 0xb6627282d890db 0x42190c4e50641 0x1394009401189ca 0x21be2728d1e8027)))) (q (q (q (w 0x33ba439c4e51b79 0x13946e4488389ca 0x22b62728dae9157 0x3752457c4e51c51) (w 0x139464348c189ca 0x28562728d4e91b3 0x365a526c4e51c2d 0x13945904a9389ca)) (q (w 0x2c862728c8e95a7 0x2ffa5a5c4e51789 0x139450f4b5389ca 0xc3c1678d5289cb) (w 0x3f6c19f88671abe 0x7d458b8041093a 0x152c22888c507ca 0x2a84499887b114e))) (q (q (w 0xdaa020c0251252 0xcdc1ba829d048e 0x219e19f8e12893b 0x240c187849d1241) (w 0x1f4441e806f10ce 0x205443188191042 0xc6c151449d946e 0x93c0e6821900de)) (q (w 0x240c30282bd0786 0x127413383751242 0x1c42788210fa2 0x13e451b881510c6) (w 0x13bc26e8591089a 0x1de4085882107ca 0x192c3278859114e 0x3ac00186450c9a)))))))))) (q (q (q (q (w 0x94228888b0ac6 0x24cc43d89291542 0x1f440a983a5137a 0xa540bf8a370046) (w 0x7363c4854b0b6e 0x7340a880410b21 0x8c2db87890a96 0x26f44948aa1146e)) (q (w 0x192c3e88153074a 0x10614a80030c8a 0x2a04514822d0ddd 0x5fc020897f136a) (w 0xa54001864d0c9e 0x28146d389fc8083 0x24820e6c9a913e6 0x232422088b71ae2))) (q (q (w 0x35043e1424f918a 0x93c23f844d111e 0xf1c2c882bb04ce 0x140a480d91dd6) (w 0x1de42a581cd0082 0x28dc01185b70f12 0x2a8449988a70c86 0x54c1d289bd1252)) (q (w 0x1934325864f0fa2 0x1614a80030c8a 0x1c5c3ad82f306f5 0x10613682f10d3e) (w 0xefc1bc80b1018d 0x1bc10c80410b12 0x1374279844d09f2 0x192c327883b10b2)))) (q (q (q (w 0x42c00186450c9a 0x114441a83c9123a 0x2054431883d0a96 0x24a45508b77105e) (w 0x1e244538eeb0b6e 0x9b4011817f146e 0x26f4499887b004a 0xa543e88153074a)) (q (w 0x1bac4fa82f08047 0x3bac417802309b2 0x16dc3c4800504da 0x24cc43d88a7146e) (w 0x26f44948b771542 0xa543e88153074a 0x143368564800b 0x2c0c2db87790a96))) (q (w 0x54c1d289bd1256 0xcec14a80030fa2 0x2c0c2db87790a96 0x54c1d289bd1256) (w 0x204414a80030fa2 0xb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50779349004306307181355049),(2,9334597494032388759593),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9371815253445391384600),(16,77076105297836920166334516),(39,102763306875727848229453844),(56,178283314408939000453610389508),(57,7969714099905612619911),(82,1067465272343003277),(83,1067447680156934276),(87,14462598659849064669190),(88,9961593115210722435078),(90,4422080338314117699579800034803847),(94,631423777164660390964994629766),(97,47153641555681391724101660),(110,7083837984370923372568),(123,14942159953224739758086),(137,6198651001501764984857),(146,17114652838),(151,954848893111279751),(154,693273021504043187489376247827),(171,212945636025492529259076435972),(189,7896021713497137275014),(191,50779349004302458756079641),(192,2150158273491089234898787252756484),(215,1143995677668720692),(219,75566055071195379098968221),(221,9224371956933029240979),(230,626464761902786407186028724254),(238,76169078833186381616939132),(239,8117409653534122811532),(250,2150158273491421285300415744196626),(273,9372085538152712339582),(277,6235715653377287422097),(287,15089819494550180372486),(288,1071984270166646959),(289,93393799624234754296659988),(290,1040449724912705683),(294,1315075283132653572),(311,2150190453584585897409895756611588),(314,262460819745340580137078677510),(315,262474118076930293647676858374),(316,32702415028987521927355516847590023453765615820804),(331,77078356052838581608562718),(333,89466598329254853243879432),(340,7121298989301028356233),(349,15237542093418975084594),(351,93089354384378223936118804),(352,307041168638452088749129302044),(353,1806001728584532012),(356,8781695134059420057773),(357,12483674284),(360,1148555358832697527),(364,139102986313902),(369,140204511649982),(370,102763306875727848229453892),(371,1148538864144449600),(372,59489240650537402473218025833338626086),(374,462803294603477711304008013758753784512516),(376,886400735498763035595321565225),(381,9408965512751396298927),(387,1071984270166614182),(390,14905446628855839596585),(391,14610298719827592028177),(393,9076843046387410460847),(394,139101711401124),(400,106115355779217),(404,14647012062339038109700),(406,1062977069368320145),(417,76169742915970285777748092),(426,138004548878532),(427,11363464596172608667668),(432,136905774579798),(444,11437260579666835849238),(448,6715326459403781218327),(452,104465886920854),(456,1107989974220185750),(475,15839584452),(480,136354877857879),(482,58035191665053984163610648),(484,37363092622690908750083621025418102599588860182534),(485,124826092160020613624643610),(486,4503234731599910820776388678795406),(521,1148544910854791304),(524,140200551833772),(531,9372008966515296960686),(532,9408974452871380934695),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(553,1459212463857246212),(564,954875284611965060),(574,12027664488512367419398),(585,963883583378350214),(586,1035941177416278150),(587,1035945575462789254),(588,1035945575865442438),(592,9335119953376042066052),(603,12101532526851450413073),(622,15053020595190753755202),(624,112709740839044),(626,9408695262137929769110),(627,113809252466820),(629,119989097627488584571437060),(630,120406322233476),(649,76169447894168094276288566),(650,262472003526792244403747471364),(662,1144045712428351662),(691,12544200349672429617172),(694,19275672131039408277628379748389519372),(695,1148524019664027807),(699,8707908162163501007048),(704,1022438075987951764),(710,12617996333166656798742),(713,10367493556174091501590),(723,999917878962077846),(726,7969952822025367494789),(764,869299193499590809),(765,140200686117036),(766,12986917703841495646235),(767,103366404595866019574505497),(770,1270082716897075218),(798,138553297895580),(800,3088737),(803,14610393321811133169730),(808,1144034165945630846),(815,9150589481488032718968),(819,139652943757470),(821,1071984270166769830),(823,106115691282591),(831,9408708771837568688293),(844,1040435979809554582),(845,1022571721747150195846537592854),(855,99517144965267),(857,1148544912331448513),(865,1148557009710989375),(886,17114832989),(888,7969952812676565639318),(889,972894627433259077),(890,693273021504043199033845661704),(891,130869466852455905547681800),(893,200118431744044),(901,1017926228882333860),(906,1648378493358686254),(907,1648386740299874350),(916,1144045712428294318),(927,9408902454662783434928),(943,102763306875727848363696148),(955,140199007821864),(984,1491011),(991,972894630990749843),(992,12953321631),(1021,140203706269886),(1022,1121500773102297223),(1028,138551351042169),(1033,22972247214609227875139588),(1034,1751936540138848260),(1035,1769950938648330244),(1036,1787965337157812228),(1037,124825944586065824656539686),(1038,1751958533056086060),(1039,1823994134176776196),(1040,1842008532686258180),(1041,9224412492627606724791),(1042,126034796591680911625715732),(1043,2089320948503085798942478038278166),(1044,3514653),(1045,3547445),(1046,124825944559043676800860182),(1051,3318031),(1052,3481873),(1053,3547409),(1055,16711876809),(1060,3514649),(1061,3547417),(1065,3416349),(1067,9371635122109512581172),(1068,3547421),(1069,3514655),(1070,3547423),(1071,12953510048),(1072,105015844151461),(1074,12953313425),(1076,9408947485157673500831),(1077,255945842735248666623579872223413935090926749535617044),(1078,106115154313361),(1079,1148557008100319391),(1080,252559716987521837668862312452),(1081,9335160514364219031750),(1084,3481897),(1085,3547433),(1086,1769972931565568044),(1087,20106723629185083024426275898724130836),(1088,1783483730447679532),(1089,1148553160883183793),(1090,1819512527466643500),(1091,1842030525603495980),(1094,14942340130748496445506),(1097,2531609),(1098,3449141),(1101,1148557009710989502),(1102,62870636653085369849487502),(1104,3449143),(1107,3547447),(1109,139104999653550),(1110,1148553159809441964),(1111,140204713099457),(1112,138550545686580),(1113,311992928795602618697247981598),(1116,756685010740740136),(1118,1121518367436087446),(1119,1785067471473744751977227037753366),(1120,12953534641),(1123,2150187984958800258232302042628102),(1126,1866199586675493380595453123526664),(1127,3449161),(1128,3481929),(1129,3514697),(1130,900800198816596040),(1131,14610298737421724516418),(1132,17114341536),(1133,623987674226953477861527462021),(1135,93696104730989123407880230),(1136,3449173),(1138,3514709),(1140,12654889823513166348320),(1143,17282053251296826546201529867038933014),(1145,954843394345042004),(1150,3514721),(1151,864771401797632064),(1154,1134987379439861884),(1155,1143994578694602878),(1156,963850593599782998),(1157,819735405523927094),(1158,16712122537),(1160,3481959),(1161,93393873249063318258499606),(1162,120960709206217),(1165,1035908187637710950),(1167,684627416702812184),(1169,810728206269186100),(1170,4685864854623749578781),(1171,569517707998579924663146971289),(1174,900803498021822473),(1178,7084373967159050666048),(1179,3434472669205577010997255577311419462680887300),(1180,972894631460675720),(1181,1117012568181407864),(1183,3416445),(1184,9150409303414520447096),(1185,3383679),(1186,93694961046367352297766943),(1189,2096542207671053905721006649448592403062715895584928088068),(1191,86871888756769),(1192,11274756136),(1196,1148545462221480112),(1197,1139538263033618577),(1204,117111478493331),(1209,129757943029936),(1210,8560329705973257527462),(1220,140200685854865),(1225,8560329705973257527465),(1230,74357498236005667501957255),(1234,11437274089914821238809),(1246,13872496536164938457144),(1247,1139529467276435661),(1248,1148555360644874430),(1249,7969961830873688367239),(1250,968374537145360519),(1251,127005338443912),(1252,118211795869897),(1253,16980336853),(1254,3136252768093556908040),(1255,84628054247701536751951879),(1256,84628017489329076144701465),(1257,36573474445607390108893204),(1261,1148544912062988454),(1262,103669742742809814099181590),(1266,1035937876733272169),(1268,136900472479784),(1275,12148088980),(1279,9076667379610442629270),(1284,77078171553884201188122744),(1285,99517144924307),(1290,140204712665279),(1294,7563957791726800871560),(1301,2089320948503085798942478038278175),(1306,1148547662855143593),(1307,67),(1308,31240913386210107012432263249245265173528812134404),(1309,990909029500231833),(1310,12618117933655130808342),(1311,990910129817165977),(1312,1148544911324610729),(1314,1116972980930379896),(1316,140203236188329),(1318,140203236270257),(1328,7822288786995836600404),(1341,59489240650537402473281080076882337830),(1343,963883583378350217),(1345,70125630574459423940616337),(1349,12618036868861838114889),(1350,12618036865563303231567),(1351,99517144998021),(1352,103367511432038939215175702),(1353,8043748802220925706372),(1354,1906764406486890619787100750528520),(1355,3210048751587784073224),(1356,1540278906014392345),(1357,762606126184779814531544555545),(1358,11363577188362450542617),(1359,9408812373322977894598),(1360,3383639),(1361,103669226351082535891025928),(1362,2089320948503085798949074168365064),(1363,59489240650537402473281076778280206358),(1364,3383607),(1365,2547993),(1366,19607897943394122334570776875350802452),(1367,2393542236369772647757286555721750),(1368,28318010464897041616727438137182326103083518574596),(1369,693272719272588296476533399572),(1370,140203706269907),(1371,16980590812),(1372,74960817064825511073480744),(1373,19608019702233996569353263451172159508),(1374,84931392682915844300881942),(1375,1022566885453503855081363529753),(1376,9335115471769868869780),(1377,93694961032856553415680031),(1378,140204713017564),(1379,102762974726247580644745236),(1380,9408839395470833500310),(1381,762606125262424593148619759641),(1382,11363568183911840456729),(1383,130304208502836),(1384,139104798736604),(1385,106115355779241),(1386,7969862721992052097160),(1387,8006751685094735937600),(1388,1121515614495211592),(1389,977365239832674376),(1390,977347095474798616),(1391,17114833116),(1392,8117540287063797440665),(1393,287233222348656069942127542292),(1394,2531613),(1395,1144051210187161672),(1396,136903694205000),(1397,1134988478279761972),(1398,11363739315200122454036),(1399,36573474423088291454156820),(1400,136903694819497),(1401,64987179143083960426365063),(1402,623997346740324037168890609694),(1403,9408965512753074151583),(1404,103669742931986839857840166),(1405,93998262371893238496002068),(1406,58336500535054879513034782),(1407,1148518521434792086),(1408,1148518522240098454),(1409,3416405),(1410,12581102847218328141856),(1411,1049444274347180072),(1412,15200540505685084471328),(1413,1062973770363863209),(1414,19275672069133640936976286897315938316),(1415,58035007098547253566505014),(1416,1148524020133765273),(1417,2793757),(1418,9335025395928628043977),(1419,933433389199311043900706537479),(1420,17114833132),(1421,8191327264457543041159),(1422,7121168378863580069916),(1423,16577372308),(1424,981897982156251301),(1425,17114800360),(1426,7969952819276588228756),(1427,12953395360),(1428,38387674831768577091616788),(1429,1108016912255041711),(1430,9150274193224595308596),(1431,2072796),(1432,16980476083),(1433,1044934631164813448),(1434,262470492037476332793191841836),(1435,140203773083820),(1436,1022566885453503851782761398294),(1437,16711876791),(1438,12147990675),(1439,14295670931),(1440,12953567401),(1441,968384434159108228),(1442,1148524019664019609),(1443,4462528775742927683232171244814364),(1444,3088693),(1445,77078245480485829779841196),(1446,1148522370866495638),(1447,855784545856962695),(1448,869295344739147911),(1449,1040433780048076967),(1450,139654620700759),(1451,16711868629),(1452,9335025395928627650708),(1454,3416373),(1455,16980222109),(1456,84931318742799567664070676),(1457,2793781),(1458,19275591001400993670928681107156402196),(1459,977365239832690760),(1460,855784546259771542),(1461,117110136520837),(1462,140204444549336),(1463,1785062519713513823478733091405844),(1464,1044941227764777096),(1465,113945538557683450266664980),(1466,100617462063273),(1467,3383655),(1468,139104194724048),(1469,7969961814377993674887),(1470,139104194724016),(1471,93089686439286747905204244),(1472,17114800344),(1473,136904768676053),(1474,1044930232648499336),(1475,8560158544446727987336),(1476,106115624149152),(1477,1139538263033618601),(1478,7969862734086948462728),(1479,968374537145335958),(1480,12282405012),(1481,12618117933655130685462),(1482,905329639316308104),(1483,106114684526745),(1484,972894631594893460),(1485,136904768807128),(1486,127558517137613),(1487,1139529467276443853),(1488,116561118470228),(1489,7969754636151019479173),(1490,1044959372659728548),(1491,9076816018191502762162),(1492,93091568128783305247465492),(1493,1121531562716471497),(1494,2892105),(1495,106691540900119108827791368),(1496,1148557009711120606),(1497,12282405037),(1498,93091568025198314727579684),(1499,12953444519),(1500,9187523501482879549592),(1501,20106967047813607907177487843408920596),(1502,12148162733),(1503,3514711),(1504,2810167),(1507,12544182333624451244061),(1508,16712007911),(1510,105565331103798),(1511,127558517104836),(1512,693273020434010430175254290440),(1513,58035006949893827085934615),(1514,959382182840967316),(1515,16712007863),(1516,11474298200596664598550),(1517,93694961032856003525468185),(1518,140204578291884),(1519,103669742715787666243502102),(1520,232759326963731764562383650841),(1521,1071984268556165296),(1522,139650862661757),(1523,106114684543133),(1525,139650191564854),(1526,106115624067229),(1527,7646755650474334818982092440109076),(1528,130857454403665),(1529,139649252040744),(1530,693273020434064477219409018897),(1531,9076816018191838306482),(1532,32947139699609123953328172),(1533,1117009263874220057),(1534,12282405028),(1536,11363577185613537116185),(1537,693273021577830176428195479560),(1538,812120101089475198925517692953),(1539,9408830389920510238877),(1540,139103792021668),(1541,12282404997),(1542,864791196093325337),(1543,93090424309049696622772249),(1544,314463369482712331315556114457),(1545,99437395542479395497361416),(1546,139104194527408),(1547,1139538264241578148),(1548,2576083914037667158376979762454536),(1549,105563585519641),(1550,2793753),(1551,102762974708232082422341700),(1552,102762974708232082421948436),(1553,6896643234174050055767373369720852),(1554,17281748935912820717348933904443293704),(1555,9076798003793396162710),(1556,19275672138467955724196192034754838548),(1557,19275672138467955724088101795205906440),(1558,140200686051497),(1559,15053020596840490975298),(1560,139102516584605),(1561,1126004372998119578),(1562,1148557009711120574),(1563,1540300897388240966),(1564,93696104703966975753502742),(1565,1044959372659425413),(1566,103367511405016790554009622),(1567,9408965508355497320607),(1568,693273020434118520414937350149),(1569,990910679572783237),(1570,12148162693),(1571,9076838540037124907174),(1572,959367336615452819),(1573,9408947493956987871391),(1574,77078097870479701925355686),(1575,262468981064678267941168398340),(1576,1121531562716373145),(1577,8191327264458348617881),(1578,720660063086346249),(1580,99517748904069),(1581,93998262389909286474366996),(1582,972895731307806868),(1583,77078097771412606093090966),(1584,2576083923407838528698169916964895),(1585,130857454641328),(1586,89765988985562362099695624),(1587,2040054),(1588,2039991),(1589,103367843513964111937658905),(1591,2089209),(1592,139100369068205),(1593,102763306749625409193877524),(1594,16711852185),(1595,2040039),(1596,136904701427878),(1598,972895730301067411),(1599,9150553435095270719608),(1600,2393611563733162676467502080507924),(1601,12953428128),(1604,1107994922022486151),(1605,9150409318807683252344),(1606,7261949424761318277202483706667046),(1608,1866199586675050582155596822380552),(1609,7969808689242353901701),(1610,2040024),(1611,1121524414547656776),(1612,9371765743541136334889),(1613,8597155632980245651604),(1614,1107986125592780823),(1615,16711999704),(1616,972894623742074901),(1617,16980222149),(1618,16845807764),(1620,968378385771577497),(1621,36573843389496063554945046),(1622,13909268418326325411862),(1623,9261373529272213880982),(1624,9224227823600260079773),(1625,1148524020133937318),(1626,12147826821),(1627,8523251546600475107475),(1628,1121524414615560345),(1629,2072826),(1630,129757943226532),(1631,130857723289776),(1632,117110136447123),(1633,124825944730198607066185750),(1634,1139516820744831124),(1635,56497220306621171344277607955120693330),(1636,9076843046387410083975),(1637,7969952822025031950489),(1638,15235195044),(1639,1148548762098712766),(1640,99139185693987379016704008),(1642,124806717800596),(1643,968391031027835033),(1644,9150620954448621805607),(1645,1062963874087960751),(1646,127008023036070),(1647,812120101089506725772176728081),(1648,17114652870),(1649,130855844028592),(1650,1148524020133937302),(1652,869295345141809302),(1653,1148524020133961878),(1654,71939277558301698171330705),(1656,9150485846462082768921),(1657,9150404799263056273449),(1658,9076770979996407218326),(1659,102763306749625409194074141),(1660,74357424264358147099312296),(1661,1108016365787996358),(1662,7969952822021810364549),(1663,846786653983331405525146026057),(1664,869295344537821334),(1665,1116992775226073129),(1666,1116992766971650089),(1667,1116991674909917241),(1668,1116976274297233449),(1669,1148553159809417388),(1671,9297978755151536250903),(1672,138004548583588),(1674,99517748977817),(1675,9408965480315199152285),(1676,84930285846742924660236313),(1678,20106967047813607907177496640575815688),(1680,869299739899117598),(1681,9408956476415150063646),(1682,77078171589914098054824056),(1683,77078356169944825700270200),(1684,157906306158329487247986210662206088093716),(1685,7646760601025529179849719768604697),(1686,16980345019),(1687,129757943062724),(1688,9408812373322977894601),(1689,9408979024651333779576),(1690,995412079304810661),(1691,981897982156210240),(1692,767558489734897463723628347399),(1693,15643262363454113710112),(1695,693273021061321334668216442902),(1697,76774722469722402436710526),(1698,767558489956262898957153460249),(1699,106114684551231),(1700,9150553421901131186296),(1701,1107986124788383891),(1702,17114833069),(1704,1148524019664019613),(1705,32038895664264827462058000),(1706,1040453574143418569),(1707,9076798001594171465878),(1708,1148557008100057247),(1709,140202632290487),(1710,16577372324),(1712,2353014557480190524965911041089556),(1713,108203214755541699262603271),(1715,113643491678315717419753528),(1716,3088665),(1717,20106967047813607907177487843408920584),(1718,1148557007630295199),(1719,9298163434072474353694),(1721,1148545463832150192),(1722,140203236507838),(1723,1148544913740849353),(1724,990910129817288852),(1725,812120101089506725772310945817),(1726,99135754527527126730063880),(1727,108312969494662),(1728,693273021061321334668216442900),(1729,1148555359436914878),(1730,1040449725718405270),(1731,76170185763930494244798588),(1732,17281748935912820717339926705188536328),(1733,65893578449967793822720146),(1734,138551350992960),(1735,16913006713),(1736,1144020420103487504),(1737,767558489734897463723427094553),(1738,76170370389032406965518484),(1740,106115624181920),(1741,9408947485158948462749),(1742,8560262138234951237713),(1743,106115154444463),(1744,106115154444447),(1745,6752269527285920596103),(1746,7969961829224622252167),(1748,9076798001594171441302),(1749,9335169515514481582200),(1750,129660762420795607546511374),(1752,1148548761762930847),(1753,117110270763165),(1754,732891939128536614101445804040),(1755,9335183041156771053688),(1756,106115624067217),(1757,9408965501757622247602),(1759,9150661547879103561848),(1760,12987449131896866013216),(1761,1117012568382709880),(1762,2072763),(1763,84933200508853468837216264),(1765,76166975773704256911294488),(1766,2941239),(1767,9408947485157740609695),(1768,1785005566613209172068741805162504),(1769,77078245480477032680317118),(1771,106114684526737),(1772,74357461274957479163379847),(1773,103366958029716727928627222),(1774,108202698242201285109932073),(1775,959376134184804486),(1776,609136625549358428175966994566),(1777,8560262142083443769477),(1778,7969952822025031950483),(1779,8523395679932774531204),(1780,8117490718327281189009),(1781,1148555360443285679),(1782,140204712829133),(1783,1148555360443162783),(1784,8154420255614295228580),(1785,7895918079571503816727),(1786,102763306749625409193877529),(1787,136352864346137),(1788,93695551342177711003418671),(1789,767558491468895913001336619015),(1790,28317776302989068642133190450579977017154502541316),(1791,1765480330611507246),(1792,1148538315999994054),(1793,8560113501852780404871),(1794,9371914347487110922366),(1795,1076486768202145926),(1796,16711868569),(1797,16711852233),(1798,104465885880343),(1799,1035950524204638342),(1800,7969898762884168753285),(1802,140200686051488),(1804,1035941177416278153),(1805,127557309145264),(1806,130870499888153826834022420),(1807,8560307171481238175876),(1808,8560239617486827618436),(1809,74356907723996135383269511),(1810,74357129233564152391721113),(1811,138549740380200),(1813,140204712665271),(1814,16980345005),(1815,131404995559591),(1816,103366958029716727928528918),(1817,136905708331224),(1818,16711876823),(1819,7785431306752970793092),(1820,136905708208329),(1821,1035950523265114246),(1822,4990042280206309504225034221305990),(1823,7969714103204348756103),(1824,102763085514801162939441172),(1825,2089213),(1826,11275280424),(1827,140204712829085),(1828,16980582620),(1829,103367622112502831582208031),(1830,972865490711117959),(1831,1044942877837525140),(1832,135805256892580),(1833,15384980920975722192925),(1834,990912328840544404),(1835,12148121748),(1836,2072823),(1837,127558516908205),(1838,19608465930102068645621777045735596052),(1839,19608465930102068645621777045601361942),(1840,2393611563733015098010211117670422),(1841,2576153250166027710283027342082068),(1842,16711868617),(1843,1148557009912316094),(1844,1035925232349929606),(1845,124523196739434889154707464),(1846,103366958002694580072947734),(1847,3088695),(1848,1126035162276708530),(1849,990910679573217413),(1850,108314043252870),(1851,693273020434118520415205924886),(1852,84628054252211733247762454),(1853,84628054292745229137264660),(1854,1531270607113789465),(1855,9408839397120100843670),(1856,103065206037019005284663316),(1857,140202632265903),(1858,8117540287063193264261),(1859,74357719601440902302261449),(1860,9408884439714182586569),(1861,140204511650014),(1862,762606126184779812882075762717),(1863,8043649699386536173714),(1864,8523368657784919343254),(1865,7969898751338826875015),(1866,106114214764697),(1867,1148524019194257561),(1868,140201625632927),(1869,83571340443672),(1870,16711876777),(1871,9076770979996205965462),(1872,9408947469215358926998),(1873,140204444418249),(1874,5152341173232510891605297156309142),(1875,767558489956258394258014412822),(1876,93696104730988573517668377),(1877,136905708183705),(1878,972894631594926228),(1879,9408879927867479834831),(1880,140202632405182),(1881,8560262140434176311432),(1882,9076798002144061571207),(1883,8191327264457945718919),(1884,9408947485158277374102),(1885,16712007895),(1886,1121518367436087431),(1887,19608019637851744244579809760379093014),(1888,136904768684247),(1889,2040023),(1890,9076770979996205637767),(1891,16980287645),(1892,136904768561305),(1893,693273021061321329719944331281),(1894,1148524020133838998),(1895,8560081976655523029127),(1896,1139528917520589001),(1897,1139528917520195737),(1898,8560262141533687939208),(1899,8560158537849188327559),(1900,930967483902603376592316440617),(1901,990909030104375444),(1902,1112516665605169316),(1903,70126220906298579530875015),(1904,1130525566757953671),(1905,93091568025198314727579668),(1906,1062977069368484009),(1907,1139538263033782441),(1908,990910679572709523),(1909,93696104843579114092019731),(1910,972894630990479507),(1911,127558852575396),(1912,140201759989950),(1913,1040432131183288470),(1914,139652339318879),(1915,139650191532151),(1916,9076798003793396162695),(1917,9187523502582458294420),(1918,16712122569),(1919,1144036914724708510),(1920,117110270763161),(1921,100617461989524),(1922,139654889177209),(1923,2072669),(1924,140203236450505),(1925,136353804632183),(1926,999917878961578119),(1927,12550840489),(1928,93696436884972440863948831),(1929,9408911461862038323398),(1931,8707908162161353261224),(1932,127006882062505),(1933,11437508280944943357974),(1934,1004424227301474462),(1935,113643491687322916674248729),(1936,8154330174825319137437),(1937,693273020434118519865450110998),(1938,792726454291046533),(1940,252563344724350999821138575364),(1941,12618469214426132832278),(1942,16711606441),(1943,977398225181523992),(1944,31133049917339088586006553),(1945,8560113505701406646407),(1946,9150292209824074612856),(1947,74356907868128918665355417),(1948,12282405033),(1949,113944505377854945593819144),(1950,869295345141883030),(1951,529893651406141811864989008023),(1952,1044931881915711621),(1953,1144036915731349662),(1954,1135017066924834897),(1955,19948899517284195091136516),(1956,136904767946806),(1957,693273020434064477219409002513),(1958,113643491678315717419524149),(1959,17114833101),(1960,93998336402091954316001318),(1961,116010624778388),(1962,113945612182512014228504598),(1963,136904768659609),(1964,1139547610493132969),(1965,7626485628130126933109549048455221),(1966,17114800297),(1967,1139538264241643693),(1968,106115624067225),(1969,118211795820692),(1970,103367511535625029246705686),(1971,140204712976574),(1972,117110136447129),(1973,1067469673342738564),(1974,614082944839078682571887001748),(1975,136905774579814),(1976,1906764406487444022121956890583060),(1977,262470492037476332790507159556),(1978,869299193499590801),(1979,7646760607675248525644175455338518),(1980,93998447118591790729068600),(1981,999917878961954963),(1982,139103791874224),(1983,1139540462325563548),(1984,1044931881915957381),(1985,1117009261793714201),(1986,139653412757623),(1988,968389931113570457),(1989,103367511432038389324652566),(1990,1062977068563013765),(1992,8560329705974398263431),(1994,14610298740171107565634),(1995,93090424349583742737989661),(1996,17614096571487847391846150224063021060),(1997,124807321968794),(1998,11437373172956055117849),(1999,4990062091780815668180820811907206),(2001,767558491468922935149192454185),(2002,767553956484439344097144332313),(2003,732897077100375133605813624840),(2004,1062179152141161841785389129750),(2005,1148555359906750654),(2006,1022566885453503851782761398297),(2007,103367843446410117325971481),(2008,954875284611965077),(2009,7969952794534355320979),(2010,7969961830870668173448),(2011,334876068736615116461166612390952561721492),(2012,2150190453584401461496005454520324),(2014,1022574139598789428403421913126),(2015,1035941177416278183),(2016,1035941177416278159),(2017,2150098843603716468584700197396484),(2018,1837514832556367876),(2019,17613609726801645310645872814238875652),(2020,15089828501747556081668),(2021,812120101089506725772310945809),(2022,7261949424761318277199185171636231),(2023,7969952790685863182469),(2024,96768365985928),(2025,67102725513416617487417479),(2026,119989023840511190087385094),(2027,693273021577830168731614085127),(2031,1391947130046575228457241455351100126353248343207345526113924008026118),(2035,139650862620736),(2036,139100435759158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a24011c22d11b1 0x20344c18a2f1372 0x1934327800502fe 0x2c3a001c2950006) (w 0x35d2012c9ad068a 0x5644824041881e 0x31e1e28a0680df 0x221206cc00d1245)) (q (w 0x1c64789410b87d6 0x108c6c741538d8a 0x280a001c0050006 0x43c47f4005839a) (w 0x736009890482ff 0x44e001811312d5 0x2862127c80d1305 0xc6e4068d8f1ab6))) (q (q (w 0xcee0808b731e3d 0xdd63bc89f312e2 0x1de4502833b1309 0xce41cd8b16877f) (w 0xf1674b89a88787 0xc941e3c5fb0865 0xa0401043e58872 0x865038165140e)) (q (w 0x110612c86d91c9d 0x44c228c0eb13ed 0x21fc1d3831a88ff 0x11fc4068a471306) (w 0x2034544431b8c86 0x354218dc31b08ff 0x404458449d8662 0x1c042fd44d9849e)))) (q (q (q (w 0x4c00880d889df 0x136618d84d881b3 0x25ba2b1c7010d19 0x1de44b68f5b185a) (w 0x158a2c4c1130f12 0x27c22b1c6d904aa 0x3c7c1d386eb985a 0x2c0c49589bd0b12)) (q (w 0xc6c1df84d90ad2 0x1e243bc854b0226 0x1ccc345431b8b6e 0x1fec3b1856f0e5e) (w 0x269a26cc40f1b36 0x112c32184d90c9e 0x2754083898b0466 0x16260018e2689b3))) (q (q (w 0x26e2377c44b0881 0xcc45a2864f101a 0x1a4a18dc31b0b12 0x162636c82550e02) (w 0x24cc3e1c8a71585 0x363418d847e905f 0x58420d84e48637 0x1e940b08eb8906b)) (q (w 0x1e9420c8d0a907b 0x8ac05e820090cf 0x368c0b0841b1602 0x2b4c21740bd8f4a) (w 0x21fe721831a8457 0x2c0c1d3892b1379 0x11445fe85691436 0x21fc4c283bf04b2))))) (q (q (q (q (w 0x1e243bc854b0226 0xd1c569487f8b6e 0x19fe1b683670cfe 0x22e2447ca151681) (w 0x136245bc00d0026 0x15a42b280eb198a 0x26f4116892b1606 0x1de42a58951134e)) (q (w 0x136632780030b6e 0xf94464c22d1639 0x21fc44784d89207 0x2c9c4f744d98636) (w 0x3bd4490c22d0006 0x3c3c56949238b0a 0x10cc1ff8ad292d7 0x1364491496d8872))) (q (q (w 0x107474144d990fe 0x248e7218a3090ff 0x80218dc4d90636 0x2ee0af80bb079a) (w 0xf441c581f91e7d 0x1e9427282cb0696 0x96436f8e4e83f3 0xc6e408831a8403)) (q (w 0x7321e6c6c71ddd 0xb2a0e6c00d0022 0x25fe20e84d9882a 0x5c40b58a8f1209) (w 0x16424d3c3451602 0x9f415a447588ea 0x26d638687fa9353 0x25ba23ac15108e9)))) (q (q (q (w 0xc6a1d0c3b90742 0x269c4d0431b8cda 0x21445c49a79372 0xccc37282b69173) (w 0x5960b28b4e93eb 0x287e18f83270595 0x26b2547c13d1e45 0x26b2464c8c9044a)) (q (w 0x232470a89d9017a 0x23fc20d8164817b 0x46470a89d9135a 0x2f605e88c9021a) (w 0x2f44c589031321 0x4f41038bba817b 0x281a086c7890766 0x1044165416587ca))) (q (q (w 0x269c50c4411882e 0x19fc5c88a06882f 0x1f740ea80c29207 0x240c07589d30266) (w 0x274a061c4170f8a 0x28bc28980fb0266 0x945034417849e 0x3ec4e98133111e)) (q (w 0x3a6c08980c3082e 0x38ac5014025901a 0x152c01289f106ea 0x9640685b70f12) (w 0x240c4f88c2d06e9 0x9409e89d301d6 0x16dc3c4854b1d36 0x96408880d0226)))))) (q (q (q (q (q (w 0x3ac1f28bd313a5 0x236451740c39206 0x5941a280c2882f 0x30c1f283748187) (w 0x16dc3c4854b1d36 0x204440680250226 0x5e406f8902804b 0x33ac1148cb30502)) (q (w 0x286451789a1068a 0x1854089858515be 0x27ca061c6210c3e 0x44c06189f1185a) (w 0x2b7c20b40c3804a 0x94061861f0c2a 0x7e2012c31b1022 0x1024218831d064a))) (q (q (w 0x25bc4c187c50187 0x1de419d41f98b0a 0xcec0fc83e48677 0x1e242a58375101a) (w 0x7e61a981130b6e 0x30e3e280c31c29 0xcee4b789711306 0x8a44c784131335)) (q (w 0x104c513437595fa 0x7c4a58375140e 0x4f4102818b00b6 0x152c3c485b70282) (w 0x2d341a5822a86eb 0x9c4a5422b9a42 0xcdc1418c0f144e 0x8ac4d68bd315fe)))) (q (q (q (w 0x28dc2b5837502ca 0x2a84099813d0282 0x32ac425882b1606 0xecc499892b1252) (w 0x161419d81011e3e 0x16dc3c487790a96 0x188430f86170226 0xc6c01281f90c3a)) (q (w 0x44e10f8956804b 0x3a6a012c8110049 0xe9c65541f9901a 0x940fc822b8286) (w 0x4cc67540258636 0x27544eb89d91956 0x26320fcc00312a2 0x5f406e89031d2a))) (q (q (w 0x5f444780c68677 0x31c1e289f2818f 0x1baa063c17d1b96 0x2e444f943758cfe) (w 0x3ac1ba83c5940e 0x105e0fc89d306eb 0x280a1bac37503f1 0x240e44786eb8a26)) (q (w 0x844f9817f0789 0x22a440b80171206 0x2c0c49589bd077a 0x5340a383750ad2) (w 0x203420b8133018e 0x28dc2db87790a96 0x5e0fc817d0006 0x37419d8b4707c9))))) (q (q (q (q (w 0x185430f862102fa 0x263a00bc1f9002e 0x217c0b24021985a 0x860108233018f) (w 0x12640fb85230d85 0x133440980390152 0x288404786e50826 0x255c29884f30a76)) (q (w 0x81446482310cf6 0x1e944c8844b146e 0x2d7c69b40dd940e 0x2f44d6865b0cc6) (w 0x2f64c88a07145e 0x5360cf8ba31269 0x126429185250fe9 0x19ec107895682cb))) (q (q (w 0x59426685310a8a 0x17b404786e50826 0x3746d180bd029a 0x281c4c887c50f4a) (w 0x15942258021145e 0x3d442e8b0311ea 0x2a8407581070212 0x254440688f111d6)) (q (w 0x15846558a9113a6 0x1de43d6854b0b0a 0x2f600185b70f12 0x67c02588b90bd9) (w 0x3ac4c582330336 0xd345818569178e 0x1024750892b0712 0x275c4ec89bd0f4a)))) (q (q (q (w 0x152c2c2856112a2 0xc2db87790f5a 0x20346168a1881bb 0xae43448744829b) (w 0x283404786e5099a 0x14c44aa83310a76 0x8dc33d814d1c56 0x162c23580c7040a)) (q (w 0x23745818aa111ee 0x1e242a58021178e 0x14a433240c78b6e 0x13920a6c89b186a) (w 0x18bc69b41658832 0x2884562854102ff 0x2a845e38a8b1322 0x152c47b88f51606))) (q (q (w 0x2b145af817e83f3 0x150c69b417f8e0a 0x26b414b89570cb6 0x5fc4c882090432) (w 0x14c429081f90cf6 0x289c36c8b8b0e7a 0x5941938705146a 0x20340638a2f140e)) (q (w 0x16dc05e813301ba 0x2764588898a817b 0xb9c001802113ae 0x2f430a861f0c42) (w 0xc3bb4017802e 0x15c35484988043 0x25645ca84cd0e86 0x14ec4fc808f0dca))))))) (q (q (q (q (q (q (w 0x8dc33d89530a62 0x19fc1f28331040a 0x2c0c47a85650896 0xe6c4758aa101d6) (w 0x16146558a9113a6 0x16dc3c487790a96 0x203474b8d0e817b 0x2f61b780bd111e)) (q (w 0xf92063c02705d9 0x2b7c4d080dd8466 0x2f430a861f0c42 0x8418d8025002e) (w 0x863778564802f 0x198c69b40259606 0x248c6c740bd8cb6 0x9200bc811002e))) (q (q (w 0x2862012c8eb01d6 0x31c1ae417f83ba 0x34845a640c78ad6 0x77609e813317a6) (w 0x22da0fcc34d1de5 0xffc16542318022 0xb9e2188d9f052f 0x8ac176cf391435)) (q (w 0x133a19dc00313de 0x296c21782a90556 0x112c2358d010452 0x162c4dd8d2103ea) (w 0x4cc09e81390ad6 0x24a46558b031542 0x3c7c1d989a31256 0x281430b86210202)))) (q (q (q (w 0x15842f8833b077e 0x1de43d6854b0b0a 0x286c52585b70f12 0x27bc18d89850456) (w 0x5c5188003002e 0x41429c8f7283eb 0x2b405481ad0352 0x7dc0f989d30cf6)) (q (w 0x259c4dd83e70c42 0x8dc11684311346 0x2c9c19882050466 0x23c4550885d11ea) (w 0xc6c2db87891522 0xc4f781f51496 0x27ba082c0171462 0x8ae502800305da))) (q (q (w 0x8ac0a789211375 0x5c51881f5020a 0x23ac7298014820b 0x152c6558a910736) (w 0x3df2115c5b70f12 0x14c429d8a5b0dca 0x2c0c47b867b0662 0x268c4b38621178e)) (q (w 0x152c1028233046e 0x28c44068a890b6e 0x217c154c00313de 0x5c518831b020a) (w 0x3f7c2c542ab83ea 0x2c0c5508569018e 0x24cc49589291056 0xce47a683c30292))))) (q (q (q (q (w 0x3ac1558a1b0736 0x8ac09982a91eda 0x152c2c28561101a 0x16dc3c487790f5a) (w 0x7d40be8a4b0636 0x5c518800313de 0x5e4038811020a 0xae2063c11b1989)) (q (w 0x96478786df15a6 0x10e4192866e820b 0x101414b41f59ec2 0xa5e36c82b68457) (w 0x264a154c44f1f31 0xaae77987710d9a 0x2f9a176c6d91715 0x1bf41aa431b8662))) (q (q (w 0xcee29e852c864b 0x10d2126c2d30499 0x223c51443559182 0x279c4068a7d1022) (w 0x5c4038a810006 0x5e119896c8007 0xdd60b8816b1489 0xef64cf80fb1301)) (q (w 0x26121dfcf5d1409 0x132a1e1c9a301f6 0x187c64043c588b2 0x105e53f82b68827) (w 0x2a22217c6d11791 0x2344fa44599eba 0x5640af8a4489cb 0x19fe38e86ac82b3)))) (q (q (q (w 0x1b0e1658bdd1a2d 0x152c2b58c1d1565 0x1bbe19789628da3 0x1dde0a7864f1521) (w 0x612447caf90bfd 0x1c0c49d48a98286 0x291245bc7e10f8e 0x196c49d48b980f2)) (q (w 0x240e0258a449193 0x2c0c4248bbf10d5 0x1a32490c89f114a 0xb2a49ac6fd0db2) (w 0x1414234494b8e12 0x262e0a482a892a7 0x110c1658ab91351 0x1a3c60b83490066))) (q (q (w 0x3c3c1b68ccd06ca 0x263636f8259052a 0x269e04180791209 0x39b425786451315) (w 0x11d42398a8b151a 0x23c223ac54b0f2e 0xcc7b546f78dee 0xda44c5c68f0d1a)) (q (w 0xb2a4d4c7630ece 0xd9c1b6834704a2 0x1df430f8c28937b 0x30ac10f896693a7) (w 0x1df4082805b011a 0x110a046ca891462 0x2702100c2011416 0x96c4a949c1881e)))))) (q (q (q (q (q (w 0x319c3b189350d16 0x1b743e88acf1c92 0x279e02a8fd293ab 0x3c6a4f8c71f1275) (w 0x234425a49f59552 0x282e6e7886893f3 0x1ed253fc6dd1e91 0x2ace36e82591352)) (q (w 0x2b3e0018f39142d 0x200c53f4af99e5a 0x286472c890c95fb 0x2b3e5678af915fa) (w 0x2be637f84570d25 0x193c54880251901 0x152c11689b7029e 0x961f285b30f2e))) (q (q (w 0xae402d84511855 0x260419882590db2 0x81401289810286 0x187c5168a8707ca) (w 0x152c3be880f1006 0x2322012c5b30006 0x390c54343e58cc6 0x18ea57ec80b1193)) (q (w 0x33344c54aff8c0e 0x96436c8b0f93ee 0x94542898d0ac2 0x2aca012cacf0006) (w 0x1b8c3dd85610bd6 0x2c462b08ab2931b 0x9258bc5eb15e1 0x13140824b1d931a)))) (q (q (q (w 0x2c742f782590d1e 0x1b8c3da87bb0ec6 0x15844058803145e 0x1162262c0250b0a) (w 0x3ac6404b1d901e 0x2f9c58f8b479dea 0x2325a6c5b30b0a 0xcc45a689a301f6)) (q (w 0x26143be861f0286 0x1ed43cc8a891462 0x2c744c68b110dce 0x2b3c3cb854b098a) (w 0x3d62046c5b3004a 0x940468ab30dce 0x200c1df40258ac2 0x9450180031402))) (q (q (w 0x2c8c4058a04811b 0x940018a010dc6 0x1d14261868a877f 0x3a743b189d50dfa) (w 0xefc4f983310f6a 0x280404685610dc6 0x19ba012c003004a 0x287c20b408d8e12)) (q (w 0xaac1a583070a4a 0x1ba155c2831de6 0x147424c406f82be 0x21aa0afc4cf09a6) (w 0x2264550884911ca 0x50c54e83079122 0x105e6448444877f 0xe545e38b631f2d))))) (q (q (q (q (w 0x234423a44c58672 0x11d646e88e31542 0xdfc435c2eb1165 0x27563808740931b) (w 0x2a14567c80f1459 0x14ec5824b118006 0x8dc4cf8963178e 0x10e4582c2050466)) (q (w 0x2a1c5a289b70c9e 0x26042a5861f1006 0x351a5a6c3310006 0x229c4cf83830466) (w 0x2a4464088f1020e 0x285c7858339029e 0x2d144db864f185a 0x99430f8803150e))) (q (q (w 0x2d3452b808f172a 0x26043c085850662 0xc54280250006 0xcc42b743839622) (w 0x60c0c084b4969b 0x12dc04c80950bfa 0x73c0e580690a76 0x8bc4cf896307c6)) (q (w 0x212c5a682050452 0x238c46888e710b2 0x2c0c47b8803150e 0x187c2a581010ad2) (w 0x60600180250f02 0x2a6461584a50cf5 0x26dc09e864f041a 0x2c0c55088f70302)))) (q (q (q (w 0x152c30f856911ba 0x9408087810006 0x12962a087448303 0x200c543840f0861) (w 0x367225bc331150a 0x30ac33d846b00b6 0x4f4327820d1532 0x2a8447b84b7136e)) (q (w 0x187c2b488dd1606 0x60452b86e50be2 0x1e042a585850ac2 0x5f45888003150a) (w 0x60601283830202 0x239c0f488a717b5 0x152c2b48c811852 0xe0e09e81010f02))) (q (q (w 0x284a0c0c5b30301 0xefa25bc7930f2e 0x28c21dfc1010f02 0x2c1c3da87991006) (w 0x203c0c082950006 0x238e1f0886a8be3 0x1e64583c80b1511 0x28bc0c086dd0f6a)) (q (w 0xf8445945f18be2 0x3e2c1bf82eb03d2 0xe647ce89d1153a 0x229c3cb83390286) (w 0x2a84473882b1096 0x22415c4b1191ba 0x14ec1af8967048e 0xf8c47384751056)))))))) (q (q (q (q (q (q (q (w 0x3a544d18107178e 0x31bc7a48a770672 0xcc401287810a96 0x15842c2849b0bde) (w 0x6042f886e30f76 0x296c58b898488eb 0x200c217847518de 0x10ca23aca370302)) (q (w 0x3d225a6c3e7040a 0x2c4474e85ef0dce 0x40430f85691006 0x16142b0847502fa) (w 0x108c01287810a96 0x268223ac1810be2 0x29d42398925172e 0x2c5c52c8331085e))) (q (q (w 0x6042f880251306 0x2d344e846e788ea 0x212c7968a191f3a 0x303a492c8e7114e) (w 0x50c1cc8247060e 0x1ed450c8e510672 0x15ac22586dd1e5a 0x17c43c0854b124a)) (q (w 0x1e3c23a8a470302 0x17c601286e70202 0xdfc17582d31165 0x11d42f8845885d7) (w 0x11e47b941818302 0x16cc0c0445988f6 0x11d605c80d28303 0x3caa2f8c9dd1521)))) (q (q (q (w 0xf044218f191542 0x3dc455d8185142e 0x1b9e08083ab0442 0x22ce139847b117d) (w 0x24964db814f142d 0x2c0c5e38e95133d 0x152c5aa8a9111d6 0x42e1f4810a93bb)) (q (w 0xb62588c22d03e9 0xb2a5a6cb97063a 0x19344644b4f9a9a 0x24d25adc0030302) (w 0x20d458082550ee2 0x10640a6483582c2 0x2c643ee87090c5e 0x53641a87a50f8a))) (q (q (w 0x2e2c548813302c9 0x1b6452485310782 0x2c0c55088f70cf6 0x267c5e3862111ba) (w 0x20d44db8211029a 0x161450b880b150e 0x26040c080250a96 0x25ca0a6cb5b0006)) (q (w 0x1b6437e8dc5143e 0x18dc317893b0423 0x20d64058a8715be 0x152c0a684c5133e) (w 0x5360018181004a 0x19ec29886d91dcd 0x2c0c3278a1f91ee 0x8b45e38621136e))))) (q (q (q (q (w 0x5c4b6899f040a 0x53c4ee40178a96 0x2a1c0fa864d136e 0x397206ec23301ba) (w 0x188458889b70c9e 0x3c2c06e899f020e 0x5345168017142e 0x943c085851302)) (q (w 0xb2a00bc0030302 0x356454340dd8cfe 0x1b9a0a6c6430c9a 0x1a4a0fac13d0c9e) (w 0x1bf456f82470a0a 0x35641ab83e50db2 0x202c4738a871056 0x20d44cf83db178e))) (q (q (w 0x152c50b81f5136e 0xeac08081810006 0x2a720fac025002e 0x17c421288f11056) (w 0xeac0808f711f16 0x10960a183390f2e 0x2d7444383d91539 0x211461783e907d6)) (q (w 0x39ec3258aaf1852 0x1e5c0a184250442 0x1e042a583ab03ea 0x5c08080031486) (w 0xb4c16041f5804a 0x193c0a689b68583 0x18845818a1e829b 0x152c114899f178e)))) (q (q (q (w 0xb4e0a6896d040a 0x1096198870505cd 0x2d5464086150fc2 0x5340be85850186) (w 0x1e0416989b7027a 0x85c614414d8202 0x127454342d38c42 0x1276327864d136e)) (q (w 0x87c1f386ef0869 0x12747b885f1040a 0x50c1cc82d3133e 0x53450b8f0b0672) (w 0x5c08081f5145a 0x1e04001854b0b0a 0x303a00bc181004a 0x210c0c2414d848e))) (q (q (w 0x202c53f801683eb 0x127608389a285a7 0x84431786370ca1 0x1d8426289a3156e) (w 0x5c40582d3121a 0x6062a580250302 0x6060c08c6f002d 0x20fa108c44b0da1)) (q (w 0x2f7c2c742d38bd6 0x18be0a888b2898b 0xb6231bce5918cd 0x1b4621c843305f2) (w 0x337a373cf071651 0x28543fc46ef8a76 0x1cce3998882906b 0xf1e6a68233078d)))))) (q (q (q (q (q (w 0x28c2443c2d314b5 0x87c5fa48b398de 0x287e10f8f4a93bb 0x2a42524c3af12a1) (w 0x10ec15446f78dee 0x29fe12e822a8553 0x17c632a83fb0be1 0x2c061c58bb719f1)) (q (w 0x17ea5adc82b06ad 0x2342184b638e0a 0x28547b3408d8fb6 0x2e2e38d874296e7) (w 0x1f2449d8dc31182 0x1a2c22b87db0f8e 0x2e8e36286810dfa 0x1bf43608b5f0aed))) (q (q (w 0x53c2f845778d02 0x11a665184688be3 0x2f0e345868d006a 0x2f1634086fd0d82) (w 0x2c141198621133d 0x29cc5d18a56960b 0x2f2631b80031747 0xb2a063c233018d)) (q (w 0x10e417c8c711b8a 0x126c5e24bcb8866 0x23a45484bd38ac2 0x26dc4b1814f0a76) (w 0x2f2c102822d046e 0x31c4cf86210c9a 0x29cc5e98bc8818f 0x17c2548c6370006)))) (q (q (q (w 0x128434745f18672 0x18dc5d144a18d16 0x3d9c5b1873c9747 0x2e8a5b1ca4d0e32) (w 0x2e8e31b8a7317a6 0x2f2622f82610d1d 0x19ea5e9c0530d61 0x2e8a5edc9630a76)) (q (w 0x14f43a24ba3900e 0x1f1c46084571642 0x2542590c68d0d16 0x37144604bdf8762) (w 0x23c0c882aa97cf 0x2c82155c283056e 0x1bf465d8dc50ed2 0x2fa635b8bc51643))) (q (q (w 0x1adc5b18b2114b5 0x2fa62b08be896c7 0x2e8c5f48e4314ed 0x2f144f24a919522) (w 0x96c234868a9747 0x11a634089350dfa 0x2c8452b49358d6e 0x18dc5f4ca570dae)) (q (w 0x2ffe590897697eb 0x1d1260bcb2113bd 0x1bf45978f7f09fe 0x305c2b08331172e) (w 0x1aec00186b717fe 0x2ffe5488bf50006 0x305e116816119d1 0x285c68185f1136d))))) (q (q (q (q (w 0x17c61a9885f0f82 0x17c42a5864d1609 0x193c58245f18f26 0x2c162a5822d136e) (w 0x27aa2f8c5f11191 0x2a4458285f1164e 0x17c631b898117fe 0x974063822b142d)) (q (w 0x23043b6843106ca 0x23243c98dc51976 0x2ffc54885f11402 0xa063c6371302) (w 0x2a445ff80c70d72 0x17c636b8b20818f 0x1d343a48f5106fd 0x2c165ba822a9523))) (q (q (w 0x226a1aac66f06a9 0x235244dc7a1142a 0x2c86009800d0022 0x351a5bac5f114b5) (w 0x390c5ba4bff840a 0x30041268a9c985b 0x30b64038c2c849b 0xefc60082eb1f39)) (q (w 0x1de43c483071242 0xdbc3d88143074e 0x226c54042eb8672 0xbac00243bf94e2) (w 0x7a410883cc800b 0x29dc6008f9d048e 0x8461d38779140a 0x360a175c6ed0705)))) (q (q (q (w 0x1f1417589fd142a 0xc1c49080050422 0x1de43c487d1077e 0x31c0a183a70c86) (w 0x2fd2002c36f0f62 0x2d6c4994211985a 0xc1e449835685d7 0x29cc23987810dcd)) (q (w 0x126c5008101178a 0x18dc06385610422 0x12b42538aee8707 0x50c1d380030dee) (w 0x1adc23489fc877f 0x11a62348a12879b 0x29ca1c1c8070705 0x1bdc41383bd0aee))) (q (q (w 0x1e3c0be85610936 0x19341d1814300da 0x129e06382110c6e 0x9741158be70861) (w 0xe0c2538a1717fa 0x96458744a78c6e 0x27ac00b86b7095b 0x84424d8561094e)) (q (w 0x5e31b8a790706 0x126c2b084ad1745 0xe0c00b80030d6e 0x18dc46440178422) (w 0x141df4383802e 0x1ae41e681010f12 0x5c1c180031746 0x31c2b082110936))))))) (q (q (q (q (q (q (w 0x11a40618a76800b 0x161400286b7126a 0x2e8c35c80c702fa 0xc108849b002e) (w 0x2e8c25685610706 0x126c1c180030d6e 0x28b2002c5610422 0x5e0028637100e)) (q (w 0x248a061c39b1dc5 0x2e2a002c005002e 0x120c43940178a7a 0x1d843e387d71276) (w 0x1c6438d8650818f 0x1b243658a568423 0xefe38d8e868707 0xbde18082f70e79))) (q (q (w 0x121e6c2d70e89 0xb5c346446995fa 0x18dc23444a79e2e 0x12b6132866a88d3) (w 0x1f242bbc3130595 0x1da45e146c98ed2 0x1b9e36a86fd1976 0x1a62376c6c11979)) (q (w 0x8746c446f78822 0x1f244a547d780ce 0x248e5e0858e9137 0x1f8249ac05d0311) (w 0x33fa44dc7dd1136 0x1c9c120494b8f26 0x1c9e050850e8483 0xa821acc24906b1)))) (q (q (q (w 0x1434052426984d2 0xa8632b8e7e814b 0x2be2286c5dd18a5 0x1e5c77549fd8dae) (w 0x2bbe3bd8f4c94e3 0x2dfa57cc5dd1f69 0x1dec0614b0f8752 0xc4e3d483128187)) (q (w 0x313a1dfc6cb077d 0x1984437443f887e 0x10ee21d881290df 0x3e9a409c7811535) (w 0x1e945a54a9b8d76 0x2d6e3bd8ed89697 0x3e8a5bfc3a31f49 0x10f47944b8b8f2a))) (q (q (w 0xbc63ca82f09747 0x3dc25e0c5bf1f5d 0x1e045f74bc38b72 0x2fbe3c98fbc978b) (w 0x3f325fac7971a55 0x10f44634c2d8f2e 0x2ee00780ba918f 0x116258ec80b1639)) (q (w 0x1e54548443d887a 0x2a462dc8aba88b3 0x3232174c27105d1 0x3e40864abb8f26) (w 0x7761b781dc821b 0x13124e9c5cb13a5 0x170c51c44c58f2e 0x2e2e1cb8b8a9473))))) (q (q (q (q (w 0xba205dc4e90175 0x171408642e98f2a 0x7763f181dc821b 0x2fba601c06d1805) (w 0xb743ed4c3584ca 0x14f43918742989f 0x11a62d9846898a7 0x315e3b0876d0725)) (q (w 0x612636cdcd0d3d 0x20b44214c71842a 0x3216125835c98f7 0x1e5c447875b117d) (w 0x13cc21d488f8286 0x1d2434f4c878cf6 0x53c4918f10991b 0x23ba491c7970caa))) (q (q (w 0x29ea477c26d0d7a 0x23c447688a71222 0x16dc408800494f7 0x1aec53b400588d2) (w 0x1d8433f45b793de 0x1d8c3b8838c991f 0x2e160478b84994f 0xb2a655c171120d)) (q (w 0x342244cbd9a5a 0x1f72669c0110026 0x19c4b14ce78ed2 0x4e455e818499d3) (w 0x164c0c24abd8aa6 0x18ac31882308b27 0x272c2308dbe8463 0x1bf434584a70e7a)))) (q (q (q (w 0x160a253c6810d82 0x119c61d8cef8062 0x1a043628ba499ff 0x344e384822a9a1b) (w 0x345e31586311275 0x1dac3e38b151275 0x27e64fc8846962b 0x15fc0168d7f055d)) (q (w 0x3e0479286d30be6 0xdd43b9834b15a6 0x101c680838b02d6 0xe2e14187a916a2) (w 0x2d4619884250e89 0x264e22484451325 0x34061ea83df1109 0x2912438c55310e1))) (q (q (w 0xfe44384d1b822a 0x2a8455f8b390b1e 0x50c1b787b10f2e 0x1e6c3678baa90e3) (w 0x1e6e2788b348d9f 0x33c268fc6350fb9 0x4c2214cf18b8a 0x34ae23384610022)) (q (w 0x34f61d983ab1459 0x24d201ec03d1745 0x155c0db49358282 0x2f020dbc6350f8e) (w 0x2a8459c8871008a 0xf2022c64d0286 0xf62c785910c96 0x19921c0c1430701)))))) (q (q (q (q (q (w 0x163a332c4df09c6 0x99c46f48718aa2 0x56c0fc4ba387f2 0x22e604188b883f3) (w 0x2f0627e85210021 0xaaa0a8c1511a71 0x1a62155c6cd0662 0x1c141aa4d398456)) (q (w 0xd563ee87e10f92 0x34040798103103d 0x345c58a87dc81e7 0x1b5c38f8b78962b) (w 0x2b7c3158d171b86 0x16ec52b880b150e 0x17c45164d418b7a 0x10c468987449a8f))) (q (q (w 0x56c14883889a27 0xd2c1e88e8f001e 0xc8c460842d0f92 0x35046a34d4f90be) (w 0x35062de85bb14ae 0x35042d88e590f6d 0x1b5c6978b989a83 0x1eea697c6fd08b6)) (q (w 0x155c2bd4cb99972 0x9b459c4d598c56 0x9b463d81849abf 0x21aa6b2c1430672) (w 0x30c7ce837f07be 0x21144218b5d1552 0x1e240a18339030a 0x2d62061c0f90766)))) (q (q (q (w 0x163c075899f0a92 0x107420a8b4e9ae3 0x2b7c68b871f0ff6 0x147c3a0441d87ca) (w 0x9b47aa8f1e969f 0x36361cd83390d76 0x6126cbc3e70861 0x210c5df8a8f1ae2)) (q (w 0x8347ce8abf114a 0x2e526b8c14f0732 0x9f414b4d9d811e 0x15f40888195148a) (w 0x209c5f442979ce6 0x368e0a789eb072e 0x18543ee876b052d 0x163455088f50cf6))) (q (q (w 0x367452b84730a76 0x10e411b8963176e 0x37142104da78662 0x267c1048b411b4e) (w 0x26046d18331172e 0x26dc1fd814f1ae2 0x2a1c3268b551a82 0x368e721836f14e6)) (q (w 0x2d745508f6506b5 0x3e40c288451086 0xce40a18399042e 0x14e405880c49b4f) (w 0x2cd441b8061012a 0x11e42a88d011bfa 0x16342c783f904e6 0x2a8455f8b391072))))) (q (q (q (q (w 0x61442188471552 0x3e41ef83d5157a 0x8bc4cf89631b4e 0x29e452182050452) (w 0x50c0f283390c9a 0x210c73c40618732 0xf9c31a8abf133e 0xe64030843506aa)) (q (w 0x2c4419889810286 0x1843e040958c9a 0x1af455d40619302 0x24445df85f114ae) (w 0xf9c5c588a3114a 0x1841168be7086a 0x368c04a89eb04da 0x2a1c3268b551a82))) (q (q (w 0x1632030ca731c86 0x1adc5508bef193a 0x295c39e88f508e6 0x14c429e85210cf6) (w 0x1d843b6822b05da 0x81421886151a2e 0x10944b687e10fb6 0x2fa204ac64d0662)) (q (w 0x3c8c4218aa118d6 0x260409e83531a0e 0x353c31582d88163 0x2a8c2c640c58646) (w 0x11cc35e806b0a76 0x27ac32685f114ae 0x14ec5f78b0885b3 0x17c43458a570d6e)))) (q (q (q (w 0x9941488e230af2 0x1db416c8133071e 0x1f6c30a87610ed2 0x101411587050fc2) (w 0x8dc4b180c50862 0x267c10480b110be 0x19344db80951d8e 0x217a058ca73150e)) (q (w 0x14ec5f442d9845a 0x287c42589010cf6 0x85c07c861513d6 0x258c5978635133e) (w 0x260404a8d071b72 0x285c058840705b2 0xd4c6a08a7300c2 0x1867218a870c9a))) (q (q (w 0xe2c4c08da7142d 0x129a058c5851622 0xfec6b842ed86a6 0x32c15b44798c9a) (w 0xa0c4b68b510472 0x26dc4c08479142e 0x2df2065c6cd0662 0x11e63668d170e36)) (q (w 0x1dac3e482970841 0x10e415584790fba 0x2d5419880cb1682 0x32e2c28ec7150e) (w 0x205c43e8103057d 0x1fac17a87151232 0x163c28d803f0eaa 0x2efc4a481f70b1a))))))))) (q (q (q (q (q (q (q (q (w 0x6a40d58b5d10b6 0x3afc44f88a5114e 0xfec0a783971586 0x1c6c65f41038672) (w 0x8ac38287e11a2e 0x8240818a170862 0x290c53c864d0d2a 0x32e06582ec852f)) (q (w 0x2ce400083f904ed 0x6144218045157e 0x3e410b83df07aa 0x1a543268a790162) (w 0x285c1cc8143052a 0x2c444c085850716 0x18d411483548003 0x147405d8f9e808b))) (q (q (w 0x1d043b087690a3e 0x19bc20587050fb6 0x1c6c16c822d086a 0xbb205dcbe70163) (w 0x32c022899f0002 0x2d546a08a8700c2 0x1ae45ba40019c86 0xe6c4178aee80c3)) (q (w 0x344c3728a5a8197 0x9de19885310a76 0x9d443e8dff0d39 0xfc05581ab0eb2) (w 0x7dc0f98b930b1e 0x14f45a8403f8412 0x9945f78a5b0dca 0x2ddc01f8133071e)))) (q (q (q (w 0x240447a885d1542 0x194428882770cf6 0x18ac31887610eda 0x1f843ed82cd0c2a) (w 0x32c50d84250456 0xf9c21c823712ce 0x82408689851682 0x161477a8a810ef6)) (q (w 0x18419882951376 0x2eec0758b58807f 0x1dac1c083b3041a 0x2d343ee8425130a) (w 0xfc4d186350fc2 0x1864dd877b00c2 0x2dd20f9c14f1abd 0x1f8430a867b0a76))) (q (q (w 0x10c44b3822b0e0a 0x261442f80c5046e 0x3bd43bd8209021a 0x3162db89bb0b0a) (w 0x31413acec71345 0x24c447e81f31436 0x2f7c2db87af1252 0x29dc03080c593de)) (q (w 0x161477a877b1a82 0x2fc2030c8071376 0x18ac318867b0422 0x1d8443942778c2a) (w 0xbd623582770fba 0x212c55089011532 0x8241d98a8f1086 0x23f417a8b928717))))) (q (q (q (q (w 0x53c56188a5177e 0x10e41558a1b0736 0xe2c4c28b4107ce 0x1b3419885850412) (w 0x339c13f8c8e85eb 0x268c31a889b0fba 0x2d8a17ac6cd05ea 0x1b0413b438b8d7e)) (q (w 0x9de5f38d41100e 0x18d413b82091345 0x24c447e8b2f084b 0x27bc5ef838b0f5e) (w 0x3bd44dd806105ea 0x201c3bd8d410b0a 0x30c690843080c3 0x261402289a3042e))) (q (q (w 0x2a042118b110662 0x36e44b344a783ca 0x3e40618a1f1a42 0x30e0f28a810846) (w 0x286c1368bef16e9 0x85c061451185b2 0x212c28889850a37 0x16dc3d789331252)) (q (w 0x2f7c4f7877b14ee 0x26146c880b08a23 0x9dc32882170432 0x2cbc47e862b0c62) (w 0x14441c587af1262 0x129c5ef89ef0ef6 0x18402289a31a82 0x2f9c21a40b1900e)))) (q (q (q (w 0xb6450d8b8b07ce 0x212c0618985045a 0x16dc3d78933114e 0x2f7c4f7877b14ee) (w 0x144605d865084ef 0x30c3158631130a 0x1ebc499884b165e 0x2c433982770716)) (q (w 0x27bc5ef80451346 0x1dec4038061094e 0x390c5aa8d410002 0x2a1c4058a2c8003) (w 0x1844088fe680c3 0x6721800100c3 0x3e741cc8fa91149 0x340c51540b1829e))) (q (q (w 0x85c6b240c3942e 0x1024706427781f2 0x15e61368bee8a73 0x3bd453b877b0189) (w 0x2bba062c9bb0b0a 0x268a38ac14f195a 0xcc45cb803f807e 0x1f746298222905f)) (q (w 0x88e31a8b5f1136 0x20bc2f986e5007e 0x2d542c280c50662 0xf2448e403f94ee) (w 0x19c432584af0e2e 0x2e2c6168bef05e6 0x286c239826d05e2 0x35042f382d914b6)))))) (q (q (q (q (q (w 0x3165bb8aa11496 0x268a1e4c1431b19 0x3144c280450a36 0x229c425887b11a6) (w 0x1ebc49989291262 0x129c4f78bdf0b6e 0x46a08a77007e 0x390c403877b16aa)) (q (w 0x161477a8424807f 0x23f459788071376 0x179c52d8b5b1262 0x31640389ef1a82) (w 0x18d444d83230445 0x1b2c1c5810d1346 0x27bc06289850be6 0x1dec5aa80010b0a))) (q (q (w 0x201c72189bb007e 0x161477a89bb05ea 0xfc72188071a82 0x18ac3188510818b) (w 0x436116804506aa 0x268c3d78d690a35 0x4344c280450716 0x31425389ef17be)) (q (w 0x35043bd8807007e 0x8aa01fce4316aa 0x19ec1c486151c5a 0x23445f788fb04ca) (w 0x14ec03584b51196 0x81411b819312c6 0x11cc35e80c310be 0x17ca061c00515b6)))) (q (q (q (w 0x27ac06180c58be2 0x30e32683530b0a 0xfec0a78bd91585 0x23d4783867a821b) (w 0x258c2c6853b1542 0x10e450b8237029e 0x11cc4cf8209012a 0x19340028adb172e)) (q (w 0x36da111c0c30662 0x2d7c44d87dd18a6 0xfec058899f0c6a 0x17cc3728095142e) (w 0x30c19882231302 0x40a04ac9b70b0a 0x267a058c64d0412 0x29e452180b11d8e))) (q (q (w 0xcac21686988163 0x8cc0c9899f052e 0x29cc0588a1710be 0x34b2058c9b7012a) (w 0xaac4e3842108f2 0xcc45a084390332 0x29cc2c280b113d6 0x2c65aa8a87012a)) (q (w 0x1f843ee8703018d 0xbb419880171a2e 0x29cc05885f30d96 0x2565438585012a) (w 0x29ec45189111575 0x9b421a83e71716 0x193423986bd17ce 0x2c405d8a728163))))) (q (q (q (q (w 0x340c02283551a2e 0x2b6c16c89eb142e 0xd4c002822d1622 0x31404a8a8716aa) (w 0x35042c28e43007e 0x390c03040018002 0x2512000c001007f 0xce41ca814f17b2)) (q (w 0xe944138b74812b 0x1d8462340b1829e 0x1f747168ce7197a 0x210c22881848177) (w 0x26141f383a7157e 0x2c44f78f691682 0x1c7416540b1829e 0x2f9c6e2873d1ebe))) (q (q (w 0x29dc37e86810d82 0x30c44d182090162 0x29fc21840b1940a 0x3c04061c239066a) (w 0x2c450d8bfd10be 0x281477a89bb1862 0x46a085851c86 0x1eba058c03f100e)) (q (w 0x2772062c4591eee 0x9441b240c78286 0x88e6f886908207 0x1db4218866f04ba) (w 0x2cbc65d8be70ed2 0x40a14bca050dfa 0x2d04046866f0eda 0x390c14b408d8662)))) (q (q (q (w 0xa5e5f38da08207 0x2c440380010205 0x34dc20a8e988207 0x2b7c43f862b1156) (w 0x1843e28ded017a 0x2c640880b10206 0x40e4b1806914ad 0x48c1b3876d1975)) (q (w 0x1c4438780ae8557 0x25243f5881703ee 0x18c02e806710b6 0x229445387550aa6) (w 0x9b45bf89231832 0x2be09e83fb0746 0x285c5fe80c310bd 0x26dc6188a43015e))) (q (q (w 0x32f2057c98113d6 0x1d0c4ad8d170e3a 0x295c1c18545002e 0x6244b1806d066a) (w 0xe8c55f884313ba 0x267c104864f07f6 0x1d0200bc13d1862 0x345c382853f0e36)) (q (w 0x322421880bb0456 0x8e452283350516 0x217c3d481170256 0x5c50b8b91068a) (w 0xaac4c080af14e6 0x26dc104864f13d6 0x1f7200bcc31133e 0x2d2057cd17116e))))))) (q (q (q (q (q (q (w 0x95c2978a45009a 0xb1418283030692 0x137c4de836706da 0xb1c21040c389d2) (w 0x291403a80b5058a 0x14fc06181170256 0x2c1405784df09d2 0xcc45938b410472)) (q (w 0x199c54380171ed2 0x16147218b5500c2 0x2c45008c311a82 0x37b420e40178002) (w 0x331205ac0170162 0x11d2061c22d0246 0x258c02d822f066a 0x210c6e189dd0312))) (q (q (w 0x9b44138b3914ae 0x7de27481430746 0x99433d86150175 0x210c4258b391202) (w 0x14fc28e892d0312 0x2ee0a185310a7a 0x1cdc23584ad1671 0x27743ed8a951086)) (q (w 0x23044b187c900ce 0x1c6c05d8c15066a 0x33cc0a181f714e6 0x260410b8297142e) (w 0x2bc32689eb0186 0x2d40308a87011a 0x2804618899f002e 0x66a080010162)))) (q (q (q (w 0x2a6200bc39712a1 0x2eaa046c8431542 0x27e40c540af8dc2 0x631b80008163) (w 0x261205ac3070315 0x1a2a05dca1b0732 0x1bf472480c38ae6 0x7d659c81f483ef)) (q (w 0x12d212bc5e91d39 0x1d2c68c42979826 0xdfc3ac8c6c8557 0x179457842ed917e) (w 0xadc197896685eb 0xc1e2f48cb88607 0xd56447875d05d9 0x286a1c5c6310ca1))) (q (q (w 0x14a43a0439598d2 0x1076331887e882b 0x3a62212cb7f14e5 0x17044bb4451881e) (w 0x195408644598b8a 0xd560a18354821b 0x11cc1aa447584da 0x17141e4435584da)) (q (w 0x1a6c1f389b48793 0x11e60a1892917ea 0x3e72253c0df0259 0x362c0f044ad98b6) (w 0x12be2f48b3a83c3 0x11d63c983a308e9 0xd562e1879706a9 0x44038e4314cd))))) (q (q (q (q (w 0x1af41aa4511800a 0x14443738a6286ab 0x299a288c0050002 0x190c2c6451b98de) (w 0x50c49484791542 0x14be2f8851088f3 0x298c5338c971645 0x14bc51188111016)) (q (w 0x400285110936 0x3a6420e84d88003 0x136610b88a8883b 0x22e2f3808b09a5) (w 0x15ea21bc237086d 0x3f22288c45b0bce 0x18c620452f80c6 0x22e22d808a8b83))) (q (q (w 0x11e2275c14909d5 0x50c73b463788e6 0x3f407788208cab 0x1b7c22d84cc8cc7) (w 0x1a6636f8ba48ce3 0x2e520b5c16b1955 0x1a5c2c6469b85ee 0x1a2a34bcaa11672)) (q (w 0x34ac00680110892 0x272c4df85210026 0x1bf41988ee50e7a 0x1c4600684468e1f) (w 0x1f8653b86b914b5 0x30120b8c1710891 0x484710482f88e6 0x216e2ab8c06906f)))) (q (q (q (w 0x2176269804d0991 0x17140a183a70309 0xecc07c8bba90e7 0x207c2758dfa911f) (w 0x22a61f4810b1102 0x3245bc12b123d 0x62247dc53d0a82 0x119c348491d840e)) (q (w 0x16ec52b494584c2 0x17423d8a9492db 0xb24165405d8282 0x1f2c3e683130d56) (w 0x1c645268fab0ed2 0x3cec3d7447b8812 0x271e38d8cfa937f 0x7a60f481ef0309))) (q (q (w 0x15a24fccde30885 0x4040c24a2b9752 0xf444604a4b8b96 0x99c7e34a7b8862) (w 0x160c41b857a84cf 0xf6c17587ae906f 0xa32175c77b075a 0xeb635686ab00ae)) (q (w 0x2a063b087671961 0x11a4547c8031509 0x41c7408cf688d3 0x113c5b24abb8efa) (w 0x4ec5dd4abd8496 0xecc1cd896e960b 0x2c260008a2492df 0x295a5a6c0570725)))))) (q (q (q (q (q (w 0x173e2b085cf1f06 0x29ba5a8c5250e81 0x359c2b447858f0a 0x21dc43c8b03125e) (w 0x1eac79b48778ef2 0x2d8e73788de96b3 0xde25b2c7a31761 0x1d846574b759ef2)) (q (w 0x2a3a3ecc7d916fb 0x18b442d4b7f8002 0x116c36f869290b7 0x2ec62ce8496972b) (w 0x1c96392848d1e25 0x6e0c4801b0309 0xbe41a58ad3083d 0x2fea17cc389071e))) (q (q (w 0x182431f441f8baa 0x492304c5830afe 0xd625eccce100ae 0x335461d435987c2) (w 0x7c21f4bf184c2 0x62c2b385690076 0x5bc0744bf5830a 0x16925fdc55d069a)) (q (w 0x283a602c7670ee6 0x3872603ca11000a 0x1a943fb4c138ea6 0x217a1c2c76d070a) (w 0xd2c46046a58466 0x146e401851a982b 0x2e420bcc0df02f1 0x12b2616c18b01d6)))) (q (q (q (w 0x20c4c944ad8672 0x7e414182b51c06 0x2a845668e6c83f3 0x31c4422884316ba) (w 0xad61d585c301f2 0x18a44c9c54b1851 0x25ac1574acd8b66 0x197432b80d892d7)) (q (w 0x132476289f881b3 0x121c3d382450bc2 0x27e600089fa848b 0x1bb2620c6d51c3d) (w 0x38ec2d546ed8dfa 0x15543d581690a1a 0x17246104c478bba 0x3d47ea4c218ef2))) (q (q (w 0x31ae2a7856898b7 0x241a636c6bb0f5d 0x12542d74c7198de 0x1fe43fd876b0e3e) (w 0x147424a4c8f8f46 0x3276634890a992f 0x3d2a655c47308e9 0x3fc40f421d843a)) (q (w 0x1b437a4cad81e2 0x32be19c8ea68deb 0x218621988610871 0x36ea658c20d1495) (w 0x17ac5c04cb9868a 0x1bd61d786f4997b 0x16463a787550b21 0x1d3e002877d1509))))) (q (q (q (q (w 0x277265fc0011509 0x4842bf4cd58276 0x33ac0298cb299cf 0x3bc40b4cf7868a) (w 0x3dbc6558a1a99f7 0x29ba655c79f06c2 0xf8c55d4d039cca 0x1430f8a889577)) (q (w 0x28141838a669a27 0x34b612c8a049a33 0x5ac0c1808d1375 0x210c0c1408d8266) (w 0x26ec77a813d17de 0x974208416b94de 0x2341c7826502d6 0x241c4d187fd042e))) (q (q (w 0xd9c59f80eb0252 0x11d450d83451816 0x16c435e84731956 0x296c03685db14de) (w 0x2a22046c9ef0bca 0x29da0b5c001101e 0x2364c2808d18ee 0x271a208c0011511)) (q (w 0xb7421349c7891a 0x38ca213c2c505ae 0x2ba2655ca771ede 0x27bc5438cab06aa) (w 0x32ae5ab8a6e95d3 0x32ac5748b3b1435 0x3464696808d130a 0x2365338a87140a)))) (q (q (q (w 0x302c4838a7f0ff9 0xe8c1da8a1b1462 0x27bc4c28b3f011a 0x2a1c5028d191a5a) (w 0xd547b7408d94ce 0x2b9c5c147fd86c2 0xdfc0a18a7f94de 0x29dc19c879504da)) (q (w 0x27bc59d86cf1436 0x3bea574c49b1492 0x2d741ae80eb15ce 0x2ba450d889f0672) (w 0x2924123877f1676 0x9da574c49b130a 0x29dc53f87950b7e 0x2cec36789a31436))) (q (q (w 0x27bc5748a890c6a 0x9de24d89851492 0x50c367c26d1871 0x1e7c1b08f6f1436) (w 0x2cec5434a7f8f06 0x286c3fe87b695d3 0x27bc13b8a5b15d2 0x9de54389851492)) (q (w 0x109a3fec03519dd 0x98c574c6d51736 0x2a1c1a982770ffa 0x1ff60b58a6e84ef) (w 0x10425cdca310bb6 0x21145ae835707c6 0x1b407c82170316 0x29fc6334411930a)))))))) (q (q (q (q (q (q (q (w 0x2fb253fc8431552 0x50c09e89bb1a42 0x1b42d88a7f0312 0x2ed4449818894ff) (w 0x21944b34bed8286 0x83410f89bb1817 0x91c20889a314fe 0x176c53785b11492)) (q (w 0x27bc4c285e514b6 0x9de54382771736 0xb5c4dd822d0871 0x4841768263029e) (w 0xce413685bb08e6 0x286c35b8ae71936 0x3d5c3b2878306c2 0x27bc1a98eab095e))) (q (q (w 0x10462f48c9f14ee 0x27bc20884af1931 0x17a4574441186a6 0x309a257c35304c6) (w 0x11cc1764a7f8cb2 0x1ff2573c79704da 0x48401a857f0aaa 0x104451885e9095e)) (q (w 0x2a1a13bca8704ee 0x622208c27704ae 0x12be02f827318f6 0xe640c482ab17d9) (w 0x302c51842ab8286 0x286a574c221043e 0x259c03482ab1e5a 0x454483e310ca)))) (q (q (q (w 0x296c53784730b86 0x10bc17a8b5714ee 0x1ff2155cae9048e 0xaac51887fd96ae) (w 0xc6c51842ab930a 0xaae15589a30ffa 0x241a18dc5bf09b1 0x2a1a0b6c16d02e6)) (q (w 0x23420882770556 0x453742ab94ce 0xc0a26cca8716ae 0x2f8402d806904ca) (w 0x11cc4dd8ef5152e 0x296c2e1842f14ee 0x2ec36e8a6f05ea 0x2d5c486879f1436))) (q (q (w 0x13645448be5130a 0xaac2088277150e 0x241a046ca67011a 0xd2c165427784b6) (w 0x3e444f742ab93fe 0x1adc3f086bf0d02 0x37647c2430394b6 0x9dc4f744118f06)) (q (w 0x9de52d86bf0606 0x2a244e48d590715 0x245422d85d9101a 0x281412c89ee8607) (w 0x2321c5c3b30776 0x10e2181ca670606 0x62c15182050616 0x26ea151c84b10f6))))) (q (q (q (q (w 0x81410384330cde 0x1ebc3a68d4489b3 0x19bc50d8ef71376 0x2aa421883e70456) (w 0x62c6c488430616 0x184151893309b2 0x27bc4d1827700da 0x96412e8129022e)) (q (w 0x3ac3d6824714ce 0xe2c1818a5b0bae 0x129c74f42a3811a 0x18c431a87610ca2) (w 0x20345448cbb1396 0x2a2226cc5550aea 0x13643cfc80d165e 0x1b6438744d98062))) (q (q (w 0x261415184d88ffb 0x11fa151c08d14ce 0x19a43b686070fba 0xbac5188ad51912) (w 0x270c247804d0ba2 0x177420887ab0a1a 0x174457744118aaa 0x286c5768b5d1256)) (q (w 0x9dc48389a30822 0x4447028857023a 0x299c07580310546 0xc0c52d808d048e) (w 0x20343878a8884ef 0x23443218d3a8547 0x24c35f8cdf1e1a 0x14ec2e882a313de)))) (q (q (q (w 0x8dc0d08a5b12ce 0x112c64d819f040a 0xd4702857d0c2a 0x1842aa85dd0afe) (w 0x1eb4533830304ee 0x148c69542a3811a 0x15546f385ab0c0e 0x14a439d44118f4e)) (q (w 0x15fc3448c9b0a3e 0x1366533855504ee 0x23440687db1511 0x9dc2aa857f0d12) (w 0x13642d2876114ce 0x23226cca670aaa 0x147439d470f901a 0x18ac69584d90a4a))) (q (q (w 0x326c344870f1512 0x9dc2aa857f0afa 0x14a42d344d994ce 0x1b46da46898a4a) (w 0x2342b9879e8e1f 0x11fa2b9ca6709b2 0x1823cfc08d0dfa 0x32ec54448578456)) (q (w 0x1da40468915901a 0x15ce2b9879f0d16 0x11fa3cfc63108fd 0x261410b89a30c6a) (w 0x1a1c6bc808d0546 0x270e13b8a670ae6 0x21ec38786d913dd 0x2452574c6b71266)))))) (q (q (q (q (q (w 0x16ba48ac08d0ec2 0x1c8c3a0851f0a3a 0x2f9c6e286510596 0x2814544825d0c56) (w 0x1eb478f8061101a 0xc0c52d85d70aaa 0x1adc04682a3130a 0x15cc3438d790d0a)) (q (w 0x1a1648a827714ce 0x268c03680f9137d 0x1b6431a877b13de 0x175c4068a89035e) (w 0x1e1c3428ae90d6e 0xe2c1818a5b048e 0x35e404682a3130a 0x9dc53385730d0e))) (q (q (w 0x1b0453b879f1386 0x9dc2b986871af2 0x27ba2b9ca67011a 0x96c50d8a051b1a) (w 0x4cc0b6817504c2 0x1c3c0d7416d8f0e 0x35ac423877b10f2 0x9dc123806d0312)) (q (w 0x1ae43c381330716 0x15cc0b689bb041a 0x2341818a5b0bae 0x350a0d7c2a3130a) (w 0xcbc7ba427782de 0x3aa41f383ed1462 0x229c4b382771436 0x35ac49989a300d2)))) (q (q (q (w 0x28143bd8f1f111e 0x6bc4f7825904b6 0x1ae40b689bb041a 0xc0c52d85d70f0e) (w 0x23415189850716 0x11fa0b6c5730266 0x2d4c07387750f92 0x1b1c7c886b1120e)) (q (w 0x2342aa825b04aa 0x15cc2ce859f14ce 0x5b453b868109b2 0x1b045e98de0835f) (w 0x371c358432f8d02 0x26ec10686c10312 0x1afc036832f02ea 0x29dc34081af13de))) (q (q (w 0x4cc2cf859d02da 0x175c1c584d90ae6 0xc0c52d82a3130a 0x320b6c08d048e) (w 0x26fa0d7c6330c5a 0x1d02151c06d0bae 0x423f430389fa 0x236046816d14de)) (q (w 0x39606f80e503b1 0x5b607c83e306ad 0x37920e2c60d0389 0xf5c133432f8ab2) (w 0x122c03b84cc86af 0x145c463438b8a8a 0x25a403d890689b3 0x15ce4c6837c8a2f))))) (q (q (q (q (w 0x1ee2229c4f308a5 0x174c69f459d8bc6 0x178e19882b08b3f 0x16cc52d8d03150d) (w 0x2eaa342c5c70b92 0x23452d86e11dba 0x16ec655468794ce 0x339a343ca670d0e)) (q (w 0x1504328445d88ba 0x15ec26586070a7a 0x241c24485a708b6 0x299c2aa8e0515f2) (w 0x155422e8517130a 0x16f44c28a5b14de 0x1a1c54385d50ba2 0x145e34285b114ce))) (q (q (w 0x15f2342c62d0af9 0x1112343c559022e 0x12923cfc03101c2 0x1b643a247b98e0e) (w 0x170c41748c78dfe 0x137c274863e905f 0x2a4c240800c922b 0x26360008a028903)) (q (w 0x273208cc1190339 0x3b0c4fd49c380da 0x24096498d931a 0x2a4e401898c93df) (w 0x2ba633d8bad19bd 0x19343be85b31cc5 0x2e6e3308d9a96a7 0x2bc25d5cc150861)))) (q (q (q (w 0x31bc5004bad8bbe 0x2f9611487c097a7 0x2f4c5028a931401 0x300c60e8ac69527) (w 0x10343e587f6958f 0x1b5c2a08e1a97a7 0xa7412389fc9807 0x318a605cc030616)) (q (w 0xd3c0744c158d82 0x16a4307877481d3 0x1dd260ec0df01c2 0x15fc305841101ce) (w 0x1e9c2aa8c1d0afa 0x1e9c4e340e78d02 0x271e37f83b68823 0x2c0734c1d9a56))) (q (q (w 0x380477c849481cf 0x5d43d585ae9873 0x19402f88189933 0x1a6612d86989937) (w 0x1784655c7ab1c49 0x33845ec849299cf 0x340e3d288ac99df 0x148428e8ab5153d)) (q (w 0x176c2aa85a4953f 0x1c041db4d198f3a 0x34de6b18dfa9a5b 0x169a41ac7a31069) (w 0x21471b4d3b8902 0x350626f8efe9a7f 0x2d926a1c3351ee9 0x307a5b2c71f0cba))))))) (q (q (q (w 0x1b042084c1f889a 0x353e3f987408823 0x22c62c289f91161 0x35344fcc7a31159) (w 0x357e2488e909a9b 0x1eac1a6816f071d 0x1f4242867082df 0x33f60908cfc8ce3)) (q (w 0x1112549c7ad1525 0x346475e88bd01be 0x2a4c4038a00917b 0x27be00789ee9a33) (w 0x12ca6b1c21f1d95 0x342229c4b508a6 0x77c19040b38166 0x77e2338d7881a3))) (q (q (w 0x2f1a190cb371695 0x20ac08384b39752 0x2ea647b8b031202 0x165e2cb859b0ffd) (w 0x3db22cdcf2f0af9 0x3f467d4d65845a 0x58e0b18ad499f7 0x3a7c2d584c11c31)) (q (w 0x1e165aa87848983 0x2d564bd80f91331 0x359e24985231ba5 0x15ac2b484f70875) (w 0x1ea4245899c89ef 0xad7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,66527433515093),(2,16979255381),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9371815253445391384600),(11,92362802389045),(13,84628054252200188107210757),(16,6896467450618365889233619794960466),(17,140200685854873),(18,761165517469425716),(30,465525886129805328843568571209341848330244),(31,16980574400),(32,1148544913472233631),(34,1139527816666407069),(39,102763306875727848229453844),(46,2089320948503085722373036492136455),(48,17047683264),(55,9297875169613139968124),(56,178283314408939000453610389508),(57,7969714099905612619911),(69,8560248631284561289361),(70,139649050722388),(74,232759326963731770060076130335),(82,130302598054029),(83,1067447680156934276),(87,136905708183753),(88,17281748995341499459411999600389816328),(89,62870636594538024132509831),(90,1785000614852978234564148115701768),(93,9371765728147973546037),(94,9408843892471847182400),(97,8707908162164105093333),(98,20106967032958327989299375140134764566),(99,693273021577830176429269262353),(101,299612924825390811113144623135),(104,544751954487231792268566470796),(108,9408843898519966613556),(110,74357498236005666696560806),(114,720662262176702604),(115,8523382169133892935827),(116,7748474768760792842387),(121,262463237855265752723526688774),(123,14942159953224739758086),(129,9150485859658302169097),(130,905329640121639048),(133,14905446628856175190060),(134,314463369556566863255616004127),(137,864770297587572761),(140,65287897924442826694787205),(146,17114652838),(151,954848893111279751),(154,693273021504043187489376247827),(166,93093375918707528813658137),(168,767558490878600102642631122951),(169,1148544913740734662),(171,212945636025492529259076435972),(172,9150301217023463555192),(175,574473699433001609407595872390),(177,7969961819875954598024),(178,1148518521837527190),(181,139646433157185),(182,93091900048575592447320089),(183,118209782268051),(184,8375646055617254277252),(188,7895918115861831000198),(189,7896021713497137275014),(191,76167972019532010070442038),(192,51081027056884454653599809),(215,995412629462950021),(219,9335052420825128099997),(221,9224371956933029240979),(226,995397782834733202),(230,1135026966690889852),(238,77075773310452154306338839),(239,990910129816895621),(240,4462669912998029629435390536597644),(244,693275137234939515924220420116),(249,8376890210369236453171560085528607),(250,15620214017936376680060815445055422484),(251,9335174025162765574357),(252,8560329682331811217561),(256,7416406362082459566212),(264,1076487319165960318),(270,693273020766173429488393814033),(273,71334962280997065810395300),(277,106115691372716),(280,9335047913926496157736),(287,15089819494550180372486),(288,1148545463831945391),(289,93393799624234754296659988),(290,574474001627545014367587459225),(294,762659318920820336917485920260),(295,138548666638360),(299,136903493230745),(307,2150098843603716459575852614696964),(308,732891939128536610253557800968),(311,2150190453584585897409895756611588),(314,1144053407868239900),(315,9371914363979785339006),(316,32702415028987521927355516847590023453765615820804),(331,17281748995341499459411999600389832712),(333,89466598329254853243879432),(336,1148538315932745878),(337,20106967047813607353775170580394483732),(340,262470492295739760873408970758),(341,9076667379610174193814),(346,255041944922882352690147565590),(349,15237542093418975084594),(351,93089354384378223936118804),(352,307041168638452088749129244700),(353,1806001728584532012),(356,8781695134059420057773),(357,12483674284),(360,1148555358832697527),(361,16711753881),(364,106115154305177),(369,140204511649982),(370,102763306875727848229453892),(371,106115154444460),(372,886458763716739079472035536943),(373,2454463747326441700742940275744788),(374,160630559239934251580816217814850313961494),(376,108202919607636518030991401),(378,136903493492905),(379,129757942767783),(380,628947895647185040374613917846),(381,9408965512751396298927),(385,1071986467445186736),(387,136903493329049),(390,14905446628855839596585),(391,14610298719827592028177),(393,1044962122311065775),(394,139101711401124),(397,84628017358724685340286996),(400,9408965499556988379308),(402,139105067139268),(404,14647012062339038109700),(406,1062977069368320145),(407,972894630655205523),(413,9372022476213258363054),(417,76169742915970285777748092),(426,31133049917339089525612569),(427,170158797070203461017491916287379673071620),(428,762608847411554062319732760617),(432,136905774579798),(442,9150409306713055330424),(444,11437260579666835849238),(448,819741999438700567),(449,128108607766600),(450,77078097847982594039636135),(452,104465886920854),(453,8560329692229227651207),(456,1107989974220185750),(458,139654687866934),(464,819738703185846329),(470,609138438975003871658447847592),(475,15839584452),(478,9150287705672744869909),(479,1108012517094449353),(480,136354877857879),(481,9371648634557662142485),(482,65289669028073076425818245),(483,1148557006153687193),(484,299617156619161780678117629977),(485,124826092160020613624643610),(486,1062977069368320165),(498,9408956492908697215096),(520,15503909071),(521,2535593389368047305812987735097364),(522,1062972121566273712),(523,9076694401208206639236),(524,140200551833772),(526,140201625485471),(527,136353669652505),(530,6288161064909165505712281920725017),(531,1144041864137384101),(532,9408974452871380934695),(535,16711999657),(539,869299193499558033),(541,2804229396311381688324),(542,262474421489161483201370275844),(543,32039670540121858879045636),(544,107764287611028),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(552,140201625657503),(553,6653432566578523140752670048976900),(556,900803496478711895),(558,7969952822025367265413),(564,1116962534630023253),(570,257522661258232982507327135769),(572,62645041573335752944782996772183531545),(573,9408947490659057017015),(574,12027664488512367419398),(575,139654889193593),(576,981902929958609095),(585,963883583378350214),(586,1035941177416278150),(587,1035945575462789254),(588,1035945575865442438),(590,9371648620261259255829),(592,76473118397796776538341508),(594,1062977069167222960),(595,6641530511650326749316),(598,2352974934330993490893130210418708),(599,160630392782161486840649955701680819585031),(601,56498437090245537931358860731899682836),(603,126456051982423),(608,609136927743874817037295599753),(610,1906764406487333341657515841339414),(620,262474119442187531080121769990),(622,15053020595190753755202),(624,112709740839044),(626,110512261349521),(627,113809252466820),(629,14647106643980540108804),(630,120406322233476),(631,140203638923455),(635,56494542798276087805665015453133619204),(646,999917329071923353),(648,990909030104375449),(649,76169447894168094276288566),(650,262472003526792244403747471364),(651,17046683737),(653,136903425761364),(662,1144045712428351662),(663,123615875086324775648419849),(668,1148524020132798487),(689,15168020649),(691,12544200349672429617172),(693,8560329705973458854023),(694,19275672131039408277628379748389519372),(695,1148524019664027807),(697,3456787027693437771643881289019594200097996822),(699,74357498236005666696650924),(700,1022569908321486752808014635049),(704,1022438075987951764),(708,13154754729),(710,12617996333166656798742),(712,12618126937555850543126),(713,1906764406486890619787100750528532),(715,77078245444445487419154622),(717,66498779337617298539855896),(718,1121531562716487833),(719,84627500849882925092773910),(723,999917878962077846),(726,7969952822025367494789),(731,9371981909726180876393),(736,693273020434118525363209576453),(743,1117002664724045849),(753,1044941227764793508),(760,16980189377),(764,869299193499590809),(765,140200686117036),(766,12986917703841495646235),(767,103366404595866019574505497),(770,1270082716897075218),(772,76170296588540364503351444),(791,255042247670922653255986462727),(795,62645041573335752944782998421450973209),(798,138553297895580),(800,3088737),(803,14610393321811133169730),(808,1144034165945630846),(810,5679292592765584805315171336822809),(815,9150589481488032718968),(817,15089733919008555704326),(818,122609909473438),(819,139652943757470),(821,1071984270166769830),(823,106115691282591),(824,7859249837935705792647),(831,9076843046387410395302),(834,8080646798916378140820),(835,990910679572979859),(836,1076479072627450006),(843,8376895164849698054275101964558358),(844,1017930627264356485),(845,71335183551842962258600072),(850,106115154288793),(855,99517144965267),(857,1148544912331448513),(865,9408654724793481027741),(868,76473819464163364680687788),(871,767558491468895913001538101270),(872,139102986444960),(883,139104932757704),(885,76169447754543311553478708),(886,16980435108),(887,99135754527523827859398673),(888,7969952812676565639318),(889,972894627433259077),(890,693273021504119760228584726550),(891,1040432130780553366),(893,200118431744044),(901,1017926228882333860),(903,6003850765341599136528846695989273),(904,8043730788922128744582),(906,2454429081983027260147209089753119),(907,1648386740299874350),(914,9408884439714182652111),(915,71334740861516989099909265),(916,1144045712428294318),(921,1148553160547639473),(927,9408902454662783434928),(935,1116958686137999445),(943,102763306875727848363696148),(955,103367511405016791560675359),(962,1144050659156238455),(973,507587455961990950708201242668),(975,896314743211597958),(984,1491011),(988,1044947826982125741),(991,972894630990749843),(992,12953321631),(993,130869429986006400537894943),(1003,17281748958198159534392938140816015377),(1004,76473265944738765915865238),(1008,9371981927318366920809),(1021,140203706269886),(1022,1139529467276304553),(1028,138551351042169),(1033,93090424327067394069930009),(1034,1751936540138848260),(1035,1769950938648330244),(1036,1787965337157812228),(1037,124825944586065824656539686),(1038,1751958533056086060),(1039,1823994134176776196),(1040,1842008532686258180),(1041,9224412492627606724791),(1042,126034796591680911625715732),(1043,2089320948503085798942478038278166),(1044,3514653),(1045,3547445),(1046,124825944559043676800860182),(1047,812120101642940573180854870041),(1050,9408979025751449460929),(1051,574470677118448066485179187353),(1052,3481873),(1053,3547409),(1054,1148539963052384409),(1055,16711876809),(1060,3514649),(1061,3547417),(1065,3416349),(1067,1144050657613242540),(1068,3547421),(1069,1148538315798208669),(1070,8560262142083443753095),(1071,12953510048),(1072,106115355680928),(1074,12953313425),(1075,140202632208556),(1076,9408947485157673500831),(1077,311992928795602618697113722910),(1078,106115154313361),(1079,140204712845471),(1080,103367511432040588549742614),(1081,84629271876933286239608852),(1083,735372957178896372704135806996),(1084,3481897),(1085,3547433),(1086,1769972931565568044),(1087,140202632143007),(1088,1783483730447679532),(1089,1148553160883183793),(1090,1819512527466643500),(1091,1144051204818452552),(1094,14942340130748496445506),(1095,20106967047813607907163977044795269142),(1097,2531609),(1098,3449141),(1101,16980345006),(1102,62870636653085369849487502),(1104,3449143),(1107,3547447),(1108,1900382778440220122319243805644870331383765364067153362948),(1109,139104999653550),(1110,1148553159809441964),(1111,140204713099457),(1112,98964167385140),(1113,136902083592256),(1115,64381978300462753186365464),(1116,9150346253019401756792),(1118,9187478466036428349572),(1119,1785067471473744751977227037753366),(1120,12953534641),(1123,114362968047785),(1124,139104864944248),(1126,1866199586675493380595453123526664),(1127,3449161),(1128,3481929),(1129,3514697),(1130,900800198816596040),(1131,14610298737421724516418),(1132,17114341536),(1133,623987674226953477861527462021),(1135,93696104730989123407880230),(1136,3449173),(1137,2555893127108827505275501581492254),(1138,3514709),(1140,12654889823513166348320),(1143,2089306092920198452038083394478102),(1145,954843394345042004),(1149,119860794826885),(1150,3514721),(1151,864771401797632064),(1153,9150337241971252297848),(1154,1134987379439861884),(1155,1143994578694602878),(1156,963850593599782998),(1157,819735405523927094),(1158,16712122537),(1160,3481959),(1161,93393873249063318258499606),(1162,138553297854620),(1165,1035908187637710950),(1166,693273020434019439573867872264),(1167,684627416702812184),(1168,3467926510924654673666570325428976252306505748),(1169,314463369556620906451144327199),(1170,9150404802561591402519),(1171,569517707998579924663146971289),(1174,900803498021822473),(1178,693273021577830168732083888135),(1179,3434472669205577010997255577311419462680887300),(1180,972894631460675720),(1181,1117012568181407864),(1183,3416445),(1184,9150409303414520447096),(1185,3383679),(1186,1062973771169046661),(1189,103366958029716727928602697),(1191,86871888756769),(1192,11274756136),(1193,995412079304810628),(1196,1148545462221480112),(1197,1139538263033618577),(1204,117111478493331),(1205,7121258456904314945672),(1206,1117002666804453463),(1207,819738703185780789),(1209,129757943029936),(1210,8560329705973257527462),(1215,140200551743647),(1220,140200685854865),(1221,8560307180278673342613),(1222,136901278269492),(1225,19275672138468560297786463791599501332),(1230,74357498236005667501957255),(1234,11437274089914821238809),(1235,9297920205609078169724),(1236,9113736524087724253348),(1242,140202632265839),(1246,99517480640660),(1247,20106967047813607907177487843408904200),(1248,9408965514402811355295),(1249,25692367197721195295514649),(1250,968374537145360519),(1251,15503827140),(1252,118211795869897),(1253,16980336853),(1254,3136252768093556908040),(1255,84628054247701536751951879),(1256,84628017489329076144701465),(1257,309510702520530126856106721300),(1258,130855843791021),(1261,1148544912062988454),(1262,84628054252205135909535761),(1266,1035937876733272169),(1267,8191250673024489439367),(1268,136900472479784),(1271,810733705035423879),(1272,9408956501705730130040),(1274,15237537560129110990870),(1275,12148088980),(1276,1148539965200146604),(1278,13758963876),(1279,9076667379610442629270),(1284,77078171553884201188122744),(1285,1148553159809269919),(1290,140204712665279),(1294,7563957791726800871560),(1295,84628054252205135909519377),(1301,56498437090246746967971531993240739860),(1306,1148547662855143593),(1307,67),(1308,3813588059840100953665745196412329075820142596),(1309,990909029500231833),(1310,12618117933655130808342),(1311,990910129817165977),(1312,1148544911324610729),(1314,1116972980930379896),(1316,92362802372633),(1317,84627943571747291191779350),(1318,140203236270257),(1328,7822288786995836600404),(1336,11437373169657520111635),(1341,1126006022466846874),(1343,9076784491345179041942),(1344,1112493574115811485),(1345,70125630574459423940616337),(1349,12618036868861838114889),(1350,12618036865563303231567),(1351,138555109138552),(1352,2393557092255555536847344857432084),(1353,16711581748),(1354,1906764406486890619787100750528520),(1355,3210048751587784073224),(1356,1540278906014392345),(1357,89464975227449398050234376),(1358,11363577188362450542617),(1359,9408839395470833492175),(1360,3383639),(1361,103669226351082535891025928),(1362,2089320948503085798949074168365064),(1363,59489240650537402473281076778280206358),(1364,3383607),(1365,2547993),(1366,19607897943394122334570776875350802452),(1367,2393542236369772647757286555721750),(1368,28318010464897041616727438137182326103083518574596),(1369,1121512868871053481),(1370,140203706269907),(1371,16980590812),(1372,74960817064825511073480744),(1373,309511609325692409056575504413),(1374,157905641483476941663405030148112050716677),(1375,1022566885453503855081363529753),(1376,9335115471769868869780),(1377,93694961032856553415680031),(1378,140204713017564),(1379,157906306158334445960094008782174246084628),(1380,9408839395470833500310),(1381,762606125262424593148619759641),(1382,20771540409080592683393609288581824532),(1383,136352327770232),(1384,139104798736604),(1385,106115355779241),(1386,7969862721992052097160),(1387,8006751685094735937600),(1388,1121515614495211592),(1389,977365239832674376),(1390,977347095474798616),(1391,17114833116),(1392,8117540287063797440665),(1393,287233222348656069942127542292),(1394,2531613),(1395,17282053251296826214083571497975488534),(1396,17281870719514216153118687201021132817),(1397,1134988478279761972),(1398,11363739315200122454036),(1399,13872496536165005320245),(1400,136903694819497),(1401,64987179143083960426365063),(1402,623997346740324037168890609694),(1403,9408965512753074151583),(1404,968391028141875336),(1405,93998262371893238496002068),(1406,139104864895041),(1407,1004424227167240348),(1408,74357424277872794607698088),(1409,3416405),(1410,164716274055689075975598083999846201761812),(1411,139654889177153),(1412,139102583783488),(1413,1062973770363863209),(1414,19275672069133640936976286897315938316),(1415,11363487112520941248532),(1416,106114214781081),(1417,2793757),(1418,76473708648580486564225144),(1419,136902687924377),(1420,17114833132),(1421,8191327264457543041159),(1422,138555176591425),(1423,16577372308),(1424,981897982156275784),(1425,17114800360),(1426,7969952819276588228756),(1427,12953395360),(1428,38387674831768577091616788),(1429,1108016912255041711),(1430,9150274193224595308596),(1431,2072796),(1432,16980476083),(1433,1044934631164813448),(1434,262470492037476332793191841836),(1435,140203773083820),(1436,1022566885453503851782761398294),(1437,16711876791),(1438,12147990675),(1439,14295670931),(1440,12953567401),(1441,968384434159108228),(1442,1148524019664019609),(1443,345762444845550384554651485931335982948374),(1444,3088693),(1445,9408965508355497320620),(1446,74356280566225577106915463),(1447,1071986468653228208),(1448,1062963875161890992),(1449,38388006873161903863152660),(1450,7895909108658213396501),(1451,16711868629),(1452,7969961829224420925593),(1453,113643491687314119574593577),(1454,3416373),(1455,16980222109),(1456,84931318742799567664070676),(1457,113945612209534162084208678),(1458,140204712845519),(1459,977365239832690760),(1460,855784546259771542),(1461,117110136520837),(1462,140204444549336),(1463,1785062519713513823478733091405844),(1464,1044941227764777096),(1465,140204712976577),(1466,20106967047813607907204522637326073878),(1467,3383655),(1468,139104194724048),(1469,7969961814377993674887),(1470,1130522268155822230),(1471,136347965653079),(1472,17114800344),(1473,136904768676053),(1474,8560194568845431963801),(1475,8560158544446727987336),(1476,106115624149152),(1477,11437445230550093045801),(1478,7969862734086948462728),(1479,968374537145335958),(1480,12282405012),(1481,12618117933655130685462),(1482,1062966623538061476),(1483,106114684526745),(1484,972894631594893460),(1485,9408947481310657765533),(1486,127558517137613),(1487,1139529467276443853),(1488,116561118470228),(1489,767561212105392368128467787817),(1490,1044959372659728548),(1491,9076816018191502762162),(1492,874020729831257094255163121693),(1493,106115624263859),(1494,136903627710633),(1495,106691540900119108827791368),(1496,8486479664990051819654),(1497,12282405037),(1498,93091568025198314727579684),(1499,12953444519),(1500,9187523501482879549592),(1501,20106967047813607907177487843408920596),(1502,12148162733),(1503,3514711),(1504,1076480171736342663),(1505,232759024658426834214059188244),(1506,933434598162037657476048125972),(1507,12544182333624451244061),(1508,1044959371854258309),(1509,139101174407328),(1510,105565331103798),(1511,127558517104836),(1512,693273020434010430175254290440),(1513,9408947493956786593967),(1514,959382182840967316),(1515,16712007863),(1516,17114652807),(1517,7140022242270630685939071413985312),(1518,140204578291884),(1519,92367097372725),(1520,232759326963731764562383650841),(1521,1071984268556165296),(1522,12953313437),(1523,16980123825),(1524,1139547058119573576),(1525,139650191564854),(1526,157905641523987286371008187405892394885128),(1527,124825428261900238379884582),(1528,1044952223686230149),(1529,139649252040744),(1530,31060032055518113687527301553520585352446738636820),(1531,9076816018191838306482),(1532,32947139699609123953328172),(1533,968374535534575763),(1534,12282405028),(1535,106114683756577),(1536,11363577185613537116185),(1537,13758963888),(1538,999917878962077875),(1539,1139528367697477686),(1540,139103792021668),(1541,89468074721833483308965926),(1542,864791196093325337),(1543,93090424309049696622772249),(1544,314463369482712331315556114457),(1545,130870610820823696716103700),(1546,130857387532464),(1547,869295345141801113),(1548,2576083914037667158376979762454536),(1549,105563585519641),(1550,1040451374985887949),(1551,102762974708232082422341705),(1552,12544330952412154273812),(1553,6896643234174050055767373369720852),(1554,17281748935912820717348933904443293704),(1555,9076798003793396162710),(1556,19275672138467955724196192034754838548),(1557,19275672138467955724088101795205906440),(1558,693301737034178025466791927816),(1559,15053020596840490975298),(1560,139102516584605),(1561,1126004372998119578),(1562,124827752556162073682960457),(1563,1540300897388240966),(1564,5172623584951930333818784113606856),(1565,1044959372659425413),(1566,103367511405016790554009622),(1567,9408965508355497320607),(1568,9187496469987362930820),(1569,990910679572783237),(1570,12148162693),(1571,69521167687169556727668870),(1572,959367336615452819),(1573,9408947493956987871391),(1574,77078097870479701925355686),(1575,139104999547045),(1576,1121531562716373145),(1577,1044948926493753519),(1578,720660063086346249),(1579,1130507972356915350),(1580,99517748904069),(1581,14647097636781151133702),(1582,972895731307806868),(1583,77078097771412606093090966),(1584,2576083923407838528698169916964895),(1585,130857454641328),(1586,89765988985562362099695624),(1587,2040054),(1588,2039991),(1589,102762974726248130400124947),(1590,930967483902603384839660306473),(1591,2089209),(1592,1121476580557750398),(1593,102763306749625409193877524),(1594,16711852185),(1595,2040039),(1596,136904701427878),(1597,84931392511760914035556374),(1598,972895730301067411),(1599,9150553435095270719608),(1600,2393611563733162676467502080507924),(1601,12953428128),(1602,762606125114837128110189740037),(1603,58487938588846607917970766699096489988),(1604,1107994922022486151),(1605,9150409318807683252344),(1606,108203214814089044510162982),(1607,631418941461494533986939224198),(1608,1866199586675050582155596822380552),(1609,7969808689242353901701),(1610,2040024),(1611,1035942826683719814),(1612,8191322758108935544991),(1613,14647043593583743614985),(1614,1121476580557750326),(1615,16711999704),(1616,972894623742074901),(1617,16980222149),(1618,16845807764),(1619,124807321936022),(1620,968378385771577497),(1621,8191327264458147291289),(1622,14942245541958624911366),(1623,93696104730988573517619222),(1624,84627943571747291124670486),(1625,1148524020133937318),(1626,12147826821),(1627,8523251546600475107475),(1628,9408965501757622247605),(1629,2072826),(1630,140204444295321),(1631,136347764326487),(1632,117110136447123),(1633,124825944730198607066185750),(1634,1139516820744831124),(1635,56497220306621171344277607955120693330),(1636,9076843046387410083975),(1637,7969952822025031950489),(1638,15235195044),(1639,1148548762098712766),(1640,99139185693987379016704008),(1641,124809201172684),(1642,693273020434127532562397208593),(1643,968391031027835033),(1644,9150620954448621805607),(1645,1062963874087960751),(1646,127008023036070),(1647,812120101089506725772176728081),(1648,17114652870),(1649,130855844028592),(1650,1148524020133937302),(1651,8191322758109136871577),(1652,9150233644879728287753),(1653,1148524020133961878),(1654,71939277558301698171330705),(1655,1148544912935469256),(1656,1117002664724062233),(1657,9150404799263056273449),(1658,9076770979996407218326),(1659,1148524020133961863),(1660,74357424264358147099312296),(1661,14499438108649850052614),(1662,7969952822022145908869),(1663,8560307184677793996933),(1664,14905446626656480772125),(1665,1148539963723669676),(1666,1116992766971650089),(1667,1116991674909917241),(1668,1116976274297233449),(1669,1148553159809417388),(1670,127007888842916),(1671,9297978755151536250903),(1672,138004548583588),(1673,1143983580826493013),(1674,99517748977817),(1675,9335169515514951745656),(1676,12080635956),(1677,74961259836229473207877752),(1678,20106967047813607907177496640575815688),(1679,139104999874717),(1680,869299739899117598),(1681,9408956476415150063646),(1682,77078171589914098054824056),(1683,77078356169944825700270200),(1684,157906306158329487247986210662206088093716),(1685,119861063303365),(1686,15503753389),(1687,1139529467276370068),(1688,9408812373322977894601),(1689,9408979024651333779576),(1690,995412079304810661),(1691,59489240650537402473407177567846678535),(1692,1040437629076996246),(1693,67103426741923787264565398),(1694,1116998264529788953),(1695,950370032562618505),(1696,139652943683742),(1697,106115624050833),(1698,767558489956262898957153460249),(1699,1139547058656444480),(1700,9150553421901131186296),(1701,1107986124788383891),(1702,1148557008100319425),(1703,9408902449713437466800),(1704,1148524019664019613),(1705,32038895664264827462058000),(1706,1040453574143418569),(1707,9076798001594171465878),(1708,1139531116745236676),(1709,140202632290487),(1710,16577372324),(1711,8523368657784918950023),(1712,2353014557480190524965911041089556),(1713,84628054328774575912042513),(1714,5030567484122618051880131759358100),(1715,631424986976031819071848169606),(1717,20106967047813607907177487843408920584),(1718,1148557007630295199),(1719,9298163434072474353694),(1721,1148545463832150192),(1722,140203236507838),(1723,1148544913740849353),(1724,990910129817288852),(1725,812120101089506725772310945817),(1726,99135754527527126730063880),(1727,108312969494662),(1728,693273021061321334668216442900),(1729,1148555359436914878),(1730,1040449725718405270),(1731,76170185763930494244798588),(1734,2454463747024210200803287043874838),(1735,16913006713),(1736,1144020420103487504),(1737,767558489734897463723427094553),(1738,76170370389032406965518484),(1739,12953452607),(1740,106115624181920),(1741,9408947485158948462749),(1742,905329639316308121),(1743,106115154444463),(1744,106115154444447),(1746,7969961829224622252167),(1748,9076798001594171441302),(1749,9335169515514481582200),(1750,129660762420795607546511374),(1752,1148548761762930847),(1753,117110270763165),(1756,106115624067217),(1760,12987449131896866013216),(1761,1117012568382709880),(1762,2072763),(1768,1785005566613209172068741805162504),(1771,106114684526737),(1773,103366958029716727928627222),(1774,108202698242201285109932073),(1775,959376134184804486),(1780,8117490718327281189009),(1781,1148555360443285679),(1782,140204712829133),(1783,1148555360443162783),(1785,7895918079571503816727),(1786,102763306749625409193877529),(1787,136352864346137),(1788,93695551342177711003418671),(1790,28317776302989068642133190450579977017154502541316),(1791,1765480330611507246),(1792,1148538315999994054),(1793,8560113501852780404871),(1795,1076486768202145926),(1796,16711868569),(1797,16711852233),(1799,1035950524204638342),(1800,7969898762884168753285),(1802,140200686051488),(1805,127557309145264),(1808,8560239617486827618436),(1813,140204712665271),(1814,16980345005),(1815,131404995559591),(1816,103366958029716727928528918),(1818,16711876823),(1820,136905708208329),(1822,4990042280206309504225034221305990),(1823,7969714103204348756103),(1824,102763085514801162939441172),(1825,2089213),(1826,11275280424),(1827,140204712829085),(1828,16980582620),(1829,103367622112502831582208031),(1830,972865490711117959),(1832,135805256892580),(1834,990912328840544404),(1835,12148121748),(1836,2072823),(1837,127558516908205),(1839,19608465930102068645621777045601361942),(1840,2393611563733015098010211117670422),(1842,16711868617),(1843,1148557009912316094),(1844,1035925232349929606),(1845,124523196739434889154707464),(1846,103366958002694580072947734),(1848,1126035162276708530),(1850,108314043252870),(1854,1531270607113789465),(1857,140202632265903),(1858,8117540287063193264261),(1860,9408884439714182586569),(1861,140204511650014),(1862,762606126184779812882075762717),(1865,7969898751338826875015),(1866,106114214764697),(1868,140201625632927),(1869,83571340443672),(1871,9076770979996205965462),(1873,140204444418249),(1874,5152341173232510891605297156309142),(1876,93696104730988573517668377),(1878,972894631594926228),(1879,9408879927867479834831),(1880,140202632405182),(1881,8560262140434176311432),(1882,9076798002144061571207),(1883,8191327264457945718919),(1885,16712007895),(1888,136904768684247),(1889,2040023),(1890,9076770979996205637767),(1891,16980287645),(1892,136904768561305),(1894,1148524020133838998),(1895,8560081976655523029127),(1896,1139528917520589001),(1897,1139528917520195737),(1898,8560262141533687939208),(1899,8560158537849188327559),(1901,990909030104375444),(1903,70126220906298579530875015),(1904,1130525566757953671),(1905,93091568025198314727579668),(1906,1062977069368484009),(1907,1139538263033782441),(1908,990910679572709523),(1910,972894630990479507),(1912,140201759989950),(1914,139652339318879),(1916,9076798003793396162695),(1918,16712122569),(1921,100617461989524),(1922,139654889177209),(1923,2072669),(1924,140203236450505),(1925,136353804632183),(1926,999917878961578119),(1927,12550840489),(1931,8707908162161353261224),(1933,11437508280944943357974),(1934,1004424227301474462),(1935,113643491687322916674248729),(1936,8154330174825319137437),(1942,16711606441),(1943,977398225181523992),(1944,31133049917339088586006553),(1945,8560113505701406646407),(1946,9150292209824074612856),(1948,12282405033),(1950,869295345141883030),(1952,1044931881915711621),(1953,1144036915731349662),(1954,1135017066924834897),(1955,19948899517284195091136516),(1956,136904767946806),(1959,17114833101),(1961,116010624778388),(1966,17114800297),(1967,1139538264241643693),(1968,106115624067225),(1969,118211795820692),(1974,614082944839078682571887001748),(1975,136905774579814),(1977,262470492037476332790507159556),(1981,999917878961954963),(1983,1139540462325563548),(1984,1044931881915957381),(1986,139653412757623),(1988,968389931113570457),(1989,103367511432038389324652566),(1990,1062977068563013765),(1994,14610298740171107565634),(1997,124807321968794),(1998,11437373172956055117849),(2005,1148555359906750654),(2006,1022566885453503851782761398297),(2008,954875284611965077),(2009,7969952794534355320979),(2011,334876068736615116461166612390952561721492),(2012,2150190453584401461496005454520324),(2015,1035941177416278183),(2016,1035941177416278159),(2017,2150098843603716468584700197396484),(2018,1837514832556367876),(2021,812120101089506725772310945809),(2023,7969952790685863182469),(2024,96768365985928),(2027,693273021577830168731614085127),(2036,139100435759158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a636286811cb5 0xb2c2afc55f174d 0x1ea41df8313039a 0x2f2448283450dfe) (w 0x35a436286810ad6 0x38e0718b90974f 0x1dd41e78cb71721 0xd1434087a901c6)) (q (w 0xa1c72d82ca81c7 0xe3a65bc0e30d02 0x1ea465b834501be 0x35c612e836a9ad3) (w 0x38c65b8d6901ba 0x3761a286810f52 0x9845e4898b18b1 0x1f744a9868a81c7))) (q (q (w 0x1ea42b586fd0d92 0x1a2a4a9c6811ebe 0x38c4a986fd0886 0x254e06e83450d02) (w 0x1aac14580e30889 0xd1434087a90d5a 0x110a65bc71901ba 0x1a3c019898b0ad6)) (q (w 0xd14340825d1ae2 0x32244ba456b81ba 0xd1434087a90516 0x32264008a4492eb) (w 0x241c6b4c90517ae 0x32dc4a980dd12ea 0x38e1a2868101c6 0x155c6958bcf0021)))) (q (q (q (w 0x1541c983cf0eea 0xb2c1a286a90926 0x38c34083131cb6 0x24121e7c71b0f52) (w 0xa2c130808d1912 0x1a3c61d84428927 0x1bf45eb84928d53 0xa2c35487190ac2)) (q (w 0x1a0406e83cf0d62 0x35fc34587a901c6 0xf3c358828b0d52 0x1ea407180dd0d02) (w 0x111413086a8879f 0x1a0435686ab0516 0x124e3d480e301ba 0x1a2c37e8803174d))) (q (q (w 0x1c6422d8d0d011a 0x38c2b08493079e 0x35a410840e38d02 0x138427686c90d56) (w 0x1aa4130825d088a 0x38c2aa877501ba 0xf3e3d48681068a 0x124e3d484911339)) (q (w 0x110c232871b0019 0x84437e8d688d53 0x1a3c345826109c2 0x15ac1658bf70d52) (w 0x1ea435886ab050e 0x124c1e780dd068a 0x15da108c68101c6 0x1a3c232800d17ee))))) (q (q (q (q (w 0x1ea42b5844504c2 0x124c1e780dd068a 0x38c108848d0d02 0x175c52840dd8d82) (w 0x38e6788a6b08b2 0x8aa108c25d0e15 0x144bd42879766 0x34ac34543cf92f2)) (q (w 0x11962a58aba88b3 0x124e531800514d5 0x15fc2bd862d13dd 0x484273456b8aae) (w 0x45c45b45778222 0x1ac622d8d2c8d53 0x31a364c0f917a1 0x34d437640c78746))) (q (q (w 0x1d3a385c6fd076e 0x1eb43c2474f8ef2 0x22de2de896c8f0b 0x16724a9c0551761) (w 0x202c0b5459d8f3a 0x38e0be80e282d7 0xd52354c1230d51 0x4ac5f843558746)) (q (w 0xe2e365838a92db 0xf224bac65d153d 0xe5c5d143c98f2e 0x5463cb8150933b) (w 0x11ea54fc78718d9 0x1a9c1c2447b8f4a 0xd663bf8358870b 0x1bd2353c6bd105d)))) (q (q (q (w 0xed410e45cd8b9a 0x1bd62e38c1e843b 0x31a2e9c5d31ac5 0x1e546c640c78b7e) (w 0x19561cc8654905f 0x3352256c3990959 0x1af43874abb8746 0x34611a80d08e1f)) (q (w 0x31218bc3170fad 0x1dec44740c58f2a 0x7d60a181f48faf 0x34da447c6bd15cd) (w 0x3a7c7db4ae78f2a 0xbb63c982ec9747 0x2b3255ec1091579 0xe645f64acd81f6))) (q (q (w 0x12be09f84ae974f 0x2482563c5b9158d 0x1e4c45449218b72 0x296435c8a749153) (w 0x2ece04781049763 0x2f3e4c181011405 0x2f4619c892106fd 0x178a4e3c457138d)) (q (w 0x90c5764bed84b2 0x296435f89ec8487 0x111c5ac890a97e3 0x1dfc1ad4b59888a) (w 0x2b2a5fbc3390732 0x1a3a565c77f07c6 0x32ea60fc6c508be 0x31b637e8c3b9a22)))))) (q (q (q (q (q (w 0x3ba2644c6dd0b39 0x9b426c4cb7822a 0x17fc2c786270c36 0x2a842b4815106fe) (w 0x21144218b031552 0x50c3cb85b90a96 0x54608083390efa 0x9b42358c7914a5)) (q (w 0x2a841bf85ff04ca 0xce43cb854b1552 0x29c226cc5b90286 0x300427b82991242) (w 0x18c26c889111ba 0x4040a88fd7030e 0x16e42a58a3314aa 0x29643be81430f2e))) (q (q (w 0x45344151800a 0x2da42b182ca8533 0xe361c6834b194e 0x13663e589c70399) (w 0x1a0409282ff0759 0x1aec53a87a10e32 0x46217fc2950d6e 0x2d5c5364119810a)) (q (w 0x158e6348a18875b 0x24a44538b77154d 0x3d8c53245ff9266 0x17fc54f461b8ef2) (w 0x17fe3c386bb04da 0x2a244dc8db11b1d 0x1c34321864d0c9e 0x1d2c3a680c5098a)))) (q (q (q (w 0x1b7c2f18d8e8c4f 0x99413689ed04b2 0x178e3bd8a030c4e 0x280a490c21f12c9) (w 0x2dd2519c77b04b2 0x50c1d3878b0c4e 0x1f5e10b87d68c4f 0x280c52ac6d917d9)) (q (w 0x7c27b4aa78ef6 0x2da64038a8489ef 0x254450c8f391405 0x2dd61dd83a70766) (w 0x21fc6a8832b0d85 0x31e6321864f1372 0x1bae09981430dd5 0x2e1e5a08b870bf5))) (q (q (w 0xbfc069854517e1 0x25945c88235066a 0x16c5c389ed13ba 0x28f4478884b0312) (w 0x2f3c4d08c790dd6 0x16cc075810101f6 0x2a245ba817d0d6e 0x19b461442ff8006)) (q (w 0x1bae2d9854b1522 0x29d435d838d13d9 0x286469087a508f6 0x1bac0998143027a) (w 0x2a245ba8d8f05fe 0x1adc3c4874f16d2 0x259217fca850006 0x884517821f1312))))) (q (q (q (q (w 0x3c1417f820d1372 0x3c1454242ff950a 0x28f65cb8d8e8dd7 0xce41bf8b111a1d) (w 0x2c4650c87890736 0x280c08789a71665 0x2c4635b82651622 0x91c08782431405)) (q (w 0x3b3c7c082b1120a 0x229c4088a2f1622 0x26843108c2111ce 0x1d3c2d9854b147a) (w 0x260c54280030d6e 0x90e50c80eb05fe 0x90c54283311b1d 0x47c08789048487))) (q (q (w 0x3ccc16b8164947b 0xdbc482817f1c06 0xc9c0c781649623 0x7e415c8bb102be) (w 0x2c4400480310066 0x363a019c6b7134e 0xcc0ad834d19ca 0x2a1400185850486)) (q (w 0xce37582ff1306 0x1adc0fc8b851761 0x363c542418f84aa 0x2c441988f4083f3) (w 0x63c0b2815b134e 0x2edc14941658d6e 0x5945d88d9d00a6 0x28d42778a40831f)))) (q (q (q (w 0x1bac0fc818f0662 0x2a1400182ff1306 0x2c0c0108a02831f 0x392c64088eb020e) (w 0x343c4d0864f0c42 0x3db46b282331372 0x7e40b28a19031e 0x152c2b085850066)) (q (w 0xc3c4874f0b66 0x1bac17f8983150a 0xa345e981cc8043 0x1c643d0847b0d66) (w 0x2f640928e891b1e 0x2fc435d8a750d02 0x1adc375802113da 0x31bc010ca850006))) (q (q (w 0x50c1368bd08067 0x28ba0b2c7810f26 0xcc583418f9016 0x90e2b1802083f3) (w 0x260a17fcc770041 0x59452c84ef85a6 0x28d643289648dd7 0x290642189b9018e)) (q (w 0x260c1d18fad1246 0x1af41368a5905a6 0x202c5178c7714ea 0x27b401085b30a96) (w 0x90c0198a890c9a 0x29c427b829e8487 0x2264554887911ca 0x2dbc1ae8891112e))))))) (q (q (q (q (q (q (w 0xce4317826d0f02 0x2db454444f78a96 0x131452c864d0bd6 0x842d9854b111e) (w 0x37e44544a7184da 0x29f452386ea9153 0xfcc55846eb8042 0x29f45c58c6f1512)) (q (w 0x291c12582490672 0x1bd47ca8a8a960f 0x227c4528b03177e 0x52427586eb160e) (w 0x29f40b2898314e2 0xce43178781148e 0x1b54125854b0b66 0x314452c41658042))) (q (q (w 0x394433e869f08e6 0x30bc2b2844b0d1e 0x2c0c4888bbf151a 0x2c1c44f88a3114a) (w 0x5945e780f5047e 0x291c53e82470daa 0x1e043cb82430042 0x5c31789ed04da)) (q (w 0x152c2d98a030672 0x343c112819a82cb 0x268402d8a710266 0xa7c36a898301d6) (w 0x21e4600835d178e 0x227c4518b5d1606 0x1e041b782430042 0xce400b89ed04da)))) (q (q (q (w 0x5942a585b31406 0x28bc1ec810a847f 0xa7a085ca7d0f82 0x2ed444b887918aa) (w 0x268440f82250216 0x291c07581070212 0x14545f7410b8f02 0x224427b844f089a)) (q (w 0x260c0858b6f06ba 0xdfc09981431a1e 0x291c53e823f1716 0x1e043cb836f0486) (w 0x5c31789ed04da 0x152c2d98a030672 0x223c27b410b82ca 0x594085814901ea))) (q (q (w 0x5c12189ed0b66 0x29d2085ca030672 0x42e085814985fe 0x248c59c8a41145d) (w 0xcc544864d1016 0x50c13685b30a96 0x5960a489ed0746 0x896075811b1845)) (q (w 0x13ba11fc0850685 0x2a2217fc02102ca 0xf66405834398de 0x16c25a88651e89) (w 0x28bc0cdc22d0336 0x1a7c3a4822503f2 0x232c46e88ed1222 0x29642398bef1516))))) (q (q (q (q (w 0x152c0998d0f05fe 0x1e5c1b782430b66 0x260c4f6814904da 0x296217fc10b02ca) (w 0xfec1a1419b8336 0x26a20cdc19b1372 0x1b54633806f04c2 0x66c1a18c611372)) (q (w 0x209c23988ef06e2 0x90c2a5856114b2 0x5944c189ed04da 0x23b4468810b0042) (w 0x16cc0a482ff1bb6 0x3234112419b945e 0xb4c52c819b08e6 0x9b43cb82430a96))) (q (q (w 0x840b2898313da 0x24444758b030216 0x52417f8ddb11da 0x32f452c410b8b66) (w 0xe7440588271512 0x27b42d982ff0216 0x840b289830292 0x19340198a888217)) (q (w 0x30a2085c10b0293 0x158a0b2c781075e 0x1fe2085c0210216 0x2a420cdc7cb0cb6) (w 0x42a121c101027a 0x28ba17fc0211e5a 0x128c33d4371964e 0x2c0c55088f7186e)))) (q (q (q (w 0xe7632685b311ba 0x127c25488e9186d 0x16cc2a5839d0aca 0x202c1b8439d8c9a) (w 0xd0e01083430216 0x8b44d08d0f1cc1 0x60451782ff0466 0x260c3c085b314fa)) (q (w 0x19343c783430216 0x63a0c0c0331512 0xe7431089a10466 0x60458b878114b2) (w 0x841a180331512 0x82019c9830216 0x26e20c0c10b0dba 0x82410c8a2f146a))) (q (q (w 0x28ba019c0330436 0x42c4c181f91d2a 0x2592019c0331342 0x131410f826509ca) (w 0x50c1cc81491786 0x17bc17f8a190672 0x5f408081810f76 0x152c2b085850066)) (q (w 0xce08580210b66 0x4120a4c2050871 0xd9a0c0c18300b6 0x5240c0818f81d6) (w 0x17bc7c588f11096 0x15842c2817d0286 0x1e3c7968a190b66 0xcc45918a890c9a)))))) (q (q (q (q (q (w 0x1d9c01286b70f76 0xcc4c6810b121a 0x3b2455941498042 0x26342b081491306) (w 0xcc01286b70042 0x2c7451740258216 0x96010810b004a 0x2ba2019c74b1985)) (q (w 0x1ec52c8bf11e8a 0x2b84482844b0c2a 0x1dcc1a48cfd1996 0x25944dc864f06ce) (w 0x6841028237045a 0x27b40128a65033e 0x2f64544410b8b7a 0xe944138a75100e))) (q (q (w 0x16f41a28a191a1e 0x2baa0a4c9b90c9e 0x12d44658bef04da 0xd9a0c0c5bd08e6) (w 0x29644f689050292 0x94532810b0bce 0x2943484149845a 0x119c1308681006e)) (q (w 0x27dc08582370332 0x52201bc02514ca 0x60453a8037167e 0x3d144dc806b0c9e) (w 0xd4c11b822d12ca 0x179c5f88a5913da 0x27dc0128a650216 0x29646c8f04806f)))) (q (q (q (w 0xc1c5424037806e 0x9453280370217 0x1543658498806f 0x137c27f84cb09a6) (w 0x161422d86090b06 0x299401b81930322 0x1bcc33d4149804a 0x2a8446888f519be)) (q (w 0x1854574418191da 0x15246658ae10896 0x2fc47a281810b1e 0x1e242de814914b2) (w 0x25944dc864f0216 0x8140c98237045a 0x27dc4f6802514ca 0x52605280370266))) (q (q (w 0x60667e87731925 0x1efc7088e4d1209 0x52408541f98bce 0x2bb20a4c02514ca) (w 0xe6c3bd8bb501e6 0x8666708f0481e7 0x98c08b8eed097e 0x1ac46868081120a)) (q (w 0x29d45f8845b0716 0x3c12040c9ed0d76 0x182c1a48e710f42 0x2f246ef8e55120a) (w 0x86e2ab845b0d02 0x26e4544897f1b05 0x26e217fc64f0c9a 0x50c09e8a190dee))))) (q (q (q (q (w 0x3e417f85930266 0x182c30389a1042e 0x98c0188edb0c5a 0x7342ab821b1406) (w 0x1764235848314da 0x20426984cd0b62 0x116c35889c70716 0x1aec53a86b71a1a)) (q (w 0x27b41dd8bf10a8a 0x29b46bb8f048103 0x204532802105ff 0x1a045f887ad1306) (w 0x864f686bb14ea 0x2992040c4871505 0x20453680250116 0x2fc435b85450042))) (q (q (w 0x864f686bb14ea 0x24142ab80311731 0x133c29e848b039a 0x179c4b4823f09a6) (w 0x2064e3845b1a1a 0x196c6258c3f06a1 0x98c73889b90016 0x11ac10d8557152e)) (q (w 0x338438c84d9039a 0x1a0474487a117b2 0xeec4e386b11a1a 0x260c010896500ce) (w 0x29d40128a650102 0x1adc5f889ed0d76 0x1f3c2ab8e708017 0xefc16581cd0696)))) (q (q (q (w 0x1ac434087a90626 0x2c7824021938e 0x1aec53a868105fe 0x3b6a005c9ed17e2) (w 0x1f5c01889a10c5a 0x155c10d8a0304c6 0x28640e685c50286 0x20401089c71306)) (q (w 0x1e245328d0d0d62 0x120c2458a6d004a 0x860058219090e 0x2060b3815d1209) (w 0x48c0d28cc1134d 0x28bc68a81488117 0x29d464f8a851022 0x193c2dd844b154a))) (q (q (w 0x29b40bd832f1372 0x2964040890500de 0x7e4099805b0302 0x48c0cf8e4d034a) (w 0x8fa037c08b13da 0x22e09181a10f7e 0x365404986071e19 0x28fc66b8555005a)) (q (w 0x8dc119803714da 0xb609181a100de 0xb401bcd8f0215 0x269c0d0402d8116) (w 0xb601681231982 0x29b466b84670101 0x48c01b8b8d0292 0xb6037802d0322)))))))) (q (q (q (q (q (q (q (w 0xb42f488111509 0x52411980a4806f 0x2a140918037145e 0xb42ee8a6d0bd2) (w 0x47c0878416805b 0x2f6453a4037868a 0x22e0528d8e80df 0x29940128c8914d9)) (q (w 0x9647e8410b805a 0x43c4d38d8f0662 0x42e0858a8513ee 0x15a42a6854f0551) (w 0x178474941498ace 0xd145c7418182ce 0x7e60158904833f 0x22c10cce091509))) (q (q (w 0xb4532802514da 0x15740fc8f528117 0x29b20fcc5a91e1a 0xb453280250432) (w 0x2a6a10dcd8f0433 0x1acc53a8c030616 0x197433d81cd1e8a 0x16c0fc86430cae)) (q (w 0x188411b82050342 0x29b43d182331342 0x23f4499887b004a 0x1de43c587af1262) (w 0x1f8c28983a50016 0x86c2e4810b13da 0x8640168a650116 0x12247a2867a83f3)))) (q (q (q (w 0x152456485ab0c86 0x8dc1028a3d044a 0x1e8c11989a10c42 0x24ac581802514da) (w 0x1e2c3d7893111fa 0x144c1d2800b0ef2 0x172408589ed0fc6 0xb4532808b0436)) (q (w 0x3d120fcc1f90432 0x19ec0e68531078a 0x190c2d186570cba 0x11ac6028c58844b) (w 0x29647a2806b096a 0x2c4f6802514da 0x172411b89650216 0xb4532808b0436))) (q (q (w 0x30141b3423f8432 0x121c2ff8a748553 0x89411f82a908d6 0x1ebc49888d311fa) (w 0x64450c878b074a 0x4cc0b48081031a 0x27b40128a6d03f2 0x42c0058779040a)) (q (w 0x188410c85c9046e 0xb453282331342 0xd9a0c8c08b0436 0x11ac32185af0ee6) (w 0x234c47e84b50cf6 0x1e2c1d287af1262 0x29647a2851300d6 0x6442f081970326))))) (q (q (q (q (w 0x9453687e30f46 0x2c3bc820513da 0x172411b89650216 0x8cc4d086210432) (w 0x22c10d802d14ca 0x163a016c2191e0a 0x22e3a587470c9a 0x17d40c8c4610421)) (q (w 0x1dac4fc85a9039a 0x35bc228819b0ed2 0x2a243d189b915ea 0x28cc5d28a6483f3) (w 0x38bc2cb42198ef2 0x614297818a8437 0x2c6428480d8844b 0x35f206ccadf1a9a))) (q (q (w 0x30f41be423f88da 0xaa63cb8aa91542 0x33e217fc4630b05 0x13a431c43139656) (w 0xac5d2434389be 0x1cf21a8c76f1c42 0x1c0419643718e02 0xe2e360847a865b)) (q (w 0xe761658bdd1045 0x86a1e2c53b1f95 0x3b342d78cab0eda 0x1eac0b48f8919ca) (w 0x21c7a0421b8812 0x11b609e858c88c7 0x127e54988b11401 0x20344f980d91405)))) (q (q (q (w 0x28145498a011022 0x36624f89fb1a32 0x35ca053c2df014d 0xa4a24fc3310d9a) (w 0x1e8473844a38096 0x1a41058d6a8953 0x12fe2938fc08417 0x29ac16983070dcd)) (q (w 0x10c450a8a6f100e 0x390c536430797ce 0x1366403880d14de 0x2bba272c6ff0d21) (w 0x203453244eb96c6 0xcdc1b244ef8002 0x229c0a1826506fe 0xe9c3c48a551266))) (q (q (w 0x1ebc12c810b1306 0x260c2e28789074e 0x2412085c0010216 0x2fb415c804b1982) (w 0x2b4c08586b712da 0x42e00082591e1e 0x26f427bcb3f1b0d 0x14560008aa68a27)) (q (w 0x9640858bfd1431 0x145628a810b8002 0x29d4142827f0a25 0x145413288bf08e6) (w 0x1714085874d0e96 0xb44c183a70286 0x45c22445278002 0x1b7c10c84630402)))))) (q (q (q (q (q (w 0x9f4085852714b2 0x42e28a8001063a 0x12c293810514b1 0x1454000810b0a26) (w 0x9ec14085128217 0x428a810b1432 0x241467b8f048217 0x286459f8345188a)) (q (w 0x245478e8d028403 0x8046348a848433 0x10a440d42019432 0x201c421874d1512) (w 0x85c036818b137e 0x260c1d185d914b2 0x2684075878b005a 0x2eea231c5b10252))) (q (q (w 0xc6c10b884313ea 0x1eba289c1430f16 0x212455489311e36 0x144c53645159086) (w 0x260c1d185b108c6 0x4a44d080eb005a 0x14563c5851488c7 0xf9c1d185c50a25)) (q (w 0x149e10b81848a27 0x612297cbbd0cdd 0x26e409d82070a2a 0x260c1f383a30a5e) (w 0x4a44d085d5005a 0x14be016898301d6 0x153601685d51305 0x804005852f06cd)))) (q (q (q (w 0x1454293452f93da 0x64400845658746 0x3a7c4dc866f14fe 0x118c2b281330276) (w 0xf9c016898301d6 0x118e72b866e8323 0x1b43d7861b14b1 0x145455481891252)) (q (w 0xe8c09d82071a8a 0x118c4dc42078f16 0xb44c18191040e 0x17ec782419187ce) (w 0x2684094836d04ba 0x193c4dc41918322 0x2682103ca6d08c6 0x81c07581290a26))) (q (q (w 0x24a43d7874b0b1e 0xdf44528aa9177e 0xe8c0c88a6d0286 0xf9c3c5802d1306) (w 0x64601689830baa 0x13dc482826106d9 0x1dc43b983490322 0x27b42978767066e)) (q (w 0x3c120c8c2010016 0x25b44a2872b0fee 0x1db43b88349120a 0xcfc1bf42078ece) (w 0x193c136862707fa 0xe8c2c7803d0c9a 0xf603181430f16 0xf2031c6c50041))))) (q (q (q (q (w 0x2a847d688b50b0e 0x1fea01ec0f7114e 0x1c343f38a891ade 0x1d246c9837b0d3a) (w 0x2ddc49787af0e9a 0x21d443c8a6d1552 0xe8c136870f06aa 0x1eba07bc5d70f16)) (q (w 0x2aa4497837f0e9a 0x1e2c14f887510f2 0x644103836687fb 0x10a41bf420789ee) (w 0x1d344038aa91512 0xe8c2938bbb1086 0x7e2231c2170f16 0x2a246b787a31aae))) (q (q (w 0x4ec40387ad005a 0x268423181f98266 0xb44c180eb0252 0xb40fc898288c7) (w 0x9942488cdc83f3 0x91c07b83fd14ea 0x260c03683a306da 0x3d8c52c81f9005a)) (q (w 0x80400589ed08c6 0x3de2a682070322 0x22c13281251511 0x1d345548aa106fe) (w 0x167c6b58a751086 0x1e2c1d1806d06aa 0x3b401e408b8286 0x2eec17989331252)))) (q (q (q (w 0x189c06287af1ad6 0x291c13684750bc6 0x29640a1878b0746 0x29d201ec2170116) (w 0x296401e806380c6 0x2c4f682170116 0xe4211802d1306 0x3dc536854d040e)) (q (w 0x9b4031403d8402 0x259452c806707fa 0x29410282350116 0x2684094836d048e) (w 0x3dc5368143007a 0x260c4f683a30a9a 0xf6100800b005a 0x18e34086c11cb5))) (q (q (w 0x6246b580331085 0x31dc54240338b8a 0x27b452c835514ea 0x80401e802d1306) (w 0xeb401e8a851c16 0x1b42045c03d150a 0x2992052ccc50aea 0x452840ed8c42)) (q (w 0x64632e8d2481ef 0x357a0fcc0dd01b1 0x329406c420182ce 0x1e644018886840f) (w 0x2d9c002802518ce 0xeb664a8ad90f5a 0x17ba1fec07b1c7d 0x200c52c44639d86))))))) (q (q (q (q (q (q (w 0x296c23180a508eb 0x2992052cc9511b2 0x200c248ca6d004a 0x14565f384388a27) (w 0x193c3be818f1901 0x299c68989bb029e 0x19bc46c851314de 0x1e0c3b38c830866)) (q (w 0x2fac5e584910f6a 0x16c45e5849111b2 0x20fc2ef85e50dc2 0xeb406c885f014a) (w 0x29bc10f8c10814b 0x257c4d88a5d1422 0x9430f8992831f 0x87c3c08101000a))) (q (q (w 0x90a293cd9114c2 0x14be4d58a0f041a 0x26bc4ae8abb13c1 0x210c4528bbf1f16) (w 0x1e3c2978abf1f3a 0x63c1c08ef50a4e 0xf9c1ff84030802 0xcd419584331492)) (q (w 0x382c59384391182 0x21aa0c7c83f0bbe 0xdfc2c782bb03d2 0x1e5c7ce83e116a6) (w 0x187c19c8bf70286 0x20ac42588a70a96 0x1d7c46e8aa111ce 0x124215dc7810202)))) (q (q (q (w 0x31021ffc8030be2 0x116c5cc8ba50062 0x1d8c3b285e50dc2 0x292201c0af0803) (w 0x200c52d418f831e 0x2ce442180c68867 0x296a293c64d0286 0x63c401852f98de)) (q (w 0x10ce7ae84328a9b 0x1cf43a285211641 0x2f9c37e862b0c62 0x54452786d5165e) (w 0x1b9a0a8c9df0732 0x1b540a88a511706 0x153452c8b2702a3 0x2940c7885f141a))) (q (q (w 0x293c5ab8a50831f 0x100c71a8a5c8a9b 0x172c2df854d164e 0x2941a9818f0b62) (w 0x200c6378984831f 0x20fc2ef83cf0922 0x63c4bb85610807 0x10043db454d875a)) (q (w 0x1eb42a68add12f2 0x25dc59380a506a6 0x2832052c3ad031e 0xbf4149418f98d2) (w 0x195475d8a508803 0x1eec2d888991092 0x1bf4061454d8dc6 0x2b2c52c8ab70dce))))) (q (q (q (q (w 0x1d8c1cc83390a9a 0x3cb44868a0d0ec2 0x30e37187bb040a 0x1d843ce8d1f0bdd) (w 0x29622a6c7bb0f6a 0x30c4ca854d0866 0x8d449640c38dc6 0x21245658189132a)) (q (w 0xdfc44f88a516ba 0x81419c814304da 0x2944529818f0f26 0x29244ef8b5718ee) (w 0x325423185b10186 0x542219c3ad014a 0x29641d680a50186 0x3bf2061c18f0866))) (q (q (w 0xaec4f041519cb2 0x63e52489e313ae 0xe0450f822f12a9 0x152c47381651096) (w 0x40415d861f0ebe 0x5963bf82050846 0x2940b283ff14cd 0x200c1b041658186)) (q (w 0x12440c7816507ff 0x1ed46378e650b62 0x108c6348e0b107e 0x30c0a88a490dc2) (w 0x21143ae882482a3 0x5960808a4b13a6 0x63e3a2833b0e79 0x1d140c784c70d35)))) (q (q (q (w 0x124421786fd0662 0xbd437087e31006 0x30c0a88af1175a 0xd840028a668677) (w 0x3d221b0c90d1646 0x1d7c473884b13a2 0x16c45378a670202 0xd84248877f15e2)) (q (w 0x31bc5d682f50dc2 0x81406181510676 0x382c20140c3814a 0xeb4061815192ee) (w 0x16c08289508187 0xcee5668c2b0746 0xd862c28e0b0a25 0x16c44d183c30675))) (q (q (w 0x50c30f877d0a96 0x8a45a383668677 0x1df430f81430676 0x12441b08a671436) (w 0x382c2c2820502a2 0x12dc41f85b11646 0x1ed43b38c7717ae 0x54606c80010dc2)) (q (w 0x7d219dc00108e9 0xcec29741f584da 0x30c1d680a502a2 0x30e7618a50814b) (w 0x2c8c5378cbb0a25 0x399470587b50ec2 0x29406181518dc2 0x195c0dd8b42814b)))))) (q (q (q (q (q (w 0x195c61340c38f96 0x121426441bb8f46 0xd8673a8c5c8677 0xb2c2fd8bdd07a1) (w 0x193c09e80328807 0x7460e883d08067 0x300a1e8cbab1601 0x1e1c534442f8656)) (q (w 0xcac3dc44338f12 0x12c024838888c7 0x121619888c688eb 0x1bda263c80d14b1) (w 0x144e20381611b32 0x296a297cdb301b1 0x131e26388071c56 0x29b4248810b0079))) (q (q (w 0x42e0168982807b 0x153630f8625132d 0x10c45a08a4d1cd1 0x161e0468bfc8acb) (w 0x37606e8f390b6d 0xa1c1c88c4504ed 0x3740018a6f0f56 0x32ca06ec3450b0e)) (q (w 0x102467b82778aca 0x3641a2880701ba 0x120624085ae81bb 0x131a2b2c00109b1) (w 0xf4c40944c78be2 0x157e2af801287a7 0x1d7a120c2410739 0xe762df877f0202)))) (q (q (q (w 0x193c50d89c11355 0x167a2c3c6430c9a 0x163652c89b9041a 0x29620e2c1c503b1) (w 0x123433540f781ee 0x16cc02741d98e36 0x14012877d0a96 0xd2408b836a809f)) (q (w 0x163e322887086d7 0x1df44c88c1b1599 0xd6a2cbc005004a 0x22647ce837f11c6) (w 0xce40a18797114a 0x6bc17f45a38efe 0x2f0426842ff801a 0x3622dbc4cf0cd6))) (q (q (w 0xf841ab436186c2 0x1dda1abc36f0f62 0x7840f145e38f2e 0x3d4084835683c3) (w 0x4262ab868481eb 0x1f7a1abc36701b1 0xf3a1b3c7c70c56 0x37ca1e7c5eb0bbe)) (q (w 0x14c2db45e98286 0x18a456345b78092 0xe8c4a845eb81f6 0x186e09d858c8c13) (w 0x3da313c0110e21 0x296207bc5e50bb6 0x29622edc4910bbe 0x61a2edc5db0bca))))) (q (q (q (q (w 0x2ab22efc8a51092 0x2aac2e646298732 0x2204133832906fe 0xe6419c836f0f62) (w 0xd3e1a7855e8b9b 0x288215dc80f0575 0x9242e6455f814a 0xfc41fb87510a9e)) (q (w 0x8346948c2902ca 0x4043bf83990276 0x224c5fb41658c3e 0x12b22e6c399030a) (w 0xb92256c0f907c6 0x1a32172c54b0b66 0x1b543b18f17084e 0x2fca317cc7718ce))) (q (q (w 0x8c4373463998de 0x2f9c3a2873d0a42 0x27b436a8e490dfa 0x8c631c80a50936) (w 0x317231cc9e70931 0x1c044fc446788ce 0x77e09381de8cab 0x1a1608e86330af9)) (q (w 0x3542346c11d17a9 0x3f40c3469b9182 0x1e2c58246cd80ca 0x1e2c09d820a8da3) (w 0x3340268c968417 0x33625f809f113a 0x20da370c10117e9 0x362371c5e708b6)))) (q (q (q (w 0x1dfc77141298252 0x6ae0d583ca8dd7 0xf2e37e8d2b076d 0x27ac11889e913b1) (w 0x198450542319c8a 0x18cc23085828de7 0x46e08d80d88deb 0x1bde27486571871)) (q (w 0x66a1a4c34901b1 0x94406c47118836 0xd961b280d884a3 0x3621b4c36901b1) (w 0x48c06c43918722 0xdb61b680d88247 0x4c2096c3530259 0x43c06c413186a6))) (q (q (w 0x45e08b80d8821f 0x36208fc11f01b1 0xd1406c412b8256 0xd8e1b180d8868b) (w 0x3621a3c34701b1 0x97406c425984b2 0x98613080d884bb 0x3032131c35304c5)) (q (w 0x33ac06c471b86a6 0x1d1e65a80d88e57 0x3623a4cccb01b1 0x322c06c474b998e) (w 0x1e0e66680d88eef 0x3623c7ccc501b1 0x2e4406c417b82f6 0x16b62d680d88f27))))))))) (q (q (q (q (q (q (q (q (w 0x3623cbca3b01b1 0xd4c71047bf93ee 0x1f7e78180d88f9f 0x362357c6af01b1) (w 0x3c8406c47e7963e 0x206e61880d89027 0x362411cddf01b1 0xd4c68348259aba)) (q (w 0x41608280d8904f 0x362220c44101b1 0x3ce406c46c38d86 0x20fe4d480d8906f) (w 0x1282435cb3d01b1 0x2f2406c44a186a6 0x88e11180d890e3 0x36243ac94501b1))) (q (q (w 0x25b406c4887985a 0x225e4b580d89127 0x129a44ec3531881 0x1a1c06c44a786a6) (w 0x22c665c80d88d0f 0x362197c32f01b1 0xa1c06c48b599ee 0x22fe1a98bce850f)) (q (w 0x362108c21101b1 0xd4c2b548c79cb6 0x1aa635480d88ad7 0x362465c35313dd) (w 0x67c06c48e396d6 0xb601680d8833f 0x3621a8c35306a1 0x42c06c4037806e)))) (q (q (q (w 0x23a65e580d88217 0x362183c30701b1 0xdac06c403d807a 0x13de27b80d886d7) (w 0x362477cbb301b1 0x18c06c408b8116 0x18be1a9862e80c7 0x1b8a06ccbbd01b1)) (q (w 0x1364535435386a6 0x3562a180d48dc7 0x24465318c7714bd 0x29ac234c469150d) (w 0x24b619c8e8c9247 0x2212497c681183d 0x21040aa83f107ee 0x1b220aac007103e))) (q (q (w 0x26747e146c980d2 0x32ea420c33906fe 0x1a4a192c6d5064a 0x13f637f874509fa) (w 0x32122efc5df06fd 0xfcc420494581fa 0x92c124839911be 0x39644018a6c87e7)) (q (w 0x21066378c6714de 0x1ab63568c6319a5 0x2446488800514d1 0x25563e683470ee9) (w 0x25762dc854b1be9 0x36a20e0c60d0381 0x173c6c0495f8f46 0x13fc49d45cf94ae))))) (q (q (q (q (w 0x3a1468d496b8c0e 0x15542ec8d3092db 0x26364078a8492ef 0x45427049938002) (w 0xe844b849959d0a 0x1d6c6ee43a1874e 0x24a44538b7706f6 0x8dc46c49979266)) (q (w 0x1f2c32b87f4934f 0xe6c1bf49a98f46 0x3ec41b449ab8672 0x17c463685050eda) (w 0x92282cb2f1976 0x2b9c0aa4025800a 0x1d742a7837f06f6 0x9b43ca899686f7))) (q (q (w 0xf9c4da82f0932f 0x265e494899716ee 0x2a1a4d7c80d0049 0x1b0423d89b196fe) (w 0xe743c949b594e6 0x26f607580251302 0x1e4c08386a5133d 0x2c0c3af80eb137a)) (q (w 0x193c4da894b11d6 0x1d3c2da80250a96 0x27fa2dac9af142e 0x29141a687ab1906) (w 0x65c493474f82d2 0x112c5fd8589076e 0x38b438285670382 0x19ec54288f71606)))) (q (q (q (w 0x14ec08388030c42 0x8dc1198963133e 0x2a1c329874f040a 0xd344ff8ce5058e) (w 0x171c3d58a450aba 0x6aa0e0c16903ca 0x32418783f507aa 0x153c22780ad1032)) (q (w 0x159c0a4875d0eaa 0x23d441d8b03178e 0x194c33d890111ee 0x1884083853b0f02) (w 0x11bc0a440ad80d6 0x1af458188cf096a 0x19ec53988f711f2 0x86c76686430516))) (q (q (w 0x27ac03580ad150e 0x5a42e387811486 0x258c29d82050072 0x267c3108107046e) (w 0x1f6c54241ab8466 0x2a1c157880305ba 0x3b343b682ab05f2 0x271479e82811172)) (q (w 0x5a40f287ab0356 0x6ae0e0885f001e 0x70616381c503c5 0x112c12f87091875) (w 0x2a1447b8b030ace 0x81432988030cf6 0x10c20e2c621020e 0x71454384090656)))))) (q (q (q (q (q (w 0x258c29d8233133e 0x1fdc54341c5846e 0x19ec23b8bae83c7 0x1ac0f18653015a) (w 0xc043b689eb0d7a 0x27fc1c48a731e7a 0x7141158d390556 0x258c4cf853b0c42)) (q (w 0x217c10282370466 0x1eac52181690356 0x2d840c240ad8b8e 0x2d745818a2a8357) (w 0x2b453541c58f02 0x2b653c85b5142e 0xdfa0f1c1eb11bd 0xdfa0a5c26b0296))) (q (q (w 0x1a2a0f1c33903c6 0x7ae22b86ff0dae 0x1ec2f081670339 0xc416e82628437) (w 0x1d94728868b0afe 0x1a4a135c7b30ec6 0x10c2145c6df04b2 0xbec21842f98646)) (q (w 0x134a17dc5fb0596 0x29aa180c6d711f6 0x95c373430f98ce 0xc3a12bca6b162e) (w 0x95c5368a6b07fe 0xc1c37e862e84af 0x29aa12bca6b04ae 0x202c537830798de)))) (q (q (q (w 0xfd66378a6e861f 0x29b21ffc34710c1 0xfd43f1880304ae 0x95e535830f144a) (w 0x2d041e8430f89b2 0xfd62fd87fa87a3 0x1b8a183c4d9060d 0x4535457f9082)) (q (w 0x34fc2f389388b6b 0x13fc31f462f92d2 0xd4e36b83528dc7 0x1c2627f853d0c4d) (w 0xd4c31789690aae 0x140428e862686a7 0x116c36f8b0b099e 0x34fc2ab876f0bce))) (q (q (w 0x95a36fc62f12d2 0x1d7e2b2874f8002 0x1e5a1a9c6df06a5 0x155c31783530e12) (w 0x1b1476f435392d2 0x1b164018a868c5f 0x1ec22246df950a 0x2272384c4d30992)) (q (w 0x291422484cf011e 0x116c3a48969088a 0x1b5c2f3835308ba 0x1d2458b826a8f2f) (w 0x116c36b85e706a6 0x53c48986ea84d7 0x285c682833904da 0x8f44018a871d9a))))) (q (q (q (q (w 0x8f64cf83e3136e 0x68c11e8ad5159d 0xf0453980eb13d6 0x2b3a11eca8504ae) (w 0x9ac542823d1b3a 0x18ac244805500ae 0x1ec008862f099e 0x2e6434687490f2e)) (q (w 0x14f42a2851109fe 0xd4c22e86d70e12 0x8f622d89690bce 0x443158d9d1b1d) (w 0x1174384853d09fe 0x15c1a9851112d2 0x179c03d86d7099e 0x253a135c23d08b6))) (q (q (w 0x286231cc2050c72 0x2a2454f89971d9a 0x363c2de8a750016 0x13641188807101a) (w 0x9ac5ef846b0ef6 0x18ac244805500ae 0x4431784cf0c0e 0x14f428884ff00f6)) (q (w 0x25a422e86d70e12 0x179c1a98749047a 0x23c250423d88b6 0x13b422484cf0c7e) (w 0x1c2427f823d088a 0x1a34288845d0dae 0x25a42f383530e92 0x1bf422c423d88b6)))) (q (q (q (w 0x232135c63f19a6 0xd4e4038d8f07ea 0x200c50b87a5150d 0x85c3bf83e3174e) (w 0x2a144cf8a6b0b7e 0x91c17a83531302 0x2c2c5d287750e5a 0x16c36b823d0ac2)) (q (w 0x1b7a17ac45b0b12 0xd4e39687f5015e 0x85c3bf83e3174d 0x2604542899f142e) (w 0x91c1528e39071e 0x16c11e8353172a 0x25c44028516854b 0x260c4c080a51d46))) (q (q (w 0x8f424d82a50b7e 0xd4e3d98a6a854b 0x2a22152c6d7054a 0x20344038d8f115a) (w 0x1d8c152845b0b12 0x129c07085a705ea 0x2e64014812d0122 0x155c303862b0c16)) (q (w 0x13fc2a2853d04d6 0x8f422d84cf0992 0x201c04640918dae 0x1e7c73887a101c3) (w 0x18fc2ab860b1732 0x245424c8d0d138e 0x2442b085850002 0x3b446ac826a854b))))))) (q (q (q (q (q (q (w 0xbd64e486d708b6 0x118c018833104c5 0x117636b89fd1806 0x27e425387011f19) (w 0x117431f86070376 0xbd44038d8f1512 0x8f422d8f63101a 0xa9615284d90dae)) (q (w 0x21c01483511731 0x26a436f435188b6 0x134c349872d1706 0x116c01480310602) (w 0x1b7a250cf630dae 0x128425388bd1592 0x12862aa8f63047a 0x234751845d159d))) (q (q (w 0x27f47b185611006 0x2a1417a86070c7e 0xbd425085a11c72 0x126217ac2a50122) (w 0x126222ec4df138e 0xbd404884a1922a 0x1e7c254808c89a7 0x155c3058b991006)) (q (w 0x2a14269848304d6 0x24422e86d70ac2 0x29ac00082f5054a 0x1282152c2f5054a) (w 0x116c1528d0d062a 0x2452152c2f50122 0x126425e852516f2 0xbd41528c7702be)))) (q (q (q (w 0x24636b845b0122 0x34bc3b781eb0c7d 0x244465856b1732 0x4b2048c23d08b6) (w 0x160c3b7855919fe 0x8f422d80910af6 0x3b5400840918dae 0x1f3c22381eb00fa)) (q (w 0x310c65b876f0aae 0x24436b845b0af6 0x111c29e8670825b 0x116c2ac86270f9e) (w 0x14f419d415f8dae 0x363c52242a58022 0x1a2c39c8e0b0872 0x75422284490992))) (q (q (w 0x18d40af8b99022a 0x4b4319862d054a 0x45622d86d70122 0x18b408a83510601) (w 0x1b5c22d8091025a 0xa9443884e68123 0x2e64084876f0c4e 0xcbc36b8129164a)) (q (w 0x15ea084c45b0122 0x1384273844704d6 0x116c048832f0dae 0x150442e41158212) (w 0x1dbc2d6412d854a 0x4b408a426b90e2 0x1b5c048826b08b6 0x2024400803c822b))))) (q (q (q (q (w 0x193467981f4825b 0x27ac50b85bf042e 0xd4c4cf898114e6 0x15843fa808d025a) (w 0x3ac6ac8109047a 0x1a4c20b86810c16 0x1d8c75a87711732 0xcbc36b826b09da)) (q (w 0x116c048857b0c0e 0x1a8a096c1150aae 0xc6c136884316ee 0x29cc4f58a1719e6) (w 0x8f41a9899f1302 0xf9c68541f59e16 0x210c32682a9011a 0x17140a188730b26))) (q (q (w 0xbd64068a18854b 0xeec4a842a5854a 0x11ac31c82a48637 0x7d426c824f0636) (w 0x97420b812d0e1a 0x42411e85610d26 0x2e640758d5909d2 0x1dc442e85450c1a)) (q (w 0x1d8c75a86810cfa 0xcbc36b826b09da 0x116c048857b0c0e 0x4b623581150aae) (w 0x1b7c0fac80708fd 0x4b439687f5054b 0x1d8c42e860b1ab2 0xcbc36b826b09da)))) (q (q (q (w 0x116c048857b0c0e 0x2842096c1150aae 0xada19dc3810bd2 0x15c096828b0e72) (w 0x21743b187b3009a 0x454197826b09da 0x4b622d86d70122 0x7f610281fd129d)) (q (w 0x1d8c3d98d590549 0xa2e22d86d7022a 0xe3c67983bb049d 0x22b46c742a592a2) (w 0x1fd4396869304ba 0x1fe46918a2c86a3 0x240433d880f0c9e 0x16fc0fe8a1f1096))) (q (q (w 0x2ae44c08a8512c6 0xa94145835106a6 0x1f4024804b008e 0x3ad43d9812d099e) (w 0x42411e87630ee2 0x18545cc80eb1ab2 0x15ec305860d0c0e 0x21742a285310aae)) (q (w 0xcbc135811509da 0x11e22d86d70122 0x203c04683f51459 0x3c34267410996fe) (w 0x424535412d8912 0xc6c18b41fd950a 0x28bc4b2800b13da 0x16f4406808b0216)))))) (q (q (q (q (q (w 0x10e460d428b848e 0xa2c26c42a5840a 0x1cb4705812d03fa 0x2e9434588c704b2) (w 0x181c42e8545008e 0x13b45cc857b01d6 0x9ac08a85571ab2 0x116c2b08091065e)) (q (w 0x22c6c740478dae 0x1e940cd408b901a 0xf244dc8d211432 0x2c53a80670066) (w 0x34244c181cd12ca 0x201c4068d8f0116 0x10cc26c823103ea 0x87c40689648017))) (q (q (w 0x176411e800b049e 0x15142a0853d0bca 0x11c2ec8565008e 0x343467080e08017) (w 0x11c25d85610016 0xce2fd8b408017 0x363a048c9211305 0x2c2c481f50066)) (q (w 0x11c2ec856508b6 0x15642ab86268017 0x4560a185cc8067 0x22b2096c3311805) (w 0x1241c9426b8c86 0x2d32145c4cd0096 0x974349405580aa 0xa2433f43178e02)))) (q (q (q (w 0x41403e86a88513 0x25bc1d383a10882 0xc6e1b7823d08b6 0x29d2197c1290b01) (w 0x22c01089830792 0x8f40008231101a 0x11c2ec84d90dae 0x11c2ec84d88043)) (q (w 0x1da43b187f68117 0x17ec6c743518e3e 0x116c010858906a7 0xd461a8808b0002) (w 0x100a1a9c00106a5 0x1fdc3fc87210c22 0xd4c3b880011b1e 0x1d8c3b480210b12))) (q (q (w 0x27f41a88cd308b6 0x3b946c743518116 0x2c36b83510d06 0x7d404580010042) (w 0x57a1a8c08b0002 0x1d9c201415f8aae 0x17ec303860d1a16 0x1ebc339869686a7)) (q (w 0x2d74424892b030a 0x3ac57688911132 0x73439083531db6 0x127c4ac874314ea) (w 0x50c4068d8f0662 0x1e2c00580470b62 0x418d845b0b12 0x201c04682470116))))) (q (q (q (q (w 0x9640af877b0ac2 0x8434c86d7174a 0x4127835103d6 0xc82010c23d0116) (w 0x1f2c303860d1866 0x28640e6808b8832 0x7d40968959101a 0x116c2c480210dae)) (q (w 0x2c36b8ee70662 0x11c2ec8564849f 0x93e127831b9b1e 0x22c3fb871f19a5) (w 0xbd43b481f50832 0xc545d286930e02 0x1b5c22d8e5113fa 0x148c43343518042))) (q (q (w 0x11740fa808b001a 0x98c004802b099a 0x2c2ec86d708b6 0xd4e1278351008e) (w 0x1b5c1a987010799 0xbaa1a9c3510016 0x1e144cc8b550d76 0x2c241db89e314d2)) (q (w 0x47218635098e 0x116c24d83530dfa 0x11c2ec85b1047a 0x93e1a88247049e) (w 0xbae508800105e9 0x11c01085d9049e 0x844038a1a849f 0xd4406e806086a3)))) (q (q (q (w 0xd4612780470bca 0x390c12780dd1b1d 0x390c17a424f86a2 0x93e1a88021049e) (w 0xbaa17ac72f0861 0x8601080470bb2 0x203474c819b0399 0x8420d87a51c86)) (q (w 0xd46228801085d7 0x196c30981bd0641 0x37c0b841bd8f96 0x106c17581eb194e) (w 0x1c7c66740df8042 0x133400681719c1e 0xa468689fd174a 0x6f406f80090062))) (q (q (w 0x2c2ec86d708b6 0x106c0238571049e 0xf3434940df8042 0x2c36b845b0e02) (w 0xa2a06fc0df037b 0x144266428b80aa 0xc7c13d807d0612 0x2e9416582630e42)) (q (w 0x116c14587710696 0x10643d2800b0dae 0x98a175c021037a 0x6f420c87a5071a) (w 0x37c17581790042 0xc8611e80470bb2 0x2e920b8c1710931 0xbac0bc8321194e)))))))) (q (q (q (q (q (q (w 0x11c2ec86d7047a 0x840de841901be 0x2e940b884cc81bf 0x37c00480310052) (w 0x11c2ec86d708b6 0x840de84190016 0xa434082408053 0x15c401086d7037a)) (q (w 0x15840708029808e 0x37c18a81f481bf 0x7d2014c45b0052 0x133470785251696) (w 0x1c041df80090056 0x1dac019815f0dfa 0x2e9434581eb0eca 0x116c01485811db6))) (q (q (w 0x2c02385d90dae 0xc6a005c021049e 0x2e010800b01ba 0xc5c145841910ad) (w 0x11c2f2845b1ca2 0x8636b8ba50ee2 0x33cc3048ab90209 0x28b42fd89b08053)) (q (w 0x116c36b8317101e 0x2c2ec85e514d6 0x8f401440df808e 0x285c2b0849b15ba) (w 0xa600580470bca 0x3eb2070c07d0209 0x149c4218a8704d6 0x8d40534105818e)))) (q (q (q (w 0x133402880cf01a6 0x4144b1833500ee 0xa407089eb04da 0x158424d8add0b62) (w 0x394418b85d914d6 0x29cc36b845b0d26 0x285c004800f1a1a 0xa600580470bca)) (q (w 0xa403bc80f15ad 0x2c2b0849b0042 0x126c03b4021808e 0xa6023800b0ac2) (w 0x3863b8811706d1 0x8407088931489 0x2e9402385e50016 0x1fdc4d840218dae))) (q (q (w 0x17645358e5101be 0x2c349872d0ed2 0x1b5c5d280210bca 0x29aa010c04708b6) (w 0x17942ec80df96fe 0xcba070c0470016 0x236451641058c5a 0x219c1f289930472)) (q (w 0x8f40708a87020a 0x29ac22d86d7062e 0x370c2a085450bb2 0x38602385e50016) (w 0x212c6d0821d15ad 0x19ec45889010cce 0x18940fe86430c1e 0x16c40758129133e))))) (q (q (q (q (w 0x258c10f89eb0fa2 0x422082c56115ba 0x1cb40828edb12d6 0xcc070868b0e72) (w 0x15142a0853d1b86 0x29ac2b0849b0a62 0x11c2ec85e50016 0x96422d86d7062e)) (q (w 0x220c3a140e18042 0x2dfc54387a50626 0x1b5c4078a2d050e 0x7e41a2802104b2) (w 0x17942ec800b14d6 0x1da070c0e1008e 0x4164018a870bf6 0x1d8c3fd82f50d15))) (q (q (w 0x190c3268a87115a 0x116c36b8317020a 0x179400585d914d6 0x42624d8561008e) (w 0x126402880a7019d 0x13346b9874512b2 0x6244b1805b066a 0x29e5358143018e)) (q (w 0x994136812514e5 0x29c4218fad018f 0x71c10b8b7f150e 0x3362053ca6b0dae) (w 0x210c2358fad19c2 0x87c03389dd152a 0x2dfc6a18a8712c6 0x29c4cf80cf8286)))) (q (q (q (w 0x16c44078a2d0212 0x33cc0828add04c2 0x285c010825913d6 0x116c36b831701c2) (w 0x179400585d914d6 0x126c2b0823d008e 0x19ec0848076814f 0x212c480821f0a62)) (q (w 0x29c2a2896313ba 0x9644f5823d19e6 0x38450b81430042 0x2b742f285d914d6) (w 0x16c42b0849b0016 0x4a44cf4021808e 0x8430a86251db6 0x29c2a0853d0066))) (q (q (w 0x32fc02385e50016 0x17642f2800b14d6 0x2c2da4021808e 0x29e02385d90bca) (w 0x22b43fb860713e1 0x203c51689b10bf6 0x2e9434987690e02 0x1b5c22d8e5113fa)) (q (w 0x29c54285d914d6 0x38602385e50016 0x267c1f384ad142d 0x25ac31687f905a2) (w 0x25643b187691b86 0x1c0416b868b0e8a 0x3844d8877f08b6 0x29ac01080a7150a)))))) (q (q (q (q (w 0x158424d8add0bb2 0x1b5c02385e50016 0xf8c07c8114820b 0x267c50b8109842e) (w 0x22e542862d0116 0x27ac19a8ce90169 0x3e40968c03104e 0x267c31f821707c6)) (q (w 0x33c50b4115950a 0x1e94321882713d6 0x256444187fb0662 0x454319893b0e3e) (w 0x26c408285fb0116 0x2b742d886d7047a 0x176453585610936 0x179400580a70042))) (q (q (w 0x1dc0708247008e 0x158424d80a7150a 0x22e02385e50016 0x3b6c2c081eb0065) (w 0x32fa019c08b08b6 0x17940058a6b0052 0x612014c0470bb2 0x2aa44248f9d17fe)) (q (w 0xce41ae88911132 0x1dfc1738a170286 0xb9c50b40a781d6 0x57c76d80a70732) (w 0x126c56e85b11806 0x91c2ec8a6b0ac2 0x2c0458b2f150a 0x162401080470bca)))) (q (q (w 0xa4198825b08b6 0x33e20489b0814f 0x285c19c8afb1715 0x33e3bf83e7019e) (w 0x29cc06782d70861 0x3b6c07582630d62 0x29c41389eb0f9e 0x22c5978a85047a)) (w 0x91c014845b0dae 0x2c2ec8a6b0042 0x10c0470bca 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,66527433515093),(2,16979255381),(3,1805979735667294212),(5,14295834745),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,9371815253445391384600),(11,92362802389045),(13,84628054252200188107210757),(16,117111478591620),(17,140200685854873),(18,8322211925),(20,14295834816),(22,138548733771828),(25,117111814430868),(27,9076694401206528942132),(30,9298122889581065871412),(31,16980574400),(32,1148544913472233631),(34,1139527816666407069),(35,14497259721),(39,186922815889428),(42,9076694405056833142919),(46,2089320948503085722373036492136455),(48,17047683264),(49,15503564852),(55,1148556452505288806),(56,178283314408939000453610389508),(57,7969714099905612619911),(59,8006751687845931024456),(64,9298127371192272715900),(69,14832804041),(70,139649050722388),(72,1134990678645768225),(74,232759326963731770060076130335),(82,16711688264),(86,5030515472806618623608389731000351),(87,136905708183753),(88,17281748995341499459411999600389816328),(89,62870636594538024132509831),(90,1785000614852978234564148115701768),(93,9371765728147973546037),(94,9408843892471847182400),(97,631415919036265033522105000068),(98,2454443940286366640565195148410902),(99,9408956436273848197159),(101,299612924825390811113144623135),(102,569512871704852527901645709457),(104,66498041319241612252029068),(106,7563957791725995524232),(108,11946795060),(110,106115153993780),(111,136353804181624),(113,1117010368754556953),(114,720662262176702604),(115,8523382169133892935827),(116,7748474768760792842387),(118,1135023662652170269),(121,51177732271744540592822693277680771078),(122,2535563669436711720926666868187157),(123,1121515618522071112),(129,9150485859658302169097),(132,37782178881757542298656793),(133,138546787024920),(134,314463369556566863255616004127),(135,84122639949876),(137,864770297587572761),(139,117107988783156),(140,65289410570969868984828037),(141,86321931657268),(143,84122639835188),(145,117108257234996),(146,17114652838),(148,117108525670452),(149,117107988668468),(151,954848893111279751),(152,7822104116319625445429),(154,693273021504043187489376247827),(164,56494542842844045061542538519756570630),(165,767558489734897463723628421127),(166,93093375918707528813658137),(168,16711753814),(169,1148544913740734662),(170,144294014114227627264418196650797851262980),(171,212945636025492529259076435972),(172,9150301217023463555192),(177,7969961819875954598024),(178,170158797516475898859954379641936593231876),(181,17046364225),(182,93091900048575592447320089),(183,118209782268051),(189,7896012694752540540980),(191,76167972019532010070442038),(192,968384431541919879),(199,76775497453693314379677870),(200,9408956492909435781240),(205,1148553159608090783),(207,968374536339898420),(213,19275590939496133135402816916963901460),(215,995412629462950021),(219,9335052420825128099997),(221,1148538315999994006),(224,52291945368091361583186060),(226,1032469801304868081667202785300),(230,1135026966690889852),(232,75564874330933330707718293),(236,1044962121573064870),(238,77075773310452154306338839),(239,990910129816969349),(240,544759510864017286549810069644),(241,767558489734897465372694536219),(244,693275137234939515924220420116),(245,15168282825),(249,8376890210369236453171560085528607),(250,17047715961),(251,9335174025162765574357),(252,15503646772),(256,8523368657784918974599),(259,16845537332),(261,20106926453279003404306745268128391185),(264,1017926228882333748),(268,5172638437512023399232252767617180),(269,7933005263191407755399),(273,71334962280997065608953908),(274,67962460577096589955951829604918042644),(277,106115691372716),(280,1376296),(286,14295834777),(287,99135754527531525179252744),(289,2393557092255555536858890199359513),(290,574474001627545014367587459225),(294,762659318920820336917485920260),(296,95119098552372),(299,117658012811350),(300,11342749748),(302,11611185204),(304,11074052148),(305,774711505958502453),(307,2150098843603716459575852614696964),(308,732891939128536610253557800968),(311,2150190453584585897409895756611588),(314,1144053407868239900),(315,9408708776785840849030),(316,32702415028987521927355516847590023453765615820804),(323,106115691372596),(324,9076843046387410395271),(331,17281748995341499459411999600389832712),(332,139103657705574),(333,89466598329254853243879432),(336,1148538315932745878),(337,20106967047813607353775170580394483732),(338,96767492497433),(340,1022565072027804383796517068822),(341,9076667379610174193814),(346,255041944922882352690147565590),(349,309511609399492896150430064665),(351,93089354384378223936118804),(352,307041168638452088749129244700),(353,1806001728584532012),(356,8781695134059420057773),(357,12483674284),(360,1148555358832697527),(361,16711753881),(364,106115154305177),(369,140204511649982),(370,12544348983853429989444),(371,106115154444460),(372,886458763716739079472035536943),(374,17282053251296826103403107055718154262),(376,108202919607636518030991401),(378,131407545901246),(379,129757942767783),(380,12953567407),(381,9408965512751597699244),(383,65894427121817113412665477),(384,8043753304170949574789),(385,1071986467445186736),(387,17114513494),(390,14905446628855839596585),(391,14362550358),(394,139101711401124),(395,127556503576628),(402,16980582596),(404,14647012062339038109700),(406,127557308883089),(413,963870386418819095),(417,138553297895631),(418,12282388532),(419,12550823988),(420,12013690932),(423,9076816011044274528403),(424,9408821374473777438855),(426,3800421132487614603289),(427,11946590260),(428,93091900048575593386975273),(432,7969961830870332522548),(433,98417364869172),(434,11946721332),(435,139104060399829),(436,97867541938228),(437,117108995416116),(438,11007066164),(440,130857454403757),(442,9150409306713055330424),(444,11437260579666835849238),(445,147288225815968923147634082938541025995494238274904219506975113220),(449,128108607766600),(450,9408888943310924046503),(452,104465886920854),(453,140203236270263),(456,1107989974219931700),(458,139654687866934),(462,12544348967910376906777),(470,16711360584),(478,9150287705672744869909),(479,1108012517094449353),(480,136354877857879),(481,9371648634557662142485),(482,99135754527523827993616401),(483,1148557006153687193),(485,1139537713949221070),(487,9335174016915488710680),(488,1108011965123903671),(489,93090424349585392206782489),(492,138555176222785),(498,9408956492908697215096),(505,421971238869983576702597875999341021536281),(510,7969898751339229552775),(511,869293145447465012),(512,1035932929870848134),(513,9408708770188167053466),(520,15503909071),(521,2535593389368047305812987735097364),(522,1062972121566273712),(526,140201625485471),(527,136353669652505),(530,6288161064909165505712281920725017),(531,1144041864137384101),(532,9408974452871380934695),(535,112713432309933),(539,869299193499558033),(541,2804229396311381688324),(542,262474421489161483201370275844),(543,32039670540121858879045636),(545,108311694327940),(546,109411205955716),(548,124804368744580),(552,140201625657503),(553,6653432566578523140752670048976900),(556,8707908162163903733966),(561,1044947826982265005),(562,309511609399492896150295822365),(563,972895731307413637),(564,1144050652847726677),(566,103366625961301252495368217),(570,104465886683271),(572,62645041573335752944782996772183531545),(573,1148545463832027319),(574,12027664488512367419398),(576,609133602755144512689227243670),(578,114362968187049),(584,138552828133500),(585,1139547059529613432),(586,1035941177416278150),(587,1035945575462789254),(590,9371648620261259255829),(593,1035927981531652233),(594,1062977069167222960),(595,5756068781163868618805),(599,19608202243916197124102777795615334407),(601,56498437090245537931358860731899682836),(603,126456051982423),(607,126457260597391),(608,609136927743874817037295599753),(610,1906764406487333341657515841339414),(611,1139516820878729288),(620,14362288214),(622,15053020595190753755202),(624,112709740839044),(626,124258572861604),(627,113809252466820),(629,2454463747326441687233791936340006),(630,120406322233476),(631,116556353429588),(635,9298118361792853803060),(638,127557107581092),(642,1139527266910634036),(646,999917329071923353),(649,8523265057397948014745),(650,16980123808),(651,17046683737),(653,136903425761364),(662,1144045712428351662),(663,117110270566452),(668,1148524020132798487),(678,116558702551133),(687,136902620020800),(689,138555176222774),(690,16980295801),(691,12544200349672429617172),(694,19275672131039408277628379748389519372),(695,1148524019664027807),(697,3456787027693437771643881289019594200097996822),(699,959380530352267398),(700,1022569908321486752808014635049),(703,1753174),(704,1022438075987951764),(707,75567051073757820792528950),(710,5679698671254388260699673343500310),(711,12618104421207048380438),(712,12618126937555850543126),(713,1906764406486890619787100750528532),(715,475416126402667306080996106262),(717,66498779337617298539855896),(718,136904768675993),(719,84627500849882925092773910),(721,4772530995569819090252438557388883972264763412),(723,999917878962077846),(730,139104865665144),(731,574474001738252496559116836999),(736,693273020434118525363209576453),(742,2535519096039289704697708442468372),(743,46528010385266047790837651514914447380),(745,10330505474838150430737),(749,1135044009858662472),(751,19607897928538539447156311339269521416),(753,12617969311019002421279),(757,20771540409080593310691008480488431641),(760,16980189377),(764,869299193499590809),(765,140200686117036),(766,12986917703841495646235),(767,2454458795264053126837832065032214),(770,1270082716897075218),(781,46528091514915948631651731727609749529),(788,2393542229418190921537392270819348),(795,62645041573335752944782998421450973209),(798,138553297895580),(800,3088737),(803,14610393321811133169730),(808,1144034165945630846),(810,1148548212007297217),(815,9150589481488032718968),(817,15089733919008555704326),(818,122609909473438),(821,1071984270166769830),(823,106115691282591),(831,9076843046387410395302),(834,7969952822025635733657),(835,990910679572701236),(836,1076479072627450006),(845,1148524020335108253),(850,106115154288793),(851,99135717629532080812924953),(854,609138438975003867262011965606),(855,92919001407540),(857,1148544912331448513),(865,9408623198495705374772),(866,139654620749944),(868,693273021061321341265084882961),(870,693273021061321341264816422917),(871,767558491468895913001538101270),(872,20106926453279002777112930517992546324),(880,31060032055518113687527301553520585352448147980313),(881,1135028616763678876),(883,139104932757704),(885,93091900066591641499508756),(886,16980435108),(887,99135754527523827859398673),(888,7969952812676565639318),(889,1148553159339507871),(890,972894631258988692),(891,77078097834465200302645448),(893,200118431744044),(901,1139537714150539464),(903,732891635790277066021579030553),(904,1148553159608033439),(906,2454429081983027260147209089753119),(907,1648386740299874350),(909,864791187838902297),(914,9408884439714182652111),(915,71334740861516989099909265),(916,1144045712428294318),(917,1148524020133707828),(921,1148553160547639473),(927,9408902454662783434928),(931,9195003956),(933,56497220237295319333010446803012304948),(935,139102583464056),(943,16980295833),(955,9150409302313867870260),(961,15235055668),(967,1139516819335446580),(969,12282134580),(973,507587455961990950708201242668),(984,1491011),(988,1044947826982125741),(991,11342610484),(992,12953321631),(993,130869429986006400537894943),(1003,299617156656059771324041732118),(1004,76473265944738765915865238),(1007,100616321007668),(1008,9371981927318366920809),(1011,16577101876),(1021,140203706269886),(1022,1139529467276304553),(1033,8154330172075734704180),(1034,1751936540138848260),(1035,1769950938648330244),(1036,1787965337157812228),(1037,139102516387892),(1038,1751958533056086060),(1039,1823994134176776196),(1040,1842008532686258180),(1041,959376132037197876),(1042,16577232948),(1044,3514653),(1045,3547445),(1046,124825944559043676800860182),(1047,299612622593791787319033012246),(1050,9408979025751449460929),(1051,12282306612),(1052,3481873),(1054,1148539963052384409),(1055,9113736524087724113972),(1060,3514649),(1061,3547417),(1065,3416349),(1068,3547421),(1069,1148538315798208669),(1071,12953510048),(1074,12953313425),(1075,140202632208556),(1076,9408947485157673500831),(1077,10537295924),(1078,106115154313361),(1079,140204712845471),(1082,1062973771168653364),(1083,735372957178896372704135806996),(1084,3481897),(1085,3547433),(1086,1769972931565568044),(1087,140202632143007),(1088,1783483730447679532),(1089,1148553160883183793),(1090,1819512527466643500),(1091,693301733602939510369716215816),(1094,14942340130748496445506),(1095,2089306092919866334079714331009046),(1097,127557644099636),(1098,3449141),(1099,7121204412059384610868),(1101,16980345006),(1104,3449143),(1107,3547447),(1108,28317776302992558027903688022739890441053253287940),(1109,139104999653550),(1110,1148553159809441964),(1111,140204713099457),(1113,136902083592256),(1114,1148524020133584948),(1115,136352864346199),(1116,9150346253019401756792),(1119,9297843628468399939605),(1120,12953534641),(1123,127558516842548),(1124,139104864944248),(1126,1866199586675493380595453123526664),(1128,3481929),(1129,3514697),(1130,900800198816596040),(1131,14610298737421724516418),(1132,17114341536),(1133,623987674226953477861527462021),(1135,93696104730989123407880230),(1136,3449173),(1137,117109934825524),(1138,3514709),(1140,139101174235188),(1143,905329639316201524),(1145,954843394345042004),(1150,3514721),(1151,864771401797632064),(1153,9150337241971252297848),(1154,1134987379439861884),(1155,1143994578694602878),(1156,963850593599782998),(1157,819735405523927094),(1158,16712122537),(1160,9335088446873300566118),(1165,1035908187637710950),(1166,693273020434019439573867872264),(1167,684627416702812184),(1169,1144050659156230229),(1170,9150404802561591402519),(1174,762606126184779812882210005021),(1175,127007083233413),(1178,693273021577830168732083888135),(1179,3434472669205577010997255577311419462680887300),(1181,1117012568181407864),(1183,3416445),(1184,9150409303414520447096),(1185,3383679),(1186,762606125114837128110189780997),(1189,103366958029716727928602697),(1191,86871888756769),(1193,1035947224730230935),(1194,9408947487359112798260),(1196,1148545462221480112),(1197,1139538263033618577),(1198,12544348967910376710169),(1199,9408839394920943370390),(1205,9150589484786903531640),(1206,5030582340612753309935096401281144),(1209,129757943029936),(1210,1148536666665394383),(1211,1148536116775346377),(1215,140200551743647),(1220,140200685854865),(1221,8560307180278673342613),(1222,138555109081153),(1225,136347495620673),(1226,544758907139062834766384636038),(1227,7647099837095935669056811355791401),(1230,93696437024583479422476329),(1234,11437274089914821238809),(1235,140200685805713),(1236,140203706245335),(1237,93696215663654594907783190),(1239,8120885333),(1240,139654620708951),(1247,20106967047813607907177487843408904200),(1249,25692367197721195295514649),(1251,15503827145),(1253,16980336853),(1254,3136252768093556908040),(1255,84628054247701536751951879),(1258,130855843791021),(1261,1148544912062988454),(1262,84628054252205135909535761),(1266,1035937876733272169),(1276,1148539965200146604),(1278,13758963876),(1279,9076667379610442629270),(1284,77078171553884201188122744),(1294,7563957791726800871560),(1295,84628054252205135909519377),(1307,67),(1308,3813588059840100953665745196412329075820142596),(1314,1116972980930379896),(1317,84627943571747291191779350),(1318,140203236270257),(1341,1126006022466846874),(1344,1112493574115811485),(1351,138555109138552),(1354,1906764406486890619787100750528520),(1355,3210048751587784073224),(1356,1540278906014392345),(1357,89464975227449398050234376),(1358,11363577188362450542617),(1359,113643491678315167663718441),(1360,3383639),(1361,103669226351082535891025928),(1364,3383607),(1365,2547993),(1367,2393542236369772647757286555721750),(1368,28318010464897041616727438137182326103083518574596),(1370,140203706269907),(1371,16980590812),(1373,84628054247701536684843025),(1374,19275591001400993855396121844251959301),(1376,9335115471769868869780),(1377,93694961032856553415680031),(1378,140204713017564),(1380,9408839395470833500310),(1381,93091900048575593386844185),(1382,2535588428842845786547071446360086),(1384,139104798736604),(1386,7969862721992052097160),(1389,977365239832674376),(1391,17114833116),(1393,287233222348656069942127542292),(1394,2531613),(1395,7261870192367526728186649626689543),(1398,11363739315200122454036),(1399,13872496536165005320245),(1401,64987179143083960426365063),(1402,623997346740324037168890609694),(1403,9408965512753074151583),(1404,968391028141875336),(1406,139104864895041),(1407,1004424227167240348),(1409,3416405),(1414,19275672069133640936976286897315938316),(1415,11363487112520941248532),(1417,2793757),(1418,76473708648580486564225144),(1421,8191327264457543041159),(1425,17114800360),(1426,7969952819276588228756),(1428,38387674831768577091616788),(1430,9150274193224595308596),(1431,2072796),(1432,16980476083),(1434,262470492037476332793191841836),(1435,140203773083820),(1436,1022566885453503851782761398294),(1437,16711876791),(1441,968384434159108228),(1442,1148524019664019609),(1444,3088693),(1447,1071986468653228208),(1448,1062963875161890992),(1451,16711868629),(1452,65289927048272686871511094),(1453,113643491687314119574593577),(1454,3416373),(1455,16980222109),(1458,140204712845519),(1459,977365239832690760),(1462,140204444549336),(1464,1044941227764777096),(1465,140204712976577),(1467,3383655),(1469,7969961814377993674887),(1470,1130522268155822230),(1471,136347965653079),(1472,17114800344),(1473,136904768676053),(1476,106115624149152),(1477,11437445230550093045801),(1481,12618117933655130685462),(1483,106114684526745),(1485,9408947481310657765533),(1486,127558517137613),(1487,1139529467276443853),(1488,116561118470228),(1489,40878426359450087458611458900663386260),(1490,1044959372659728548),(1492,874020729831257094255163121693),(1496,9298194951023394496617),(1498,93091568025198314727579684),(1499,12953444519),(1500,9187523501482879549592),(1501,20106967047813607907177487843408920596),(1503,3514711),(1505,232759024658426834214059188244),(1506,933434598162037657476048125972),(1507,12544182333624451244061),(1510,105565331103798),(1515,16712007863),(1516,17114652807),(1517,7140022242270630685939071413985312),(1520,232759326963731764562383650841),(1521,1071984268556165296),(1522,12953313437),(1523,16980123825),(1524,1139547058119573576),(1525,139650191564854),(1527,124825428261900238379884582),(1530,31060032055518113687527301553520585352446738636820),(1532,32947139699609123953328172),(1533,968374535534575763),(1537,13758963888),(1539,1139528367697477686),(1540,139103792021668),(1541,89468074721833483308965926),(1543,93090424309049696622772249),(1545,130870610820823696716103700),(1546,130857387532464),(1547,869295345141801113),(1548,2576083914037667158376979762454536),(1549,105563585519641),(1550,1040451374985887949),(1554,17281748935912820717348933904443293704),(1556,19275672138467955724196192034754838548),(1562,124827752556162073682960457),(1571,69521167687169556727668870),(1572,959367336615452819),(1574,77078097870479701925355686),(1575,139104999547045),(1577,1044948926493753519),(1579,1130507972356915350),(1581,14647097636781151133702),(1582,972895731307806868),(1583,77078097771412606093090966),(1585,130857454641328),(1586,89765988985562362099695624),(1587,2040054),(1588,2039991),(1589,102762974726248130400124947),(1590,16980148388),(1591,2089209),(1592,1121476580557750398),(1593,102763306749625409193877524),(1594,16711852185),(1595,2040039),(1597,84931392511760914035556374),(1598,972895730301067411),(1599,9150553435095270719608),(1600,2393611563733162676467502080507924),(1603,58487938588846607917970766699096489988),(1607,631418941461494533986939224198),(1608,1866199586675050582155596822380552),(1612,8191322758108935544991),(1613,14647043593583743614985),(1614,1121476580557750326),(1616,972894623742074901),(1617,16980222149),(1620,968378385771577497),(1622,14942245541958624911366),(1623,93696104730988573517619222),(1624,84627943571747291124670486),(1629,2072826),(1631,136347764326487),(1636,9076843046387410083975),(1640,99139185693987379016704008),(1645,1062963874087960751),(1648,17114652870),(1649,130855844028592),(1650,1148524020133937302),(1651,8191322758109136871577),(1654,71939277558301698171330705),(1655,1148544912935469256),(1657,9150404799263056273449),(1658,9076770979996407218326),(1661,14499438108649850052614),(1664,14905446626656480772125),(1666,1116992766971650089),(1668,1116976274297233449),(1669,1148553159809417388),(1671,9297978755151536250903),(1672,138004548583588),(1675,9335169515514951745656),(1678,20106967047813607907177496640575815688),(1679,139104999874717),(1680,869299739899117598),(1683,77078356169944825700270200),(1684,157906306158329487247986210662206088093716),(1685,119861063303365),(1688,9408812373322977894601),(1689,9408979024651333779576),(1693,67103426741923787264565398),(1694,1116998264529788953),(1696,139652943683742),(1697,106115624050833),(1699,1139547058656444480),(1700,9150553421901131186296),(1701,1107986124788383891),(1703,9408902449713437466800),(1704,1148524019664019613),(1705,32038895664264827462058000),(1706,1040453574143418569),(1707,9076798001594171465878),(1709,140202632290487),(1712,2353014557480190524965911041089556),(1715,631424986976031819071848169606),(1717,20106967047813607907177487843408920584),(1718,1148557007630295199),(1719,9298163434072474353694),(1721,1148545463832150192),(1722,140203236507838),(1724,990910129817288852),(1725,812120101089506725772310945817),(1730,1040449725718405270),(1735,16913006713),(1737,767558489734897463723427094553),(1738,76170370389032406965518484),(1739,12953452607),(1741,9408947485158948462749),(1743,106115154444463),(1744,106115154444447),(1746,7969961829224622252167),(1749,9335169515514481582200),(1750,129660762420795607546511374),(1756,106115624067217),(1760,12987449131896866013216),(1761,1117012568382709880),(1762,2072763),(1768,1785005566613209172068741805162504),(1771,106114684526737),(1774,108202698242201285109932073),(1780,8117490718327281189009),(1781,1148555360443285679),(1782,140204712829133),(1783,1148555360443162783),(1787,136352864346137),(1790,28317776302989068642133190450579977017154502541316),(1791,1765480330611507246),(1792,1148538315999994054),(1795,1076486768202145926),(1796,16711868569),(1799,1035950524204638342),(1802,140200686051488),(1805,127557309145264),(1814,16980345005),(1816,103366958029716727928528918),(1822,4990042280206309504225034221305990),(1824,102763085514801162939441172),(1825,2089213),(1827,140204712829085),(1832,135805256892580),(1836,2072823),(1839,19608465930102068645621777045601361942),(1842,16711868617),(1843,1148557009912316094),(1845,124523196739434889154707464),(1846,103366958002694580072947734),(1854,1531270607113789465),(1857,140202632265903),(1858,8117540287063193264261),(1860,9408884439714182586569),(1861,140204511650014),(1868,140201625632927),(1869,83571340443672),(1871,9076770979996205965462),(1873,140204444418249),(1874,5152341173232510891605297156309142),(1876,93696104730988573517668377),(1878,972894631594926228),(1879,9408879927867479834831),(1880,140202632405182),(1881,8560262140434176311432),(1882,9076798002144061571207),(1883,8191327264457945718919),(1885,16712007895),(1888,136904768684247),(1889,2040023),(1890,9076770979996205637767),(1891,16980287645),(1892,136904768561305),(1894,1148524020133838998),(1897,1139528917520195737),(1899,8560158537849188327559),(1901,990909030104375444),(1904,1130525566757953671),(1912,140201759989950),(1914,139652339318879),(1916,9076798003793396162695),(1923,2072669),(1924,140203236450505),(1925,136353804632183),(1933,11437508280944943357974),(1935,113643491687322916674248729),(1943,977398225181523992),(1944,31133049917339088586006553),(1946,9150292209824074612856),(1953,1144036915731349662),(1954,1135017066924834897),(1955,19948899517284195091136516),(1959,17114833101),(1968,106115624067225),(1975,136905774579814),(1977,262470492037476332790507159556),(1981,999917878961954963),(1983,1139540462325563548),(1986,139653412757623),(1988,968389931113570457),(1994,14610298740171107565634),(1997,124807321968794),(2005,1148555359906750654),(2009,7969952794534355320979),(2012,2150190453584401461496005454520324),(2015,1035941177416278183),(2018,1837514832556367876),(2023,7969952790685863182469),(2036,139100435759158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133470788ad1361 0xcc3b2853d077e 0x97c0158edb0b02 0xa401080090062) (w 0x2c53586d708b6 0x22c02385d90bca 0x17ec17a87f68043 0x39442ec8a6b1362)) (q (w 0x2e9434987010ed2 0x179422d86d70042 0x126c03b800b008e 0x2c18a8a850ac2) (w 0x116c01080470bca 0x89449a86628043 0x2e00589e48053 0x37a2018c25d06d1))) (q (q (w 0x197469540338c66 0x8b433781fa808f 0x16ac74f866900a2 0x52203bc1671d6a) (w 0x2fd2045c78118b6 0x2bb2053c56709e6 0x29aa067caef1692 0x31b2070ca571c62)) (q (w 0xc1421041058896 0x4b60a18592822b 0x22a41bb85531cd9 0x2b0a0a4c36f0f62) (w 0x2d9c58d415f87e2 0x5c60b3858514ae 0x83409d83fb0c51 0x200c01241798f22)))) (q (q (q (w 0x7ee41b8230837b 0x7f609b813f1029 0x87641a83c715fd 0x3b62a680ed1341) (w 0x16533800514dd 0x8963a6875d1851 0x9060368c650e1d 0x18ea127c2590461)) (q (w 0x24aa12dc4df09d2 0x1f9c67a426b838a 0x48c0b381a1009a 0xae4118428b8bba) (w 0x47c130836c85af 0x43c1a4835684c3 0x350457f87dc85d7 0x132a17ac5a716fa))) (q (q (w 0x100a189c5070a02 0x1dc41ab431585f2 0xc863b983568637 0xda2197c23311b1) (w 0x65c17a43498692 0x1eac3c9803702d2 0x46c119878e806f 0x13fc08a8ce285eb)) (q (w 0x3dfc218822d006e 0x1bf44748dc5165e 0xb418782f517ce 0x299a08ac561101a) (w 0xa2c1b042f5900e 0xbd4145c1230bba 0x87208ac115061e 0x45456f87c51e9e))))) (q (q (q (q (w 0xc3c406802d0516 0x876406802c822b 0xae217ac807120d 0x1abc12c86d91172) (w 0x13fc66d42b98662 0x1bf46e28f7f0842 0x10c4597822d006e 0x2f9c4748b970516)) (q (w 0x2a1c1878803005a 0x2d0c2d54037822a 0x29140b38a5716ce 0x5740b38a4486a7) (w 0xc3c704803686c3 0x17ec17c82ca806f 0xc6c2ca825d12aa 0x23640cb87a306da))) (q (q (w 0xddc12e89f886ef 0xc3c46c819706da 0x2b7c0164377806e 0xb21c0c6150c3e) (w 0x1ca1c6c7a3115e 0x2c0c3a54073846e 0xbac522439391ee 0x353a130c2611c12)) (q (w 0x134453d83130e66 0x2d0c6e1876b0322 0x1e8c52b835302e2 0x59c0dd8009001e) (w 0x15241c9867a82e3 0xbae2d385ab0c86 0xd8c12e85fb0629 0xcbc0b381bb037e)))) (q (q (q (w 0x8b41bb8261001e 0x454187803711b2 0x233422584e48627 0x24ec44b823100d6) (w 0xbac235848f00ae 0x3ac0b385c70a76 0xd4c3b9817085d7 0x654189878305d6)) (q (w 0x258c102838d0f46 0x6ec0df8009134e 0x984007832f02ce 0xa2c531838106ee) (w 0xdc70488d9045a 0x16aa0b8c115061e 0x5c40d0804d0642 0x1e8c1bb826102ce))) (q (q (w 0xde1878115006e 0xbea08ac2e50049 0x1f9c1ab834704ba 0x151a0b8c36d040e) (w 0x1d0433281958a3e 0xffc1ab42618fea 0xb96401808c8517 0xb92145c28b06d9)) (q (w 0xb2a172c36d02e2 0x1adc4f2817b0512 0xc0d087bf04ba 0xb942b089230bda) (w 0xc6c3f380370b0a 0xa2c116817106da 0x32ec016417b868e 0xd5c103817b0513)))))) (q (q (q (q (q (w 0x1adc66489e482f7 0x1efc04982e50006 0x8dc18d87e7006e 0xdb40bd802b0516) (w 0x81c14481710d8a 0x2a1a049c7e718ce 0x24c169880303ea 0x81c14487d102e2)) (q (w 0x5c613680c48127 0xff20bdc02114c5 0x1b140164289845a 0x3744a084930e56) (w 0x48c08f80370b0a 0x1b12145c3ad0126 0x178c4db822d11b2 0x16cc02788dd1542))) (q (q (w 0xeb404980eb142e 0xdc012849b0516 0xb4e35d80028517 0xa2e11880370516) (w 0xa2c59685f10439 0x23bc24d8093075a 0x48c2778b2c843b 0x1b9a145c0370126)) (q (w 0xa2c0498123043a 0xbae401802c85cb 0x65c46c42e585ca 0xb945338b8105f7) (w 0xb9604981230516 0x943be854d1651 0x24c091811b01d6 0xdc1d6847305ca)))) (q (q (q (w 0x65c5c08ef48237 0x24c01b8585045a 0x2a844a588d9032f 0x24c075804f11ba) (w 0xb942d9854b075a 0x1f044dd4313806e 0x252c32781970626 0x46c02788dd1542)) (q (w 0x16cc2a5809301d6 0x46e1d6803705ca 0x65e54387e10005 0x279403c825916e1) (w 0x295c46a80030d6e 0x24c087811f006e 0x46c172821d0d2a 0x1ae415c823084b3))) (q (q (w 0xae612c811b0d7a 0xae40018023136d 0x6f40cb894b0c9e 0x3ac02788dd1542) (w 0x16cc2a586950126 0x46c01b821d05ca 0x26bc01b400384b2 0x13e03c82308047)) (q (w 0xdc5bf8bd9150d 0x24c087811f148a 0xa2c001802314e6 0x48c48882ea8047) (w 0xdc04987ad0b0a 0xde0118c770006 0x3dbc53b82fb0f6d 0xc0118c77006e))))) (q (q (q (q (w 0x5c44740038126 0xe52011c3390462 0x127201bcc6f1006 0x8c5718331172e) (w 0xc3c089bb029e 0x31dc0de8a770b66 0x1e611687c08047 0x31bc30f83ad0046)) (q (w 0x78c0e54023806e 0x382412b40379052 0x8e3d680230127 0x1eb401180250125) (w 0x382463a84908047 0x1eb4704874e8127 0x31d4011851b0126 0x24e36e82308047))) (q (q (w 0x20341158e2d1511 0x3b1474f83891e86 0x2a1c50d87ab0a1a 0x2862087c1670046) (w 0x3b3450b880d1bda 0x6ec7628e9f0022 0x2d640b380230f46 0x20344e58a188237)) (q (w 0x10b439489d4823f 0x47c1c4822b080a 0x1f74542411f8346 0x151c307811f1006) (w 0x35045a186691e86 0x3ad47628cf51d3e 0x1cc08d810f0046 0x58c57c8b5902ce)))) (q (q (q (w 0x1eac4038a16823f 0x2d6408d810f023e 0x8040b18af90046 0xda087caf916b2) (w 0x1bac44888991552 0x1214118801704da 0x644695857b12d6 0x18944018a870376)) (q (w 0x3ac102800307c6 0x26dc378899f0342 0x804539879502c6 0x59c01181a3021e) (w 0x141c56240178a46 0x15ec4e586690022 0x148c00b8a851a2e 0x19a200bc02302c6))) (q (q (w 0x58c02c852b1396 0x1e8c5438803150a 0xde011816719ea 0xdbc5db87fd051d) (w 0x8c5438803150a 0x5c67a87a3006e 0x5e0b38201021e 0x200c5428d17156d)) (q (w 0x2b247708eb7150e 0x5e0b38023002e 0x2e35b8ed70015 0x2b247708ab703e9) (w 0x1da01bc01702ce 0x272c55b81bf0ec2 0x11a02cc1f51c5a 0x58c57c80590376))))))) (q (q (q (q (q (q (w 0x15ec00b81670de2 0x396474f4047806e 0x181c6a08f430c7e 0x1660b386f102c6) (w 0x17443d786410cf5 0x18c44068f4514b2 0x197476280110016 0x185430380590f46)) (q (w 0x1cc1008643008e 0x1e2c0b381a3040a 0x43c00b839b0ef6 0x18ac008400b8006) (w 0xdc0fa80478c62 0x5c0058ac91d6e 0x8c2005c23d02ce 0x29345f140179712))) (q (q (w 0x1b04670871919de 0x16627f8740806f 0x197439287691d15 0x1de0a78b3880e7) (w 0x1d143ed87c91181 0x46e0bb8388821f 0x2b0c0a78dad1149 0xcac170411f8c9e)) (q (w 0x58e2fd84348247 0x8c11981811e69 0x267c10a89808303 0x3a8c4028906832f) (w 0xbd472189048343 0x68c192893a8347 0x138427684e70886 0x1b9411841a3920a)))) (q (q (q (w 0x78e4868230837f 0x3a6a10ac0010afd 0x201c5bf421d8006 0xa2e2f283ce84b3) (w 0x25aa15cc95d0049 0x1e9438842e58a3e 0xbd63c8899c85d7 0xbfa17dc39d0049)) (q (w 0x137c60e4127824e 0xc4e3d186f685ff 0xbe218ac78b1355 0x10346f542f9881a) (w 0xc8611a886c8637 0x8fa192c3a30e1d 0x8b4289423f8b76 0xd4e3c0892c865f))) (q (q (w 0xc021abc7a30de5 0xebc4a2430188be 0xdde1d785c086c7 0x1f5a1c0c7811751) (w 0xe942ff43898baa 0xe4e35e8578871b 0xaea1cac6e917f1 0x1e2c27542bb8b72)) (q (w 0xe863c08abc873b 0x12ba1d6cacd0049 0xe9c36843b78f2a 0xf1e2f58024877f) (w 0xa2105c5d70415 0xe8c1204029875e 0xa8e1dd82a28483 0x168a0aaca3702a9))))) (q (q (q (q (w 0x172c0b243af8732 0xc9e193823082cb 0x8c2129c2530461 0xc74118425184a2) (w 0xcc61988230863b 0x8c21e4c6d90461 0x1b4c11843cd8d8e 0xcce1998230879f)) (q (w 0x8c218fc31f0461 0x23c11840898112 0x20e0418230811f 0x8c203fc07f0461) (w 0x1f4118407580ea 0x9ee13d823080fb 0x8c213ec27d0461 0xa14118427f84fe))) (q (q (w 0xa0e1418230850b 0x8c212ac2550461 0xab41184087810e 0xa9e1538230855b) (w 0x8c2140c2810461 0xabc11842b18562 0xade15b8230855f 0xa3a118c2b30461)) (q (w 0xa54146428f852a 0xa4614a8290851b 0x1b82131c29504c5 0x20340d142958f02) (w 0xfd614383908567 0xfee36a82b31489 0x26946c9833f1aa5 0x1ebc49988a70416)))) (q (q (q (w 0x93c347433f8bae 0xffe40788fe87fb 0xfec1598ebb1489 0x1a3c16e826287f7) (w 0x3b0c52244038d16 0xf4620483d0882f 0x10663d284091899 0xa3220dc331172d)) (q (w 0xf241fe42fd85fa 0x31c21fec4490886 0x291401188ff1016 0x1b5420144218566) (w 0x1c6422286aa885b 0x2e0a219c9070892 0xf3421944418126 0x98c39b86908867))) (q (q (w 0x100e198832b0806 0x78a222c8030345 0x11144838799085a 0x112422182b3148a) (w 0x10b63d084328567 0x24c59181bd120d 0xd5459d890a8867 0x247c24d85ef0866)) (q (w 0x161463b891b0842 0x2941ff44338ac2 0xff21ffc1a30866 0x68447f43fd8566) (w 0xd5446a80a50bca 0x108448f81a307fa 0xffc4798c771236 0x24220d0ca45193a)))))) (q (q (q (q (q (w 0x323a0d0c1a1082e 0x6821fec40f1aea 0x241a0d1c1a3101a 0x81442f43ff885a) (w 0x1de46354417910e 0xee401e8a2e8843 0x8452c43b98766 0x10ce2c28491085b)) (q (w 0x8c2221c2ff0399 0xfea222c32704aa 0xfee015816f82de 0x3520b7c08302dd) (w 0xa341e640d58666 0x1c643b486ab0d6a 0x31ac40f44479d16 0x12ac21d4449995a))) (q (q (w 0x1c42781b10bfa 0x182003c0db0076 0x26dc2b0849310de 0x19ec29a809a88b7) (w 0x10fc0038647057a 0x239473e8bc709f2 0x206454e88311132 0x62c01d8157102a)) (q (w 0x4041c081c5108a 0x2b9454e400781b6 0xec0038157039e 0x4040e288450316) (w 0x1d742b6400781b6 0x7400f8019161a 0x225425940198f02 0x1c0e5885511c2)))) (q (q (q (w 0x714422818b0032 0x932003c1010f02 0x2154554889505ea 0x2284558401d90a2) (w 0x1faa00fc3df07aa 0x13e414a86470e26 0xf3453940db9cfa 0xcc413282710462)) (q (w 0x239c45382f511be 0x91c00f894701b6 0x2064080818b00b6 0x28b440f8d0107f2) (w 0x239406d401f87b6 0x55e44888991286 0xfe40ab801f06b9 0x40440c881f1a02))) (q (q (w 0x252406d401f8f02 0x36e44f88a71606 0x39944b0806914a5 0x289c4d98a6910ca) (w 0x237c138801f18ee 0xf8c01283db01b6 0xfe440383390f22 0x62c1ea83df1102)) (q (w 0xbbc3f5401f8202 0x2374453894311be 0x135c300829511ce 0x7c0e481b109b6) (w 0x21343c88101003a 0xf541ef888107f2 0x26c060867a803b 0x19ea00fc8330c8e))))) (q (q (q (q (w 0x72400f84f50fca 0x239c581885911ee 0x743aa86050ad2 0xf7c08087810316) (w 0x2ac41ae401d909a 0x21144218b5d1552 0xca40fe8863003a 0x1e0409b813f0672)) (q (w 0x761ef83d50202 0x1a00fc6030361 0x4ec1cc8217003a 0x25f40118a26800f) (w 0x2d9c69d401d98ee 0x13a426f858514ae 0x38c239846c8137 0xdf206dca5714d6))) (q (q (w 0xdf209bcf1b1c82 0xb0a09fc3ef0f22 0x7c3ea884f05aa 0x72c0e787550a9e) (w 0x2a141ee877d18e6 0xfb41f489b710de 0x4fc543813707d6 0x24fc4298a79044a)) (q (w 0xae453588431552 0xe7c0c288451606 0x267c0be83bd032e 0x1bfc2308692803f) (w 0x2ce06880b2826f 0x143c16d802f04c5 0x44c1402f8d22 0x4fe12982ae81a3)))) (q (q (q (w 0x46a0abc04f0015 0x6bc742411b8502 0x380431680c2832f 0x702061c977032e) (w 0x6e407440a38146 0x33940c68d9481d3 0x6363b5876d0f96 0x65e24582850cd5)) (q (w 0xa4a0d7c0831f9d 0x38f467a41b19d8a 0x245bd800a8373 0x11c56841c98aaa) (w 0x11e2aa8eb51d6e 0x19a40fec529169d 0x11e37e8be7008e 0x55e004855502ad))) (q (q (w 0x93622b86d71d65 0x8c214ac5231f7d 0x15540dc42b9848e 0x1240268cf48373) (w 0xb0e04987ba857b 0xada16ac24f0fbd 0x339216dc283079a 0x33920c6c18d0326)) (q (w 0x5220adc15b069a 0x24c591414986e6 0x12e426185a48327 0x95438086930e8a) (w 0xbbe2ad865713f2 0x1b04208836708b1 0x1a0459785f10e16 0x14745a842f58dfa)))))))) (q (q (q (q (q (q (q (w 0xd3620a85ae8653 0x109a1b9c3290a7e 0x311c7bf42a7854e 0x142c1c782810506) (w 0x38b438281231662 0x1eac19884310456 0x1e8c5cd437d82d2 0x6c4e7881687bb)) (q (w 0x1c5c21a8919040a 0xbcc1a083e71106 0xdfc1bc870d0a32 0x212c453838d02e2) (w 0x1e1c1d387af1266 0x22d413b401b84da 0x2a7a13bc409068a 0x9ae3bd83b104d6))) (q (q (w 0xbce0dd84bb0541 0x27e4198825305ad 0x9240a281548683 0xbc40b8829d0086) (w 0x1cec3a2870d0616 0x9b44948b7710f6 0x1ebc49988a71716 0x10e3bd878b0736)) (q (w 0x339c0b484950541 0x17ea14ec6570ab6 0x10c4409837984a2 0x1aec00d438d8662) (w 0xe345ec801b94ea 0x42c45a8a190276 0x1e8c3bc85c9148e 0x158424883dd1372)))) (q (q (q (w 0x25942048d42871b 0x4041df8a1f1432 0x26e43bc85c9041a 0xfb62b0849107ba) (w 0x1ee147807b15e5 0x19ec19180bf1e8a 0x79c0f784351a86 0x28643678b8b07ce)) (q (w 0x260c1e881670466 0x229c42588fd07da 0x1aec54f89331262 0x26e43d187790b92) (w 0x1e1c2b0849107ba 0x2d7457641e794ea 0xfc41fb82c1108a 0x4ec69481ab1496))) (q (q (w 0x2e5c4c188bf041a 0xf441988a190672 0x1de42e48a7d03ce 0xf744dc81c70f46) (w 0x28620e3c5610922 0x71c1cd81e787a2 0x71e2b084910f46 0x26a4008850900b1)) (q (w 0xe340e38719149a 0x124430a863d0686 0xefc0f340598ac2 0x1de42e48983117e) (w 0x12441ee89b90f46 0x19dc5cb81e78ac2 0x20346c78811038e 0x4ec0b883c8838f))))) (q (q (q (q (w 0x42c45a8a19074e 0x1c3438c8a75038e 0x17243a287410d6e 0x158424883dd1372) (w 0x82a0b8c80d1b1e 0x42c45a8a19074e 0x26e43bc8bb1038e 0x363c2b0849107ba)) (q (w 0x25945ec880d14b2 0x137c0b885410a86 0x59c2fa428f901a 0x25d429e8ab50b5e) (w 0x1d04008851d0cba 0xa160c7a31352 0x363c5d885f5038e 0x1e8c32b8ef90e32))) (q (q (w 0x1eb4160871f0022 0x390c2b08491051e 0x2abc18b41c7901a 0x130c4c180910266) (w 0x71c2f0854505e6 0x3be416883e71432 0x195c3e587f913f2 0x5c400887870e62)) (q (w 0xb0438c871f14ea 0x17246c787ad051e 0x390c2b084910f46 0x195c32a4171901a) (w 0x124437f8011038f 0xa3e4068d8f0ac2 0x7840b3813106c9 0x1f342d782dd05be)))) (q (q (q (w 0x1fd455a89f90eda 0x13a438f865d091e 0xa3c3d18009001e 0x1642b0849102e2) (w 0x20444068e431b1e 0x82c50c4059900e 0x4c608588b50776 0xf4468e826d1431)) (q (w 0x172403581310762 0x1aec3c387a30ef2 0x12441ee89b914ea 0x59c03d41318ac2) (w 0x286203dc7a307a2 0x19c45a8d1d0852 0x1ec4c181e70776 0x1aec107813114b2))) (q (q (w 0x1c7c4b280bf0f0e 0x2934441833514ea 0x16418583310646 0x26e43d187790b92) (w 0x363c2b0849107ba 0x1a4202cce43101a 0x46a03dc6ff0606 0xefc57a40bf8812)) (q (w 0xa9407d812f040e 0x1de42e4810b005a 0x46e4d085610922 0x10841ef844f1e8d) (w 0x24ac58181c50ace 0x41c577839b019e 0xe45238bb10236 0x268407687a30b92)))))) (q (q (q (q (q (w 0x2fc50c833114b2 0x1ab208dc5610922 0xf3414289a903b2 0x1e8c198811b0e32) (w 0xa8a08dc5610922 0x1afc3bc80fb042e 0x1d64133837a825f 0xf445e384211432)) (q (w 0x229c5818b770496 0x24a45e283df07aa 0x2d6c13589331256 0x4bc10e81070762) (w 0x1afc5ec8a750f0e 0x29f45238a590236 0x12443d180250b92 0x46e4d0856101da))) (q (q (w 0x231434f84d508f9 0x205c3ac826f0876 0x92c5e385670842 0x24a45e28b0316ee) (w 0x2a7c1ef83d51256 0x172408383b104d6 0x4c635d87870ef2 0xa844dc8c0b06a1)) (q (w 0x21dc099813b04da 0x85c1dd8bbb1432 0x4c408588b501f6 0x2f6453a87870d76) (w 0x172401c8a7d148e 0x2d0c24d80250ef2 0x3c2b084910012 0x27e4029844481f7)))) (q (q (q (w 0x300c00886570542 0xcc40df807d12b2 0x268408d8b4301f6 0x1584248805901da) (w 0x390c6c7880d100e 0x136202cc009001e 0x17542de898302ae 0x3b66c7880d0b62)) (q (w 0x3ee0df8719032d 0x93c16b804b0561 0x4ec4c1411b8662 0xc544af85dd1ade) (w 0x14c13e80570362 0x28642aa87a304ca 0x257c1058d6e80a7 0x1d4024898312ca))) (q (q (w 0x14c15b804f009a 0xe6c5778933114e 0x1ae434a80bf1432 0x193c03b40498ef6) (w 0xadc4dc8265009b 0x11e4068804f168a 0x14e1cd8aef1252 0x10241408475056d)) (q (w 0xc1c23980531432 0x46c35c8a650092 0x3b40108a590662 0x20344038d8f14ca) (w 0x70c02882028093 0x66c0b987cd12be 0x2bd46b7840f07ba 0x1463d1800f1372))))) (q (q (q (q (w 0x203403783c90091 0xa41bb8fc48093 0x11cc6bd86a70cf2 0xa47b080d08053) (w 0x24c4278884b11a6 0xbac5ad80111266 0x1aec3c3880d116a 0x14e2de840f08a2)) (q (w 0x15e4cb86430725 0xd5410e8aef1252 0x11cc0298a19074a 0xc1c2de802114b2) (w 0x363c40389b900a2 0x1aec4068a65148e 0x30d476640518092 0x2d6c50c817f1252))) (q (q (w 0x1e1c068821d0e2a 0x11cc32785d10d76 0x14c1dc8f3080a7 0x18cc6bc4053860e) (w 0x1974008806f9a56 0x114c23582a112be 0x234c41089a11186 0x35c07e80f90266)) (q (w 0xa8c6b5893101d6 0xe4523877b16b6 0xe603683bb14ca 0x35ac421874d1059) (w 0x2864136813b0b1a 0x8340368039116a 0x79435d87870776 0x1d0201cca590ba2)))) (q (q (q (w 0x1c3408e86e30806 0x1bfc756857b0cfa 0x34ac2358ddd05e2 0x16ac5bb8a190022) (w 0x24a40e483131d3e 0x260c5ad85dd02ce 0x1e8c2aa8039043a 0x8452c85d100a6)) (q (w 0x1e1c5328009001e 0x1445ec8a750d76 0x1640248bd914ea 0x390c6c7880d100e) (w 0x2fbc29c8b928013 0x28640108a5908e6 0x2a8435d864f03e6 0x16f41d88a9f1252))) (q (q (w 0xa4476640398ef6 0x15a024c161182e 0x2864216892908e6 0x2a7c01c89b90092) (w 0x1dec2de86950d76 0x8401b40398762 0x34410e803914ea 0x126c01b403994ca)) (q (w 0x234c01484168093 0x1b449989311096 0xa45ad803c8053 0x11440cd81cd09e2) (w 0x28644dc8d210f4a 0x12453a83551e62 0x16f43c48a470d7e 0x2418380390772))))))) (q (q (q (q (q (q (w 0x203472188071b1e 0x20347218a65085a 0x1acc4d481cc8053 0x10b453240398e32) (w 0x229c09986ce807b 0x17744998a190372 0x260c1d88b5b188e 0x29d43c3849b043a)) (q (w 0x26e46b783fc8093 0x20bc19f813300a3 0x1e1c24d8a7d0ef6 0xba419282cf04da) (w 0xeec036887b1536 0x229c35f892916ee 0x79430d40539266 0x1663b6836880af))) (q (q (w 0x14c27b805715ea 0x212c43d8325048e 0xeec53a849b1266 0x162029c7a30092) (w 0x7941ab8af504ba 0x2aac02b40598f46 0x13dc02c89b91b26 0x14c54f8b5b0e9a)) (q (w 0x29d43c3849b04da 0x14e3d180490776 0x14bc32b85991b29 0x2d6c27b8d5b0722) (w 0x10243c385550f46 0x18cc2308d7880b3 0x197432b89a1039a 0x3ac3958c8f01f2)))) (q (q (q (w 0x8342c6818b0266 0x1de20483bb1372 0x1dc0f2817500a1 0x286402c89331096) (w 0x29d4024806d00a6 0x364a024c49b0f46 0x35ac554874d0852 0x1e2c02b820d1086)) (q (w 0x35bc0204053874a 0x1b402940579372 0x32029c6bf0936 0x17740408eaf05fe) (w 0x155409980531306 0x3a7c221405980ae 0x1de2aa89830bba 0x1dc029c13b00a5))) (q (q (w 0xe2c50c805700b2 0xf402487191352 0x10b201ec7a314ca 0x2994014803d0ba2) (w 0x390c6c7880d100e 0x1c6414840298012 0x33943b6831b0fee 0x1e8c2048ca902d2)) (q (w 0x197460a81cc807b 0x1c644d48a4d1aea 0x492024c5610922 0xf4024840d051a) (w 0x1262b084911306 0x150c14f806b12c9 0x1ec52c8741048e 0x19740e68c030dfe))))) (q (q (q (q (w 0x26a43fb87fb0ed2 0x10a02bc7a31106 0x296439987350742 0x302c37f89b9086a) (w 0x26840e683dd0466 0x1d642358bc70542 0x1c3438f869d0d42 0xf9c367813300ae)) (q (w 0x229c43d8b0316ee 0x24cc4958929073a 0x29d435d8a9f04da 0x28643c583390092) (w 0x8744c183b1007a 0x943bc85c914fa 0x10e2b084910f46 0x66c3b5842f0901))) (q (q (w 0x2bd46b7805106ae 0x314099813b1372 0x1c6453a86bb04da 0x1261dd87a30e1a) (w 0x14c63186d714b1 0x1fec32e8d6f039a 0x172402488831352 0x1262b084910f46)) (q (w 0x4ec52c8f090035 0x12420789b900a6 0x1e8c3bc85c9148e 0x73200dc5610922) (w 0x300c4ac8745038e 0x287c4b283350a8a 0x29d454f89331096 0x4041dd838b0dae)))) (q (q (q (w 0x12443bc85c901ba 0xf744dc40498ac2 0x26fc097820d1342 0x4041c58a750f0e) (w 0x158424887790b92 0x296413b806d0776 0x11ec53a40498092 0x286402486b70d76)) (q (w 0x201c01480430036 0x247218d8f101a 0x25642fa89748037 0x35cc4d48c63039a) (w 0x12441988719079a 0x1c7c4ba87428053 0x17ec12882b08087 0xcc41e884310526))) (q (q (w 0x4041d989be8093 0x259404880690092 0x1c8437f87450a86 0xc4c02181cd18c6) (w 0xcc452c8bb10bea 0x12443d187790baa 0x15840148a750f0e 0x300a021c7ad02fa)) (q (w 0x4ec55740538662 0x2bd450c83e7041a 0x195c3e582d10ff2 0x15e2b084910f46) (w 0x175402b80530399 0xcc44ac8a750f0e 0x26a463181cc80a7 0x256402980490e42)))))) (q (q (q (q (q (w 0x12443d183310086 0x1eb40be85610052 0x845d840298792 0x1e9423d83d08087) (w 0x35bc6ab80508093 0x50c09d84d90f46 0x363c40688070266 0x1c64149844480a3)) (q (w 0x21240c4805b06e2 0x17ec2068caf114a 0xecc2ea833107ce 0x14e0248a190f16) (w 0x350c4b280690859 0x10c1c48d6b1342 0xecc3bd85d50e32 0x15e0248a190f16))) (q (q (w 0x10c21986371e3d 0x1f2c1838fab14ea 0x1fec77881cd0cae 0x14c02b874318c6) (w 0x1e2c1d985d50662 0x26e2029c0491432 0x14c048820d1312 0xf240248a1900a2)) (q (w 0x6c0148a6502fa 0x390c4038d8f0012 0xde41b64049901a 0x299402484f70862) (w 0x2440688070052 0x390c6c7801b0662 0xab457c82608053 0x1fbc3f9873d037e)))) (q (q (q (w 0x8dc2188b450fe2 0x2b22024c3310872 0x3ca028c5dd0102 0x227c05580a916ba) (w 0x1441838ac3023e 0x94c0d185590092 0x29f4523824705ba 0x26845a289b90412)) (q (w 0x25942fd83e7172e 0x28641cd8439046e 0x12619884310812 0x1e84223846b1725) (w 0x32c4528043177e 0x16f4687864f1586 0x10e50c839b1372 0xd0415783cd0801))) (q (q (w 0x13642aa80510106 0xcc417c8b450086 0x363c20483e7101a 0xb8428187408087) (w 0x6fc0ca40518e0e 0x144380873d0e82 0x17ec02480430fe6 0x2421c8431046e)) (q (w 0xa44c18807043a 0x20346c7801b0662 0x17ec21840439c86 0xa7414940498662) (w 0xe43dc82b7039a 0xcc40df808f12b2 0xabc12380ce8073 0x10c420484011432))))) (q (q (q (q (w 0x2ec44d081070b92 0xcc45cb82f90072 0x91c1e482b080a3 0x56c50c8293019e) (w 0x2ec402880830346 0xe44d081070b92 0xe61988b9705f2 0xb240e6865d088d)) (q (w 0xf3423d8c631352 0x1e8c02480390e32 0xbe40218a650922 0xcc4014821d1306) (w 0x390c6c780090036 0x1c2a004c80d100e 0x158400dcb2f0be2 0xa404686ec8053))) (q (q (w 0x31f414a8f7a8073 0x20c0cc816f0346 0xa9c1be4043809e 0x5a420d827b0556) (w 0x313c11540498f56 0xe3c65482af0eda 0x1eac24d80430092 0xcc4263885f02d2)) (q (w 0x2c0c08285668087 0x33c57782471256 0x63a024c5170fc2 0x23c15b86fd05ee) (w 0x12743108049037e 0x106c4d183310006 0x6bc099831480a3 0x2be415782b304ca)))) (q (q (q (w 0x334462e40538bba 0x68c4b381110a76 0x14c02d80830112 0x24cc49888a711a6) (w 0x8f43f08a5b15de 0x23453385dd02ae 0xe40218a1b00a2 0xe600185170662)) (q (w 0x1f841368d970739 0x2f9c376802114ee 0x286c1d8808d14ce 0x1272021ca310006) (w 0x2e2c02483e70bf2 0x17c45978a770c2a 0x229c2b08be70036 0x286c57789330006))) (q (q (w 0x159401c80430006 0x2428b81f51462 0x29da028c8071022 0x158402886bb0036) (w 0x159401c85170086 0x244088a3103ea 0x328c6364043900e 0x2a7c5e282471efe)) (q (w 0x41c37e801b14ee 0x1dec28b85610c42 0x272c75240518762 0x299c2aa85dd0a1a) (w 0x217c00a823300a2 0xdbc16c81690f56 0x5f400180390086 0x201c4088a310aca))))))))) (q (q (q (q (q (q (q (q (w 0x3e1200ac00903ea 0x1afc3bd82a30dda 0x10e07c82748073 0x8344d180451375) (w 0x3b1c0fa4051842e 0x8452d40538012 0x268c07c803900af 0x299c028808d00a6)) (q (w 0x28c40fa8015130a 0xe640380091022 0x2cbc3b4876d0445 0x7d401c8cbb0dfa) (w 0x201c0048a67011a 0x15d415e82ae8073 0x68c3ee88ab04fa 0xd94095876d068e))) (q (q (w 0xcc41b5882506da 0x2465d81f480a3 0x1663b48c0880a7 0x240fa808d00a6) (w 0xca41a64053900e 0xe41e4805280ef 0xf3413f867e8073 0x19a4337843080a7)) (q (w 0x15843d685f50b52 0x1dac19884e309be 0x6fc252407b8ec2 0x367c1d38a1a8103) (w 0x14c7c287e11776 0x1f2403d82cb0266 0x1de428b87610ed2 0x2d7c4d182170786)))) (q (q (q (w 0x1c0c1988081130a 0x1c0c00a85650fb6 0x204451881f50072 0x14b203dc8070012) (w 0x13fc3a28741079a 0xcc403d82c51c5a 0x137c40388111462 0x1ee00481f50e06)) (q (w 0x300c7c2812f14b5 0x268c03d8be705ea 0x2044518856516be 0x2400a898503ea) (w 0x3fa203dc039100e 0x97416583251b3e 0x14146e28a5b048e 0x24cc43d85610be2))) (q (q (w 0x145c1dd8a77153e 0x12469040898ef2 0x268c33b820d1a86 0x28c452d812f0546) (w 0x259c35d8f851022 0x24cc4258101143e 0x1de41dd8a77153e 0x26ea024c8070a2e)) (q (w 0x286c417813b10ca 0x259c024849b098e 0x212c0448101143e 0x145c53b8a9f1266) (w 0xeec3bc88111462 0x2f9c00d8807130a 0x7d440388111462 0xe42b080150012))))) (q (q (q (q (w 0x19443e387da802b 0xf2439e87450a42 0x1ec0fa83310dfa 0x20440048a31002a) (w 0xd41314009900e 0x1c041938744802b 0xd5450c40358792 0x340d1403994ea)) (q (w 0xd4a006c0130022 0xd8c51c401187c6 0x4e4a5875d0aa2 0x12602780830565) (w 0x1ee1408177033d 0x1dac7708e070b49 0x20e3d187f90ff6 0x32044c19b0019))) (q (q (w 0xbbc00640918172 0x6fc19889591806 0x4ec65840a98f46 0x66c3dc800c8157) (w 0x1e8c4ac840f06ae 0x2fe3858ade8173 0x1c644d480730019 0xb2c1a3836880e7)) (q (w 0x18c12780531316 0xffa062c3cd0d02 0x14c74482cb069e 0x18c12789c7125e) (w 0xf343d087e30d02 0x318c039405381f6 0x18e1988719079a 0x22e324808b11ad)))) (q (q (q (w 0xbf2065c409086d 0xd62067c12517b2 0x8fc00940d18672 0x3e246d2401380da) (w 0x3201ec409007a 0x6cc15940d78c56 0x28403a807f03b6 0x3761998a1d0c66)) (q (w 0x1254101800f0385 0x119a007c4bf12a6 0xf7400740ed8242 0x1e8c45682c71932) (w 0x35d404182d10f96 0x3e20487fb0e3e 0x35e2079c13b1239 0xf3439f40fb9a56))) (q (q (w 0x15f44ca84a6820b 0x13242db808709fe 0x15542438d85099e 0x386a043c4550bb2) (w 0x24406941118792 0x32048c227143a 0xccc50e80910a7e 0x46e02d8091844e)) (q (w 0x18208fc79d03c5 0x185408f812595be 0x2e74006411f8846 0x1d1439e87690e46) (w 0x4be17f893a8257 0x2632098c42300c1 0x2c9449d4157823e 0x282469880c312da)))))) (q (q (q (q (q (w 0x166a0adc5550bb2 0x203c1ec4161823a 0x4ba08fc11f02ae 0x1854092412f8822) (w 0x4964078a850846 0x1da460480150d15 0xb1436a86fd156e 0x185453a80159136)) (q (w 0x49463b880f023e 0x299456f8a6682af 0x203c092880b16ae 0x185400a41698c2a) (w 0x2cd41868268802b 0x19d425a846f111a 0x21e446883d3161e 0x62c422884716ba))) (q (q (w 0x1ecc2ed86bd00da 0x260c36a82210b96 0x545238a7d117e 0x187430b879d0752) (w 0x4940ab81691c12 0x4aa00ac11f101e 0x367a08fcab70dfa 0x1f1c08f4125863a)) (q (w 0x226c1988ab70792 0x2d7c0c889f88257 0x28405941579c5a 0x2a3a050c2290a86) (w 0x151a059cec31e0e 0xb8409b8521013e 0x1c0412a80350e7a 0x2d201ac3c90662)))) (q (q (q (w 0x7440b141378fa6 0x1c843f687710596 0x1bfc63180fb08b2 0x17ec0c886570cba) (w 0x56c1e4803513f2 0xfdc59a40358662 0x198c2e6862907ae 0x17320b1c13b09ba)) (q (w 0x13740b1866307c2 0x14cc14b41638276 0x1e541db816308de 0x58e10683390276) (w 0x298c3128035133d 0x18547838a850c3e 0x5451680b3150e 0x33c53940359d86))) (q (q (w 0x29e450b81630862 0x26040368d091486 0x1db402a8c8e82d3 0x31fc168838b12be) (w 0x1e8c0ef81690812 0x26040ad8df714ae 0x27e419583dd136e 0x1c343a9827880ab)) (q (w 0x2ddc3fb867d06b6 0x10243488d1116ba 0x92c3e988451086 0x62c50b82470492) (w 0x29cc0758163026e 0x118437f812f01f6 0x188c3bf8a4314f2 0x1b46fb87a30c32))))) (q (q (q (q (w 0x187c531815b14ae 0xf744db820d0c2a 0x18944cf8015145a 0x1540c886570cba) (w 0x5451686190c46 0x267c4c080351a12 0x298c0598a870c4a 0x18547838a850c3e)) (q (w 0x293463140559d86 0x29cc039c71900e6 0x295c02a86b70d7a 0x2cc543803502b6) (w 0x187c3128a63133e 0x3b0c5168f07150a 0x258a00ac0150c2a 0x3c1c54240358e4e))) (q (q (w 0x267c2aa816080ab 0x15430f862514c6 0x540be86150b0a 0x21a00ac0151c12) (w 0x35541e7865f0cb2 0x14ec6dc896280ab 0x1fa4480867b010f 0x85c0c286291096)) (q (w 0x3e40bc89b70732 0x1bf44b98d168167 0x3ee198812b0792 0x197c19487610b5d) (w 0x4cc3188d170fb6 0x19bc314889b0e0a 0x4ae2aa83e70816 0x4de22780651399)))) (q (q (q (w 0x1c31483e70165 0x29e400a8585026e 0xe6407c82171486 0x3ec5318be9000f) (w 0x2ce4648795133e 0x1c1c11780810205 0x66c0d3893b03fe 0x1984207845106ae)) (q (w 0x20a44db818b0396 0x4cc09d87a31092 0x2b2c0d58a871132 0x2a143bf83e31006) (w 0x85c19880150166 0xe6419c899f01f2 0x37dc010841e8103 0x345a040c0810167))) (q (q (w 0x8ac716870506e6 0x15543d583310862 0x8ac1c3813e826f 0x4dc63f807f0862) (w 0x150c7bf407f8662 0x1c1412d852d0e82 0x10c411584051c5a 0xcc46d0823900fe)) (q (w 0x256c173407f90be 0x4de19881bf0a8a 0x1fe3d583d100fd 0x200c5438661001d) (w 0x200c1e88a86801f 0x285c03f8a850f56 0x1fe4c08a730102 0x1d0c18480b70a8d))))))) (q (q (q (q (q (q (w 0x9fc38e81d918c6 0x4cc2ef4081879a 0x12340ec85af04ca 0x18c468b81030cbe) (w 0x4ac040889b1b72 0xce41e687a70aaa 0x368450b87910732 0x37dc0318a870662)) (q (w 0x2040038a628103 0x3e410b8a571bee 0xcc46d08a170f22 0x6a003c063150e) (w 0x26044cf800700aa 0x1d41fd400780fe 0xb6c42f82b10472 0x1561e683310506))) (q (q (w 0x15450b80b302f1 0x267c07c8007136e 0x1fc0318a871302 0x1fc0318a87151e) (w 0x349a02acbe5000f 0x5e43148a8707ce 0x298a03fc13b041a 0x29ca040c10101f6)) (q (w 0x1fc543879500c6 0x314c44d407f82f2 0x107c0df8635162a 0x26da05bc5b11bee) (w 0x2045af805500fe 0x26041988007016e 0x68c140838e80ff 0xb845fd825318fe)))) (q (q (q (w 0x7540eb81d31662 0x10c41158e2d0e0a 0x1fc50b87ab10be 0x3203fc0070662) (w 0x2202040c6330c5a 0x19ea05bc3d707c2 0x40c29d80c903e2 0x3264b1820d14ae)) (q (w 0x25dc06186330019 0x1122061c5d902b6 0x16c5318c91004e 0x3240df82310186) (w 0x91c13282730632 0x20741ae8d931112 0x20e44808d43110a 0xfdc5ae8b031552))) (q (q (w 0x210c423884b07ce 0x18a41eb83e1108a 0x29e400a85cd030a 0x1dfc19884231486) (w 0x4ec10683990672 0x2a1c0318a730f2a 0x2dc5da40279006 0x3241fb8319059e)) (q (w 0x2aa441c89011d52 0x210c423884b16ba 0x29e44b185d3108a 0x295c09d83990efe) (w 0x5e11a80168193 0x7040c880e512bd 0x17ec04f80cd0066 0x222c0648235002e))))) (q (q (q (q (w 0x295c1db8cfb1032 0x3f40778a630186 0x5401380eb0202 0xce419884231486) (w 0x29cc3ca820d0732 0x26dc4018a8700c6 0x37dc061841e802f 0x1544018a87002e)) (q (w 0x1fc54280071302 0x1eac03183d0800f 0x2a140038a170d8a 0x2d94699400780fe) (w 0x203c0308a85002f 0x4ec22d4027945a 0x298c407801f150a 0x26045168015004e))) (q (q (w 0x142c25f87d8803f 0x150c06a810501a6 0x6ec11d893b0e06 0xccc0308d6d16ca) (w 0x62c4b1813300b6 0x2a1442286c91496 0x298c2fa880f038a 0x3e400f8a17004e)) (q (w 0x34f400a899f07b6 0x26040038a2d0442 0x36ac56f401f94ae 0x184013ca8516ca) (w 0x7c5168033901e 0x2ac22d401f800e 0x225449b40559a7a 0x72c166831110aa)))) (q (q (q (w 0x7a40f688670856 0x62c01d83db0c86 0x2c4c0e7406381f2 0x19ec29a80c1014e) (w 0x26dc09a807100c6 0x6402a8a171ada 0x2114525818b0076 0x1e041c081c51176)) (q (w 0x184542801714c6 0x541ed80f9101e 0x88469e8a4314f2 0x267a00cc49b145a) (w 0x260400f80190066 0x26040598007145a 0x663d18af6800f 0x285c13683f30481))) (q (q (w 0xca45398c990f1a 0x18c468b812f0cbe 0x1bf45f38b2f0c56 0x210c5548a4314f2) (w 0x2a1c2aa806d0316 0x274091401f802e 0x1c8c63f82cb04be 0x2cbc6e28d1700ee)) (q (w 0x1eac2aa86fd0e82 0x14c429d8963066a 0x194c0bc867b142e 0x5c543801f136e) (w 0x62c4258901002a 0x7e07c821700da 0x112c3ae814d18d9 0x298c3c089c30ad2)))))) (q (q (q (q (q (w 0x2c0c5ae8015003e 0x85c036818b108a 0x11c440a401f81f2 0x3ee448b83950d3e) (w 0x29cc37d81ad0d7a 0x3c1c584fb136e 0x298c50b87d50aaa 0x1d6c19e8a870496)) (q (w 0x72c0e787530eae 0x200c0b681c50dd6 0x2a143bf83e31596 0x24fc5bb82bf003e) (w 0x2114421885316ba 0x5452b806d0316 0x3e410b8a4314f2 0x267c51685f1001f))) (q (q (w 0x7e4c080071a12 0x1d1401dc1910ca9 0xcd402ac6d71806 0x211450f89630a8a) (w 0x8453181c500c7 0x2a141f18803150e 0x54516800f003e 0x267c07c80071a12)) (q (w 0x390c542400f9302 0x1c64078061003f 0x2cc00780778846 0x1fe763800f9302) (w 0x10c41f380cf0849 0xba04ec981142e 0x116400687310c66 0x1da43e5871f1a56)))) (q (q (q (w 0x27420482d10ff6 0x1c4fc832b0e02 0xbe00783dd136e 0x1184298853b0069) (w 0x64433d86330dfe 0x295c00a802f0c86 0xf744db820d1bee 0x210c5548981001e)) (q (w 0x62c017c84b1202 0x295c0368df71a12 0xf744db820d000e 0x26040078803150e) (w 0x27632e8eb0806b 0x257c1688fbf18ad 0x195c037409f8812 0xe2c04e809f0322))) (q (q (w 0x4cc09d8a170812 0x1c684802f0b3e 0xf744db820d14ae 0xd40758981001e) (w 0x1fc5428803150e 0x7f42d2402f945a 0x36ac3b0876b0652 0x1bf45f38b2f1976)) (q (w 0x350c3218bda806b 0x285c204838b0106 0x212c227890102ca 0x26dc10685cf1922) (w 0x2a144018a8707ba 0x298c2fa8101006a 0x29e400a8a2d005e 0x1b46fb800f1a12))))) (q (q (q (q (w 0xbe4c0800714ae 0xbc037c4230065 0x1fe6a3802f801e 0x91c4fe803b0d25) (w 0x159c3ae844b181e 0x545ae8b030ad2 0x18c36b81010f02 0x2a144018a870202)) (q (w 0x84531841f00fe 0x1c6848981145a 0x1e007806f005e 0x682007cbe5133d) (w 0x236c1b0402f81ce 0x3cbc2aa81b90626 0xee3d1858502fa 0x1a031c65d0135))) (q (q (w 0xb943a0406f80f2 0xca456086890b4e 0x2f9c37e857706c2 0x24ec037804701da) (w 0x1f8c51689cb173e 0x5f45318f2f0aaa 0x11e5478585000e 0x2cbc7bf84ff021d)) (q (w 0x158451683c90dfa 0x11bc21f406f951e 0x11343ac8ae70d3e 0x23942b38bc7089e) (w 0xd4c44f890f1132 0x41c3ca8339038a 0xc14218407f8b8e 0x96c27f87410a5a)))) (q (q (q (w 0x2f9c37e8b2f1efe 0x26c1f18a848137 0x341413686bd00fe 0x1f8c023856100de) (w 0x295c4cf8a79002a 0x11e5398a17145a 0x3b401d82bd0015 0x5f479785550f46)) (q (w 0x28b400380170b0a 0xa4a005c047150e 0x5e15882d7009e 0x64447e8dc10221) (w 0xd7c4fc88990c86 0xf2400b824704aa 0x285c19c8007002a 0x2a1417c83e30662))) (q (q (w 0x2d144db82091c86 0x1e0451680070662 0x5e2e3899f020e 0x1af403f83e3003d) (w 0x298c00b8d0504da 0x29cc0238a870016 0x295c4cf8a79002a 0x272c097400b942e)) (q (w 0x5e516802914c6 0x80409780ed005d 0x15542c2817d1e5e 0x2a1c36080728053) (w 0x5c542802f9006 0x311a005ca2d0016 0x5f42c28f2f0392 0x2b416c89b6802f)))))))) (q (q (q (q (q (w 0xdbc52b801714c6 0x1c0148017800e 0x2b419789b68077 0xdbc00b803b14c6) (w 0x28b452b80070016 0x2c4c68afd0017 0x5e72181308017 0x2a1c40185f11509)) (q (w 0x28b400580a90016 0x11e010800a8077 0x2a3c51685f10015 0xac131404f950e) (w 0x24ec23189fd049a 0xf9c099809d0376 0x22445548b8b0d9e 0x1b5c2f88a850022))) (q (q (w 0x34143ca804714c6 0xec027803d142e 0x2c2f0899f145a 0x4603b8a73000e) (w 0xae543880b009d 0x38043b78dc30489 0xac01dc15313b6 0x178400886cb090e)) (q (w 0x106c005c0070016 0x2a12008ca2d000e 0x28b411988030a2a 0x2a12015c0070016) (w 0x36ac0ab403d806a 0x11bc045404796ca 0x12d433d844d08ee 0x2c0c46888fd0dde)))) (q (q (q (w 0x1af444f88a3114a 0x13e107853b00d6 0xa7c068824b02a9 0x19ec480887b1056) (w 0x1b3c0a581ef028a 0x14ec107804f1716 0xce413686bd00d6 0xcd45cb404f8f2a)) (q (w 0x298c027c04f12c6 0x542c285b10bba 0x26dc0be8a791486 0x217c6828a1707ba) (w 0x11c54280070466 0x28c456406f8016 0x6440ae836100e7 0x4742aa86851746))) (q (q (w 0x1fe1ee87a30466 0x1fc53185c7009d 0x34140238a8500de 0xf744db885f142e) (w 0x8cc008802b150e 0x290c00a8585145a 0x2c003817d14f2 0x4c4008ca5714e6)) (q (w 0x2c4078026802b 0x28b2008c0150022 0x2a1c401800b007a 0x5600380110bc2) (w 0x9e00381810015 0x23046318463166d 0x29142ae80e90982 0x24ec013821b033a))))) (q (q (q (w 0x126c03181bb0232 0x1e8c00382330bc2 0x440058015145a 0xc0432b8072804f) (w 0x59c1b08f35010a 0x1e8c1ee802702ba 0x2c5168233002a 0x4600380110bc2)) (q (w 0x4421180330015 0x56769801a8023 0x9e003800b0022 0xa600380290021) (w 0x9c542802f0021 0x2fc5424027945a 0x440148061101e 0x182013c0270846))) (q (q (w 0x2a1c4018a85002a 0x2e00380110016 0x1b2c24385e10075 0x1c00880270016) (w 0x128c16b40079d86 0x203c50c400b8562 0x564d88a6a8023 0x84c0c14027800e)) (w 0x14c9630206 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,12953264180),(2,1144053407936053374),(3,14429388853),(4,121),(5,70126183859674299409661992),(6,14631420108),(7,1116998821131255836),(8,138550679445558),(9,140707112654039586281339179267438332688488580266592242348102852633),(10,139654621479032),(11,16980574273),(12,1148555358362935455),(13,139103724798145),(14,136896043286552),(15,140204376555640),(16,1745097),(17,16711688345),(18,8322211925),(19,139654620708917),(20,46528010385273302637171533040167600148),(22,138548733771828),(23,9150625510284313206904),(24,97868145918004),(26,76473708648581585203077240),(27,1148544912935420097),(28,623991299749632836744430034969),(31,16980574400),(32,1148544913472233631),(33,76776124557366243046400021),(34,1139527816666407069),(36,689131016530862120),(38,124824837894011392767606815),(40,76472491149949824915636264),(41,1148544912061792296),(42,631424381369396858138857439352),(43,139652271947848),(44,139105067139236),(46,2089320948503085722373036492136455),(48,17047683264),(56,136352327729217),(58,79723788034088),(59,16643981377),(60,12953313433),(61,968374534258720808),(62,110510113611816),(64,121510330744989),(65,77077507502624395243356350),(67,74960522115090809147236425),(68,9408947476363593891999),(70,139649050722388),(71,110511187370024),(72,8043496574799511093288),(73,16712015912),(74,232759326963731770060076130335),(80,66498484113156975319195783),(82,16711688264),(86,5030515472806618623608389731000351),(87,136905708183753),(88,17281748995341499459411999600389816328),(90,1785000614852978234564148115701768),(91,14610384314609596538926),(92,77077581258067244876169375),(93,9371765728147973546037),(94,9408843892471847182400),(98,9076838532340676722728),(99,9408956436273848197159),(101,9408708772937080184977),(103,1148544911391768617),(107,1139532216055480524),(108,11946795060),(109,6937198167393267421107041014636569),(110,4320660849356812362560594879356968),(111,136353804181624),(112,6937198167393267421107041015103510),(113,1117010368754556953),(121,693273020434127527064704851976),(122,2535563669436711720926666868187157),(123,1121515618522071112),(125,9335169511115562352680),(129,9150485859658302169097),(132,37782178881757542298656793),(133,138546787024920),(134,314463369556566863255616004127),(137,864770297587572761),(138,1531287650819547204),(139,117107988783156),(141,8043496574799510306825),(143,9335097457371493302447),(146,106115154436136),(147,8043753310768690602117),(148,117108525670452),(150,1906764406486890619799745604034580),(151,9150625511935057764472),(155,9334957830937288777768),(164,255943100479493417313745382518411280690967333384282116),(168,16711753814),(172,9150301217023463555192),(175,93694961019345754533568543),(181,17046364225),(189,136352931709012),(198,42374254154374595812178530807709925529),(200,9408956492909435781240),(201,17114800168),(205,1148553159608090783),(209,9798992004),(219,9335052420825128099997),(222,8523538517),(223,15638011944),(238,77075773310452154306338839),(241,16712122408),(245,15168282825),(251,9335174025162765574357),(252,15503646772),(253,12281348136),(259,16845537332),(264,1017926228882333748),(266,2072790),(268,5172638437512023399232252767617180),(273,71334962280997065608953908),(274,1866199586674607837779829656305684),(288,2089306088687961815077417696567316),(289,2393557092255555536858890199359513),(295,11073388584),(299,117658012811350),(300,16644038743),(302,11611185204),(321,127005875298344),(323,106115691372596),(324,7969898769481171411079),(325,1139547609486663704),(332,139103657705574),(333,89466598329254853243879432),(340,1022565072027804383796517068822),(343,792724804889280552),(344,1044931881714614312),(346,255041944922882352690147565590),(348,8560081975004241395749),(349,37782141979262745515040793),(353,16711876648),(357,12483674284),(361,544992185599828009),(362,100615246479400),(363,1044931881580167208),(365,1040432131048800296),(369,140204511649982),(370,1117015317967151224),(373,140202430881951),(374,17282053251296826103403107055718154262),(380,17114341551),(381,1531271707766464537),(387,17114513494),(391,14362550358),(395,127556503576628),(399,11879702568),(400,106115154288785),(402,89464311009554755215458329),(403,11879686184),(404,129756265242800),(406,127557308883089),(408,12953460776),(409,11879456808),(413,963870386418819095),(418,12282388532),(420,90169886793780),(426,3800421132487614603289),(427,140202162356383),(435,139104060399829),(436,97867541938228),(437,117108995416116),(438,11007066164),(442,9150409306713055330424),(449,128108607766600),(450,9408888943310924046503),(456,1107989974219931700),(457,124825391327875845084078121),(458,4021795574921199894572),(470,287228386386983553665035608086),(471,582584350045143931915580874082809567977492),(475,2089306088687998771623656480251911),(478,9150287705672744869909),(480,136354877857879),(482,99135754527523827993616401),(483,2352974941282796569023163608047641),(484,1908776),(485,1139537713949221070),(488,1148553160346312887),(492,138555176222785),(494,1148536115432775837),(498,9408956492908697215096),(506,1107991623487373364),(512,1035932929870848134),(520,15503909071),(521,2535593389368047305812987735097364),(524,1148548759816691878),(525,106113409425448),(526,140201625485471),(527,136353669652505),(542,262474421489161483201370275844),(544,136903627808808),(552,140201625657503),(562,309511609399492896150295822365),(564,1144050652847726677),(573,1148545463832027319),(585,1139547059529613432),(587,1035945575462789254),(603,126456051982423),(610,1906764406487333341657515841339414),(635,9298118361792853803060),(638,127557107581092),(642,1139527266910634036),(663,117110270566452),(687,136902620020800),(689,138555176222774),(695,1148524019664027807),(697,3456787027693437771643881289019594200097996822),(703,1753174),(707,75567051073757820792528950),(711,12618104421207048380438),(712,12618126937555850543126),(713,1906764406486890619787100750528532),(715,475416126402667306080996106262),(718,136904768675993),(719,84627500849882925092773910),(730,139104865665144),(743,46528010385266047790837651514914447380),(745,10330505474838150430737),(751,19607897928538539447156311339269521416),(760,16980189377),(765,140200686117036),(788,2393542229418190921537392270819348),(818,122609909473438),(823,106115691282591),(835,990910679572701236),(845,1148524020335108253),(850,106115154288793),(857,1148544912331448513),(865,9408623198495705374772),(866,139654620749944),(870,693273021061321341264816422917),(883,139104932757704),(888,7969952812676565639318),(890,972894631258988692),(909,864791187838902297),(917,1148524020133707828),(931,9195003956),(943,16980295833),(955,9150409302313867870260),(961,15235055668),(973,507587455961990950708201242668),(984,1491011),(993,130869429986006400537894943),(1021,140203706269886),(1036,1787965337157812228),(1037,139102516387892),(1041,959376132037197876),(1045,3547445),(1054,1148539963052384409),(1055,9113736524087724113972),(1060,3514649),(1061,3547417),(1065,3416349),(1068,3547421),(1069,1148538315798208669),(1071,12953510048),(1074,12953313425),(1076,9408947485157673500831),(1077,10537295924),(1082,1062973771168653364),(1084,3481897),(1086,1769972931565568044),(1087,140202632143007),(1095,2089306092919866334079714331009046),(1097,127557644099636),(1101,16980345006),(1107,3547447),(1113,136902083592256),(1114,1148524020133584948),(1115,136352864346199),(1120,12953534641),(1123,127558516842548),(1128,3481929),(1137,117109934825524),(1153,9150337241971252297848),(1170,9150404802561591402519),(1181,1117012568181407864),(1183,3416445),(1189,103366958029716727928602697),(1191,86871888756769),(1196,1148545462221480112),(1215,140200551743647),(1220,140200685854865),(1221,8560307180278673342613),(1222,138555109081153),(1225,136347495620673),(1235,140200685805713),(1240,139654620708951),(1262,84628054252205135909535761),(1276,1148539965200146604),(1278,13758963876),(1279,9076667379610442629270),(1295,84628054252205135909519377),(1314,1116972980930379896),(1318,140203236270257),(1344,1112493574115811485),(1354,1906764406486890619787100750528520),(1355,3210048751587784073224),(1356,1540278906014392345),(1360,3383639),(1361,103669226351082535891025928),(1364,3383607),(1371,16980590812),(1373,84628054247701536684843025),(1386,7969862721992052097160),(1389,977365239832674376),(1409,3416405),(1425,17114800360),(1428,38387674831768577091616788),(1431,2072796),(1432,16980476083),(1436,1022566885453503851782761398294),(1442,1148524019664019609),(1451,16711868629),(1454,3416373),(1462,140204444549336),(1465,140204712976577),(1467,3383655),(1472,17114800344),(1483,106114684526745),(1488,116561118470228),(1498,93091568025198314727579684),(1500,9187523501482879549592),(1505,232759024658426834214059188244),(1507,12544182333624451244061),(1510,105565331103798),(1515,16712007863),(1516,17114652807),(1520,232759326963731764562383650841),(1522,12953313437),(1523,16980123825),(1525,139650191564854),(1527,124825428261900238379884582),(1537,13758963888),(1539,1139528367697477686),(1545,130870610820823696716103700),(1548,2576083914037667158376979762454536),(1549,105563585519641),(1554,17281748935912820717348933904443293704),(1572,959367336615452819),(1583,77078097771412606093090966),(1587,2040054),(1588,2039991),(1591,2089209),(1593,102763306749625409193877524),(1595,2040039),(1597,84931392511760914035556374),(1599,9150553435095270719608),(1600,2393611563733162676467502080507924),(1603,58487938588846607917970766699096489988),(1613,14647043593583743614985),(1616,972894623742074901),(1631,136347764326487),(1648,17114652870),(1650,1148524020133937302),(1654,71939277558301698171330705),(1657,9150404799263056273449),(1666,1116992766971650089),(1668,1116976274297233449),(1669,1148553159809417388),(1679,139104999874717),(1685,119861063303365),(1697,106115624050833),(1700,9150553421901131186296),(1701,1107986124788383891),(1704,1148524019664019613),(1712,2353014557480190524965911041089556),(1715,631424986976031819071848169606),(1721,1148545463832150192),(1722,140203236507838),(1737,767558489734897463723427094553),(1741,9408947485158948462749),(1743,106115154444463),(1756,106115624067217),(1761,1117012568382709880),(1762,2072763),(1768,1785005566613209172068741805162504),(1771,106114684526737),(1774,108202698242201285109932073),(1783,1148555360443162783),(1787,136352864346137),(1790,28317776302989068642133190450579977017154502541316),(1791,1765480330611507246),(1796,16711868569),(1802,140200686051488),(1825,2089213),(1827,140204712829085),(1839,19608465930102068645621777045601361942),(1842,16711868617),(1843,1148557009912316094),(1845,124523196739434889154707464),(1857,140202632265903),(1868,140201625632927),(1885,16712007895),(1888,136904768684247),(1891,16980287645),(1892,136904768561305),(1894,1148524020133838998),(1914,139652339318879),(1924,140203236450505),(1925,136353804632183),(1944,31133049917339088586006553),(1975,136905774579814),(1977,262470492037476332790507159556),(1994,14610298740171107565634),(1997,124807321968794),(2009,7969952794534355320979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c015ccbf14d5 0xee04c843c8067 0x29aa01ec0070b69 0x260400380e30212) (w 0x11c6a8899e808f 0x29ac4c083550662 0x1f52023ca57000e 0x164404b864b072a)) (q (w 0x2a840e7858f01c2 0x21144218853127e 0x38c52189630052 0x189452b8a6b08e6) (w 0x1dfc0038db9042e 0xbac49d84f1081e 0xf8c4c080f908a2 0x9c0238a17001e))) (q (q (w 0x29cc1e0803d150a 0xa60038a2d14d6 0x29ac12c8037150d 0x28b40148047800e) (w 0x101c19884308053 0x26040148143142e 0x13e0038a6b145a 0x3e410b80870161)) (q (w 0x101c0718045133e 0x28b40148143142e 0x34240038a6b08e6 0x13c35e898100da) (w 0x4a022ca5714e6 0x2d7455088d11f2a 0x211442188471032 0x2c40c5824b0a6e)))) (q (q (q (w 0x11cc1f18217016a 0x4e3bf86bd00da 0x258c29d821f0161 0x49c49d8a450142) (w 0x11443d2819b0102 0x4c4cf8c49002a 0x101c0718a791486 0x1c53584730be6)) (q (w 0x1af44c0806d1a12 0x1bd449d401394ae 0x5422887a50336 0x4c07580f9133e) (w 0xf042f984071302 0x2a14539800714d6 0x4e40a0804f008a 0x26040148143142e))) (q (q (w 0x11c0038a2d14d6 0x1db40ee4013945a 0x1e944a586430ff2 0x2ca446e8a871542) (w 0x50c50b861f05f6 0x152c4c081010f02 0x1c5358473004a 0x101c0718a5714e6)) (q (w 0x26040148143142e 0x4c5318a2d14d6 0xdc2344015800e 0x29ac0098a63002a) (w 0x92009ca2d000e 0x5ec00ac3990576 0x1164c08a170053 0x298c2dc8465001d))))) (q (q (q (q (w 0xe640008a850042 0x1c5358a170672 0x3e0098a2d1302 0x24ea027c0210025) (w 0x11443d2819b1806 0x101c53581bd150e 0xcc4027800714c6 0x3e516800f0026)) (q (w 0x212c50f886512c5 0x298c08082fb11ce 0x28b40078d09009e 0x1c53589810b7e) (w 0x13d42998f72801f 0x73c33d81ad0352 0x2a141f186250396 0x60c02f806501f6))) (q (q (w 0x28b453c8a4301f2 0x260410685bf027a 0x29ac00789b70c9e 0x91c1574013800e) (w 0x2a141f0877f176a 0x16c0778e471bfa 0x1b34543826504e2 0x57c5f08a97030a)) (q (w 0x290c19c8399021a 0x8342df813d14f2 0x3c4db864f1302 0xcc40038a6b08e6) (w 0x49444d404f945a 0x3284258405f8c6a 0x40c29d81830cf6 0x285a031ca5712c6)))) (q (q (q (w 0x4c4cf804f0642 0x3cc2009ca63145a 0x298c03180131a12 0x2c0c46888f505f6) (w 0x229c425882b10b2 0x23c447588ed1542 0x4f4539847301b6 0x193c4c0820d0b7e)) (q (w 0x295c535800f136e 0x28b2009c0070be6 0x2602009c013008e 0x1c53580130052) (w 0x217c09b82388053 0x28b4542849300be 0x13e0108012808f 0x13c53181010825))) (q (q (w 0xa450b80470efe 0x26042df813d0782 0x29ac00789b70c9e 0x4a014c013000e) (w 0x1160038a6b008a 0x2a14022847b0d89 0x28b40df80290002 0x6009800714d6)) (q (w 0x8341e0824302f5 0x3c4db864f1302 0x3424009800714d6 0x6f40bd40018002) (w 0xe0c022847b150e 0x28b4009849b0002 0x2632000c00714d6 0x562000c001007a)))))) (q (q (q (q (q (w 0x8b456a81a50242 0xe5c13682ec801f 0x1e941e840138672 0xf600380de8053) (w 0x41988b45004d 0x14ec4d38962808b 0x38455088f50cf6 0x22dc52b803714e6)) (q (w 0x1894104802714d6 0x1144db864f0002 0x267a023c00714d6 0x11e00080470836) (w 0x3202027cb451361 0x2f1c08388e71826 0x84531854b0b66 0x193c20d899f0c4a))) (q (q (w 0xb5c123804f136e 0xcc4023808f037e 0x28b4000800714d6 0x285a023c0330efe) (w 0x1bc44cf404f8026 0x5ea02fca6315b6 0x10454340638b66 0x29ca020c6430c9a)) (q (w 0xce44478065806e 0x1be52b800714d6 0x11cc35e883d009d 0x19340208a8714e6) (w 0x40038a6b0c86 0x1af455180e08083 0x29cc035853b08e6 0x2d1419a8a4d12c6)))) (q (q (q (w 0x40208259150e 0x1c53588b714ae 0x13e19a80ca8083 0x234402783c512c5) (w 0x38400988ed142e 0x295c00084730d7a 0x4e0038a6b116e 0x632037c39700dd)) (q (w 0x106453182e3070a 0x2b42048e1508f6 0x29345cb806f142e 0x2a1c0098a730e32) (w 0x1044db864f04b2 0x22dc52b87d10002 0x39aa020c00714d6 0x1be23986bd17de))) (q (q (w 0x341419c846502f5 0x2f9441e899f142e 0x19343278a87136e 0x40038a6b0c86) (w 0x152c0bd40738082 0x1c535826d098a 0x203fc3970672 0x397c0bd408180f2)) (q (w 0xf043bf899f0c4a 0x104039800714d6 0x29cc03f8a170d4a 0x1fe02080730002) (w 0x19ec1f387c31201 0x253c3e5862505c6 0x34142988545133e 0x25645cb893b142e))))) (q (q (q (q (w 0x2934359847b1ae6 0x2044db807f0706 0x29ac0398259150e 0x10424d8001000e) (w 0x5647d98a4480e7 0x8b40078289010a 0x1040318072801f 0x1c5358033008e)) (q (w 0x1145164041945a 0xf40148a86808b 0x1c535814f142e 0x1ea46a58048807b) (w 0xcc401e82db0506 0x1144db814f142e 0x4cc516800714d6 0x39aa01ec0010082))) (q (q (w 0x1ac23986bd0726 0x1e44db40458a76 0x1c5358001029e 0x1ac29d806e808f) (w 0xb8c4b1864314e6 0x13c3b682650ff2 0x339476687a50812 0x22dc0238a17004e)) (q (w 0x40038a6b14ae 0xf40208133145a 0x187c312805e808f 0xa400789248093) (w 0x942498b7315b6 0x3e24d8a6b150a 0x73c2c5824b0075 0x20ac42c8aa106be)))) (q (q (q (w 0x2f1c08388e711ba 0x5ec2fb854b0b66 0x83c5cb893b133e 0x199438f8a730782) (w 0x1fdc17189631182 0xcdc3b6834b0ff2 0x33943d28409009e 0x193c0a3814f142e)) (q (w 0x1dfc0248079136e 0x11c24d8027001e 0x29e40208133007a 0x28b4000800714d6) (w 0x1a6c5408d9a801f 0x190c32789b7081e 0x258c0228a728053 0xee2b78989149a))) (q (q (w 0x26dc0a7801300c9 0x217c50b80290076 0xf8c4cf82330836 0x295c45b80270066) (w 0x28b4000800714d6 0x124c0108013801e 0x1312019c007150a 0xf9201dcc8101ea)) (q (w 0x6d47cd886903d6 0x103c19583231502 0x4119856f0d36 0x53c01d403d945a) (w 0x16cc30f803d136e 0xce40108a630a96 0x217c6828a171e16 0x8cc013841b0052))))))) (q (q (q (q (q (q (w 0xcc3bf83e3133e 0x29e4516800f0026 0x264c000800714d6 0x284a000c00714d6) (w 0x3e63b801d0286 0x4b2009c0070429 0xad4517401d8732 0x9e2dd81090286)) (q (w 0x463b80070531 0x28c401189848067 0x31dc0198a748077 0x8c51740338002) (w 0x8c511403d9306 0x95c4bd402392f2 0x11610a8a2e8083 0x29ba023c01514cd))) (q (q (w 0x15fa024c3071006 0x126c2f7404f800e 0x18e68f899a80bf 0x1c032c2151431) (w 0x87c3268a9480d7 0x1be2e1894d00d2 0x26e2039c0070089 0x78c5f287611a3e)) (q (w 0x3e4000806f00e6 0x11cc2e1810d0286 0x2194022406f809e 0x375c4d64045800e) (w 0x1bc1998045130e 0x13c23985c3021a 0x17bc161404581f2 0x284c007862880df)))) (q (q (q (w 0x18a2007cc77096e 0x19bc19d40798286 0x161c3ed85930e0a 0x3c23980791432) (w 0x13c25b85c3000e 0x3e1f3800118ee 0x263a031c06314e9 0x18c0228a191a3e)) (q (w 0x1d84102800f01f2 0xcc40f184390862 0x40498bd718ee 0x747638c1a801f) (w 0x281c3268473008a 0x31dc0078a2f144e 0x24c5eb804f0b86 0xe64032400f8002))) (q (q (w 0x1c0498bd7001e 0x9942ef400f8002 0xac419c814300b6 0x23450d804305ae) (w 0x24c19881931512 0x463b804f096e 0x24c5eb85c300e6 0x126c037800f009e)) (q (w 0x10e003800102fa 0x3c02181930175 0x1c24d8bd700de 0x3e000809302fa) (w 0x2884021c0211445 0x3e000800f014a 0x2f944dd40459006 0x42402d89a3152e))))) (q (q (q (q (w 0x286c05d847305ae 0x78c0c98f6f011a 0x4049817d0662 0x255a031c04f0b86) (w 0x21242e981870236 0x170c0f2885b075e 0x1960a18a311452 0x26b4327820d0039)) (q (w 0x1f5200ec5c300ca 0xaa437c87bd127a 0x1c7c1f3873d0fea 0x19b4278800d1d32) (w 0x1963cc86431f2a 0x16c034809112ad 0x194193886880e7 0x2a5440c864310fe))) (q (q (w 0x170c3bf8093076e 0xce4000879908e6 0x3bc07e804f0286 0x1c7c29f8cec80cb) (w 0x1d405e800d092e 0x87c4ab809101ba 0x463b8007040a 0x2aa42b9407590b6)) (q (w 0x624032884307c2 0x79442d807300ea 0x28c451485c30936 0x7407581430672) (w 0x11cc3e880271322 0x13c0008c77144e 0x2ed419982b880cb 0x9c44158957016e)))) (q (q (q (w 0x16c0348c9b04ca 0x2a6454b8be111e2 0x3bc03289ad0c9e 0x11cc0138991003a) (w 0x289c5148a070e36 0x1bc3d884b700c6 0x1c24d85c317ae 0x24c027817d18ee)) (q (w 0x3c3bf87d10002 0x1e64057400f808a 0x2945108a231462 0x3e0008045001e) (w 0x1c052805f0585 0x762b0800102fa 0x9e40181931461 0x3c00e804f004a))) (q (q (w 0x76405800f8002 0x3bd418f81b7023d 0x18d42c9889b0c86 0x1c54489a30442) (w 0xad423983ab0126 0x3c02781430066 0x1e6c00640458002 0x1c7c1668a7d0f96)) (q (w 0x1fec6858e670ff2 0xfac32186450c96 0x1e42c983e707d2 0x12dc3d883ab0442) (w 0x13c0a1800118ee 0x13c0198473008a 0x16455b4045801e 0x2a2404689a30c6a)))))) (q (q (q (q (q (w 0x50c15a80010126 0x259202cc00f009e 0x16e02d80690122 0x21a41bf82cd0291) (w 0x21fc5548aa10552 0x2a540c486431086 0x11cc0a1885b00b6 0x193c04a405b94fa)) (q (w 0x2684110805b1372 0x11407e80590026 0xad423983390756 0x31dc25b801d0066) (w 0x3c02781430002 0x299c2f78b6c8027 0x4c3cc8058808b 0x5f4003849b008a))) (q (q (w 0x400e80330126 0x15c07b8b6c8027 0x2992019c0010126 0x1c0098033042a) (w 0x203c0074013803a 0x13c2df806b0026 0x4634800f101e 0x3c40780248027)) (q (w 0xe2007c013009e 0x463b8007042a 0x4e401804f001e 0x288450380150085) (w 0x13c0008013014a 0x31bc53b40139016 0x56009800118ee 0x541aa8c6f1435)))) (q (q (q (w 0x3c02780130002 0x29400988b2801f 0x15a00ac001001e 0x4007801318de) (w 0x13c6378046801f 0x4e00780010026 0x1c0098c070021 0x4634800f002a)) (q (w 0x1d8c0fb87ba801f 0x200c01e401198ce 0x4636a80108027 0x3c000803b0026) (w 0x5ac00780010046 0x31bc003800f0082 0x203c01d40138002 0x6f40128001002b))) (q (q (w 0x4c003800f0082 0x6004800118de 0x35a003c4110795 0x3824030400f8c62) (w 0xb400080031c86 0x1d7c01640138002 0x68a009c0010026 0xb5c02584f70692)) (q (w 0xf2419888930562 0x68a00ec001049e 0x1ec16a88e3022e 0x1a016c001068a) (w 0x142003c6fd06ce 0x2d5c54240338002 0x110401f403d8012 0x93c0194043807a))))) (q (q (q (q (w 0xf402180338002 0x2d5c01f803c8087 0x16bc6a489b6807f 0x1d0413682e51832) (w 0xb2c6cf8723142e 0x85c43a822304ba 0x267c3b087690652 0x1f6c5988a73001e)) (q (w 0x2cbc543881b1b8a 0x1bf4721800717ce 0x37dc52b806d0aaa 0x4c4c080010042) (w 0xfc021803d0012 0xd54539400796ae 0x1c004802a801f 0xf6400e8a2e807b))) (q (q (w 0xe201fc03d003b 0x8436a8a5917ae 0x1c01e857f18ee 0x85401f80131306) (w 0xcc5164007800e 0x1c542839f0746 0xce00480131302 0xed463f83f51459)) (q (w 0x1eac1a2802d11c6 0x240098981000e 0xcc50b402d8002 0x240158009005a) (w 0x158a00ec01d0057 0x260c003801d0746 0xac008802b0026 0x2602008c803000f)))) (q (q (q (w 0x91c1b440138012 0x203c003401d866e 0x40018a2d0057 0xdaa009c0130012) (w 0x240c158402d8002 0xf24198889305ae 0x28b4000824f005a 0xe6004802b0067)) (q (w 0x21e41bf801d0649 0x1e5442188471552 0x8340c4800104da 0x2a1c1ee89b70276) (w 0x267c094806d1006 0xbc539401d8002 0x1c0158a2d003a 0x4c6fb8a570072))) (q (q (w 0x84200ec0090042 0x66c0068d2b0ed2 0x103c228801906ae 0x37fa006c0010f46) (w 0x377434e887d08de 0xdfc192875b059e 0xfc45548b7710f2 0x3094421884707ee)) (q (w 0x26dc09d80f31ba2 0x28b44018a87001a 0x1b453c8007101e 0x4c00e82171bee) (w 0x295c35e826d0f2a 0x3601c80090042 0x33c3e586570ffd 0x2a1c3d3812f0e32)))))))) (q (q (q (q (q (q (w 0xdbc0068a730022 0x360048a6b0072 0x33c41182071acd 0x2a1c3d08bd919c2) (w 0x29cc2c2836f0022 0xe4009800d06aa 0x4004802114ae 0xe7c1d18032801b)) (q (w 0x36009800d074e 0xac4449804b0345 0xb41e4833105ae 0x31fa008c001049e) (w 0x28b406c89ff11c6 0x285c1a287ab0056 0x66000800d0012 0xdd452282190d0d))) (q (q (w 0x200c543872b116a 0x28b429780d90be6 0x5f447180190056 0x8450b83450026) (w 0x1c3e8800d0012 0x1245ab800d8002 0x2c8c01d4013800e 0xac00386d51006)) (q (w 0x440134019801a 0x46006802b000e 0xd543da88031edd 0x8436a80110abe) (w 0x64015800d000e 0x31bc5f540118026 0x1e008800d000e 0x1e0038c690019)))) (q (q (q (w 0x400b880f0215 0x26040018a2c801b 0xe000800d0012 0x446387710061) (w 0x21ac3a381a2801b 0x1f44c540118002 0xdb43c182d70022 0xf2412780070662)) (q (w 0x1c451640118002 0x2403b40118022 0x187c5978a848027 0x5e0038a630c2a) (w 0x8344b18989136d 0x17d401a4019843e 0x7600384930be2 0x211c4fe88790535))) (q (q (w 0x27e40338abb0322 0xc2c19a832b12c6 0x860638007083e 0x19c3fc83e71ba1) (w 0x370c0c889630f96 0x8402a8c030a8a 0x1e8c1ee89b70276 0x640638007083e)) (q (w 0x17ec6a189628043 0x3ac421800d13ba 0x50c0148bc31672 0x107c36b802114d6) (w 0x64063800714c6 0x190c6ba80828043 0x350c4b1853b0cf6 0x374442583e71202))))) (q (q (q (q (w 0xf744db813b0b3e 0x6652b806d0032 0x645358037001d 0x31c0108a570bea) (w 0x745428803150e 0x33cc0098a2d002e 0xc20f817d0022 0x3e0048a17000e)) (q (w 0x91c127824114e5 0x400385050036 0xcc417c800a8023 0x436b824f00a6) (w 0xd5c19580b8802f 0x50c1d64019936e 0x644535401b94d6 0x2c2008d611d06))) (q (q (w 0x20fc02580c514e6 0xcc427e82d70562 0x1df450b824f0792 0x295c0038a63003e) (w 0x89463d400b8002 0x4ec00c401d830a 0x3c245398795003a 0x6c36b800714c6)) (q (w 0x2a1c00b8cf3018e 0x17c4542877d1006 0x28b410b8621083e 0x1c53183bd00ee) (w 0x285c007899f02fa 0x26da00bc0090006 0x177c6c9813318be 0x31cc3ae87510a92)))) (q (q (q (w 0x29ac5818aa90f46 0x31c1e388451086 0x2c67985cf00da 0x2a143be8803150e) (w 0x5c52b85f50022 0x188410b8077145a 0x5f4007899f077a 0x1c5318003083e)) (q (w 0x25e2001c009142e 0x3b04020400b9d92 0x1b6c145800b004a 0x408587ad000e) (w 0x42c00386e68017 0x2e00180010016 0x231c4bf841d0111 0x8a007c00103d6))) (q (q (w 0x52008c007101e 0x2c0088c6f037a 0xc36a859d061e 0x2e401800a8023) (w 0x440058b231309 0x12005c0030daa 0x29947328e431016 0x126c05280071446)) (q (w 0x140128150800b 0x1b9c53240058006 0x3aec2bf4011800e 0x1436a8011004a) (w 0x1c5d040058006 0xcb4089801c8023 0xc5c00684c301d6 0x37ba006c0010b96)))))) (q (q (q (q (w 0x400786c30ed2 0x3c46438114801f 0x17446e88f501fe 0x834327804d003a) (w 0x2e04006800f135a 0x165c4018a310f32 0x9b47328a250286 0x289c3ca80270746)) (q (w 0x172c3be861f101e 0x29436a8c770022 0x126c0528bcd0936 0x1600280030016) (w 0x143da879d1771 0xc005817d0daa 0x245314003800e 0x2e0008776800b))) (q (q (w 0x22d2006c0010721 0x4143400f8002 0x5600081f88023 0x7ea00bc00107e9) (w 0x2a1a000c0030002 0xc00a8a7705a6 0x600380050002 0x160018c690025)) (q (w 0x1eac00681770015 0x245168a6b0022 0x964003c0050006 0x5c007800a801b) (w 0x400487a5145a 0x14001800d000e 0x318d2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h48 h64 h81 h92 h94 h112 h114 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3265 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,Z4047,Z775,Z775⟩,Z1582,(R u37 Z2291 37)⟩,⟨⟨Z180,Z3521,Z180,Z180⟩,⟨Z970,Z4160,Z970,Z970⟩,Z1796,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z475,Z3764,Z475,Z475⟩,(R u85 Z1168 85),(R u101 Z1934 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z567,Z3937,Z567,Z567⟩,Z1366,(R Z2168 u122 122),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 Z796 48),Z4067,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1605,(R u48 Z2342 48)⟩,⟨⟨Z288,Z3575,Z288,Z288⟩,Z1014,Z1822,Z2619⟩,⟨⟨Z500,Z3833,Z500,Z500⟩,Z1216,(R u101 Z1987 101),(R u120 Z2841 120)⟩,⟨⟨(R Z615 u92 92),Z3959,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1401,Z2213,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4090,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2381 u112 112)⟩,⟨⟨Z366,Z3639,Z366,Z366⟩,(R u21 Z1057 21),Z1854,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,(R u57 Z1251 57),(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z668 u69 69),Z3985,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1452 21),Z2231,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z152,Z3471,Z152,Z152⟩,⟨(R u114 Z929 114),Z4119,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u114 Z1755 114),Z2427⟩,⟨⟨(R u65 Z440 65),Z3710,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1128 u94 94),(R u101 Z1890 101),(R u120 Z2690 120)⟩,⟨⟨Z544,Z3911,Z544,Z544⟩,Z1314,Z2117,(R u121 Z2935 121)⟩,⟨⟨(R Z722 u94 94),Z4023,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1518,Z2258,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3271 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z781 48),Z4051,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1586,(R u101 Z2307 101)⟩,⟨⟨Z184,Z3545,Z184,Z184⟩,⟨Z981,Z4167,Z981,Z981⟩,Z1800,(R u114 Z2586 114)⟩,⟨⟨Z479,Z3773,Z479,Z479⟩,Z1180,(R u101 Z1939 101),(R u114 Z2797 114)⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,(R Z1388 u92 92),Z2188,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z4073,Z806,Z806⟩,(R u64 Z1626 64),Z2348⟩,⟨⟨Z305,Z3582,Z305,Z305⟩,Z1021,Z1830,Z2639⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,Z1222,(R u101 Z1998 101),Z2858⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1405,Z2219,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z4100,Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R u48 Z2386 48)⟩,⟨⟨Z378,Z3651,Z378,Z378⟩,(R u85 Z1064 85),Z1865,(R u120 Z2678 120)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,(R u121 Z1271 121),Z2064,(R u57 Z2916 57)⟩,⟨⟨Z693,Z3997,Z693,Z693⟩,(R u21 Z1467 21),(R u48 Z2235 48),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨Z943,Z4126,Z943,Z943⟩,Z1760,(R Z2432 u112 112)⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,(R u21 Z1133 21),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,(R (R Z1338 u92 92) u122 122),Z2140,(R u121 Z2939 121)⟩,⟨⟨Z734,Z4029,Z734,Z734⟩,Z1554,Z2265,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u48 Z3283 48) 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z787 48),Z4055,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1591,(R u101 Z2317 101)⟩,⟨⟨Z188,Z3563,Z188,Z188⟩,(R Z985 u81 81),Z1811,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z489,Z3789,Z489,Z489⟩,Z1190,Z1958,Z2824⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R Z1392 u92 92),Z2194,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z814,Z4078,Z814,Z814⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2372⟩,⟨⟨(R Z326 u5 5),Z3608,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1037 u92 92),Z1840,Z2644⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,(R u120 Z1226 120),Z2011,(R u120 Z2891 120)⟩,⟨⟨(R Z644 u5 5),Z3971,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1409,Z2223,Z3086⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,Z4104,Z920,Z920⟩,(R Z1735 u50 50),(R u48 Z2390 48)⟩,⟨⟨Z403,Z3656,Z403,Z403⟩,(R u21 Z1078 21),Z1869,Z2682⟩,⟨⟨Z532,Z3900,Z532,Z532⟩,(R Z1282 u81 81),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨Z698,Z4013,Z698,Z698⟩,(R Z1496 u94 94),(R u48 Z2240 48),Z3158⟩⟩,⟨⟨⟨Z164,Z3505,Z164,Z164⟩,⟨Z954,Z4148,Z954,Z954⟩,Z1772,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z463,Z3724,Z463,Z463⟩,(R u21 Z1143 21),Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z555,Z3925,Z555,Z555⟩,Z1342,Z2147,(R u121 Z2943 121)⟩,⟨⟨Z744,Z4034,Z744,Z744⟩,Z1565,(R Z2272 u112 112),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3321,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 Z792 48),Z4063,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1597,(R u48 Z2332 48)⟩,⟨⟨Z262,Z3569,Z262,Z262⟩,Z992,Z1817,Z2610⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R Z1204 u56 56),(R u37 Z1970 37),(R u120 Z2837 120)⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,Z1397,Z2203,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z88,Z3395,Z88,Z88⟩,⟨(R Z825 u112 112),Z4082,(R Z825 u112 112),(R Z825 u112 112)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2376 u112 112)⟩,⟨⟨Z335,Z3613,Z335,Z335⟩,(R Z1041 u92 92),Z1845,Z2655⟩,⟨⟨Z516,Z3871,Z516,Z516⟩,(R u57 Z1239 57),(R u48 Z2026 48),(R u120 Z2901 120)⟩,⟨⟨Z650,Z3979,Z650,Z650⟩,Z1413,Z2227,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨Z139,Z3458,Z139,Z139⟩,⟨(R u114 Z924 114),Z4112,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1751,Z2421⟩,⟨⟨(R u1 Z414 1),Z3668,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1106 85),(R u37 Z1876 37),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z539,Z3904,Z539,Z539⟩,Z1310,(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R Z718 u94 94),Z4019,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1511,Z2251,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z175,Z3512,Z175,Z175⟩,⟨Z962,Z4156,Z962,Z962⟩,Z1782,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,(R u85 Z1157 85),(R u37 Z1912 37),Z2753⟩,⟨⟨Z560,Z3929,Z560,Z560⟩,Z1362,Z2161,(R u57 Z2949 57)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1571,(R u37 Z2278 37),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u48 Z3267 48) 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z4048,Z776,Z776⟩,Z1583,(R u37 Z2294 37)⟩,⟨⟨Z181,Z3522,Z181,Z181⟩,⟨Z971,Z4161,Z971,Z971⟩,Z1797,(R u114 Z2574 114)⟩,⟨⟨Z476,Z3765,Z476,Z476⟩,(R u85 Z1169 85),(R u101 Z1935 101),(R u120 Z2793 120)⟩,⟨⟨Z587,Z3938,Z587,Z587⟩,Z1367,(R Z2169 u122 122),Z2999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,Z4068,Z798,Z798⟩,Z1606,(R u48 Z2343 48)⟩,⟨⟨Z290,Z3577,Z290,Z290⟩,Z1015,Z1824,Z2620⟩,⟨⟨Z501,Z3835,Z501,Z501⟩,(R u120 Z1217 120),(R u101 Z1995 101),(R u120 Z2842 120)⟩,⟨⟨(R Z616 u92 92),Z3960,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1402,Z2214,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4097,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),Z2382⟩,⟨⟨Z370,Z3641,Z370,Z370⟩,(R u21 (R Z1059 u5 5) 21),Z1855,(R u114 Z2675 114)⟩,⟨⟨Z522,Z3880,Z522,Z522⟩,Z1256,(R u120 Z2053 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z669 u69 69),Z3987,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1456 21),Z2232,Z3129⟩⟩,⟨⟨⟨Z155,Z3488,Z155,Z155⟩,⟨(R Z930 u81 81),Z4121,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1756,Z2428⟩,⟨⟨(R u65 Z441 65),Z3712,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),(R u101 Z1891 101),(R u120 Z2691 120)⟩,⟨⟨Z545,Z3915,Z545,Z545⟩,Z1322,Z2135,(R u121 Z2936 121)⟩,⟨⟨(R Z723 u94 94),Z4024,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1519,Z2259,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u48 Z3274 48) 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,Z4052,Z782,Z782⟩,Z1587,(R u101 Z2310 101)⟩,⟨⟨Z185,Z3546,Z185,Z185⟩,Z982,Z1801,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z480,Z3774,Z480,Z480⟩,Z1182,(R u101 Z1940 101),(R u114 Z2798 114)⟩,⟨⟨Z591,Z3943,Z591,Z591⟩,(R Z1389 u92 92),Z2191,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z808,Z4074,Z808,Z808⟩,Z1627,Z2361⟩,⟨⟨Z308,Z3589,Z308,Z308⟩,Z1022,Z1831,Z2641⟩,⟨⟨Z505,Z3859,Z505,Z505⟩,(R u120 Z1223 120),(R u101 Z1999 101),(R u120 Z2886 120)⟩,⟨⟨Z621,Z3965,Z621,Z621⟩,Z1406,Z2220,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z897,Z4101,Z897,Z897⟩,Z1712,(R u48 Z2387 48)⟩,⟨⟨Z397,Z3652,Z397,Z397⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1866,(R u120 Z2679 120)⟩,⟨⟨Z529,Z3895,Z529,Z529⟩,(R u121 Z1274 121),(R u57 Z2067 57),(R u57 Z2917 57)⟩,⟨⟨Z694,Z4003,Z694,Z694⟩,Z1470,(R u48 Z2236 48),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z160,Z3496,Z160,Z160⟩,⟨Z944,Z4130,Z944,Z944⟩,Z1765,(R Z2433 u112 112)⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,(R u21 Z1140 21),(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z550,Z3922,Z550,Z550⟩,(R (R Z1339 u94 94) u122 122),Z2141,(R u121 Z2940 121)⟩,⟨⟨Z736,Z4031,Z736,Z736⟩,Z1558,Z2269,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,Z4058,Z788,Z788⟩,Z1592,Z2325⟩,⟨⟨Z190,Z3564,Z190,Z190⟩,(R Z988 u81 81),Z1813,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z491,Z3791,Z491,Z491⟩,Z1193,(R u37 Z1959 37),Z2826⟩,⟨⟨Z598,Z3948,Z598,Z598⟩,Z1393,Z2195,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z815,Z4079,Z815,Z815⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2373⟩,⟨⟨Z331,Z3610,Z331,Z331⟩,Z1038,Z1842,Z2645⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,(R u120 Z1227 120),(R u48 Z2016 48),(R u120 Z2892 120)⟩,⟨⟨Z645,Z3974,Z645,Z645⟩,Z1410,(R u48 Z2224 48),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,Z4107,Z921,Z921⟩,(R Z1737 u50 50),(R u48 Z2392 48)⟩,⟨⟨Z404,Z3658,Z404,Z404⟩,(R u21 Z1081 21),Z1870,Z2683⟩,⟨⟨Z533,Z3901,Z533,Z533⟩,Z1288,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨Z701,Z4015,Z701,Z701⟩,Z1501,(R u48 Z2241 48),(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z172,Z3506,Z172,Z172⟩,⟨Z956,Z4151,Z956,Z956⟩,Z1773,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z465,Z3756,Z465,Z465⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z556,Z3926,Z556,Z556⟩,Z1352,Z2154,(R u121 Z2944 121)⟩,⟨⟨Z747,Z4035,Z747,Z747⟩,Z1566,(R Z2274 u112 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 Z793 48),Z4064,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1598,Z2335⟩,⟨⟨(R Z270 u5 5),Z3570,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1010,Z1818,Z2615⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,(R Z1206 u56 56),(R u37 Z1971 37),(R u120 Z2838 120)⟩,⟨⟨(R Z612 u92 92),Z3954,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1398,Z2204,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3399,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z826 u112 112),Z4083,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2377 u112 112)⟩,⟨⟨Z344,Z3615,Z344,Z344⟩,(R u21 Z1044 21),Z1849,Z2656⟩,⟨⟨Z518,Z3872,Z518,Z518⟩,(R u57 Z1242 57),(R u48 Z2029 48),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z651,Z3980,Z651,Z651⟩,Z1414,(R u48 Z2228 48),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨(R u114 Z925 114),Z4113,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u114 Z1752 114),Z2424⟩,⟨⟨(R u1 Z417 1),Z3670,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u37 Z1879 37),(R u114 Z2687 114)⟩,⟨⟨Z541,Z3906,Z541,Z541⟩,Z1311,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z719,Z4020,Z719,Z719⟩,Z1512,Z2252,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z176,Z3515,Z176,Z176⟩,⟨Z967,Z4157,Z967,Z967⟩,Z1785,(R u48 Z2457 48)⟩,⟨⟨Z472,Z3761,Z472,Z472⟩,(R u85 Z1159 85),(R u37 Z1915 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z564,Z3930,Z564,Z564⟩,Z1363,(R Z2164 u122 122),(R u57 Z2950 57)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1572,(R u37 Z2284 37),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3268 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,Z4049,Z777,Z777⟩,Z1584,(R u37 Z2296 37)⟩,⟨⟨Z182,Z3524,Z182,Z182⟩,⟨Z972,Z4165,Z972,Z972⟩,Z1798,(R u114 Z2580 114)⟩,⟨⟨Z477,Z3767,Z477,Z477⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨Z588,Z3939,Z588,Z588⟩,Z1378,Z2170,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z804,Z4069,Z804,Z804⟩,Z1609,(R u48 Z2345 48)⟩,⟨⟨(R Z297 u69 69),Z3578,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1018,Z1825,Z2627⟩,⟨⟨Z502,Z3840,Z502,Z502⟩,Z1219,(R u101 Z1996 101),Z2849⟩,⟨⟨(R Z617 u92 92),Z3961,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1403,Z2217,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4098,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),(R u48 Z2383 48)⟩,⟨⟨Z375,Z3644,Z375,Z375⟩,(R u85 Z1060 85),Z1859,(R u114 Z2676 114)⟩,⟨⟨Z524,Z3881,Z524,Z524⟩,(R u121 Z1265 121),(R u120 Z2056 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z670 u69 69),Z3993,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1461 21),Z2233,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z156,Z3489,Z156,Z156⟩,⟨Z936,Z4122,Z936,Z936⟩,(R u114 Z1757 114),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z443 65),Z3713,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1892 101),(R u120 Z2692 120)⟩,⟨⟨Z546,Z3916,Z546,Z546⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2138,(R u121 Z2937 121)⟩,⟨⟨Z724,Z4027,Z724,Z724⟩,Z1524,Z2263,(R u64 Z3214 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u48 Z3276 48) 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z784 48),Z4053,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1588,(R u101 Z2311 101)⟩,⟨⟨Z186,Z3559,Z186,Z186⟩,(R Z983 u81 81),Z1808,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z486,Z3784,Z486,Z486⟩,Z1187,(R u101 Z1941 101),Z2806⟩,⟨⟨Z592,Z3944,Z592,Z592⟩,(R Z1390 u92 92),Z2192,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3341,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z809,Z4076,Z809,Z809⟩,Z1640,Z2362⟩,⟨⟨Z309,Z3602,Z309,Z309⟩,Z1031,Z1834,Z2642⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,(R u120 Z1224 120),(R u101 Z2000 101),(R u120 Z2888 120)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,Z1407,Z2221,Z3052⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3445,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z906 u50 50),Z4102,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1723,(R u48 Z2388 48)⟩,⟨⟨Z400,Z3653,Z400,Z400⟩,Z1076,Z1867,(R u120 Z2680 120)⟩,⟨⟨Z530,Z3896,Z530,Z530⟩,(R u121 Z1277 121),(R u57 Z2070 57),(R u57 Z2918 57)⟩,⟨⟨Z695,Z4006,Z695,Z695⟩,(R u85 Z1487 85),Z2238,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z945,Z4131,Z945,Z945⟩,Z1770,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,(R u21 Z1141 21),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z551,Z3923,Z551,Z551⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2142,(R u121 Z2941 121)⟩,⟨⟨Z737,Z4032,Z737,Z737⟩,Z1559,(R Z2270 u112 112),Z3251⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3318,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z789,Z4059,Z789,Z789⟩,Z1595,Z2329⟩,⟨⟨Z258,Z3566,Z258,Z258⟩,Z989,Z1814,Z2594⟩,⟨⟨Z492,Z3792,Z492,Z492⟩,Z1194,(R u37 Z1960 37),(R Z2829 u56 56)⟩,⟨⟨Z602,Z3949,Z602,Z602⟩,Z1395,Z2197,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z817,Z4080,Z817,Z817⟩,(R (R Z1656 u94 94) u128 128),Z2374⟩,⟨⟨Z333,Z3611,Z333,Z333⟩,(R Z1039 u92 92),Z1843,Z2646⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,(R u120 Z1228 120),(R u48 Z2020 48),(R u120 Z2895 120)⟩,⟨⟨Z647,Z3975,Z647,Z647⟩,Z1411,Z2225,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u114 Z922 114),Z4108,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1749,Z2401⟩,⟨⟨Z405,Z3661,Z405,Z405⟩,(R u21 Z1086 21),(R u37 Z1873 37),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z534,Z3902,Z534,Z534⟩,Z1296,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z710,Z4017,Z710,Z710⟩,Z1506,(R u48 Z2242 48),Z3183⟩⟩,⟨⟨⟨Z173,Z3508,Z173,Z173⟩,⟨Z957,Z4152,Z957,Z957⟩,Z1774,(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨Z469,Z3758,Z469,Z469⟩,(R u21 Z1145 21),(R u37 Z1909 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z557,Z3927,Z557,Z557⟩,Z1355,Z2156,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z748,Z4036,Z748,Z748⟩,Z1569,(R Z2275 u112 112),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,Z4065,Z794,Z794⟩,Z1599,(R u48 Z2340 48)⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,Z1011,Z1819,Z2616⟩,⟨⟨Z498,Z3825,Z498,Z498⟩,Z1213,(R u101 Z1985 101),(R u120 Z2839 120)⟩,⟨⟨Z613,Z3955,Z613,Z613⟩,Z1399,Z2205,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z827 u112 112),Z4084,(R Z827 u112 112),(R Z827 u112 112)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2378 u112 112)⟩,⟨⟨(R Z349 u69 69),Z3620,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1046 21),Z1851,Z2657⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,(R u57 Z1245 57),(R u120 Z2043 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z660,Z3981,Z660,Z660⟩,Z1415,(R u48 Z2229 48),Z3105⟩⟩,⟨⟨⟨Z149,Z3467,Z149,Z149⟩,⟨(R u114 Z927 114),Z4114,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1753,Z2425⟩,⟨⟨(R u1 Z420 1),Z3707,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u114 Z2688 114)⟩,⟨⟨Z542,Z3907,Z542,Z542⟩,Z1312,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R Z720 u94 94),Z4021,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1516,Z2253,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z177,Z3517,Z177,Z177⟩,⟨Z968,Z4158,Z968,Z968⟩,Z1787,Z2488⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z565,Z3933,Z565,Z565⟩,Z1364,(R Z2166 u122 122),(R u57 Z2952 57)⟩,⟨⟨Z772,Z4043,Z772,Z772⟩,Z1577,(R u37 Z2285 37),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 (R u48 Z3270 48) 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,Z4050,Z778,Z778⟩,Z1585,(R u101 Z2304 101)⟩,⟨⟨Z183,Z3525,Z183,Z183⟩,⟨Z980,Z4166,Z980,Z980⟩,Z1799,(R u114 Z2583 114)⟩,⟨⟨Z478,Z3769,Z478,Z478⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨Z589,Z3940,Z589,Z589⟩,Z1384,Z2181,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,Z4072,Z805,Z805⟩,(R u64 Z1621 64),Z2346⟩,⟨⟨(R Z298 u69 69),Z3579,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1019,Z1828,Z2629⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,(R u120 Z1221 120),(R u101 Z1997 101),Z2850⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1404,Z2218,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4099,Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),(R u48 Z2385 48)⟩,⟨⟨Z377,Z3645,Z377,Z377⟩,(R u85 Z1062 85),Z1862,(R u114 Z2677 114)⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,(R u121 Z1268 121),(R Z2059 u112 112),(R u57 Z2914 57)⟩,⟨⟨Z671,Z3995,Z671,Z671⟩,(R u21 Z1462 21),(R u48 Z2234 48),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z158,Z3491,Z158,Z158⟩,⟨Z941,Z4123,Z941,Z941⟩,(R u114 Z1758 114),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z446 65),Z3715,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1132 21),(R u101 Z1894 101),Z2693⟩,⟨⟨Z547,Z3917,Z547,Z547⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2139,(R u121 Z2938 121)⟩,⟨⟨Z730,Z4028,Z730,Z730⟩,Z1553,Z2264,(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u48 Z3280 48) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z786 48),Z4054,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1589,(R u101 Z2316 101)⟩,⟨⟨Z187,Z3560,Z187,Z187⟩,(R Z984 u81 81),Z1809,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z488,Z3786,Z488,Z488⟩,Z1188,Z1957,Z2823⟩,⟨⟨Z595,Z3945,Z595,Z595⟩,(R Z1391 u92 92),Z2193,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z4077,Z811,Z811⟩,(R (R Z1653 u92 92) u94 94),Z2365⟩,⟨⟨(R Z323 u5 5),Z3604,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1036 u92 92),Z1839,Z2643⟩,⟨⟨Z507,Z3862,Z507,Z507⟩,Z1225,Z2009,(R u120 Z2889 120)⟩,⟨⟨(R Z643 u5 5),Z3970,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1408,Z2222,Z3076⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z908 u50 50),Z4103,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1727,(R u48 Z2389 48)⟩,⟨⟨Z402,Z3654,Z402,Z402⟩,(R u21 Z1077 21),Z1868,Z2681⟩,⟨⟨Z531,Z3897,Z531,Z531⟩,(R u121 Z1280 121),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z697,Z4011,Z697,Z697⟩,(R u85 Z1488 85),Z2239,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨Z946,Z4132,Z946,Z946⟩,Z1771,(R u48 Z2439 48)⟩,⟨⟨Z462,Z3722,Z462,Z462⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1341,Z2143,(R u121 Z2942 121)⟩,⟨⟨Z743,Z4033,Z743,Z743⟩,Z1560,(R Z2271 u112 112),Z3253⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R u48 Z790 48),Z4062,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1596,(R u48 Z2330 48)⟩,⟨⟨Z261,Z3568,Z261,Z261⟩,Z990,Z1815,Z2604⟩,⟨⟨Z495,Z3810,Z495,Z495⟩,Z1199,(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨Z604,Z3950,Z604,Z604⟩,Z1396,Z2201,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨Z820,Z4081,Z820,Z820⟩,(R (R Z1657 u92 92) u128 128),Z2375⟩,⟨⟨Z334,Z3612,Z334,Z334⟩,(R Z1040 u92 92),Z1844,Z2647⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,Z1235,(R u48 Z2022 48),(R u120 Z2898 120)⟩,⟨⟨Z648,Z3978,Z648,Z648⟩,Z1412,Z2226,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z923,Z4111,Z923,Z923⟩,(R u114 Z1750 114),Z2420⟩,⟨⟨(R u1 Z408 1),Z3665,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u37 Z1875 37),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z538,Z3903,Z538,Z538⟩,Z1309,(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z712,Z4018,Z712,Z712⟩,Z1507,Z2243,Z3192⟩⟩,⟨⟨⟨Z174,Z3509,Z174,Z174⟩,⟨Z959,Z4153,Z959,Z959⟩,Z1775,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z470,Z3759,Z470,Z470⟩,(R u85 Z1156 85),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z558,Z3928,Z558,Z558⟩,Z1358,Z2158,(R u57 Z2947 57)⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,Z1570,Z2276,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 Z795 48),Z4066,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1603,(R u48 Z2341 48)⟩,⟨⟨Z287,Z3574,Z287,Z287⟩,Z1013,Z1821,Z2618⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u120 Z2840 120)⟩,⟨⟨(R Z614 u92 92),Z3958,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1400,Z2206,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3424,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4089,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2379 u112 112)⟩,⟨⟨(R Z350 u69 69),Z3632,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1050 21),Z1853,Z2667⟩,⟨⟨Z520,Z3874,Z520,Z520⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R u120 Z2908 120)⟩,⟨⟨(R Z666 u69 69),Z3983,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),(R u48 Z2230 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z150,Z3470,Z150,Z150⟩,⟨(R u114 Z928 114),Z4117,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u114 Z1754 114),Z2426⟩,⟨⟨(R u65 Z434 65),Z3708,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R u114 Z2689 114)⟩,⟨⟨Z543,Z3908,Z543,Z543⟩,Z1313,(R u121 Z2109 121),(R u57 Z2929 57)⟩,⟨⟨(R Z721 u94 94),Z4022,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1517,Z2257,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3519,Z179,Z179⟩,⟨Z969,Z4159,Z969,Z969⟩,Z1788,(R Z2511 u50 50)⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,(R u85 Z1167 85),(R u101 Z1933 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z566,Z3934,Z566,Z566⟩,Z1365,(R Z2167 u122 122),(R u57 Z2953 57)⟩,⟨⟨Z773,Z4044,Z773,Z773⟩,Z1580,(R u37 Z2287 37),Z3263⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
