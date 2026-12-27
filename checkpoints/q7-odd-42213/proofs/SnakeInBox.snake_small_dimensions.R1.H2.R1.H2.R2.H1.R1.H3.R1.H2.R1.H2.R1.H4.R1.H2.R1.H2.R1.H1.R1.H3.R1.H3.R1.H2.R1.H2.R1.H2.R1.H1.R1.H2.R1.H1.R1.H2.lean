import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2612830 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819341499) (lf 2056427) (lf 9518817198302440767492)) (node (lf 10403111059) (lf 1630403) (lf 16980599003) (lf 10403111059)) (node (lf 120409073885339) (lf 14027448521) (lf 117657408552976) (lf 120409073885339)) (node (lf 1532079) (lf 139103053652125) (lf 12885778496) (lf 1532079))) (node (node (lf 13221798021) (lf 103916399665309) (lf 16040714415) (lf 13221798021)) (node (lf 117110136348821) (lf 127008023060679) (lf 140204511707326) (lf 117110136348821)) (node (lf 999903581552427150) (lf 186923151433748) (lf 86871887822876) (lf 999903581552427150)) (node (lf 11745419407) (lf 140202699514015) (lf 139651399532616) (lf 11745419407))) (node (node (lf 84122371432583) (lf 9298010295745849426076) (lf 2056403) (lf 84122371432583)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 3391773) (lf 118209782161559)) (node (lf 11342749829) (lf 119311441764505) (lf 15435874339) (lf 11342749829)) (node (lf 97318390276241) (lf 1892455) (lf 16643981419) (lf 97318390276241))) (node (node (lf 112710479093893) (lf 140200551866527) (lf 1040505) (lf 112710479093893)) (node (lf 1261025489527668744) (lf 14832738501) (lf 3293515) (lf 1261025489527668744)) (node (lf 127005875298439) (lf 14967070875) (lf 117659824472116) (lf 127005875298439)) (node (lf 1387141674136010772) (lf 15638257833) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 1204359) (lf 16845889723) (lf 1941677) (lf 1204359)) (node (lf 1220629) (lf 46734143692805) (lf 16846119099) (lf 1220629)) (node (lf 981886983952621714) (lf 14027432137) (lf 86871619387416) (lf 981886983952621714)) (node (lf 11879686309) (lf 14967038159) (lf 139650862661696) (lf 11879686309))) (node (node (lf 13355786375) (lf 106115557138589) (lf 16040960209) (lf 13355786375)) (node (lf 1237015) (lf 118211393151111) (lf 8523849849) (lf 1237015)) (node (lf 35736342749209) (lf 9002984002601856041108) (lf 126454307012636) (lf 35736342749209)) (node (lf 1450033) (lf 122060556402896) (lf 139652204838996) (lf 1450033))) (node (node (lf 84122371432581) (lf 69823350956063) (lf 1728691) (lf 84122371432581)) (node (lf 100615985488007) (lf 1679555) (lf 3309867) (lf 100615985488007)) (node (lf 12148056197) (lf 136903762043081) (lf 100066832859176) (lf 12148056197)) (node (lf 11879686289) (lf 1071984270166999206) (lf 17047576702) (lf 11879686289))) (node (node (lf 113810124972175) (lf 140200551768223) (lf 1040487) (lf 113810124972175)) (node (lf 119307280490633) (lf 1695823) (lf 3318163) (lf 119307280490633)) (node (lf 10920940892388331929608) (lf 68725718556749) (lf 139650057355316) (lf 10920940892388331929608)) (node (lf 1098981675319574676) (lf 136904835915945) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 872488965) (lf 35738221977629) (lf 16980484301) (lf 872488965)) (node (lf 46732801187861) (lf 13490495621) (lf 139104127525053) (lf 46732801187861)) (node (lf 846763051944411276) (lf 1712273) (lf 109961363914776) (lf 846763051944411276)) (node (lf 15906218149) (lf 14966972575) (lf 15436636262) (lf 15906218149))) (node (node (lf 13355901063) (lf 139101174472861) (lf 130857723101360) (lf 13355901063)) (node (lf 47830836387863) (lf 1646665) (lf 3227907) (lf 47830836387863)) (node (lf 35736342732817) (lf 119311441649815) (lf 116558836432926) (lf 35736342732817)) (node (lf 35737416572945) (lf 14765719760) (lf 136353804124246) (lf 35737416572945))) (node (node (lf 110512261243017) (lf 106115691372719) (lf 16712114389) (lf 110512261243017)) (node (lf 6715326495144419672198) (lf 1794255) (lf 3359031) (lf 6715326495144419672198)) (node (lf 56628540153895) (lf 16711885013) (lf 126455112319016) (lf 56628540153895)) (node (lf 7084346957107568115856) (lf 1908841) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 927837191354310790) (lf 4362575921) (lf 843831) (lf 927837191354310790)) (node (lf 118757524684936) (lf 14966972615) (lf 3416479) (lf 118757524684936)) (node (lf 1044931881915957412) (lf 14832853149) (lf 126456051843126) (lf 1044931881915957412)) (node (lf 1499191) (lf 16712016073) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 16040911055) (lf 13221568645)) (node (lf 99516339658901) (lf 7822338331541218279556) (lf 1139548160517701820) (lf 99516339658901)) (node (lf 1302559) (lf 14430134419) (lf 15771828248) (lf 1302559)) (node (lf 11879702695) (lf 140202699612319) (lf 17047249022) (lf 11879702695))) (node (node (lf 40133852209157) (lf 139100905906333) (lf 2007267) (lf 40133852209157)) (node (lf 100615985504407) (lf 119310502125765) (lf 3375385) (lf 100615985504407)) (node (lf 99517413531813) (lf 999917878962077846) (lf 139648580960286) (lf 99517413531813)) (node (lf 106114751783057) (lf 1062977070576468132) (lf 15772467302) (lf 106114751783057))) (node (node (lf 86321394720901) (lf 140200686117039) (lf 16980549813) (lf 86321394720901)) (node (lf 10330320810210796666888) (lf 1053962173398220994) (lf 3506497) (lf 10330320810210796666888)) (node (lf 127005875314855) (lf 16711884953) (lf 139649252048936) (lf 127005875314855)) (node (lf 12550856883) (lf 66527500509225) (lf 12550856883) (lf 12550856883))) (node (node (lf 936845489248256136) (lf 106115624304816) (lf 16712106200) (lf 936845489248256136)) (node (lf 50029859676187) (lf 16040714383) (lf 83572547584016) (lf 50029859676187)) (node (lf 10994736881380318609442) (lf 14832803997) (lf 139650191573046) (lf 10994736881380318609442)) (node (lf 104465887019158) (lf 15638012073) (lf 104465887019158) (lf 104465887019158))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 1941613) (lf 1106053)) (node (lf 14161207443) (lf 1728707) (lf 16980598971) (lf 14161207443)) (node (lf 102815008776339) (lf 1712335) (lf 15771762704) (lf 102815008776339)) (node (lf 1925295) (lf 14967070935) (lf 15772155968) (lf 1925295))) (node (node (lf 9597689991) (lf 139100906021045) (lf 140203773452495) (lf 9597689991)) (node (lf 6641530511650192507012) (lf 118210990497927) (lf 140204511576254) (lf 6641530511650192507012)) (node (lf 18144022470681) (lf 121510599237781) (lf 13087506460) (lf 18144022470681)) (node (lf 16040452263) (lf 14967087313) (lf 15772319828) (lf 16040452263))) (node (node (lf 92918464454791) (lf 9298023808193998979228) (lf 2056371) (lf 92918464454791)) (node (lf 100615985488019) (lf 8560262142083443753096) (lf 3408169) (lf 100615985488019)) (node (lf 99517413499013) (lf 14564384969) (lf 16643981347) (lf 99517413499013)) (node (lf 11879686313) (lf 128108608413863) (lf 16644923512) (lf 11879686313))) (node (node (lf 87420906365063) (lf 105015642808479) (lf 991335) (lf 87420906365063)) (node (lf 84122774184073) (lf 15906480325) (lf 3391829) (lf 84122774184073)) (node (lf 819750800968704134) (lf 14698569883) (lf 126455917625396) (lf 819750800968704134)) (node (lf 103915996881045) (lf 16712016103) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 1597575) (lf 9224227824150620029082) (lf 16980484301) (lf 1597575)) (node (lf 29139004497941) (lf 117111747322053) (lf 9372081034554964132026) (lf 29139004497941)) (node (lf 1286173) (lf 1712333) (lf 98966247473176) (lf 1286173)) (node (lf 12685025453) (lf 17114587351) (lf 14228676692) (lf 12685025453))) (node (node (lf 11208351879) (lf 139101174472885) (lf 130857723298000) (lf 11208351879)) (node (lf 17044108140563) (lf 127008023044231) (lf 8523849793) (lf 17044108140563)) (node (lf 35736342749201) (lf 1761367) (lf 136349911810076) (lf 35736342749201)) (node (lf 35737416622121) (lf 14899970264) (lf 126458199326806) (lf 35737416622121))) (node (node (lf 92919001325701) (lf 106115691405495) (lf 1126034062429536434) (lf 92919001325701)) (node (lf 118208171532423) (lf 1794253) (lf 3391797) (lf 118208171532423)) (node (lf 810742502202318980) (lf 119311441666201) (lf 105564391079976) (lf 810742502202318980)) (node (lf 12953460905) (lf 1044962122311188646) (lf 138555109113976) (lf 12953460905))) (node (node (lf 113811198713999) (lf 7084410014100092207262) (lf 1040471) (lf 113811198713999)) (node (lf 84122707067016) (lf 14027448519) (lf 3514795) (lf 84122707067016)) (node (lf 10920940892388331913224) (lf 68725718556701) (lf 12214362166) (lf 10920940892388331913224)) (node (lf 1098977826827436180) (lf 2040041) (lf 1098977826827436180) (lf 1098977826827436180)))) (node (node (node (lf 9463472261) (lf 68723839311925) (lf 16980484269) (lf 9463472261)) (node (lf 99516071190675) (lf 14295867589) (lf 1139548161054703836) (lf 99516071190675)) (node (lf 990878240020267148) (lf 14430150867) (lf 116558433779736) (lf 990878240020267148)) (node (lf 12684992653) (lf 17114587295) (lf 16643981379) (lf 12684992653))) (node (node (lf 13356032135) (lf 103915996946589) (lf 130857454665904) (lf 13356032135)) (node (lf 100615582834835) (lf 12101532530700077023240) (lf 3252619) (lf 100615582834835)) (node (lf 35736342700049) (lf 999917878962176198) (lf 117658348077086) (lf 35736342700049)) (node (lf 106114751783081) (lf 1892579) (lf 138552827412566) (lf 106114751783081))) (node (node (lf 7379382255801213173892) (lf 106115691372703) (lf 16712114357) (lf 7379382255801213173892)) (node (lf 7895918115861830975622) (lf 1925327) (lf 3408183) (lf 7895918115861830975622)) (node (lf 100617059377319) (lf 14564368537) (lf 15771959336) (lf 100617059377319)) (node (lf 12282405043) (lf 66527500755017) (lf 12282405043) (lf 12282405043))) (node (node (lf 792713258540826760) (lf 11806208975238779502624) (lf 712759) (lf 792713258540826760)) (node (lf 118757524668552) (lf 16040714439) (lf 3441021) (lf 118757524668552)) (node (lf 1044928033423917192) (lf 139103053766869) (lf 12214689846) (lf 1044928033423917192)) (node (lf 1396149973036613654) (lf 16712016041) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 13221601413) (lf 106115557187765) (lf 16040911023) (lf 13221601413)) (node (lf 99516071190661) (lf 1630279) (lf 1139544861982818492) (lf 99516071190661)) (node (lf 87421577519247) (lf 8043744303020015894674) (lf 136349643374616) (lf 87421577519247)) (node (lf 12819243183) (lf 140202699579599) (lf 126457259802696) (lf 12819243183))) (node (node (lf 40133852274697) (lf 7084401006900703232156) (lf 2007251) (lf 40133852274697)) (node (lf 118208171548823) (lf 119311039013061) (lf 3408153) (lf 118208171548823)) (node (lf 11611218085) (lf 999917328870719638) (lf 12214255651) (lf 11611218085)) (node (lf 12953460911) (lf 1099005867595432100) (lf 136354877866086) (lf 12953460911))) (node (node (lf 95118293082253) (lf 140200686117023) (lf 2007253) (lf 95118293082253)) (node (lf 1261025489527685140) (lf 14027432133) (lf 3457353) (lf 1261025489527685140)) (node (lf 127004935774343) (lf 9150562459341049888920) (lf 100067638165556) (lf 127004935774343)) (node (lf 12282388627) (lf 1908967) (lf 12282388627) (lf 12282388627))) (node (node (lf 936845489248239752) (lf 12953567408) (lf 136905574121688) (lf 936845489248239752)) (node (lf 87421711769747) (lf 8781650092566125265038) (lf 85771570872336) (lf 87421711769747)) (node (lf 1433773) (lf 16980353229) (lf 13087801408) (lf 1433773)) (node (lf 100617260679318) (lf 1941739) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204357) (lf 16845873339) (lf 2072813) (lf 1204357)) (node (lf 14161240211) (lf 1859779) (lf 17114816731) (lf 14161240211)) (node (lf 981886983952629915) (lf 14027448465) (lf 136349106503696) (lf 981886983952629915)) (node (lf 1925307) (lf 17114587355) (lf 136352327729216) (lf 1925307))) (node (node (lf 10134560903) (lf 139100906021021) (lf 140203773452463) (lf 10134560903)) (node (lf 7822122132367603810436) (lf 127007083520135) (lf 140203706269886) (lf 7822122132367603810436)) (node (lf 35736342749213) (lf 9003002018649834406084) (lf 116558702215196) (lf 35736342749213)) (node (lf 16040583343) (lf 14967054545) (lf 136353669906516) (lf 16040583343))) (node (node (lf 92919001325703) (lf 1564735) (lf 1859795) (lf 92919001325703)) (node (lf 118208171532435) (lf 12175328519692063703106) (lf 3457321) (lf 118208171532435)) (node (lf 12148121765) (lf 16711885015) (lf 16912449571) (lf 12148121765)) (node (lf 106114751766673) (lf 131407143297191) (lf 16912449643) (lf 106114751766673))) (node (node (lf 113809185431687) (lf 140200551833775) (lf 991319) (lf 113809185431687)) (node (lf 119307280507029) (lf 13758931085) (lf 3424597) (lf 119307280507029)) (node (lf 1035923583082487942) (lf 1810525) (lf 136351522422836) (lf 1035923583082487942)) (node (lf 846776247694688404) (lf 15638257865) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 1548349) (lf 16980484269) (lf 1597587)) (node (lf 46731190542357) (lf 13758963909) (lf 8389369917) (lf 46731190542357)) (node (lf 85837127663781805736280084) (lf 14027432081) (lf 105563317338136) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 14967038111) (lf 14362001475) (lf 15906250925))) (node (node (lf 13355835527) (lf 106115557073053) (lf 130857723297968) (lf 13355835527)) (node (lf 17044108140551) (lf 7896134315035445444742) (lf 8523817025) (lf 17044108140551)) (node (lf 18143888220177) (lf 122610110881991) (lf 139648446742556) (lf 18143888220177)) (node (lf 26941189333009) (lf 14899970256) (lf 14362173526) (lf 26941189333009))) (node (node (lf 110511187370117) (lf 106115691405471) (lf 16980582645) (lf 110511187370117)) (node (lf 118209782210711) (lf 1925325) (lf 3506485) (lf 118209782210711)) (node (lf 1368103) (lf 136903762043033) (lf 13087604776) (lf 1368103)) (node (lf 11879653521) (lf 1071984270166769830) (lf 139654620758136) (lf 11879653521))) (node (node (lf 113810124955783) (lf 9371810785588751483038) (lf 1040439) (lf 113810124955783)) (node (lf 972861642219094152) (lf 14966989007) (lf 3482023) (lf 972861642219094152)) (node (lf 128104984289447) (lf 14832853205) (lf 13087719478) (lf 128104984289447)) (node (lf 9002857884217955877012) (lf 1908937) (lf 9002857884217955877012) (lf 9002857884217955877012)))) (node (node (node (lf 10000343173) (lf 68723839311901) (lf 15906480301) (lf 10000343173)) (node (lf 99516339626131) (lf 13758931077) (lf 1139548161054703804) (lf 99516339626131)) (node (lf 990895282651873420) (lf 14698586323) (lf 117657945423896) (lf 990895282651873420)) (node (lf 15906349229) (lf 140202699612375) (lf 16644595832) (lf 15906349229))) (node (node (lf 1122313) (lf 139100905971885) (lf 129757943038128) (lf 1122313)) (node (lf 118207768879251) (lf 12101532530700077006856) (lf 3293443) (lf 118207768879251)) (node (lf 1351717) (lf 999917878962176150) (lf 126454441230366) (lf 1351717)) (node (lf 97318524493969) (lf 1099008067021586628) (lf 139652339056726) (lf 97318524493969))) (node (node (lf 7379454313395251101828) (lf 140200686117047) (lf 2072821) (lf 7379454313395251101828)) (node (lf 1253401) (lf 1794243) (lf 3506487) (lf 1253401)) (node (lf 127005338443943) (lf 16711885001) (lf 136350717116456) (lf 127005338443943)) (node (lf 12550840499) (lf 66527500754985) (lf 12550840499) (lf 12550840499))) (node (node (lf 936828446616682632) (lf 106115624304816) (lf 2039929) (lf 936828446616682632)) (node (lf 17044376608787) (lf 13893165199) (lf 3539325) (lf 17044376608787)) (node (lf 1044931881915957384) (lf 14832804045) (lf 136351656640566) (lf 1044931881915957384)) (node (lf 105015642742935) (lf 16712016073) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 11074183301) (lf 106115557187741) (lf 17114718415) (lf 11074183301)) (node (lf 117110136316053) (lf 56630151028807) (lf 2089087) (lf 117110136316053)) (node (lf 999886538786652302) (lf 1744981) (lf 138548666662936) (lf 999886538786652302)) (node (lf 16040468655) (lf 122609976598687) (lf 15772221512) (lf 16040468655))) (node (node (lf 40134926016521) (lf 9298023808194401697948) (lf 2007219) (lf 40134926016521)) (node (lf 100615582834823) (lf 8560262142083443769540) (lf 3473689) (lf 100615582834823)) (node (lf 99517145063557) (lf 14564384981) (lf 12885426211) (lf 99517145063557)) (node (lf 11879702673) (lf 1099008066618687652) (lf 138553901154406) (lf 11879702673))) (node (node (lf 112710479126669) (lf 105015911309471) (lf 2007221) (lf 112710479126669)) (node (lf 1261021641035644936) (lf 14832771277) (lf 3490121) (lf 1261021641035644936)) (node (lf 100617059360903) (lf 14967087323) (lf 105565196386356) (lf 100617059360903)) (node (lf 1482805) (lf 16712016103) (lf 1482805) (lf 1482805))) (node (node (lf 10134659219) (lf 12953551024) (lf 16712007896) (lf 10134659219)) (node (lf 102815008792731) (lf 1712209) (lf 86871082516496) (lf 102815008792731)) (node (lf 1532077) (lf 14832738461) (lf 117660629778496) (lf 1532077)) (node (lf 104465886920854) (lf 1958123) (lf 104465886920854) (lf 104465886920854))))) (node (node (node (node (lf 1597573) (lf 12819325083) (lf 1941709) (lf 1597573)) (node (lf 7748434236364146507923) (lf 46734412161093) (lf 17114816699) (lf 7748434236364146507923)) (node (lf 981886983818403986) (lf 14027432137) (lf 85772107743256) (lf 981886983818403986)) (node (lf 128655344124076) (lf 14967070879) (lf 138551351017536) (lf 128655344124076))) (node (node (lf 11208302727) (lf 106115557138605) (lf 9372022478413690945710) (lf 11208302727)) (node (lf 7822230220957683957892) (lf 127008023109831) (lf 1148555359906676926) (lf 7822230220957683957892)) (node (lf 18144022437905) (lf 9003002018649834406036) (lf 117658213859356) (lf 18144022437905)) (node (lf 16040452239) (lf 122060556402896) (lf 138552693194836) (lf 16040452239))) (node (node (lf 110511187370119) (lf 35738356211743) (lf 1859763) (lf 110511187370119)) (node (lf 118209782145171) (lf 1695949) (lf 3506473) (lf 118209782145171)) (node (lf 11611185285) (lf 14564384921) (lf 17046683683) (lf 11611185285)) (node (lf 12953460909) (lf 1071984270166999238) (lf 17046683755) (lf 12953460909))) (node (node (lf 96217938927759) (lf 140200551833759) (lf 991287) (lf 96217938927759)) (node (lf 119307280507017) (lf 15906611405) (lf 3490133) (lf 119307280507017)) (node (lf 1384489) (lf 68725718605909) (lf 138550545711156) (lf 1384489)) (node (lf 1098981675319574692) (lf 15638257833) (lf 1098981675319574692) (lf 1098981675319574692)))) (node (node (node (lf 106662426886276) (lf 68723570860085) (lf 15906480301) (lf 106662426886276)) (node (lf 46732801155093) (lf 14295834821) (lf 1711436585126035516) (lf 46732801155093)) (node (lf 85837127663781805736230924) (lf 1712329) (lf 13087473688) (lf 85837127663781805736230924)) (node (lf 12684992677) (lf 17114587343) (lf 14362894422) (lf 12684992677))) (node (node (lf 11208417415) (lf 139101174472877) (lf 1071986469257216176) (lf 11208417415)) (node (lf 30238650343447) (lf 8486430125394151096454) (lf 8389599297) (lf 30238650343447)) (node (lf 35736342732825) (lf 122610110881943) (lf 13087522846) (lf 35736342732825)) (node (lf 35737416605737) (lf 14899937488) (lf 15772336214) (lf 35737416605737))) (node (node (lf 92919001391241) (lf 140200686117051) (lf 2040053) (lf 92919001391241)) (node (lf 118209782145159) (lf 1695939) (lf 3522869) (lf 118209782145159)) (node (lf 56628003282983) (lf 14564368585) (lf 117659019165736) (lf 56628003282983)) (node (lf 12953460881) (lf 1071983720075411622) (lf 139654889193596) (lf 12953460881))) (node (node (lf 783713206245908614) (lf 1581121) (lf 843863) (lf 783713206245908614)) (node (lf 118757524684948) (lf 16040730831) (lf 3449251) (lf 118757524684948)) (node (lf 792726454291169416) (lf 16980353243) (lf 117659958689846) (lf 792726454291169416)) (node (lf 1098981675319459988) (lf 1908905) (lf 1098981675319459988) (lf 1098981675319459988)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 17114718439) (lf 11074084997)) (node (lf 117110136283283) (lf 14295801989) (lf 1139548161054572732) (lf 117110136283283)) (node (lf 990895282651824268) (lf 14698602707) (lf 126454038577176) (lf 990895282651824268)) (node (lf 8707709976289488437388) (lf 122610245099679) (lf 16913031292) (lf 8707709976289488437388))) (node (node (lf 22541666164743) (lf 139100905971869) (lf 2056437) (lf 22541666164743)) (node (lf 87421443301511) (lf 114912455614661) (lf 3547567) (lf 87421443301511)) (node (lf 29140078370853) (lf 972895731106496662) (lf 136350046027806) (lf 29140078370853)) (node (lf 11879702697) (lf 1099008067021586596) (lf 15435915366) (lf 11879702697))) (node (node (lf 7379454317793297612932) (lf 106115691307167) (lf 16980549845) (lf 7379454317793297612932)) (node (lf 10330320810210796666888) (lf 1925339) (lf 3375425) (lf 10330320810210796666888)) (node (lf 100616656707719) (lf 14564270233) (lf 138549740404776) (lf 100616656707719)) (node (lf 12148170899) (lf 57731273269289) (lf 12148170899) (lf 12148170899))) (node (node (lf 936845489248256140) (lf 12953567420) (lf 16712106216) (lf 936845489248256140)) (node (lf 32437673631771) (lf 16040845519) (lf 3383707) (lf 32437673631771)) (node (lf 1044931881915941000) (lf 16980353237) (lf 138550679928886) (lf 1044931881915941000)) (node (lf 104465887019174) (lf 16712016041) (lf 104465887019174) (lf 104465887019174)))) (node (node (node (lf 13221666949) (lf 139101174472891) (lf 17114718383) (lf 13221666949)) (node (lf 99516339626117) (lf 118211393167559) (lf 140204511707358) (lf 99516339626117)) (node (lf 999903581552459926) (lf 1531274456545656852) (lf 139648178307096) (lf 999903581552459926)) (node (lf 12819226791) (lf 140202699579551) (lf 136352864600136) (lf 12819226791))) (node (node (lf 40134926082057) (lf 9298023808194401632412) (lf 2056419) (lf 40134926082057)) (node (lf 118207768879239) (lf 7969930299079227113608) (lf 3490073) (lf 118207768879239)) (node (lf 12148088997) (lf 119311441764553) (lf 14362001443) (lf 12148088997)) (node (lf 106114751766697) (lf 1099008067021340836) (lf 139653412798566) (lf 106114751766697))) (node (node (lf 112711552868493) (lf 140200551866551) (lf 16443416757) (lf 112711552868493)) (node (lf 1261025489527685128) (lf 15906513101) (lf 3244363) (lf 1261025489527685128)) (node (lf 127005875364007) (lf 14832853147) (lf 13087703092) (lf 127005875364007)) (node (lf 169328817643540) (lf 15638257865) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 14161191059) (lf 1614019) (lf 17114833147) (lf 14161191059)) (node (lf 120407194837147) (lf 14027448521) (lf 13087408144) (lf 120407194837147)) (node (lf 1925293) (lf 16980353181) (lf 126456722931776) (lf 1925293)) (node (lf 855784546461073558) (lf 1925347) (lf 855784546461073558) (lf 855784546461073558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7960f2843d03dd 0x50e04f81430466 0x7920f7c1d303f1 0x61a2e8c09f027a) (w 0x1262127c24f04b2 0xcca24cc49b086e 0x13dc268449b8736 0xefa25cc4b909a3)) (q (w 0xf221dcc3b90872 0x110424f43bf888e 0x174e202849289ef 0x4222eac4570902) (w 0x175e08981170406 0x17661c4829f0671 0x41a2edc08b03bd 0x172a2eec1db03b2))) (q (q (w 0x61a2efc45308b2 0x167a126c24d04ae 0x144212bc35906ae 0x95e12b851b06aa) (w 0x125a260c4f10981 0x274193451188fe 0x178e13381f88bc3 0xed2271c4f109c5)) (q (w 0xa8419b45e5880a 0x139627784e48bcf 0x1252145c28b0649 0x117c2f044ef88fe) (w 0x17a615183388bc3 0x61a1fac3f508f9 0x72c13e45eb837e 0x17be18783b08bdb)))) (q (q (q (w 0x13822f8c4050931 0x5e416284c909d2 0x17ce0ab81fa89c3 0x125a2fac13903c9) (w 0x17322fbc23708b2 0x6240c345f988d6 0x17f627884ca8bf7 0x12622cac595001d)) (q (w 0xe061c085ff8816 0x139e27384eb0999 0x61a300c23703d1 0xe0c2f4460384be) (w 0x18161c683388bd3 0x7ea303c4050855 0xdec1d346098892 0x1836202842c8c17))) (q (q (w 0x17da0bcc4c902f1 0x10f424944c986fe 0x14be297800e887b 0x17de0e984590c01) (w 0xca2118c23104f9 0x12242254601851e 0x183e23f849e8913 0x18461118235030d)) (q (w 0x1d2309c1d303d5 0x5140f3461580ba 0x89411c81868c2f 0x18660eb80868473) (w 0x7a412e818f030d 0x186e0e981ef03d6 0x142a30ec1d9030d 0xf0c23b461f83de))))) (q (q (q (q (w 0x188e12582768c43 0xed2310c44f0c41 0x103c16c4625880e 0xa04219842d05d6) (w 0x10cc0c6842a8c4f 0x18ae22784768c53 0x1372316c487030d 0x5a415984c709d6)) (q (w 0x9ec116824c898f 0x114c23b44dd84fa 0x139627284f28c5f 0x12c625984b10001) (w 0x9d2259c44f0769 0x47a279c19f0332 0xc5c244463181fa 0x18ce0e981e68913))) (q (q (w 0x133a31ac155030d 0x51431944b7896e 0xb1626f82c4899f 0x61a26fc21b030d) (w 0xeda110c2330442 0x13c425d4637880a 0x63c0f444cb8996 0x136e27684da89e3)) (q (w 0x12ea31cc413076d 0x13b4262463b89c6 0x18b2276c4bd098b 0x18ec06d462d8802) (w 0x18ec190463d8642 0x18fe23f84a08c77 0x1da320c2970775 0x3ec04346438392)))) (q (q (q (w 0x191e0d080728c8b 0x7aa26fc22709bd 0x5f412146498292 0xb7c216423d847a) (w 0x68403842438866 0x193601f81688c97 0x11da1fac35507e9 0x1946227864f87d6)) (q (w 0x11e2329c36b0641 0x6ec13d4655868a 0x3dc07c84e08caf 0x19661a8847881f3) (w 0xf8c23b465b88a2 0x5ec0be826c87c7 0x1400180d28cbb 0x197e229865481a7))) (q (q (w 0xcca330c3890665 0x1652331c3170706 0x6240f24665818e 0xe2c251466784fa) (w 0x8b40c3466984aa 0xe4c251421d843a 0x45c1b881088cd7 0x71c13e41178222)) (q (w 0x36631d80d88cdb 0x19be018803303f5 0x18cc03e801d0b29 0xb0a338c1d303d2) (w 0x113c23c4673861e 0x19de1d983c88ceb 0x19d233cc02701e1 0x94410e467b86b2)))))) (q (q (q (q (q (w 0x188a33ec27b04fa 0x71c0dd8187043a 0x6ec26f46238cfa 0x19b6113866c8cff) (w 0x1a061bd83070761 0x932272c4e5091d 0x1a0e13b827d038e 0xeba342c303075d)) (q (w 0xeaa343c3030712 0x11f2344c38306e2 0x54077468b87ba 0x66413d468d81e2) (w 0x9f40e2824c8d1f 0x71c0c3469184ee 0x9dc13e824b04a2 0xf8e22783e28d27))) (q (q (w 0x1a5618783ed0865 0x61a34bc4a90a39 0x3f410546998496 0x1a6e12a81f681fb) (w 0x1a7600a801703c9 0x166a34fc07d03dd 0x58a2cdc3d907aa 0x1a860cf81f5005e)) (q (w 0x3c2351c4050929 0x12a42d346a5868e 0x1a9e1ed842c8b4f 0xca22fdc19b0bf5) (w 0x111c0f346a9813a 0xc4c35444398872 0xe0c19c444788be 0x9ec0d284308d53)))) (q (q (q (w 0xe2c19c46ab8376 0xecc1ed83ca8d5b 0x1ac601381fa8d5f 0x137a359c45308f1) (w 0x1ad613e827b04a2 0x482324c45d0c91 0x80413646b780ce 0x180e132860284db)) (q (w 0x7da35cc4ab0b99 0x67c0fd46bb8346 0x61c35ec1d303de 0x1af413646bf8906) (w 0x12a42c3426d83de 0x13c627881ea8b0f 0x112a360c38b0669 0x26c32446c3840a))) (q (q (w 0x1b1e30181ee8d8b 0x9b2364c31100f5 0x74c0f486bd0c36 0x186e12a81ee84db) (w 0xb02365c62d0941 0x1ca366c30f07ca 0x9ea039c0270056 0xbc0fb46cf849a)) (q (w 0x1b4e1ac86b28da3 0x87c0c382510cad 0x67431646d5845e 0x8bc10f81868daf) (w 0x1b6e25485668db3 0x902329c0910ca5 0xf1a0c0c17b0302 0x113c32a42418766))))) (q (q (q (q (w 0x17e623285f88cab 0x18b2366c2a50d99 0x1b7625284a3083e 0x1b7e0e980b90bc5) (w 0x19fe35a867f0d25 0x128a35ac43f0779 0x1b86316818704c2 0x122a325c02b0c95)) (q (w 0xff4213448b8802 0xabe14082ae884f 0xc6a156c2810559 0x9fc14c431b8506) (w 0x17661a185d88533 0x184a371c4530c65 0xd04223461388a6 0x18e622a8638888f))) (q (q (w 0x189a320c45b0c81 0x12d4000462782fe 0x12d627584be8003 0x3a000c4e90001) (w 0xa0c00742cf859e 0x9fe13f800e8507 0x3a140c281001d 0xb240074285850a)) (q (w 0xb5616a800e8593 0x3a25fc54d001d 0x15ec00744e98b16 0x15362cb800e89d7) (w 0x3a2bdc599001d 0x15b4007458b8b1e 0x163e2c8800e8adb 0x3a287c50f001d)))) (q (q (q (w 0x13fc007455f8abe 0x3e291800e89ff 0xb62006c00d05b1 0x2c16c4007800e) (w 0xb6602386cc8017 0x1c005800d0b29 0xa4416145238b86 0x1652161c3ed061e)) (q (w 0x10aa2c8c0bd0166 0x7e22cbc4070616 0x12b42e745998c06 0xc0c1d346cd895e) (w 0x17ea373c38f0dcb 0x5d40b981f704be 0x56420b83e7077e 0x17ee0ac83c8877f))) (q (q (w 0x1ba61f783b3082e 0x129436bc18b0dad 0x96c13d82770946 0x71434c46eb873e) (w 0x1a6613e82770372 0x7ea376c25104f5 0x740f346ef80e6 0x1bce2fe81de8de3)) (q (w 0x61a37ac47f0945 0xcda0dcc1c50372 0x75407e41c58882 0x1bde1ca852281fb) (w 0x125a37cc4e30641 0xe5c29146fb8906 0x342754397873a 0x15ea1cec0070016))))))) (q (q (q (q (q (q (w 0x1bf62e480070016 0x31606280cb0b29 0x13ba065c0cf0cc9 0x74c0f44665881a) (w 0x1c0613386f48dff 0x1842381c4170c1d 0x10ca382c3fd0346 0x105c2524707882e)) (q (w 0x1c2e010827e8e13 0x5aa386c03f01c1 0x7fa387c0e109da 0x160c1ce4711819a) (w 0x1c4e20e860e873b 0x199622c82350cc9 0x9e238ac00d0501 0x9e612d86dd038e))) (q (q (w 0x5e60d581af02f1 0x1c5e20d815f0791 0x34003800b0b15 0x93c36e47198b5e) (w 0x6ec12786ca8e37 0x120c24a46cb838e 0x184420684948e3b 0x2c385471f830e)) (q (w 0x1c8e13486dc8e43 0x7ca392c2330442 0x1bf225cc0df0972 0x12e237ec5c9001a) (w 0x37a25cc247015e 0x61a06fc16909da 0x1722276c1c70376 0x1c9e1fe8401093e)))) (q (q (q (w 0x1c52394c44303d5 0x1da38ac29f0546 0x6415e41bd837a 0x1bc40f442c18582) (w 0xa8c06783388de3 0x1cb618c82828e57 0x7a2397c41f0941 0x1da398c0a10442)) (q (w 0xcca009c0790026 0x18841e44733872a 0x8242454621878e 0xd361a684788917) (w 0x199a39ac2ff075d 0x174a333c24f044e 0x1cde24085d388aa 0x3c4053800900a9))) (q (q (w 0x1a4a39cc68d01de 0x30407746938daa 0x1b2e20b86ca8dab 0xcdc1c48029055d) (w 0x1c02a473b866a 0x1cf6188830b0016 0xcd239fc4070869 0x12407947418182)) (q (w 0x30430483368e87 0x19b412782768e8b 0x3bc01280f28e8f 0x193e226864e8e93) (w 0x1d2e2048145076d 0x1aea3a6c3b3076d 0x1b440f746bb834a 0xbc0b246d183a6))))) (q (q (q (q (w 0xf741d986208e9f 0x1d4e18983248ea3 0xd261f8834908f5 0x129425186bb0c59) (w 0x27c32443f18c06 0x185e113861688f7 0x12623aac19902c9 0xc3c21a475786ee)) (q (w 0x1d6e11984ce8eb3 0x1d761c482ff074d 0xd0c3afc30f075d 0xc9400f83268ec3) (w 0x7a40eb870a8ec7 0x11cc2c6476583ca 0x1d9e27381de8b1b 0x17823b4c41f0949))) (q (q (w 0xd0c1d345e186a6 0x119c2b5476b861e 0x1dbe18883ac8edb 0x175a3b8c417093d) (w 0x1154249406180c2 0x1dce23f85d28baf 0x1dd620e838f0949 0x77a351c4550d45)) (q (w 0x6440a547778122 0x1dee1c984a48ef3 0x1df620e83a10949 0x115423f822f0929) (w 0x11fc26444958826 0x1dfe18583b08993 0x11f23c0c305075d 0xbc419b478387e6)))) (q (q (q (w 0xd640774785866a 0x17fe1bd85fe8f0f 0x15ac33a83450b19 0xcd22b5c76d0b26) (w 0xce22c6c3330062 0x105c3a842a98552 0xfde1fb84768ceb 0x116c300476d88a6)) (q (w 0xc1c14682be8c03 0xc1e1c58760857f 0x17823b0c22b0bd9 0xc6404345e18626) (w 0x1e2605a809303ae 0x17a62ec85e90015 0x1c723c5c38b074d 0x66c218471d880a))) (q (q (w 0xaa605f82a88f1b 0x17a2026c04d0585 0x11c05f82a3057e 0xafe14782bc8547) (w 0xb7c19284410925 0x1632161c45705b6 0xc642f345e9862e 0x1e3e23f86a28bcf)) (q (w 0xafa11bc2370be1 0xafe14f830107da 0x1d4a3c8c2af0665 0xc5c19a4753851e) (w 0x1e561ba83248f27 0x3c23cbc15902e5 0x1792023c0bd008e 0x11240fc45e588aa)))))) (q (q (q (q (q (w 0xddc22b83248f33 0x1e6e0ac81fa88af 0x1e7604e845f03d5 0x1d1601380290e89) (w 0x1e7e0e9845d03d5 0x1c4a3d0c38b093d 0x99c0ff4713871e 0x1e9609f879e8f47)) (q (w 0x2c003800d09d1 0x98407e44e98b46 0xcd4155872c81fb 0x17408945a38672) (w 0x6cc2f5411386fa 0x1cb6010814a8bd7 0x1c005800d0a1d 0x81c08345198a32))) (q (q (w 0x1e9e301863e840f 0x1ea600e801502dd 0x1cca3a9c45b0ea5 0x81c08e4317862e) (w 0x3041a38338823b 0xa2e1ba828a840f 0x17ca399c0c1066d 0xe2c10347ab819e)) (q (w 0x1eb62578542840f 0x19da043c43b010d 0x105c34a467782be 0x1ec618880788f5f) (w 0x13ba3a2c74501e1 0x119c29d47b38816 0x1d5e20287568a77 0x18023dac1450c71)))) (q (q (q (w 0xd32300c313067e 0xb8c14c47b788a6 0xf74237854085c7 0x4b407043dd88ee) (w 0xa8e1a582a28f73 0x19b426f824f0cad 0xd5c2f746578e8e 0xeac17683b08e8f)) (q (w 0x1194227854285db 0xf76232854307ba 0x3ca273c4e70641 0x2d42f347bb8096) (w 0x1ef601082988bcf 0x1efe205830b0869 0x1f0632884610a85 0x150620b84630a81))) (q (q (w 0x19442a1838b093e 0x151c23f83dd0a7e 0xc441d747c38f82 0x15163e185448f8b) (w 0x15162a286510f59 0x19442a185410949 0x150412a853a8a83 0x14f41ee853f0716)) (q (w 0x150c3e085470a8a 0xcfc3a943dd8ca2 0x14f61a585e68a77 0x1d6a16cc35705b1) (w 0xb74161453f88ba 0x150622a871c8587 0xafa026c3570099 0xdcc2ea42bf867e))))) (q (q (q (q (w 0x150e1a1875c86e7 0x1cf22a2c45f0e61 0x116438f45478606 0x151e18785468bab) (w 0x1c8211bc37f046d 0xb843de45e7801a 0xeb4187835a8e3b 0x11bc2dd471f8756)) (q (w 0x1262398c4650e43 0x15ea39ec40d046a 0x29a3a9c0bf016a 0x1d0a3adc0090006) (w 0x24c07747438136 0x119c2bc475d816a 0x119c2b747ad88c2 0x11cc2d847c188ca))) (q (q (w 0x13fa3e0c7c10aea 0x140c0058007001a 0x1f0e1c5833a8a07 0x1f1e185837d0759) (w 0xce23e4c33d08ad 0x198a3e5c0250052 0xc1400346638542 0xf7407c47cd861a)) (q (w 0x12c61ee84b081f3 0x1382000c3dd0001 0xf740bc44e187ba 0xf761f083c882f3) (w 0x10ba3e7c3b302b2 0xfda3e8c1910312 0xc2421547d3889e 0xe3c28c47d58816)))) (q (q (q (w 0xc6406383348faf 0x1f6e20284348fb3 0x16fa21ec4430879 0xec23eec46108c6) (w 0xd8c08347df868e 0x1f2c0764085810a 0xabc19c4107817e 0x51c1dc43638b46)) (q (w 0x56c15583ca8fc3 0x16640a9861c82b7 0x180c253461d83fa 0xb9c16f83a8894f) (w 0x1dde10887768753 0x10aa3a8c3fd0ea1 0xf7c1fd83fd061e 0x53414d84c687bf))) (q (q (w 0xffc1fe83c9078e 0xed43de83b68537 0xf6401e829a898f 0x72c215855305fa) (w 0xff40d4850307b6 0xfec16b82d3059a 0xf7c2ce87510b86 0xfec16684c6807b)) (q (w 0x73c01e429b87fe 0xb361ed83c8807b 0xff41e48033078d 0x1f407942d787fe) (w 0x49c07043df81e2 0x54405781f2898f 0x140e23185b883e7 0xd4414d403d807a)))))))) (q (q (q (q (q (q (q (w 0x10ac23e84b30576 0x170c15dc44f07d6 0xffc1fd83fd007a 0xfec1fe82ba807b) (w 0x23c06e42bb87fe 0x5a60a881688aa7 0x16760fb874f03f1 0xed23a7c01f0531)) (q (w 0x19e2396c3b70e5a 0xc442154679805e 0x5fc0e883fb07fa 0x9aa0bfc03d0306) (w 0xf6c0bf41d18726 0x17ea135c3e102ff 0x1c9a2fdc3ff07fa 0x1c9e01e8583095a))) (q (q (w 0x18861ff83fd0c41 0x1a2c1a283550559 0x170c1f482d7078e 0xffc16983fd0e4e) (w 0xc4c3e442d782fe 0x1826304833487d3 0xf22345c4ad0b85 0xffc1fe803304d6)) (q (w 0x1d461c582d68e4f 0x160c3a884ad0b91 0x11f42e14751807a 0xb5c196826b0ea2) (w 0xb4e1698727055a 0x9ae1fe826b0799 0xff4135816d078d 0x170a0b6c17f07fe)))) (q (q (q (w 0x1282135c4ad0c42 0x100413585c903a2 0x160c0c2818307fa 0xf942fd82d7007a) (w 0x5b60bf816d05a6 0x5fe1fe84010f41 0xa6a0c1c16d0a05 0xd540c185c3089e)) (q (w 0x11f40c185c306a2 0x60e1f581830b86 0x16e40bf846f0b5d 0x60c345416d82da) (w 0x5b42e4803d0b06 0x5b601f816a807b 0x1bca0bfc033055d 0xb41574183811e))) (q (q (w 0xfec1fe86a6805b 0xaec2e18503007a 0x60008178807b 0x19120bcc3110861) (w 0xe4c380418583b6 0xac0d0816483a3 0xe4c3d182670242 0xa6e1f687da84d7)) (q (w 0x14b215dc22b04f9 0x8b436e42d3895a 0x132428e422d84f2 0x9e6285851f0a0e) (w 0xaf216bc03d0d8d 0x17da196c3e5061e 0xf435f43518132 0xe4e0b083ca86ab))))) (q (q (q (q (w 0x7e41258251030d 0x74c0fd43cd807a 0xff6256858687f7 0xaf21ffc4a90b89) (w 0x10061ab830f07da 0x11f61ed84170481 0x180a264c03d0f4d 0xd9c1624503807a)) (q (w 0xd5c3af42c586d2 0x160e20b84a08a17 0xb361d984170599 0xed22c3c2550945) (w 0xf6c1da45af887e 0xf412745b98766 0x61e01e8186849f 0x1372126c03d0499))) (q (q (w 0xf411c44dd807a 0x88601e82208473 0x87226fc03d09bd 0xf433e421d807a) (w 0x172601e86828b87 0x1a422fbc03d0cfd 0xf436745fb807a 0x188601e86d88c07)) (q (w 0x1b82308c03d0c21 0xf41364645807a 0x166601e859884db 0x1a1dfc03d077d) (w 0xf434c4007807a 0x6e601e81b88cfb 0x32005c03d0015 0xf42ea400d807a)))) (q (q (q (w 0x19fe01e871a8bab 0x1512341c03d0e49 0xf43334545807a 0x151e01e85468ccf) (w 0x195a276c03d09d9 0xf43654657807a 0x1a4601e86928d17 0x1c52311c03d0c45)) (q (w 0xf41f84693807a 0xa8e01e82a287e3 0x1f322f5c03d0bd5 0xf42f34699807a) (w 0x129e01e84a68bcf 0x187231ac03d0c69 0x1c2af403d807a 0x1c006856c8c3b))) (q (q (w 0x1afe006854c8d4f 0x1c006800b0b1d 0x1b2e0d9821c8d8f 0x9ec13e8227049d) (w 0x137c12782768d9f 0x1b3e36781b3037e 0x14602883f90ce5 0x1872339c41f0d29)) (q (w 0x93a30ec00d0016 0x6fe13b827d037e 0x1b7234ac4090771 0x3425f46d98a06) (w 0x17ac13d44bf800e 0x6fc117821f049e 0x9dc12585ea837f 0x17ac37646dd84fa)))))) (q (q (q (q (q (w 0x17ae36e821f0c42 0x482370c2690ed1 0x1b605b806d023a 0x2de003800b0d7d) (w 0x9a408ec261030d 0x9a620f861084c3 0x18ca028c35700a1 0x12bc28646bf827e)) (q (w 0x140c11085f48ddb 0x12bc2ae45f584ca 0x6dc0e181868de7 0x1afe22e86be8e03) (w 0x976131825d030d 0x18ca01ec5030079 0x63c24c47158272 0x25404f850e8e37))) (q (q (w 0x74c2f947258a0e 0x105c0e1842c8e4f 0x2c25f442d87ce 0x1a9e00586a6897f) (w 0x92e128824b030d 0x11a0bac3ef02e9 0xc0c1d6404786ae 0x974318818686af)) (q (w 0x1efc0ce87d48c63 0x1b2c2e142398472 0x86427245c38dba 0x3ba272c65306d6) (w 0x30c2ca46cb8172 0x23428d46dd8192 0x62c281408d8a56 0xb5a3a8c1f702de)))) (q (q (q (w 0x88438a475f8b22 0x16442f985948e2b 0x2922f9c09b0126 0x1da603e8003017a) (w 0x17ce3d281d30be5 0x148a3d0c41b0791 0x1f1c18187a386e2 0x3f23d3c3af0756)) (q (w 0x18b207ec1870c5a 0x21c0f447c98c52 0x21e0eb809501f6 0xd5a07dc3910a45) (w 0x108421847cd8722 0x184424881b70fab 0x1f8e17082988fb7 0x1f9602580450a99))) (q (q (w 0x1f9e04c822103c9 0xeec1db801f05c5 0x1c8e391864485c7 0x16122f9c4650be5) (w 0x17cc28d47e98bee 0x17ce3b684650aea 0x7dc13287150a05 0x16540ab845d0e2b)) (q (w 0x17343d28095013e 0x14ac2e185850956 0x170e0e9846506d6 0x14da3f4c4ab0fd1) (w 0x1fae05480b10bc6 0x27c2ca81570e29 0x17340e987a5012a 0xefc398471588ca))))) (q (q (q (q (w 0x23409780d9006a 0x1fac22e87150a56 0x1fa42e686cf0b0a 0x74c23280d50b86) (w 0x5c41f38720877f 0x18443808153027e 0xd522e1c4650446 0x1bc424b80a500fa)) (q (w 0x8dc2e181d30dfe 0x177c06a831d0e7a 0x1f6a052c4650b96 0xdec29186bf0606) (w 0xefc2e580a506de 0x17cc3b684650aea 0xdf43d140a588e6 0x101c14683b886ab))) (q (q (w 0x11943e98564877f 0x19442b240a5814a 0xdbc1bd861c8b87 0x17ce33782808bbf) (w 0x172a367c3e10f2d 0xc2c14c46f18956 0x1db619587c08e2b 0x10743cbc4090861)) (q (w 0x1e9623286b88f47 0x15d423786e90b75 0x172c23287a508e6 0x1c82374c4650b0a) (w 0x17e41278195085a 0x72c232827d04f6 0xd543bf442d8dd2 0x1e9c1c383910a46)))) (q (q (q (w 0xdac091863c8dd3 0x10b63e9842c8c7b 0x1c861b7837b0a45 0x12c0a086cf0e61) (w 0x119428d85750b22 0x1cc421187ce8b23 0x124c1b7837b0a46 0x173423f803d0826)) (q (w 0x15d422a859108d6 0x139c3bb403d88ca 0xd941bf852b0122 0x10b4239803c89cf) (w 0x148c11c8380807b 0x1c7c1ad838707f2 0x8e61bf87cd0dd2 0x8e21adc7a1030d))) (q (q (w 0xf406a832b063a 0x77a11cc465085a 0x12ec28885fd041a 0x4a423580db0b9a) (w 0xdfc11c85370162 0x1154052803d011e 0x124a11cc465085a 0x1154208828d0b5e)) (q (w 0x10b40e885f888d7 0x1dda2c8c4650aea 0x36c2d7c4bb0bfa 0x4bc2c885370162) (w 0xf404782390a56 0xf62398465014a 0xf42c285eb0859 0x1f4c19587c108ca))))))) (q (q (q (q (q (q (w 0x128417b86f4807b 0xdbc25f40db88fe 0x10b61ae85228473 0x1884277851105ce) (w 0x1bd431f80db084a 0x17e422a8495049e 0x36e32784650b76 0x125614881490775)) (q (w 0xa342f383010869 0xedc1da848109da 0x12fe2a084ec8603 0xc02288c4550c6d) (w 0x11543518541087e 0x10941e44301880a 0x36e23780da884b 0xaee2a084ed0575))) (q (q (w 0xa6a180c3ed0601 0x87c276829b861e 0x193c23285848b23 0x18d421240db81b6) (w 0x106437e4425830e 0x108421545e7882e 0x107421684a28bd7 0x103420584c90a06)) (q (w 0x10b623f84ef092e 0x120c277c717030d 0x1dcc2fc4483887e 0x18de1ed874c8c6b) (w 0x15942fc84e70ee5 0x3c206dc0db0c9e 0x80411d44e78172 0x104c38d86388477)))) (q (q (q (w 0x4261b081088827 0x1b121b0c3430cc5 0xfb41df463983a6 0x125622e8494877f) (w 0x3f20b4c3d502d1 0x2403640fd8442 0x8b612d822c80db 0x382036c2d100d9)) (q (w 0x3ea12dc1330076 0x193c2fc40fb870e 0x97435b8630870f 0x10b413484c887ab) (w 0xe1c3b6866508b2 0x1d7a06dc64f01b6 0x9a60e9863909e2 0x1c5206dc46501b5))) (q (q (w 0x63c39642b7856e 0x10921c3c3b30c6e 0x61a212c7010c4e 0x10b622c86110df6) (w 0x1f5a264c00d0a5d 0x6e403b4631870a 0x46c34c80748373 0x1a409040ff81fe)) (q (w 0xdec27440698722 0x66c0c3411b86de 0x3fe02c80fe8337 0xa4c005800d04fd) (w 0x18c03a4293852e 0x193e17682928c7f 0x34141827f08ad 0xdcc185800b000e))))) (q (q (q (q (w 0xd4c1bb83b105da 0x115e22a863686e7 0xe1e20283db070d 0x9ea306c3e70c19) (w 0x106c0c3466389da 0x141401d859e8ccb 0x1b1617b84308d6f 0x87c31084ed0fa9)) (q (w 0x1b3e1c28770843f 0x1b8231ac3770c69 0x1f405143a18742 0x18d632d86348dd3) (w 0x10b237dc30b09d1 0x8ac15d442d8e7a 0x18d423285a48457 0xc0215dc65101b6))) (q (q (w 0xe8408e43018b22 0xf4c2d0411d8efa 0x191c0b743a18b7e 0x16409e87e7036a) (w 0xd0c19941b5809e 0x189c0c343d38716 0x12142438717078e 0x105c34584a1087e)) (q (w 0x15cc2c8c3db04aa 0x1712313c5b70b8e 0x16041c584af0e06 0x16dc2e385ad0c4e) (w 0x171e33a85c68b8b 0x16dc2e385c50b81 0x19442e045b788c6 0x1e6419a45b78b6e)))) (q (q (q (w 0x12b434885808b8b 0xffe32a85c107fe 0xc92120c4190481 0xffc2db43258526) (w 0x1f421ffc5730b5a 0x5ec1638309084e 0xf1c01981628ae7 0x86c27641638792)) (q (w 0x13b633685c90c06 0x24604887670ca5 0x1cda2c0c19f0d1d 0x4a427e45ad86de) (w 0xcc0ff45b78266 0x103411784988b8f 0x10361c28586845f 0x10c224cc29f0665))) (q (q (w 0x11842da460385e6 0xe241a184988c4f 0x1f6416082828933 0xbfc14f84990e56) (w 0x130a17fc3890686 0xe2439a44c38df2 0x1a4c19646358686 0x3400386c704fe)) (q (w 0x13a2323c3430016 0x3ca274c71901b6 0xf3a329c0a700aa 0x1a336c333088a) (w 0x2fc05a86530d0e 0xdfc1bd83470e72 0x2c157465386de 0x1bec3ef467585d6)))))) (q (q (q (q (q (w 0xd1c1d5838305da 0xd36226834c8d17 0xd34233830b0a45 0xeac1c182ed0fbe) (w 0xc2c353444d868e 0x1f7c1768691089a 0xbb61a383ab0706 0xbb2226c30b0c39)) (q (w 0xa0c19946538ca6 0x1a64005800d0502 0xdec1a383050746 0x1eb439043a386de) (w 0x1a441d783890716 0x194a1a6c34d068e 0xd34176831d0746 0x1e0432942ed85da))) (q (q (w 0xd1c1bb811b0712 0xdcc345411b85da 0x46e11582ed0236 0x38c15786a90019) (w 0x5d4306875b014e 0x16043b0834706e6 0x6cc13d81a50462 0x10fc1ee40e38236)) (q (w 0x6cc13d81a50b02 0xf7c18c873b0bae 0xb0c16f80a7016a 0x1d84071837b0fbe) (w 0x46c0d98231068e 0x1d4c236856c814f 0x29c0778749016a 0x46c0df83470d22)))) (q (q (q (w 0x29c3d487ba814f 0x46c1a381b30b02 0x29c31085ec814f 0x29e1a386870236) (w 0x2c349827f0801 0x1a0431a8007001a 0x29e1a385ad014e 0x38e21182a7078d)) (q (w 0x46e06780c704fd 0xb320bac2190bb5 0x1e520d9c47d0066 0x12b42bd41bf8526) (w 0x8c6232857c8457 0x12ca161c2bb0ac1 0xfac22783bb0ef2 0xbb6202845685bf))) (q (q (w 0xcea1a6c4110779 0xe2c2854373855e 0xe0c1b683aa8747 0xd1c05d860487bb) (w 0x100601f855287bf 0x129413d86d704ed 0x1b61c8806c8823 0x12142438425078d)) (q (w 0x1dc420b83e7087e 0x5be0ab816e8723 0x74c30d802f0d35 0x24c04d858a805f) (w 0x109605e87268847 0x115e05980bd0b15 0x2422a9c09901d5 0xa9c12040918432))))) (q (q (q (q (w 0x16a432d85cc8483 0x175e0a0857a8b03 0x7661e681d9030d 0xa2c1b684990df9) (w 0x1562145c33f0626 0xe841ec83b302b6 0x1bf219fc5a107a2 0xe241c182930f2a)) (q (w 0x15621d0c45b0626 0x16841ec833f0bae 0x116c145853a867f 0x93429c428b8b52) (w 0x1eb2126c12304ee 0x1c3c0d482750496 0x1d5c366424d849a 0xcfc01f824d0b12))) (q (q (w 0x25c0f185590a5a 0x16a409f81450142 0xa2c2d08089026a 0x168c3ee40978b02) (w 0xc8c1d083790dd2 0xcf41d083aa8143 0x147c04b801d0142 0x19d204bc5810b52)) (q (w 0xeac1d7836d06ea 0x1d4c1d083390b46 0x16a400e80970682 0xbc4149401d8516) (w 0xc4c2d1833706ba 0x8408d87ac812f 0xc4c00e845b0652 0xce2050c5a90b02)))) (q (q (q (w 0x1f7208dc2f305ee 0xc9c01080a1012e 0x16a422d83130652 0x16a419e8581003a) (w 0x25e1538660803b 0x16d2050c3750efd 0x762c0801d08ca 0x78e03e80810221)) (q (w 0x1e4a126c6cd0b11 0xa8419642758706 0xa2e1c6836284ef 0xa7e349829f000d) (w 0x182178c07d0c01 0x1c2030c2cb06fa 0xc05141a7834e 0x177c3bf861c8147))) (q (q (w 0x1132179c5ad0d0e 0xb0c36d42f78606 0x109a191c5650656 0x8b2194c42b0376) (w 0xca421a422d873e 0x94c06685c48653 0x17240dd821c865b 0xc2439f421d89ba)) (q (w 0x188425f430987da 0x6fc30e41bb8376 0x17a415741bf88b6 0x33419d4317862e) (w 0x69e17c81a68673 0xbe623e81b30559 0xbac19fc4f70935 0xd0c17942ef85de))))))))) (q (q (q (q (q (q (q (q (w 0xe6c30742f38586 0xf6c12043a1883a 0xbde17b83a68483 0x56e1d983e102b5) (w 0x5e21d3c2ab066d 0x11d42e14179839e 0xb1c18981be87a3 0x2405141bf8596)) (q (w 0xe0c1c4861c8147 0x159c1bb82f6858f 0x16b42b342cb8952 0x6fc16384a90596) (w 0x6fe19e83d10aca 0x6e00d82e50531 0x62e100818b0335 0x12c20cdc5f90c4d))) (q (q (w 0xe4a055c0ab015a 0x6940ff40ad854a 0x7a2152c15f0cee 0x7ba100c1d30402) (w 0x117403f82010106 0x82434f86fe80ff 0xecc03f844b040a 0x61a03fc45d03a6)) (q (w 0x11741d9815f0e96 0x1f40fd408380fe 0x7b203ec08303a6 0x11740a283b7032a) (w 0x20c03e835b0403 0x1f60e983b300fe 0x52424a82e30c91 0xc6c361407f88ba)))) (q (q (q (w 0x102416881ed030e 0x12541db82ad05c6 0xe22e80030292 0x120c24b87e30769) (w 0xc41528611080a 0x74c05681610796 0x20e1d987b508ba 0x20c202827f0769)) (q (w 0x11740e983b300fe 0x12a42bd408380fa 0x5840018280854b 0xecc1e483c70cee) (w 0xe20b807d03a6 0x7c17180ad04fd 0xecc0a282010776 0x80603e845d03a6))) (q (q (w 0xecc0b0866f0795 0x12a42ca42c783a6 0xb8e2a6862f0597 0x20c03e82c70af6) (w 0x74c1d9807f0006 0x1fe22e874a8007 0xc5414986250015 0xc40ff82090896)) (q (w 0x11740e983c5055a 0xecc38b807f030e 0x1532041c4190006 0x5840a4801d0596) (w 0xeec320827e803b 0x1014317801c8527 0x5841498417063a 0x117403e80830796))))) (q (q (q (q (w 0x1c2c1da80030766 0x20c1e581610526 0xc03e845d0766 0xa040a48292803b) (w 0xecc1e483c702c2 0x20e001807d08ba 0xed4214834f0579 0x2b424a828f0502)) (q (w 0xecc0018083003a 0x179a001c07d08ba 0xb5424183c705c6 0x5240a282810592) (w 0xc4c225807d0526 0x11741d981d30006 0x20e1558392803b 0x9fc14a8419000d))) (q (q (w 0x179c20282e2815b 0xeec1da81490592 0x8040c38489015a 0x74c1e583c702be) (w 0x20c00e807d08ba 0x13ba056c3b30006 0xeec14a80070912 0x74c10082810292)) (q (w 0x20c00e807d08ba 0xc05682a70766 0x1c14a834c8007 0xef200ec45d0292) (w 0x1f622e8149052a 0x7b2001c3db0005 0x20e22e8145046a 0x117412584df099d)))) (q (q (q (w 0x13c42cc826c815b 0x36c2d8415f83a6 0x22c3dc41618b4a 0x16e438e82ec8403) (w 0xabc19b426d880a 0x139a147c7ab0f36 0xdd4291429386b2 0x11d40cd42ab86da)) (q (w 0xabe06084568337 0x9da15ec4850819 0xe6c17742778686 0x2b612880ac858f) (w 0x182128c455070d 0x2f43a24005800a 0xb8e1cd833e80c3 0x1d62134c45d04d1))) (q (q (w 0x6640b142e58812 0x14b20b1c42f0792 0x121436740918122 0x142c1ae874685df) (w 0x18b40cc83c885ef 0xc0c17d4315887e 0xd84146864685f7 0xc6e1e082770482)) (q (w 0xa0414187330ad9 0x240638372866f 0xd3612581f6867f 0x1632118c2310b09) (w 0xadc0b1434f8716 0xecc1e38149027e 0x11741ed85b90c6e 0x3c4014828a82c7)))))) (q (q (q (q (q (w 0x2ec1ef83470d1a 0x6f618881bc8517 0xeba15bc3890dc9 0x172a1adc3ab05ba) (w 0x15321b0c65108ca 0x13ca1b9c09b0126 0xe6425143878302 0x1042a64393890a)) (q (w 0x2d42a640418092 0xd842d94399817e 0x26c04985f2876f 0x10dc39443c183a6) (w 0x3cc3ae87e4878b 0x16cc1a383610b66 0x1f9435243c786c2 0xf1c04d80930732))) (q (q (w 0x16ca1ccc3610b66 0x173a1e3c3610d4a 0xc6436043c988c2 0xf2205ac347016a) (w 0xf2e1b085b30746 0x16cc06084670aed 0x46c24f43d986c2 0xf6436084410716)) (q (w 0xd842d983c9068e 0x10403e80548237 0x2d41cc80ed020e 0xea436084450796) (w 0xf6413a811b016e 0x16cc1a383c90716 0xa41e3404186c2 0xf64356804106e6)))) (q (q (q (w 0xd842d983470792 0x1043db85ca8083 0x1672020c3610b66 0xf44191407d8d76) (w 0x16c32140b58ad2 0x112c22a856681db 0x76c0ff82090952 0x157c0c38319018e)) (q (w 0xf442b281410276 0x41c17686da820f 0xf9c1d9815b0f42 0x15a405a856102b2) (w 0x17c2083c3d10aca 0xbcc22a825104da 0xf442b281bf0db6 0x41c2b480b50ac2))) (q (q (w 0x159c3798591016b 0x41e1e885650586 0x2d420b838b0949 0x1c0c2b34107820e) (w 0x11942b0838b095e 0x2d408382550aba 0x65a05ac3d10aca 0x1440a541078036)) (q (w 0xefc146804d0ae6 0x17403b404d87da 0x2d4231856280a3 0xad205ac3d10aca) (w 0x119c2b240398072 0x2d605a855b07a2 0x10c2016c2f50059 0x107418184a50316))))) (q (q (q (q (w 0xdbc1bd8719071e 0x11fc2e984050d46 0x50632b80b48237 0x16440acc4630b55) (w 0x12bc2be84670ade 0x2d208dc11b0b66 0x46c0cd415b89be 0xe141c787188237)) (q (w 0xecc1ed807e837f 0x94619e83dc8413 0x1bda15ac43b02bd 0xc05a42c38736) (w 0x5d426582008007 0xbd61c586d885e7 0x7bc0fe838703b1 0xa8416041d98496))) (q (q (w 0x11940ac42a187ca 0xb06232851482b3 0xec2191c4650235 0x149a1aec3af06ba) (w 0x118c2c7437388ca 0xe6625486fc870f 0x7f21cdc5f70169 0x2d2012c027004a)) (q (w 0x10428e41fd8baa 0xebe33d85128753 0xefe1be8371000d 0x2d20c6c18d0fc1) (w 0x2ec07742298452 0xf1e204867e8177 0x95438484630aa1 0x153c1c584670a92)))) (q (q (q (w 0x1564328855508ca 0x1e400980568797 0xf46185860a8027 0xf6632884610aa9) (w 0xe843b9837b0471 0x152a11cc3d90ab2 0xf2e25784a90796 0x155c15d82390a9d)) (q (w 0x8e632885550796 0xf2e20f878d0941 0x2d21cfc39f0e45 0x7bc05a40998132) (w 0xb441ca831683df 0x75e0eb80b485a3 0x10d218bc4370d69 0x8cc05a43d987b6))) (q (q (w 0x4e609c80b48467 0x2d20f3c1e70169 0x50c05a41eb83d6 0x7a60f480b48287) (w 0x2d210dc21b0169 0x27405a4227844e 0x7b60f680b4813b 0x2d20f2c1e50169)) (q (w 0x117405a43dd8ba2 0x27e04f80b487cf 0x2d204ac0950169 0x26c05a40938126) (w 0x103622980b48137 0x2d2214c4590169 0x4f405a442b88be 0x74e0e980b4827b))))))) (q (q (q (q (q (q (w 0x2d20eac1d50169 0x4fc05a42238446 0x5160a280b4827f 0x52a0a4c1490169) (w 0x77411e414b83ba 0x8d611a80b4847b 0x2d2217c6330169 0x88405a444d8dc6)) (q (w 0x114e30980b48443 0x2d222bc69d0169 0x111c05a44598dbe 0x117627880b4888f) (w 0x2d222fc6110169 0xb5c05a44618ce2 0x125635e80b485af 0x2d224bc6490169))) (q (q (w 0x7740c044398872 0x126634180b48303 0x2d224dc7050169 0x199c05a44a18a8a) (w 0x12fe36880b48963 0x2d2265c53f0169 0x1e2405a44cf8eca 0x11ee23d80b489bb)) (q (w 0x2d226fc79d0169 0x1e7c05a44e78c32 0x13c62f080b489df 0x2d211bc2370169) (w 0x1d0c05a44f38eba 0x147631780b48a17 0x2d2296c6390169 0xfec05a435186a2)))) (q (q (q (w 0x14fe39280b487f7 0x2d207ec0fd0169 0x1afc05a4087810e 0x15262fa80b48a8b) (w 0x2d22a5c7e70169 0x77411d426984d2 0x10b621680b48477 0x2d20dac1b50169)) (q (w 0x1acc05a44ed89da 0xb7e0ee82de8a9f 0x1ba22a8c6d30169 0x154c05a455583ba) (w 0x109621280b48aa7 0x2d22abc65f0169 0x2b405a402f805e 0x57e0af80b4815b))) (q (q (w 0x2d200ec01d0169 0x20c05a407f80fe 0x28e0ee80a28107 0x2d2026c1dd0099) (w 0x10405a416382c6 0x7761e280b48083 0x2d21e0c3c10169 0x108c05a43a98752)) (q (w 0xad615a80b4878b 0x2d2104c2090169 0x46c2d840b58c2e 0x4de09b81e08847) (w 0x78606480c30b15 0xee201dc03b0401 0x806203843505b6 0xb6e00580070991))))) (q (q (q (q (w 0x8840cc81a100f1 0x4161af810480f3 0xcf4189845b0649 0x1326386859e864b) (w 0x15661c283710edd 0xd222adc6f10b99 0xcdc287434988a2 0x3417885d8866f)) (q (w 0xbc629d837506da 0x2dc14083d30731 0xafc155800b000e 0xdb41ba82f10692) (w 0xaae189853b06ee 0x127a0f2c09b03c9 0x193a15fc485072a 0xcf41f483770b5a))) (q (q (w 0x36e06d836085e3 0xcc4153835b0739 0x1294350843f079e 0x105c17783910ee2) (w 0x30415a43318716 0xdcc29543498e82 0x16ec2c885f886b7 0x10442c3436188de)) (q (w 0xd842ba436d84aa 0x17c0dc436188ca 0xa3c2918055061a 0x9d4078878500e2) (w 0x5f40bd8319068e 0x3042ca81db079a 0x18202ac1190562 0x1a3202ac055068e)))) (q (q (q (w 0x15602a80c1068e 0x16c2009c3110025 0x1561b0857500aa 0x17e34387210761) (w 0xa3420383ed0769 0x6e633d85b080e3 0xaba13ac6510b61 0x46c0dc428f8a5a)) (q (w 0xd860eb81e88373 0x9321b9c11b04e9 0xc42e3424d87fa 0x54416685ba8063) (w 0x17ac22f4151829a 0xdde0a281ec86eb 0xb8a12dc08f04b5 0x1bf214fc29f083a))) (q (q (w 0xd0c2d686350d02 0x6ec10f827c85c7 0x1b1a0ddc303080a 0x9d210fc52307c6) (w 0xe0c291427588e6 0xe2c12786f48723 0xe6623685cc872b 0x6ec390822f072a)) (q (w 0x119c13a865504ea 0x74c2a481f68377 0x1434256851e845f 0x147c348869684eb) (w 0x194428d439584aa 0x8e21cac395079f 0xe5437643d38a8a 0x4fe09f8238872b)))))) (q (q (q (q (q (w 0x8a410d810509b9 0x13c421584cf04fe 0x2741a080bb088e 0xd0404e87488177) (w 0x41414b80ba820b 0x8e205dc1b9088e 0x12c4251410582ee 0x11b42ba41778716)) (q (w 0x1eb414bc5cd0437 0x5c0ee81770aae 0x26c1a386d501e6 0x50415241778372) (w 0xd1c27980410b2a 0x6e40bb8557014e 0x112409a81e68283 0x8e41d3816b0876))) (q (q (w 0x2fc01a804501d2 0xec417386aa82d7 0xa5a0bbc15b0a8e 0x1843e5838b0aae) (w 0x7761a380bf01e2 0x130c0b4816b0b7d 0xd404484a90b52 0x166a0b4c0450472)) (q (w 0x5a42bc416b8d5e 0x6a41b2816b0952 0x19e42a3827d0762 0x2c0bb82390052) (w 0x1f2c1c1838b0712 0x2fc0788061008a 0xd1c15180410e92 0x2ec0a081dd014e)))) (q (q (q (w 0x75c0f540298372 0x24c1b040458126 0x2ee285850480c3 0x82a05fc0c10929) (w 0x110c0f4414183aa 0x1e0c11c4169886e 0x19ec3b6802882d7 0xc2c3ef40298736)) (q (w 0xfcc11c417786fa 0x5ce0b9823883af 0x65a0eec0c105ad 0xf8c2d54197838e) (w 0x79e0f884710f82 0x74c0fb81530441 0x82e257851a83d7 0x74c3bd803d00f9))) (q (q (w 0x10ac32c403d84ce 0x145401e85130416 0x7bc0e883a9019a 0xc34028403d84ce) (w 0x9940b281fa80a3 0x1bba0e8c1d30c3e 0x16c28d844d0312 0x74c28183950466)) (q (w 0x16c0e480728313 0xc4430a800a80e7 0x61c0a081010eea 0x57411080730c5a) (w 0x6240ff80270056 0x1ce28381d303a2 0x141c25f84cb0a05 0x40601e8509024a))))) (q (q (q (q (w 0x8cc02d81e3022d 0xe9403c411782fa 0x11e40fb81e907e2 0x1d203cc50303a6) (w 0x119428d40758622 0x31c28a807902bb 0x1e4206815c80f3 0x16428780c70a2a)) (q (w 0xb0428d407580ea 0x95c23c4079881a 0xac403c82c10a36 0x15e2878057018e) (w 0xf9c0f681bd0441 0x1d402b8059002e 0x146200bc11703a6 0x15e242862d00d6))) (q (q (w 0x34c002838b094e 0x15c31884a6800b 0x1428780810226 0x14fc08b8017034e) (w 0x127413c80730202 0x4ac27c81250a0e 0x502002c03d0a12 0x5a40c3850f0102)) (q (w 0x7ac0a9811707ba 0x14fc2a4822f03de 0x4e40b740178a0e 0x10c0fb85030382) (w 0x13e4002801702ae 0xf428481250256 0x304352400583a6 0x14940528527002f)))) (q (q (q (w 0x29400b8532807b 0x152c01e81250a62 0x74c0bd813909be 0x14b42974017809e) (w 0x2cc2128125007b 0x1422c801705ae 0x4f4229835a8087 0x192c3d84057836a)) (q (w 0x13e02782cf039a 0x10c027809b00ad 0x77416b81f70166 0x11640e980170a06) (w 0xd6a00bc005084a 0x1d4406081f503d6 0x12c0f280eb08a6 0x10e0e9809b027a))) (q (q (w 0x12e27f812b0a5d 0x57c2a4840d06b5 0x24c077834703de 0x9bc021804b0166) (w 0x13f2021c42508b2 0x5c0218131024a 0x14da00bc00508b2 0xd64021c53308ca)) (q (w 0x5940198679040e 0x12e22c849507f6 0x12c05e80b30079 0x1422c8125007b) (w 0x116401e404b802e 0x13e05d8594807b 0x1194280850b0b15 0x2f4060854f009e)))))))) (q (q (q (q (q (q (q (w 0xa3c00240578166 0x1ac232826880d7 0x4ac02b80e506b2 0xf60028017007a) (w 0x264103835906b5 0x9c019867901d6 0xf424a83fb02ca 0x1600280170096)) (q (w 0x4a4290826703dd 0xb6a00bc005025e 0x12941c2838f00a2 0x1d5413281a10346) (w 0x7ec0e9826b02ca 0x74c00b826b0b6e 0x190a019c0050252 0xdf4005830500ca))) (q (q (w 0x1dba01ec05b06e2 0x16c01e81150212 0x9ac281825f0466 0xcc0f7800903a6) (w 0x140e9826b0b6e 0x2542974009802e 0xb5c2a481570286 0x240f785e303f6)) (q (w 0x1409481d3002e 0x5e0e9847a8013 0x4e43358437085d 0x7ac0fb815301fa) (w 0x1dea019c26703a6 0xcc13381d300fa 0x14d423785328067 0x12e1c5876e807b)))) (q (q (q (w 0x140c0258775077d 0x33c297809f022e 0xcc2db803d018e 0xce00281290012) (w 0x334293846f0a51 0x4bc00480330a42 0x14ba002c0050252 0x26c049800f024a)) (q (w 0x1600180048013 0x10a019c4650a65 0xd641a3835b024a 0x4c402484fc807b) (w 0x13ea021c5210a5e 0x494095800f0092 0x1d2407980b30086 0x19e40fd400f81de))) (q (q (w 0x3c04e80090ed2 0x1412004c1d3007a 0x1ac2007c50108ca 0x2405c803d83a6) (w 0x12e23281b88087 0x12c2e681610de1 0x10c0758293013a 0x1403680470516)) (q (w 0xf12021c0090172 0x24c1a3859508ca 0x3ac07882930136 0x119429140478172) (w 0xcdc16a8551078a 0x24c07482c9059e 0x14606a81f10136 0x8fa025c3470095))))) (q (q (q (q (w 0x40c1f3806108ba 0x12c2ca816109ce 0xd641a3835304de 0xd6c098800f0092) (w 0x1b2c15a8359068e 0x2e4021804700a2 0x2613781d30012 0x1b2c1a380050335)) (q (w 0x7ba021c0090132 0xf42ca814304ba 0x154c15a81850086 0x26413780b90f0e) (w 0xc8c35c403d8012 0x143c380ef068e 0x241a880410132 0x11942a885228083))) (q (q (w 0x6e416482cf05aa 0x2cc05e80c10a5a 0x14dc095804e8087 0x12e23282ae808f) (w 0x124007812b0065 0x39c2a880470096 0x10406080bd0166 0x10c0754033807a)) (q (w 0x2600480990066 0x9d2019c4970a1d 0x4a4004826f000a 0x142568538807b) (w 0x132c12e403d807a 0x115c07f81108083 0x9c31f404380b2 0x88402d80870b16)))) (q (q (q (w 0x7bc0fd849504ba 0x74c232801703c2 0xf423a800f0622 0x1400482750266) (w 0x1040f7400f84de 0xf400780cd002f 0x19c02c81bc801f 0x1b741fa8012804f)) (q (w 0x3240a98199004e 0x74c13181f700ce 0x9e04f80428027 0x112c274848b0b39) (w 0xa141f1840d07ee 0xb5414182c9059e 0x128411080270dba 0x30c06480cd03a6))) (q (q (w 0x4a428d40138026 0x4c32880278a6e 0x4e004800f000a 0x324061853f0065) (w 0x74c27c812b0a12 0xce009810b0012 0x324061847b09fd 0x4c01981330b6e)) (q (w 0x5c2db401383a6 0x10428440178026 0x5c27c81ef0256 0xf3a00bc0130012) (w 0x18fa019c00f0012 0xf5401280fb00ba 0xc4403180ed04ba 0x50c0438594807b)))))) (q (q (q (q (q (w 0x7bc131825d0442 0x4a43288537007a 0x3c00980170066 0x14ac097851a801f) (w 0x1409782d28027 0x141378275001e 0x194400940058012 0x16004800f000a)) (q (w 0x2618783ed0c0d 0x15b2007c3ef0bc9 0xb2a00bc6910376 0xaec2a640338ca2) (w 0x3e00782de807b 0x162c2a6827f07d1 0xfe411c403d807a 0xe2c3b883868083))) (q (q (w 0xb2416a84e908fe 0x8ac2a6803d059e 0x5e2a6801709d6 0xa1400b800f0a45) (w 0xb242a682d504fe 0x11cc0f3400f859e 0xf61c581be802f 0x1cba021c3e70169)) (q (w 0x1154136404784b2 0x12e0e9834c8093 0xd22027c319067d 0x12441ba40518052) (w 0x1660e1823880af 0x8e202ec1390471 0xfbc11c40618396 0x1961f0823880c7)))) (q (q (q (w 0x8e2033c1cd0471 0x54c11c406b836e 0x1ce0aa823880db 0x8e203ac13b0471) (w 0x5c411c407982ae 0x2060b3816480fb 0xe1a043c1670295 0xed41f585950b72)) (q (w 0x10a4142827f080a 0x7ba007c00f0a9a 0xe1c2ca4095815a 0x26e1ed83eb0133) (w 0x3a04ec47d0549 0x119c2b6409f8952 0xa0c140838d0672 0x2742c740a58a5e))) (q (q (w 0x2943158594813b 0xd1c06840a58136 0xbd401e87c30666 0xcc007403d8656) (w 0x2d623185948067 0x15ec23e851d0131 0xce04d82810066 0x12cc1dd8191010d)) (q (w 0x9fc05a8099889e 0x27404d8033050a 0xa1401980990b2a 0x26c140800f04fe) (w 0xf403a8694801f 0xa0413f809f0af6 0x46404d82c90506 0x1652007c00f014a))))) (q (q (q (q (w 0x1652007c00f0caa 0x3c2c5865108ca 0xf603386c88067 0xe5c19d82b90669) (w 0xa4406283b9051a 0x1ac0c340998772 0xe241c8406b80b2 0x141403384348137)) (q (w 0x1840318434813b 0x2961858407013f 0x1da05ac7310b61 0x1552011c07b0046) (w 0x75c23b407b8ec6 0x2ee02c81048173 0x77a05ec13f09dd 0xbac30140c3841e))) (q (q (w 0x326362833a818b 0x89c0ad806d0095 0x117c16e83ca8097 0x11fc20587b30926) (w 0xb1c21940d18852 0x10fc28840d3883a 0x31606280c881cb 0x1ce03280730f41)) (q (w 0x1c005800d001d 0x1dcc007c37b06de 0xaec08d80c98742 0x14443df87bc81cf) (w 0x81421f806b076a 0x115420285f10ba6 0x1243ee40e980c6 0x46c17180e701d2)))) (q (q (q (w 0x3ae07384ad0576 0x21c22f841b02c5 0x842f885d30906 0xbb42dc80490826) (w 0x39c3ee83db0766 0xb8c0758455080a 0x39c25682bb0236 0x1461e0805081d7)) (q (w 0xf7c33681a100dd 0xbec1a387c50552 0x1442037c389054e 0x18c09f80570872) (w 0x39e07387dc80af 0x16e42098021010d 0x3a41ed83b305da 0x86073840508aa))) (q (q (w 0x106c202800302c5 0x1240738021085a 0xfb4235402181ce 0x150c2d680eb073a) (w 0xc0401082bb0236 0x18d400740498042 0x12415d811b0042 0x8615d811b05e2)) (q (w 0x18c20480590869 0x12bc23185bc8093 0x118c2bf40878042 0xd3c3c84087810e) (w 0x165c05b40e78716 0x1f2205bc3db0482 0x2dc15682eb033e 0xf6c0d9847d059a))))))) (q (q (q (q (q (q (w 0x105c252877105de 0x12bc0438021049a 0xe2c1c782f8816f 0x841268087016e) (w 0x127c1c583b6816f 0xf943d78629062a 0x105c25780b7061e 0x2de010824d010e)) (q (w 0xe74075c3db0b2d 0x21c05b841705de 0xcea076c021049a 0x13dc07682a70662) (w 0x11d420b82310716 0x2dc010824d010e 0x1c1c3148314810f 0x3b61ed80b7882e))) (q (q (w 0xc5a00ac01500a5 0x14e20a8147052a 0x1c006800b0065 0x119c2318570800f) (w 0x3618187a28017 0x1c1c1218303000d 0x105c177806500c2 0xc2c207843081df)) (q (w 0x160c243866281e3 0x1c181879681e7 0x93c0e3841705de 0x3c4043800b01e6) (w 0x105c079824f038e 0x1f0a005c0870016 0x14c01980cf0062 0x13c220844305ea)))) (q (q (q (w 0x1dd4003838b0cd2 0x2c0ac82bd04aa 0x105c0754031810e 0xaf43ba80070062) (w 0x2e043800b04aa 0xc601085a70b51 0x1a1c12880a1000d 0x841e4404f867a)) (q (w 0x5dc00340218016 0x66a050c6870d12 0x6408240f1809e 0x1eb200cc3b90532) (w 0x188c04840f38016 0x12a400580870062 0x2c07880f30042 0x841cd87ac8043))) (q (q (w 0xc8a005c00b010e 0x1a010c00b060e 0x18d41ae83b105ce 0xfb419440318686) (w 0xec400382e104ee 0xd0c31a803106ba 0x21c005830f0646 0xfb4172400b8042)) (q (w 0x2cc049815e8043 0x1e406783fa810f 0x24e1e880068123 0x2ea059c393000d) (w 0x144103405d80ba 0xa7c00340518716 0x1dac1a1837d06e2 0x30430440bb8716))))) (q (q (q (q (w 0xc2c00340c1868e 0x1dc421f80b701c6 0x1a071c2ef0716 0x3461d080d1057e) (w 0x202060c38b0181 0x25c00340f18342 0xdda04bc441090a 0x1222079c3e70466)) (q (w 0xd1c02840fb83aa 0xae01580f080a3 0xe2c38985ad0125 0x128c24280068127) (w 0x117a078c38b0eea 0x3463c780d1083e 0x15643e3800d000d 0x3ac003400d8392))) (q (q (w 0x34a075c41705de 0x127c243806b00c6 0xaac18980e7083a 0x19407140d3867a) (w 0x1cfa069c0d300cb 0x6c1dc40fd80c6 0x6e2048075032e 0xee205cc44f0171)) (q (w 0x1642048075020e 0x1d602785a480b3 0x25c3b840ff8caa 0x1b9c3c580e70616) (w 0x148c185805e812f 0x1a02fc5ad056e 0x39e1c687c706ae 0x9c07081830975)))) (q (q (q (w 0x174c106848101ce 0xd0c2cf803f0be2 0x38628d808f00be 0xc2c112806b01f9) (w 0x16b415b85230702 0x39c1a180e881cf 0xd94070c31d01c2 0x1954378865501fe)) (q (w 0x172c109818281cf 0x141412d84bb0ee6 0x2ec2cf838b0ede 0x3fc07385cd0a36) (w 0x1ae2073c65506ca 0xd1c02f85cb0716 0xd9407383470756 0x197411d40e78caa))) (q (q (w 0x10f4236857503f2 0x17c20585ff065e 0xe341c585cd0136 0x26e137838b0ab6) (w 0xd0c2d285af0991 0x146c0458013067a 0x3f632a80e70a56 0xf442d682b7000d)) (q (w 0x12ac04b85cc81ff 0xdac2d283130556 0x14ac07e80ff0b96 0xd9432a80e70136) (w 0x169406986b8812f 0x14ac07f85cb06d6 0xd9432a80e70136 0x3a42e5409b812e)))))) (q (q (q (q (q (w 0xcf41a185a506d6 0x39c29580970136 0xc9a04bc3650caa 0xd1c02f407b80f6) (w 0x195404b836500bf 0xb4204dc6550de2 0xc3c185800705de 0xd1c073c78b0dce)) (q (w 0x195404b809b0b9a 0x85c09b409786ca 0x6ec34885748137 0xe0c1c4832481fb) (w 0xe6144803881ff 0xc9c03d80a306c5 0x1d203dc3130ec6 0x3f42e5852b06d6))) (q (q (w 0x86a03ac0970b0a 0x161403a80a38c46 0x15d2080c5cd012e 0x16ec311810388e2) (w 0x161408080ef00ea 0xd0c2f74075812e 0x116c03d40ef86ca 0xcf415b80ff067a)) (q (w 0xd94295836b0b4a 0x161407780fd0b96 0x2ac06f407b812e 0xb14270814f035a) (w 0x30c01c82b3053a 0x12f42fe84db0136 0x14dc09384c90976 0x1dbc17e8505043a)))) (q (q (q (w 0x164c2e08365075a 0xd9c28d808f007e 0x1ec02785a506d2 0x1d41eb80fd0b96) (w 0x25c2c280ef0b3e 0xe2c23485cc8073 0x173201cc5bb0072 0xe412080eb0146)) (q (w 0x195404b858500f6 0xd9407f83aa8073 0x172c1b585a5068e 0x25c2c28039014e) (w 0x14ac1a380a080eb 0xe433d803900ea 0x10d416183c68073 0x131a03ac3ed0612))) (q (q (w 0x18ea03dc5050d6e 0xf0c3884097811e 0xac0ff409b8672 0xae01683390892) (w 0x15d4057863b0801 0xcb2016c51b011e 0xd401e40a1871a 0x1ec057805b01ba)) (q (w 0xc4404f40358a6e 0x123c201803b0a0a 0x133425a82190072 0x172c0ba84b709ea) (w 0xf628d858501fa 0x8b404b80350cfd 0x169404783990716 0xe401e852b009e))))) (q (q (q (q (w 0xd62cf85850a36 0x8c03b81a702f1 0x94c1258193032a 0x8e188867d04f6) (w 0x6c204818f0031 0x18c06c80a903b2 0x16943118061014a 0x3f40458039009e)) (q (w 0x8c282812d0d6e 0x15d4311852b00c2 0x6628d8585006a 0xc3c02080310eb1) (w 0x662c280610032 0xc440e783d90b75 0x139428284690806 0x8742e6852b05e6))) (q (q (w 0x169401685370dd6 0x3f42e58039009e 0x146c00c803f0b0a 0x26c0c782008037) (w 0x2140158187000e 0x604101835f0bba 0xeb4034811f0242 0x73c1c682530bf6)) (q (w 0x48c28285370622 0x1004264803b0152 0xe408586f90976 0x23c00d858501fa) (w 0x146c2cf804f0b4a 0x188c00d40078032 0x1614003852b0b3e 0x12740188328800f)))) (q (q (q (w 0x11c42ba82ff061e 0xfb42c2831b0b76 0x71c03a4019800e 0x15d400c85cd05ea) (w 0xc3c18d85bb08e2 0x272003c585000e 0x1c8425d830304b6 0xbc42d280e90306)) (q (w 0x167c28d8007080a 0x12ac003401980c6 0x17341c580d28037 0x40c2dd40238036) (w 0x173403282f5005b 0x8f401180590956 0x9bc03180190b96 0x66003852b0422))) (q (q (w 0x8e1bf804f01d1 0xcf41bc80e70d71 0x10741aa4031800e 0xc443b780670866) (w 0x173412d838b0a0a 0x23c37c84ab0976 0x8c2e580310b4a 0x146c003803900c6)) (q (w 0x132200cc0190b3e 0xd62d280238c76 0x14ac009808b009e 0x146c00c80070072) (w 0x13c07085a48077 0xf601d800706fe 0x1b84322800d0a09 0x173401381330716)))))))))) (q (q (q (q (q (w 0x169404784ab006a 0xec01e85cb0062 0x146c00380390032 0x109c17f8574800f) (w 0x181c2dd819d08e2 0xc3c14d83ed0636 0x6600383430126 0x6600c801b0b95)) (q (w 0xc6c00dc4710b75 0xa440c64031800e 0x1cac3ec80210066 0xfb4018857505ea) (w 0x17341c580070686 0xac09040078032 0x28402a85368033 0x86003834703e2))) (q (q (w 0x15d401680eb0731 0x16141a386870042 0x1c82010c59f000e 0x1c1a3805f0d0e) (w 0x304342817e8057 0x12ac2e6838b040e 0x15d4010802b0b96 0xae00383470036)) (q (w 0x17c390841900dd 0x82016c02b000e 0x8601685cb0956 0x842e683db01c5) (w 0x13429140218056 0x1c1a582f70d0e 0x8400383a30042 0xb6415085948057)))) (q (q (q (w 0xd2c187802b0a7a 0x62003c0070042 0x19540034019819a 0x16c2010c0b5000f) (w 0x1dc2003c0070bf2 0x841c7830301da 0x8400380eb000e 0x3942e940078ca2)) (q (w 0x1e00580068043 0xf3200cc38d0031 0x1c42015c0c703b6 0x674213402d84ba) (w 0x2dc3b8403185fe 0xd60758303071e 0x8201cc00701f5 0x86003813f00c6))) (q (q (w 0xee00382230a81 0x146a01ec1b90a29 0x2c2c240418016 0x2c02785b0809b) (w 0x9202ac473009f 0x1e403e81730316 0x11bc027402580c6 0x1542ba80030b76)) (q (w 0x13e32d80070016 0x16c202ac4450131 0x169406d85cb01a2 0x2ca02cc007009e) (w 0x1c403f8261023a 0xeba02dc00707ce 0x2c2d2405f809e 0x17e027805f00cb))))) (q (q (q (q (w 0x84007830300ad 0x1c0a14021800e 0x19e00381ec80af 0x74a034c00707cd) (w 0x1c0a2406f800e 0x1d6003814880e3 0x56a03bc0070469 0x1c2304079800e)) (q (w 0x1fe003849680f7 0x7f2042c0070871 0x1c24c408b800e 0x24e003849a811f) (w 0x14b204bc007046d 0x1c2164099800e 0xbe003802e8137 0x7204ec0070159))) (q (q (w 0x1c041401d800e 0xe00380028107 0xea204fc00702c5 0x1c10440a1800e) (w 0x10e00380428147 0x13b2052c0070451 0x1c09f40a7800e 0xa600380288153)) (q (w 0x1204ac0070129 0x1c05f4005800e 0x11600380448157 0x2f2056c00707a5) (w 0x1c04340b3800e 0x176003805c810f 0x12a048c0070121 0x1c079404b800e)))) (q (q (w 0x1e0038050816f 0x13c0518665013d 0x14400585ba80a3 0x10141b9803b0caa) (w 0x17c25580a101b6 0x16ec1ed80350b9a 0x1614005867b08e2 0xd6014800b0cf6)) (q (w 0xd428b83e30081 0x2c2e5403588e2 0x87a010c6550042 0x18dc0c384070072) (w 0xecc051824100e6 0x2c05480690b76 0x1cc65508e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098845719447346883892655210500),(1,1892535),(2,12281454625),(3,140202162446489),(4,16980492489),(5,121),(6,1148539962381279377),(7,139103053734094),(9,9150287705672744706081),(10,7379382258550462029958),(11,1753143),(12,69521167628617264013762601),(13,136354877866039),(14,1139534965170094213),(16,14429421608),(17,5030532793992497589425826229854228),(18,851280945893924904),(19,9150296712871999447073),(20,1581209),(21,968380035039068307),(22,7932924208294994952351),(23,140200686051463),(24,628945781835020350068461330609),(25,9798992004),(26,12214263832),(28,14428856360),(29,2072763),(30,14362001432),(32,16644243480),(33,12953469101),(34,134151425695891),(35,140204511338671),(36,13960060968),(37,106115557154856),(38,16644571200),(39,213),(41,138002468020357),(42,5030621959530230292471058785362040),(43,11611119749),(44,140204376555640),(45,1148545463496548511),(46,127554959769640),(48,12953460776),(49,1908776),(50,16644735060),(51,1098981675118133396),(52,245),(53,12483698728),(54,100617059360808),(55,1499315),(56,1417381),(58,1351813),(59,16980091053),(60,12953559214),(61,74962403673992324487102584),(62,1044931881714614312),(63,11946590341),(64,1035923583015108649),(65,139100167708820),(66,15235252388),(67,1098983874476843155),(69,139104999653550),(70,9150287705672744869909),(71,1148539963455037597),(72,118209782013992),(73,139104261480615),(74,12953510038),(75,2072733),(76,12282175621),(77,16980345006),(78,12953575607),(81,1892525),(82,12953559197),(83,1581215),(84,1351720),(85,118209782341785),(86,12617965608),(89,12282134568),(90,136354878636152),(91,97868145991828),(92,2039848),(93,140202162593949),(98,71334556403085101264928918),(100,17114833111),(101,9150553435095270719608),(109,8322211925),(120,140202162618558),(124,2150128559605231334346751075393563),(168,9408956436273848197159),(176,1139547059529613432),(181,16711876648),(182,89464347903039054343864345),(195,12483674284),(226,1130522268155822230),(249,93695551328666361425813529),(280,136353804714048),(302,105015642783903),(332,954875284611965060),(333,16980189360),(343,824242854582845526),(353,9408956492909435781240),(378,140202162446508),(387,17114521801),(395,138004548583588),(397,15503909065),(438,140202632290487),(463,140202162356383),(475,16913186940),(511,7181353014),(529,16644751446),(602,3514649),(604,19647073881740212246355976),(608,3416349),(610,3481897),(612,693321382779867144933582512148),(616,3383607),(625,3416405),(693,1491011),(745,16980590812),(760,16980345020),(761,896316943107244164),(767,16980222140),(798,37782067949077225378332692),(806,89464347903039054343880729),(808,249),(810,2040023),(825,140201222865071),(831,140202632290476),(849,16980590780),(920,16644882519),(935,954875284611965077),(949,122060556394697),(995,14899847325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2612830,get4 s2612830 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2612830 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x11b400580590b99 0x16625580518caa 0x16c038840900a9 0x202ac3ed073e) (w 0x4407b80f5006e 0x43c08680d704e6 0x134426084b509ae 0x91c0f984d309aa)) (q (w 0x85402a8537015e 0x14ac046801306ca 0xc6c05d876b0b76 0x170402785a501aa) (w 0xef2000c38b0caa 0x102402b8299010a 0xe7c04787c700e2 0x461c5804f00d2))) (q (q (w 0x35429b80270971 0x8e1b58022804f 0x44295808d0026 0x42cf803f004e) (w 0x2c2d285cd02a2 0x195401c805100b2 0xd406a856b009e 0x1ac33981868003)) (q (w 0x5a008c30f0092 0x28c00d40018002 0x11b42e6838b0cfe 0x432a800b0b0a) (w 0xd140b54001802e 0x2c32885748027 0x19440b040018002 0x13c010800b076e)))) (q (q (q (w 0x2640228032802f 0x6e00080a900d2 0x4c00080910082 0x9e232803c8043) (w 0x2a428d80250035 0x9c05c8001015a 0xc4400a401b8042 0x5f4024805d0022)) (q (w 0x18c25585cd05ea 0x405980910026 0x2c00d80d5002e 0x400180b48023) (w 0x4605c800b0022 0x18403c806d00f9 0x12c009804c802b 0x4e0088001015a))) (q (q (w 0x18c05c80150461 0x4400080ad0152 0x13c03240118026 0x17cc0e2808a8027) (w 0xabc04383470156 0xcac03780690132 0x4a00ac03b0002 0x3242e640138ca2)) (q (w 0x6200bc00b0b96 0xfb4018401984ba 0x400180090536 0x110418180c48013) (w 0x10142f886a3001e 0x8606581fe8037 0x24c0d28421003a 0x17c404d843f0902))))) (q (q (q (q (w 0x76000806f0ba6 0x434174828701f1 0x741b2800f063e 0x1414188843104e2) (w 0x6a40d581af0362 0x164c0f8832b07fe 0x13042cf852b080a 0x23426484bb09c6)) (q (w 0x9bc00a851b012e 0x1424e80090026 0xc5a007c0110002 0x1a8c033801d8e9e) (w 0x5b410681350bfe 0x1a4124800f04e6 0xf5c202806f009e 0x131400185bb0b3e))) (q (q (w 0x132425a84d9097a 0x5428d8097011a 0x1274004801304de 0x3e0088001000a) (w 0x6a400d80770031 0x406680110006 0x22c2ff801c8033 0xb40bd80770106)) (q (w 0x19340b6814d026a 0x131400785370032 0x167c26483d7097a 0x24046803b0a36) (w 0x172c04b8405002a 0x13c24e800b0b76 0x14137800300de 0x5c00880130002)))) (q (q (q (w 0x14aa007c4ab0013 0x1414006808d0046 0xe2c00480050362 0x1c28d801305ea) (w 0x4005800f0b9a 0x2dc046400d8022 0x56000806f0112 0x1364139848d0641)) (q (w 0x132425d84b509c6 0x440048005001a 0x1c17a80150a36 0x2c00785cd0002) (w 0x53401040098026 0x3c4251864d00a6 0xf5c25e8245098a 0x167c00684c90012))) (q (q (w 0xbd428d8015060e 0x4403780070716 0xc2dd8013000a 0x2c00785cd0002) (w 0x11942e640058caa 0xc3988422800f 0x1632880050002 0x1402680290081)) (q (w 0x2c23485ba8013 0xc5a006c0010006 0xdb402382c3080e 0x7dc00880030102) (w 0x1fc00f8075013a 0xac04a80cf0066 0x1734000806f0086 0x14211804d0016)))))) (q (q (w 0x18f42954003801a 0x2c403d80a5011a 0x161429b8095005e 0xc00380db0016) (w 0x13c034800d00ca 0x2406a80050002 0xcac00282308003 0x29c00040038006)) (w 0x6510006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h80 h81 h92 h112 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612830 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),(R u65 Z443 65)⟩,⟨Z654,(R u120 Z2043 120),Z3908,Z654⟩,⟨(R u85 Z1066 85),Z2375,Z4073,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1532,(R u120 Z2842 120),(R u65 Z71 65)⟩,⟨Z504,Z1799,(R (R Z3259 u123 123) u128 128),Z504⟩,⟨(R Z775 u80 80),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3940,(R Z775 u80 80)⟩,⟨(R u85 Z1167 85),Z2428,Z4113,(R u85 Z1167 85)⟩⟩,⟨⟨Z172,Z1551,(R u121 Z2940 121),Z172⟩,⟨Z548,Z1869,Z3452,Z548⟩,⟨(R u114 Z925 114),Z2253,Z4003,(R u114 Z925 114)⟩,⟨Z1220,Z2594,Z4156,Z1220⟩⟩,⟨⟨Z291,Z1595,(R u59 (R u57 Z3000 57) 59),Z291⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1936 101),Z3668,(R (R Z591 u28 28) u44 44)⟩,⟨Z982,(R u101 Z2317 101),Z4040,Z982⟩,⟨(R (R Z1314 u28 28) u58 58),(R u114 Z2677 114),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1488 85),(R u120 (R u114 Z2792 114) 120),(R u65 Z25 65)⟩,⟨Z459,Z1727,(R u121 Z3150 121),Z459⟩,⟨(R Z670 u69 69),(R u120 Z2049 120),Z3919,(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),(R u112 Z2413 112),Z4078,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1538,(R u120 Z2888 120),(R u65 Z118 65)⟩,⟨Z512,Z1809,(R u64 Z3265 64),Z512⟩,⟨Z783,Z2167,Z3954,Z783⟩,⟨Z1182,(R u112 (R Z2483 u80 80) 112),Z4123,Z1182⟩⟩,⟨⟨Z178,Z1563,(R u121 Z2944 121),Z178⟩,⟨Z555,(R u101 Z1890 101),Z3524,Z555⟩,⟨(R u114 Z929 114),Z2257,Z4018,(R u114 Z929 114)⟩,⟨(R u120 Z1224 120),(R Z2642 u123 123),Z4161,(R u120 Z1224 120)⟩⟩,⟨⟨Z335,Z1599,(R u59 (R u57 Z3010 57) 59),Z335⟩,⟨Z606,Z1958,Z3756,Z606⟩,⟨(R Z1014 u28 28),Z2346,Z4049,(R Z1014 u28 28)⟩,⟨(R Z1337 u92 92),Z2682,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1512,(R u114 Z2796 114),(R u1 Z36 1)⟩,⟨Z478,(R u114 Z1754 114),Z3204,Z478⟩,⟨(R Z718 u80 80),(R u120 (R u112 Z2057 112) 120),Z3928,(R Z718 u80 80)⟩,⟨(R u85 Z1109 85),(R u112 Z2417 112),Z4090,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1542,(R (R u120 Z2909 120) u128 128),(R u65 Z129 65)⟩,⟨Z519,Z1818,Z3321,Z519⟩,⟨Z791,Z2205,Z3970,Z791⟩,⟨Z1199,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4130,Z1199⟩⟩,⟨⟨Z187,Z1584,(R u121 Z2975 121),Z187⟩,⟨Z559,(R u101 Z1895 101),Z3572,Z559⟩,⟨Z945,(R u112 Z2261 112),Z4027,Z945⟩,⟨Z1229,Z2647,Z1229,Z1229⟩⟩,⟨⟨(R Z352 u69 69),(R u64 Z1621 64),(R u59 (R u57 Z3014 57) 59),(R Z352 u69 69)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1995 101),Z3875,(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1037 u92 92),(R u112 Z2359 112),Z4058,(R Z1037 u92 92)⟩,⟨Z1341,(R u114 Z2687 114),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,(R u120 Z2838 120),(R u65 Z65 65)⟩,⟨Z497,Z1760,(R Z3208 u128 128),Z497⟩,⟨Z724,(R u121 Z2106 121),Z3935,Z724⟩,⟨(R u85 Z1156 85),Z2424,Z4102,(R u85 Z1156 85)⟩⟩,⟨⟨Z156,Z1546,(R u121 Z2932 121),Z156⟩,⟨Z544,Z1846,Z3432,Z544⟩,⟨Z920,(R Z2221 u123 123),Z3980,Z920⟩,⟨Z1216,(R u114 Z2590 114),Z4149,Z1216⟩⟩,⟨⟨Z284,Z1588,(R u121 Z2979 121),Z284⟩,⟨(R Z587 u44 44),(R u101 (R Z1904 u69 69) 101),Z3618,(R Z587 u44 44)⟩,⟨Z971,(R u112 Z2268 112),Z4033,Z971⟩,⟨(R u121 Z1274 121),Z2667,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1656 u80 80) u128 128),(R (R (R Z3101 u92 92) u123 123) u128 128),(R Z404 u80 80)⟩,⟨Z622,(R u101 Z2000 101),Z3895,Z622⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2368 112),Z4064,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u120 Z2692 120),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z2753,(R u65 Z19 65)⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z3138 121),(R u65 Z447 65)⟩,⟨Z656,(R u120 (R u112 Z2045 112) 120),Z3913,Z656⟩,⟨(R u85 Z1068 85),(R u112 Z2409 112),Z4074,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1533,Z2849,(R u65 Z115 65)⟩,⟨Z506,Z1800,(R (R Z3260 u123 123) u128 128),Z506⟩,⟨Z778,Z2156,Z3948,Z778⟩,⟨(R u85 Z1168 85),(R u112 Z2463 112),Z4119,(R u85 Z1168 85)⟩⟩,⟨⟨Z173,Z1552,(R u121 Z2941 121),Z173⟩,⟨Z550,Z1870,Z3509,Z550⟩,⟨Z926,(R u112 Z2254 112),Z4011,Z926⟩,⟨(R u120 Z1221 120),Z2630,Z4157,(R u120 Z1221 120)⟩⟩,⟨⟨Z331,Z1596,(R u59 (R u57 Z3001 57) 59),Z331⟩,⟨Z593,(R u101 Z1937 101),Z3708,Z593⟩,⟨(R Z983 u81 81),(R u101 Z2320 101),Z4043,(R Z983 u81 81)⟩,⟨Z1331,(R u120 Z2678 120),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1496,(R u120 Z2793 120),(R u65 Z27 65)⟩,⟨Z471,Z1749,Z3155,Z471⟩,⟨Z671,(R u120 (R u112 Z2051 112) 120),Z3923,Z671⟩,⟨(R u85 Z1104 85),(R u112 Z2414 112),Z4082,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1539,(R (R u120 Z2906 120) u128 128),(R u65 Z126 65)⟩,⟨Z513,Z1811,(R u64 Z3268 64),Z513⟩,⟨Z785,Z2170,Z3958,Z785⟩,⟨Z1187,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z4126,Z1187⟩⟩,⟨⟨Z181,Z1580,(R (R u121 Z2945 121) u123 123),Z181⟩,⟨Z556,(R u101 Z1891 101),Z3564,Z556⟩,⟨(R Z930 u81 81),Z2258,Z4019,(R Z930 u81 81)⟩,⟨(R u120 Z1226 120),(R Z2644 u123 123),Z4165,(R u120 Z1226 120)⟩⟩,⟨⟨Z336,Z1600,(R u59 (R u57 Z3011 57) 59),Z336⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1985 101),Z3763,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1015 u28 28),Z2348,Z4051,(R Z1015 u28 28)⟩,⟨(R Z1338 u92 92),(R u120 (R u114 Z2684 114) 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1513,(R u114 Z2797 114),(R u65 Z62 65)⟩,⟨Z488,(R u114 Z1755 114),(R Z3205 u128 128),Z488⟩,⟨(R Z719 u80 80),(R u121 Z2093 121),Z3929,(R Z719 u80 80)⟩,⟨(R u85 Z1110 85),(R u112 Z2418 112),Z4097,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1543,(R (R u120 Z2910 120) u128 128),(R u65 Z130 65)⟩,⟨Z541,(R Z1843 u44 44),Z3322,Z541⟩,⟨Z794,(R Z2217 u123 123),Z3971,Z794⟩,⟨Z1213,(R u121 (R u114 Z2516 114) 121),Z4131,Z1213⟩⟩,⟨⟨Z189,Z1585,(R u121 Z2976 121),Z189⟩,⟨Z560,(R u101 Z1896 101),Z3574,Z560⟩,⟨Z967,(R u112 Z2262 112),Z4029,Z967⟩,⟨(R u121 Z1265 121),Z2655,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1627 u28 28),(R u59 (R u57 Z3015 57) 59),(R Z400 u80 80)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1996 101),Z3876,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1039 u92 92),Z2361,Z4059,(R Z1039 u92 92)⟩,⟨(R (R Z1362 u25 25) u28 28),(R u114 Z2688 114),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1527,(R u120 Z2839 120),(R u65 Z68 65)⟩,⟨Z499,Z1765,(R Z3210 u128 128),Z499⟩,⟨Z761,Z2112,Z3937,Z761⟩,⟨(R u85 Z1157 85),Z2425,Z4107,(R u85 Z1157 85)⟩⟩,⟨⟨Z159,Z1547,(R u121 Z2933 121),Z159⟩,⟨Z545,Z1855,Z3433,Z545⟩,⟨(R u114 Z922 114),(R Z2222 u123 123),Z3985,(R u114 Z922 114)⟩,⟨(R u120 Z1217 120),(R u114 Z2591 114),Z4151,(R u120 Z1217 120)⟩⟩,⟨⟨Z287,Z1589,(R u121 (R u114 Z2980 114) 121),Z287⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1932 101),Z3656,(R (R Z588 u28 28) u44 44)⟩,⟨Z972,Z2273,Z4034,Z972⟩,⟨(R u121 Z1277 121),(R u120 (R u114 Z2674 114) 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z3102 u92 92) u123 123),(R Z405 u80 80)⟩,⟨Z645,Z2009,Z3896,Z645⟩,⟨(R u85 Z1060 85),(R u112 Z2369 112),Z4066,(R u85 Z1060 85)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u101 (R u85 Z2736 85) 101),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1482 85),(R u120 (R u114 Z2790 114) 120),(R u65 Z21 65)⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z3143 121),(R u65 Z450 65)⟩,⟨(R Z668 u69 69),(R u112 Z2046 112),Z3915,(R Z668 u69 69)⟩,⟨(R u85 Z1073 85),(R u112 Z2411 112),Z4076,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1536,Z2850,(R u65 Z116 65)⟩,⟨Z507,Z1801,(R (R Z3262 u123 123) u128 128),Z507⟩,⟨Z780,Z2164,Z3950,Z780⟩,⟨(R u85 Z1170 85),(R u112 Z2466 112),Z4121,(R u85 Z1170 85)⟩⟩,⟨⟨Z175,Z1553,(R u121 Z2942 121),Z175⟩,⟨Z551,(R u37 (R Z1888 u5 5) 37),Z3512,Z551⟩,⟨(R u114 Z927 114),(R u112 Z2255 112),Z4013,(R u114 Z927 114)⟩,⟨Z1222,Z2639,Z4158,Z1222⟩⟩,⟨⟨Z333,Z1597,(R u59 (R u57 Z3002 57) 59),Z333⟩,⟨Z595,(R u101 Z1938 101),Z3710,Z595⟩,⟨(R Z985 u81 81),Z2329,Z4047,(R Z985 u81 81)⟩,⟨(R Z1335 u92 92),(R u120 Z2679 120),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R u120 Z2794 120),(R u65 Z32 65)⟩,⟨Z472,(R u114 Z1750 114),(R u64 Z3174 64),Z472⟩,⟨Z694,(R u112 Z2052 112),Z3925,Z694⟩,⟨(R u85 Z1106 85),(R u112 Z2415 112),Z4083,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1540,(R (R u120 Z2907 120) u128 128),(R u65 Z127 65)⟩,⟨Z517,Z1813,(R u64 Z3271 64),Z517⟩,⟨Z788,Z2201,Z3960,Z788⟩,⟨Z1188,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z4127,Z1188⟩⟩,⟨⟨Z182,Z1582,(R u121 Z2973 121),Z182⟩,⟨Z557,(R u101 Z1892 101),Z3569,Z557⟩,⟨Z936,Z2259,Z4021,Z936⟩,⟨(R u120 Z1227 120),(R Z2645 u123 123),Z4166,(R u120 Z1227 120)⟩⟩,⟨⟨Z344,Z1603,(R u59 (R u57 Z3012 57) 59),Z344⟩,⟨(R Z613 u80 80),(R u101 Z1986 101),Z3830,(R Z613 u80 80)⟩,⟨Z1022,(R u112 Z2356 112),Z4052,Z1022⟩,⟨Z1339,(R u120 (R u114 Z2685 114) 120),Z1339,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1516,(R u114 Z2798 114),(R u65 Z63 65)⟩,⟨Z491,(R u114 Z1757 114),(R Z3206 u128 128),Z491⟩,⟨(R Z721 u80 80),(R u121 Z2096 121),Z3930,(R Z721 u80 80)⟩,⟨(R u85 Z1111 85),Z2420,Z4098,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,Z1544,(R (R u120 Z2911 120) u128 128),Z141⟩,⟨Z542,(R Z1844 u44 44),Z3325,Z542⟩,⟨Z883,(R Z2219 u123 123),Z3974,Z883⟩,⟨Z1214,(R u114 Z2588 114),Z4132,Z1214⟩⟩,⟨⟨Z190,Z1586,(R u121 (R u114 Z2977 114) 121),Z190⟩,⟨Z565,(R u101 Z1898 101),Z3578,Z565⟩,⟨Z969,(R u112 Z2266 112),Z4031,Z969⟩,⟨(R u121 Z1268 121),Z2656,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1654 u92 92) u128 128),Z3052,(R Z401 u80 80)⟩,⟨Z619,(R u101 Z1997 101),Z3879,Z619⟩,⟨(R Z1040 u92 92),(R u112 Z2366 112),Z4062,(R Z1040 u92 92)⟩,⟨Z1384,(R u120 Z2690 120),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1529,(R u120 Z2840 120),(R u65 Z69 65)⟩,⟨Z501,Z1771,Z3211,Z501⟩,⟨(R Z772 u80 80),Z2117,Z3938,(R Z772 u80 80)⟩,⟨(R u85 Z1159 85),Z2426,Z4109,(R u85 Z1159 85)⟩⟩,⟨⟨Z160,Z1549,(R u121 Z2934 121),Z160⟩,⟨Z546,Z1865,Z3436,Z546⟩,⟨Z923,(R u112 Z2250 112),Z3987,Z923⟩,⟨(R u120 Z1218 120),(R u114 Z2592 114),Z4152,(R u120 Z1218 120)⟩⟩,⟨⟨Z288,Z1591,(R u121 (R u114 Z2981 114) 121),Z288⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1933 101),Z3658,(R (R Z589 u28 28) u44 44)⟩,⟨Z979,(R u101 Z2304 101),Z4035,Z979⟩,⟨Z1288,(R u114 Z2675 114),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z647,Z2011,Z3897,Z647⟩,⟨(R u85 Z1062 85),(R u112 Z2370 112),Z4069,(R u85 Z1062 85)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u101 (R u85 Z2742 85) 101),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1487 85),(R u120 (R u114 Z2791 114) 120),(R u65 Z23 65)⟩,⟨Z455,Z1723,(R u121 Z3144 121),Z455⟩,⟨(R Z669 u69 69),(R u112 Z2048 112),Z3918,(R Z669 u69 69)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2412 112),Z4077,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1537,Z2858,(R u65 Z117 65)⟩,⟨Z510,Z1808,(R Z3263 u123 123),Z510⟩,⟨Z782,Z2166,Z3951,Z782⟩,⟨(R u85 Z1171 85),(R (R u112 Z2482 112) u128 128),Z4122,(R u85 Z1171 85)⟩⟩,⟨⟨Z176,Z1559,(R u121 Z2943 121),Z176⟩,⟨Z554,(R u101 Z1889 101),Z3514,Z554⟩,⟨(R u114 Z928 114),(R u112 Z2256 112),Z4015,(R u114 Z928 114)⟩,⟨(R u120 Z1223 120),(R Z2641 u123 123),Z4160,(R u120 Z1223 120)⟩⟩,⟨⟨Z334,Z1598,(R u59 (R u57 Z3003 57) 59),Z334⟩,⟨Z600,(R u101 Z1939 101),Z3713,Z600⟩,⟨Z989,Z2335,Z4048,Z989⟩,⟨(R Z1336 u92 92),(R u120 Z2680 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1507,(R u120 Z2795 120),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z475,(R u114 Z1752 114),(R (R Z3183 u58 58) u61 61),Z475⟩,⟨Z697,(R u120 (R u112 Z2054 112) 120),Z3927,Z697⟩,⟨(R u85 Z1107 85),(R u112 Z2416 112),Z4084,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1541,(R u120 Z2908 120),(R u65 Z128 65)⟩,⟨Z518,Z1814,(R u64 Z3277 64),Z518⟩,⟨Z789,Z2203,Z3968,Z789⟩,⟨Z1193,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z4128,Z1193⟩⟩,⟨⟨Z184,Z1583,(R u121 (R u114 Z2974 114) 121),Z184⟩,⟨Z558,(R u101 Z1894 101),Z3570,Z558⟩,⟨Z943,(R u112 Z2260 112),Z4024,Z943⟩,⟨(R u120 Z1228 120),(R Z2646 u123 123),Z4167,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z347 u69 69),Z1606,(R u59 (R u57 Z3013 57) 59),(R Z347 u69 69)⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1987 101),Z3861,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1036 u92 92),(R u112 Z2358 112),Z4055,(R Z1036 u92 92)⟩,⟨(R Z1340 u92 92),(R u120 (R u114 Z2686 114) 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,(R u120 Z2837 120),(R u65 Z64 65)⟩,⟨Z495,(R u114 Z1758 114),(R Z3207 u128 128),Z495⟩,⟨(R Z723 u80 80),(R u121 Z2102 121),Z3933,(R Z723 u80 80)⟩,⟨Z1128,Z2421,Z4100,Z1128⟩⟩,⟨⟨Z149,Z1545,(R u121 Z2931 121),Z149⟩,⟨Z543,Z1845,Z3339,Z543⟩,⟨Z894,(R Z2220 u123 123),Z3978,Z894⟩,⟨(R u120 Z1215 120),(R u114 Z2589 114),Z4148,(R u120 Z1215 120)⟩⟩,⟨⟨Z191,Z1587,(R u121 Z2978 121),Z191⟩,⟨(R Z586 u28 28),(R u101 Z1901 101),Z3614,(R Z586 u28 28)⟩,⟨Z970,(R u112 Z2267 112),Z4032,Z970⟩,⟨(R u121 Z1271 121),Z2657,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z3100 u92 92) u123 123) u128 128),(R Z403 u80 80)⟩,⟨Z621,(R u101 Z1998 101),Z3881,Z621⟩,⟨(R Z1041 u92 92),(R u112 Z2367 112),Z4063,(R Z1041 u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u120 Z2691 120),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1530,(R u120 Z2841 120),(R u65 Z70 65)⟩,⟨Z502,Z1796,(R (R Z3258 u123 123) u128 128),Z502⟩,⟨(R Z773 u80 80),(R (R Z2139 u41 41) u44 44),Z3939,(R Z773 u80 80)⟩,⟨(R u85 Z1166 85),Z2427,Z4111,(R u85 Z1166 85)⟩⟩,⟨⟨Z161,Z1550,(R u121 Z2939 121),Z161⟩,⟨Z547,Z1866,Z3437,Z547⟩,⟨(R u114 Z924 114),Z2251,Z3997,(R u114 Z924 114)⟩,⟨Z1219,(R u114 Z2593 114),Z4153,Z1219⟩⟩,⟨⟨Z289,Z1592,(R u121 Z2982 121),Z289⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1934 101),Z3665,(R (R Z590 u28 28) u44 44)⟩,⟨Z980,(R u101 Z2311 101),Z4037,Z980⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u114 Z2676 114),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z3132 121),(R u65 Z441 65)⟩,⟨Z648,(R u112 Z2042 112),Z3905,Z648⟩,⟨(R u85 Z1064 85),(R u112 Z2371 112),Z4072,(R u85 Z1064 85)⟩,⟨(R Z1393 u123 123),(R u101 (R u85 Z2745 85) 101),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
