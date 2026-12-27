import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2653949 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953475846196) (lf 155655) (lf 155655)) (lf 16040583343) (lf 122060220809414) (lf 1007675)) (node (lf 82209907429028706310520840) (lf 139101174472891) (lf 6510338079) (lf 3195179)) (node (lf 981886983952629915) (lf 14295867589) (lf 131407277777063) (lf 3375481)) (node (lf 1351843) (lf 6375989319) (lf 1076488969238724782) (lf 15771861020))) (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 1080961229026328720) (lf 14967087323) (lf 9445872513899808129212)) (node (lf 46731190542357) (lf 1564735) (lf 53332690051105) (lf 3227973)) (node (lf 34636831121431) (lf 14430036103) (lf 7584161833) (lf 3441023)) (node (lf 11745419399) (lf 53331750395921) (lf 9445818463007429755056) (lf 1335336))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 9002857884217955877012) (lf 68725987057741) (lf 3195139)) (node (lf 117108257235077) (lf 35738356162593) (lf 1153045214564942032) (lf 3359063)) (node (lf 53328528793617) (lf 1695949) (lf 68727060930661) (lf 85772107743256)) (node (lf 1925295) (lf 8855446076609906966672) (lf 2023603) (lf 15435874339))) (node (node (node (lf 42333143965709) (lf 138553498501216) (lf 42333143965709) (lf 42333143965709)) (lf 1405158271601672216) (lf 123709890863261) (lf 3178773)) (node (lf 87971199090824) (lf 1153027620231053472) (lf 130307766132901) (lf 3457381)) (node (lf 88521223381137) (lf 7315628109) (lf 139104127590605) (lf 131951596797976)) (node (lf 12684992653) (lf 121510330785941) (lf 7852433461) (lf 15301640232)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 26941055115281) (lf 1108007568553951430) (lf 1135045110511911098)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 123710025195735) (lf 3522861)) (node (lf 33537319477275) (lf 14295801989) (lf 9076870068535266394278) (lf 3473785)) (node (lf 1351717) (lf 14027448519) (lf 62129722695761) (lf 10940039198))) (node (node (node (lf 10000375941) (lf 15302418532) (lf 10000375941) (lf 10000375941)) (lf 12148170899) (lf 14967070875) (lf 210014909087838)) (node (lf 46732801187861) (lf 4228243487) (lf 106389051217826615441096736) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 15637995717) (lf 16175145189) (lf 85771570872336)) (node (lf 1035923583015338118) (lf 16174948559) (lf 1007715) (lf 12886237248))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 135252682358950) (lf 51132995575837) (lf 3318163)) (node (lf 117110136283269) (lf 141300197744829) (lf 1153045214430625952) (lf 3440987)) (node (lf 53330676293661) (lf 1695939) (lf 68727060930605) (lf 10200875032)) (node (lf 3288703013) (lf 6107619411) (lf 1859795) (lf 1925283))) (node (node (node (lf 17043571204103) (lf 131956697071716) (lf 17043571204103) (lf 17043571204103)) (lf 16845889723) (lf 139103053652125) (lf 3277079)) (node (lf 87971199090824) (lf 581699) (lf 9003074085041039229092) (lf 3309933)) (node (lf 123708011454621) (lf 15906513101) (lf 1957999) (lf 10940022812)) (node (lf 4228259887) (lf 990909030104334484) (lf 16443547861) (lf 16107044904)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 6510288983) (lf 14020088513050675216444)) (node (lf 3422724115) (lf 139101174472877) (lf 123710025097375) (lf 3309881)) (node (lf 85837127663781805736230924) (lf 8412670172895966150788) (lf 62129454243941) (lf 3219847)) (node (lf 99517413499013) (lf 16040714439) (lf 13577312604388730732592) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 1925315) (lf 13221666949) (lf 13221666949)) (lf 4094074917) (lf 68725987057755) (lf 141304224686305)) (node (lf 117108257235091) (lf 12953575599) (lf 12986944727638820388896) (lf 3293515)) (node (lf 855771900802187406) (lf 15637979273) (lf 909419) (lf 98965710602256)) (node (lf 7046832169) (lf 15101206733) (lf 2023669) (lf 14227767331))) (node (node (node (lf 10268778631) (lf 15772336214) (lf 10268778631) (lf 10268778631)) (lf 135252682358950) (lf 139103322218715) (lf 3416479)) (node (lf 7822230220957683957892) (lf 106115557105825) (lf 8634112179769926238370) (lf 3440993)) (node (lf 87045020344130017658339344) (lf 1925339) (lf 110016824881924623630434348) (lf 13087473688)) (node (lf 7315365933) (lf 14698602707) (lf 1024117) (lf 16912769148))) (node (node (node (lf 87420906365063) (lf 138553901154406) (lf 87420906365063) (lf 87420906365063)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3326235)) (node (lf 50029859676187) (lf 1630403) (lf 9003074085041038983332) (lf 3375473)) (node (lf 123708011454609) (lf 15906611405) (lf 7449927759) (lf 10469531676)) (node (lf 7449600047) (lf 1098999269653250196) (lf 2023655) (lf 13087703092)))) (node (node (node (node (lf 1409392645) (lf 138551351017536) (lf 1409392645) (lf 1409392645)) (lf 106114751766673) (lf 5973385241) (lf 139104127525053)) (node (lf 945853788618653843) (lf 139100905971869) (lf 1008928926708908190) (lf 3350935)) (node (lf 8117414157133615939724) (lf 14430101703) (lf 62129454243881) (lf 3441021)) (node (lf 1026915284114751620) (lf 1712209) (lf 9445818464107210014896) (lf 15771877406))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (lf 846776247694688404) (lf 68725718605853) (lf 141304157569248)) (node (lf 86321931657349) (lf 12819226783) (lf 141302345490593) (lf 3375445)) (node (lf 18144022470681) (lf 127556637982856) (lf 1958123) (lf 117657408552976)) (node (lf 1532077) (lf 123709085556881) (lf 2007219) (lf 15033172003))) (node (node (node (lf 10268844169) (lf 126458870415456) (lf 10268844169) (lf 10268844169)) (lf 4362412057) (lf 123709890928845) (lf 3547567)) (node (lf 10256524826167014998022) (lf 869299194305052832) (lf 107598678076773038304280644) (lf 3539297)) (node (lf 106113677910169) (lf 6241787981) (lf 132507057823917) (lf 125354526933016)) (node (lf 15906250925) (lf 102762089264516544363790356) (lf 8389566565) (lf 1597480))) (node (node (lf 927828394321764486) (lf 68723570745373) (lf 6510338139) (lf 3227943)) (node (lf 120407194837147) (lf 55531042086981) (lf 13208364209916567371846) (lf 3482023)) (node (lf 303139) (lf 1695823) (lf 132507192058031) (lf 123155772080156)) (node (lf 12819226791) (lf 12617996333166656897046) (lf 1024123) (lf 125356405981236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 135254830145746) (lf 16980599003)) (node (lf 82209907429036952849072140) (lf 103916399665309) (lf 6376087639) (lf 3244331)) (node (lf 981886983818403986) (lf 15369609413) (lf 128108608413863) (lf 3408249)) (node (lf 1368227) (lf 7449731143) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 11289668610479358230546) (lf 14832853203) (lf 9335178535360133824700)) (node (lf 46730922074117) (lf 4362592315) (lf 53332690018385) (lf 3211591)) (node (lf 34636696870927) (lf 15503777927) (lf 132506789404901) (lf 3506559)) (node (lf 15503581351) (lf 62128917192721) (lf 1007733) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 15772319828) (lf 11208351879) (lf 11208351879)) (lf 1098981675319459988) (lf 53332555702301) (lf 3227907)) (node (lf 117110136316053) (lf 11806208975238779502624) (lf 1013431976714698912) (lf 3408215)) (node (lf 53330676293663) (lf 1679555) (lf 62129722662989) (lf 86871619387416)) (node (lf 1532067) (lf 1728595) (lf 2056419) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 126459138850916) (lf 95118293082253) (lf 95118293082253)) (lf 4228358203) (lf 139103322218653) (lf 3326229)) (node (lf 10738671764) (lf 1153027620096835744) (lf 128108474179749) (lf 3359079)) (node (lf 106113677893785) (lf 7315496973) (lf 139104127590573) (lf 138548666662936)) (node (lf 15906349229) (lf 121510330671253) (lf 16980549861) (lf 15435874344)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 53332287348821) (lf 2072701)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 123710025195679) (lf 3211569)) (node (lf 33537051025429) (lf 15369543813) (lf 9076843046387410583718) (lf 3506553)) (node (lf 55528357437477) (lf 14966989007) (lf 13577312605488510992464) (lf 10603528222))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 1532083) (lf 9224371956933029675162) (lf 210014909087806)) (node (lf 83417800140907063963435012) (lf 11732417495893935505438) (lf 12986944728738600517664) (lf 3195211)) (node (lf 86441664369572614550798350) (lf 13356277897) (lf 131957033582820) (lf 86871082516496)) (node (lf 2751782949) (lf 14027448465) (lf 1007699) (lf 1597475))) (node (node (node (lf 22541129293829) (lf 125358687682646) (lf 22541129293829) (lf 22541129293829)) (lf 16510337202) (lf 68725718556701) (lf 3326211)) (node (lf 6641530511650192507012) (lf 106115691323553) (lf 1859683) (lf 3318163)) (node (lf 53328528744465) (lf 1794255) (lf 68726792429645) (lf 98966247473176)) (node (lf 7315267629) (lf 14430150867) (lf 1728691) (lf 16107044899))) (node (node (node (lf 25840603766799) (lf 138553766936676) (lf 25840603766799) (lf 25840603766799)) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3293463)) (node (lf 1269787) (lf 680003) (lf 8707908163813707907236) (lf 3211631)) (node (lf 106113677861009) (lf 14832738501) (lf 7584211047) (lf 10469310492)) (node (lf 7449485359) (lf 1098999269653364884) (lf 16443547829) (lf 16912449576)))) (node (node (node (node (lf 1597587) (lf 12885778496) (lf 1597587) (lf 1597587)) (lf 91882494649641645491191848) (lf 53332287348761) (lf 14020088509751603462204)) (node (lf 10403094675) (lf 139101174472861) (lf 122610245099679) (lf 3178813)) (node (lf 86322065875085) (lf 1630279) (lf 7047274597) (lf 3375485)) (node (lf 125906229502117) (lf 16040845519) (lf 132507192107217) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 16107044931) (lf 13221798021) (lf 13221798021)) (lf 3557072917) (lf 53332555816989) (lf 141304224686273)) (node (lf 99516339626131) (lf 12953575583) (lf 123710025212113) (lf 3342667)) (node (lf 999903581619609754) (lf 127557309087940) (lf 876643) (lf 105562780467216)) (node (lf 89464347790445215167578120) (lf 16174948557) (lf 2056437) (lf 14228414548))) (node (node (node (lf 84122371432581) (lf 131955757547606) (lf 84122371432581) (lf 84122371432581)) (lf 532533) (lf 139103053766869) (lf 3449251)) (node (lf 47830836387863) (lf 141300197728433) (lf 1876069) (lf 3473761)) (node (lf 88521357631641) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 116558433779736)) (node (lf 90673421238059478307602444) (lf 14430134419) (lf 958565) (lf 12080021544))) (node (node (node (lf 96217938927759) (lf 16108052592) (lf 96217938927759) (lf 96217938927759)) (lf 68723839311917) (lf 9298154428528259072156) (lf 3522845)) (node (lf 10404369013426366930962) (lf 1728707) (lf 1892455) (lf 3408241)) (node (lf 8264866511433774596240) (lf 14832738445) (lf 7449927727) (lf 13087506460)) (node (lf 11879702695) (lf 1761367) (lf 2023639) (lf 116560312827956)))) (node (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 132504104607917) (lf 6510288921) (lf 9445872513900345131228)) (node (lf 1220629) (lf 139100905906333) (lf 1004422578034032798) (lf 3522881)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 7047274537) (lf 3359103)) (node (lf 1368103) (lf 62128917192783) (lf 8892402629997261095088) (lf 131951999451166))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (lf 1098981675319574692) (lf 53332555767885) (lf 141303352131776)) (node (lf 99516339658901) (lf 864796144299262110) (lf 123709890896033) (lf 3391829)) (node (lf 18144022470673) (lf 127557309087880) (lf 1925347) (lf 126453501706256)) (node (lf 1925293) (lf 16175079633) (lf 2056439) (lf 15033720928))) (node (node (node (lf 684626317392527492) (lf 15033262176) (lf 684626317392527492) (lf 684626317392527492)) (lf 532521) (lf 139103322218709) (lf 3383707)) (node (lf 1253401) (lf 1153027620231151792) (lf 107598678076773038304280612) (lf 3375461)) (node (lf 123705863954585) (lf 7315529805) (lf 139104396091597) (lf 126454038577176)) (node (lf 12684992677) (lf 102762974726248130400632852) (lf 8389566549) (lf 14227767336))) (node (node (lf 927837190414786694) (lf 95507501207548606221221916) (lf 6510338135) (lf 3375401)) (node (lf 120409073885339) (lf 55530505150469) (lf 13208364209916567371814) (lf 3359091)) (node (lf 319523) (lf 5436465223) (lf 132507191861423) (lf 125354795368476)) (node (lf 11745419407) (lf 122609976631495) (lf 8389615707) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 135254360342726) (lf 16980598971)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 6376054863) (lf 3309867)) (node (lf 981886983952621714) (lf 13758931077) (lf 127008828350631) (lf 3424633)) (node (lf 1466531) (lf 5302181903) (lf 62129856946281) (lf 138548935098396))) (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 1482931) (lf 14967070931) (lf 9445872510601273245884)) (node (lf 46732801155093) (lf 4362592287) (lf 53332689952801) (lf 3227975)) (node (lf 34636696838159) (lf 127008023044231) (lf 15638257893) (lf 3539327)) (node (lf 127005338427527) (lf 12396716465226540220432) (lf 958563) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 131955623329876) (lf 13356032135) (lf 13356032135)) (lf 16577454247) (lf 68725987057693) (lf 3260675)) (node (lf 99516339626117) (lf 106115691421873) (lf 1153045214564941984) (lf 3424599)) (node (lf 53328528777241) (lf 1794253) (lf 62129722662957) (lf 10200834072)) (node (lf 1053944579064430754) (lf 5839167571) (lf 2056403) (lf 1925155))) (node (node (node (lf 112710479126669) (lf 15301697636) (lf 112710479126669) (lf 112710479126669)) (lf 12819341499) (lf 139103053717709) (lf 3211543)) (node (lf 10268868744) (lf 1597507) (lf 130307497435301) (lf 3424615)) (node (lf 123705863938201) (lf 14027432133) (lf 8855504637150434525356) (lf 86871887822876)) (node (lf 15906218125) (lf 134704470204565) (lf 16980549845) (lf 876584)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 5973401685) (lf 14020088513050675347548)) (node (lf 1204243) (lf 139101174472885) (lf 123710025162959) (lf 3326259)) (node (lf 51131384569883) (lf 125907840311429) (lf 9076870067985174806694) (lf 3539321)) (node (lf 55528894308389) (lf 16040730831) (lf 13577312605488510992432) (lf 98966650126366))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 1466515) (lf 1810525) (lf 210014908956734)) (node (lf 86321931657363) (lf 12953575611) (lf 12986944728738600452128) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 15637995657) (lf 1925227) (lf 10939924496)) (node (lf 3288670247) (lf 132506252353743) (lf 811091) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 16510238886) (lf 68725718491165) (lf 3350935)) (node (lf 7822122132367603810436) (lf 141300197744817) (lf 6913040483) (lf 3375457)) (node (lf 53330676293657) (lf 1925327) (lf 68726792429613) (lf 105563317338136)) (node (lf 4094009381) (lf 14698586323) (lf 9224480056518695862450) (lf 16107462768))) (node (node (node (lf 43432789811215) (lf 15772467302) (lf 43432789811215) (lf 43432789811215)) (lf 1548349) (lf 8265136760400524181660) (lf 3326231)) (node (lf 17044376608787) (lf 811075) (lf 9003056068993060733092) (lf 3285391)) (node (lf 123705863905425) (lf 15906480325) (lf 7584211023) (lf 98966515908636)) (node (lf 4228243495) (lf 1098995421161226388) (lf 16443416757) (lf 105565196386356)))) (node (node (node (node (lf 873787397950718084) (lf 15772155968) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783057) (lf 5973401625) (lf 141304224653501)) (node (lf 12013707411) (lf 103915996946589) (lf 122609976598687) (lf 3211583)) (node (lf 121506840682645) (lf 12027664488512300269574) (lf 57731273498665) (lf 3391869)) (node (lf 125906229436549) (lf 14966972559) (lf 141303419314353) (lf 117658348077086))) (node (node (node (lf 1543626759) (lf 16107724912) (lf 1543626759) (lf 1543626759)) (lf 99517816152213) (lf 68725718605909) (lf 141304224555201)) (node (lf 117108525670547) (lf 106115691307167) (lf 123710025212065) (lf 3211601)) (node (lf 999903581619609742) (lf 114362498449544) (lf 1007723) (lf 13087408144)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 2007267) (lf 14362001443))) (node (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (lf 434217) (lf 121510733455517) (lf 3482023)) (node (lf 47830836371475) (lf 141300197728417) (lf 59930162520133) (lf 3490145)) (node (lf 106113677910173) (lf 1679437) (lf 139104396091621) (lf 117657945423896)) (node (lf 11879686309) (lf 1744981) (lf 958549) (lf 12885426216))) (node (node (node (lf 113810124972175) (lf 16913358972) (lf 113810124972175) (lf 113810124972175)) (lf 68723839311901) (lf 9298167940976408625308) (lf 3522847)) (node (lf 87421711769747) (lf 1859779) (lf 61029942616135) (lf 3441009)) (node (lf 8265006124671624773776) (lf 15906480269) (lf 110620845065368920025317422) (lf 116558702215196)) (node (lf 12819243183) (lf 48934106488855) (lf 206715971502168) (lf 117659824472116)))) (node (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 1794139) (lf 9445872513900345131196)) (node (lf 46730922074131) (lf 9298023808194401632412) (lf 1843297) (lf 3547567)) (node (lf 1302559) (lf 13893165191) (lf 7584161893) (lf 3383707)) (node (lf 56628003282983) (lf 53331750412305) (lf 9445818464107209818288) (lf 138549069316126))) (node (node (node (lf 9597689991) (lf 123159530176596) (lf 9597689991) (lf 9597689991)) (lf 1098981675319574676) (lf 68725987057749) (lf 3162371)) (node (lf 117108525703317) (lf 1581121) (lf 141302345474209) (lf 3424597)) (node (lf 53328528793629) (lf 127557309071496) (lf 2056427) (lf 15771762704)) (node (lf 1433763) (lf 15101206673) (lf 2023651) (lf 15301640227))) (node (node (node (lf 15944059559941) (lf 15772418144) (lf 15944059559941) (lf 15944059559941)) (lf 532505) (lf 123709890928797) (lf 3326223)) (node (lf 5972893719) (lf 1153027620231151776) (lf 107598678058756990325784612) (lf 3391845)) (node (lf 106113677910161) (lf 7315497029) (lf 139104396091565) (lf 10201423896)) (node (lf 11611185293) (lf 102762974708232082422267924) (lf 8389566517) (lf 14362001448))) (node (node (lf 927837191354310790) (lf 106115557187765) (lf 53332690001951) (lf 3522857)) (node (lf 120409073901723) (lf 55531042021381) (lf 13208337187768711561254) (lf 3391859)) (node (lf 417827) (lf 6376005711) (lf 1080995317913796782) (lf 126454307012636)) (node (lf 16040452263) (lf 135804653068487) (lf 8389615675) (lf 12080472116))))) (node (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 62125695688721) (lf 135254830145734) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 6376054815) (lf 3326251)) (node (lf 1286173) (lf 15369674949) (lf 9076870068535266394310) (lf 3449251)) (node (lf 1859747) (lf 7449862223) (lf 62129856946257) (lf 10603487262))) (node (node (node (lf 13221568645) (lf 15301640259) (lf 13221568645) (lf 13221568645)) (lf 12550840499) (lf 16846151899) (lf 8255299647)) (node (lf 46731190509573) (lf 4228341791) (lf 12986944728738600517712) (lf 3342663)) (node (lf 86441664234464075638292494) (lf 8486466157489704943750) (lf 16175145191) (lf 83572547584016)) (node (lf 15503515783) (lf 15101206735) (lf 958547) (lf 12885426211))) (node (node (node (lf 891803995215036551) (lf 138552693194836) (lf 891803995215036551) (lf 891803995215036551)) (lf 12752142502) (lf 68725718556749) (lf 3293443)) (node (lf 117110136348821) (lf 106115691421857) (lf 1153045214564843680) (lf 3391835)) (node (lf 53328528777233) (lf 1925325) (lf 68727060930637) (lf 10939990040)) (node (lf 1417261) (lf 6107603027) (lf 2056371) (lf 1335403))) (node (node (node (lf 918828892453707908) (lf 15772450916) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 139103053717661) (lf 3227927)) (node (lf 10738671752) (lf 565315) (lf 9003074085041039229124) (lf 3178861)) (node (lf 106113677893777) (lf 14832771277) (lf 9298240007368015970476) (lf 10469269532)) (node (lf 1433647) (lf 1098999269653364932) (lf 16980549813) (lf 1925160)))) (node (node (node (node (lf 1597575) (lf 125357211287616) (lf 1597575) (lf 1597575)) (lf 62125695639569) (lf 48934106603545) (lf 14020088513050675347516)) (node (lf 1543675923) (lf 106115557073053) (lf 123710025162911) (lf 3227961)) (node (lf 85837127537679366701088780) (lf 125908377182341) (lf 1908841) (lf 3187075)) (node (lf 55528894341157) (lf 14966972615) (lf 13577312605488242360368) (lf 105563719991326))) (node (node (node (lf 11074183301) (lf 1925187) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 53332555817045) (lf 210014103650366)) (node (lf 99516071190675) (lf 106115691405471) (lf 12986944728738332016672) (lf 3260747)) (node (lf 122608365609119) (lf 14027366537) (lf 893035) (lf 9664004112)) (node (lf 3288670245) (lf 123709085573265) (lf 13651140117477859147826) (lf 1597603))) (node (node (node (lf 9731907719) (lf 14362173526) (lf 9731907719) (lf 9731907719)) (lf 16510337190) (lf 123709890978005) (lf 3375365)) (node (lf 7822230218758660702340) (lf 141300197744801) (lf 15504023779) (lf 3408225)) (node (lf 53330676293649) (lf 1794243) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 7315234853) (lf 14295916691) (lf 2007157) (lf 16912449571))) (node (node (node (lf 9961593105863934074886) (lf 131956831289446) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3277083)) (node (lf 32437673631771) (lf 1614019) (lf 9003074083391570215076) (lf 3342703)) (node (lf 123708011454617) (lf 13758931085) (lf 7584210991) (lf 105563585773596)) (node (lf 7449468967) (lf 9003002017000365523092) (lf 16577781975) (lf 12080144436)))) (node (node (node (node (lf 1409359877) (lf 131954281152576) (lf 1409359877) (lf 1409359877)) (lf 132504104607919) (lf 6510288981) (lf 141304224522429)) (node (lf 14161191059) (lf 139100905971885) (lf 1008928926708973774) (lf 3309887)) (node (lf 121506572181645) (lf 12027736546106338197510) (lf 7584161895) (lf 3416479)) (node (lf 810742502000967812) (lf 8781650092566125265038) (lf 9445818464107210014928) (lf 123155906297886))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (lf 103915996881045) (lf 51133398294557) (lf 141303419248833)) (node (lf 117110136283283) (lf 12819325087) (lf 123710025113761) (lf 3293521)) (node (lf 1318945) (lf 1044949476048404616) (lf 1941739) (lf 116557896908816)) (node (lf 1433773) (lf 132506252353741) (lf 2007251) (lf 14362632278))) (node (node (node (lf 10268778629) (lf 125359358771296) (lf 10268778629) (lf 10268778629)) (lf 434201) (lf 139103053766813) (lf 3514795)) (node (lf 47830836371463) (lf 141300197630113) (lf 59930430971973) (lf 3514795)) (node (lf 88521357598865) (lf 5436448837) (lf 132507057823949) (lf 123155503644696)) (node (lf 11879686285) (lf 102762974726248130400632900) (lf 958517) (lf 548904))) (node (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 68723570810909) (lf 1826911) (lf 3244321)) (node (lf 102815008792731) (lf 1613893) (lf 61029808136231) (lf 3457393)) (node (lf 1335331) (lf 8707854109071898083468) (lf 132507192058063) (lf 117658213859356)) (node (lf 16040468655) (lf 12617996333166656897094) (lf 2056315) (lf 123157382692916)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14362001475) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132504104607889) (lf 104576584825608357357961242) (lf 9445872513900345000124)) (node (lf 46731190509587) (lf 9298010295745849426076) (lf 53332690051153) (lf 3178821)) (node (lf 34636831121435) (lf 15503909063) (lf 7047258153) (lf 3408255)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 9445818464106941382832) (lf 327715))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 1098977826827436180) (lf 53332555767837) (lf 3187075)) (node (lf 99516071190661) (lf 35738356260897) (lf 141302345375905) (lf 3490133)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 1941613) (lf 138548129792016)) (node (lf 1532079) (lf 16174948497) (lf 2023635) (lf 15302156388))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 335897) (lf 139103322218701) (lf 3522833)) (node (lf 88520954912905) (lf 9445602264933595480224) (lf 107598678076773038304034852) (lf 3424613)) (node (lf 123708011454623) (lf 5167947789) (lf 132507057627309) (lf 15771828248)) (node (lf 15906218149) (lf 102762974726248130400518164) (lf 7852564565) (lf 15033172008))) (node (node (lf 82208726765350394861289480) (lf 106115557187741) (lf 6510338127) (lf 3162411)) (node (lf 981871590655615122) (lf 11953940561512599404548) (lf 13208364209916567142438) (lf 3252619)) (node (lf 811043) (lf 7449747535) (lf 1080995317913600174) (lf 10469859356)) (node (lf 12819226767) (lf 1108007568553951430) (lf 1007707) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e640584111019 0x21ee41d84111079 0x21ec20b840d1091 0x134029801490f7) (w 0x91c2e0824e90fb 0x8e42dc8242848f 0x93e112824a8473 0xfe243fc5f90c59)) (q (w 0x16ac1eb4881878a 0x16ac31648838c1a 0x14402b8014910b 0x1b7638b86dc910f) (w 0x16cc31048898de6 0xa2c11e45b38c4a 0x189638e86c08c43 0x1b3c445c7170e29))) (q (q (w 0x223e255860d111b 0x13ae27585b509e1 0xfa2278c56b0c55 0xfaa1f4c3f10b6e) (w 0xfc62f2861b0b8a 0x224605780bf0029 0x1c4c449c71d0e35 0x121c44ac6110c5a)) (q (w 0x16fc20348978bf2 0x123418c84018802 0x226e2d8823c9133 0x2276064830907d9) (w 0x200440185550ff1 0x22862dd861a913f 0x712451c15b01cd 0x39a157c2af056a)))) (q (q (q (w 0x133427c48a582b2 0x1c6c38e8700914f 0x22ae06183ea9153 0x22b6360871d0d71) (w 0x22be0b781590f2d 0x1c6c458c71d0d99 0xfdc45683dc9167 0x22d61e285d5081a)) (q (w 0x1bee32d86fb0b5d 0x1aea45bc5170b1d 0x22ee36788b98e2e 0xfdc458c8b10d81) (w 0x1b5636b86d4917b 0x18a236bc31f0809 0x1c1c35e48bf8bf2 0x230624784028d7b))) (q (q (w 0x1c8a461c50f0675 0x1b3c25846578cae 0x12a2462c6bb0ca2 0x175420b83df1176) (w 0x231e18083e68953 0x1002464c5ed1155 0x58c3b248cb8642 0x199633280d8919b)) (q (w 0x233e3b680c30ee9 0x23463ed80c30fa5 0x16ca378c71d0de1 0x192433548d38aaa) (w 0x19ae06180e48c93 0x23562f385e50fe5 0x2112379c7170de5 0x1fea46bc8010186))))) (q (q (q (q (w 0x1ac246cc7f50dae 0x6d419f86850d96 0x2376114823c91b7 0x2dc00a48df816e) (w 0x238e190801491c3 0x23962f3828d0c3d 0xf661ec85a707bd 0x1a1e0da864d0d0d)) (q (w 0xfaa473c5b70809 0x179c30f48e98796 0x18140e248eb8532 0x23be0a980e091db) (w 0x1fca333c6ff0ccd 0x233e46780bb017a 0xcea478c2250479 0x19b21b2c33906ca))) (q (q (w 0x7540e2466d8c9a 0x11a42ad85b291e7 0x23de190840491eb 0x23e63b0851d0eb1) (w 0xf7a47dc2990479 0x10f43b143df918a 0x1fdc0b787ec91fb 0x238e17888e291ff)) (q (w 0xd4a480c5cb0809 0x12e430f4903874e 0x241e3838704920b 0x232a484c8b90e05) (w 0x123c200490b8912 0x1b8e38e86e2921b 0x17fc316490f8db6 0xeec2aa85969223)))) (q (q (q (w 0x172c12649138c62 0x180c21549158b7e 0x1a1634281b4922f 0x1c22378c6f10e35) (w 0xe442c046558caa 0x246e2dc861a9233 0x3a248ec9090be9 0x5248fc1630176)) (q (w 0x9323c9c7890f26 0x60c0c289218be6 0x8942f388fa9247 0x58c14982e2924b) (w 0x24a63838718924f 0x382470c0c911c1 0x17e4308492b80b2 0x24be02c80e6925b))) (q (q (w 0xb62498c5f90c1d 0x52499c1f903e6 0x24d607180b9015a 0x221a49bc0b901d1) (w 0x24e607380e3015a 0x13b249dc429092d 0x181c2e6493d860e 0x24fe23d83f68c0f)) (q (w 0x190a4a0c7070d89 0x190e00186830dfe 0x139c27681df0acd 0x251630485cc9287) (w 0x251e14282970389 0x9a43044949847a 0x182611685cd0496 0x194632887150c21)))))) (q (q (q (q (q (w 0x1ab2446c88d0c21 0x115c215494b8dfe 0x158427340f981f2 0xa1c14d81c48857) (w 0xa6e459862c850f 0x712325c64d0c95 0x8fc11e82b703b6 0x2372326c225049e)) (q (w 0x2cc49248dd8166 0xa842fb862c929b 0x254611581c4929f 0x21fa4a9c0c51249) (w 0x1c842558611057e 0x196c32986cd0e26 0xf141fb86c10d8a 0xafe21e85db0bf2))) (q (q (w 0xf6a329c5f90c19 0x196e2f0843f0152 0x12aa360c8bd0955 0x7642cb46c5911a) (w 0x12ba446c1c50b3e 0x2843b648bd8746 0x255e35e871892ab 0x14fc17b860d07b2)) (q (w 0x25662ed84e909da 0x256e0fc81f305b5 0x257623d84810f29 0x1832303c3d10c0d) (w 0x2544125495f86ba 0x8ea4a8c1830346 0x9a42e64961844a 0x60c0e289510456)))) (q (q (q (w 0x196433e49638346 0x190e32181b48cb3 0x6d24b2c19312c1 0x255c1ed46838d06) (w 0xacc12749678c1a 0x1ab6356833e92d3 0x23c213ec27d0389 0x62411c496b8516)) (q (w 0xa5414181c492db 0x25be37c86f68507 0xbc11e49718da6 0x25d60ed823c92e7) (w 0x13a2052c0a512a9 0x5143b749558ac6 0x18f40014977829a 0xacc16c463d8c7e))) (q (q (w 0x25e621f83da8c7f 0xafa4bdc43f0955 0xa8412742bf88f6 0x25fe23d86c092fb) (w 0x25260c182251291 0x52187c30f09d9 0x172c1e782410066 0x260647083eb07d2)) (q (w 0x1f724c1c5b90495 0x8b42e6498588f6 0x3d404c4987879e 0x4d43c640b5816a) (w 0x262e23383ea9313 0xf1421f88c50cb5 0x38c04d83da918b 0x263e09e86c4931b))))) (q (q (q (q (w 0x100a4c8c5dd04ee 0x7ec03d49938796 0x9f6144827c932b 0x1bc631486f10b19) (w 0x6624abc9570c21 0x8ec17180c503aa 0x265e0b4828b047a 0xb8416e821504f9)) (q (w 0x171c0ea823a9333 0xf6a4cdc1d90c3a 0x176c2fc844b12ae 0x2584017889a92af) (w 0x22244dc5b1044a 0xacc123499d80e6 0x26862b58628933f 0x236a4d1c44b07b5))) (q (q (w 0x240a078c0ef01e2 0xf9c19a8459089e 0xeec2954903860e 0x91a4d2c3350672) (w 0x1c1c39049a78562 0x26ae2f8824c9353 0x26b60db81b90575 0x258236fc9290dbd)) (q (w 0x12241ff497392e6 0xec41a989af87a2 0x10124d8c335074e 0x4624d9c5f307a6) (w 0x4141a9816908c2 0xf2c1e8848d019a 0x17cc4d984050802 0x4662f98404820b)))) (q (q (q (w 0x11862ce85010b41 0xd4a280c5a90c19 0x3ec04283af0772 0x8840e2826b0226) (w 0xb7416c863703aa 0x258411e80cd02d2 0xfc02181a104fa 0x8940c1800b000a)) (q (w 0x220445683da8227 0xa3443a827c915b 0x9fc14781c4936b 0x89c0cc823a84ff) (w 0x114126428f8372 0xe461c8857e936f 0x15c62b8857311b5 0x6624dcc2250499))) (q (q (w 0x133c28449bb8066 0x163438386f4937b 0x7e40d449bf8dca 0x172c48a824b1383) (w 0x15044df84fa9387 0x271601f80e6937f 0x93412589b71381 0x59406849c1880a)) (q (w 0x1401f80e701ca 0x92c0fc81a90016 0x15ac4df49c7849a 0x9411f49bf899a) (w 0x16324e4c0bf01d2 0x13e2444c4db1112 0xac413f49cb8ad6 0x16324e6c2e105c6))))))) (q (q (q (q (q (q (w 0x16a427c49cf8ad6 0x117c1d884c893a3 0x15040d5888893a7 0x15ac26689bf0bb2) (w 0x22264d486e48357 0x24da4d4c9231381 0x112c44b493780ae 0x1ac32149c184ee)) (q (w 0x4b407780ed00d2 0x183a076c13b0252 0x140c12640ef8a82 0x1be4370413b880a) (w 0x39c01180e28a07 0x38c057887c8c87 0xb820b6c16d01ce 0x9f415786e183e6))) (q (q (w 0x86415746f98512 0x80a4eac2dd05c6 0x1be4157821500e6 0x1be64ea828904fa) (w 0x187c4ebc5c70479 0xf5c1ee842d0136 0xac410d81c493b3 0x276e16e82e3055a)) (q (w 0x1c124eec1a30491 0x17d430889299252 0x27862e885f913bf 0x27824f1c6250e01) (w 0x6624f2c40d0896 0xfb401989e7860e 0x684470823f13d3 0x146c4f28753134e)))) (q (q (q (w 0x17c42f9875b0eaa 0x1d443a385b10b7e 0x1d8c12a874b044a 0x1d04144826d049e) (w 0x1d7c13e82b10516 0x9543a5828d0e8e 0x27b645485f493d7 0x1d54243840d0c52)) (q (w 0x26043a9824f0be6 0x15ac2fc87590bd6 0x1d843a185d10356 0x12f40af851b0ec6) (w 0x24cc3ad86350c6e 0x1d1c0d181a112b6 0xac412a874b0ea2 0x17d44f183f89303))) (q (q (w 0x91a4f7c40d078a 0x3324c0c2b11302 0x18d430f845b08c6 0x7124f8c0050016) (w 0x27d60c989f3855a 0x2584112899705ba 0x3dc135499782d2 0xa840e2874313ef)) (q (w 0x18a43158193090e 0x1d840d5856b0eb2 0x1c1c39089970c6e 0x33420685f50e0a) (w 0x26043af87470ea6 0x258428d80050016 0x17e42e885f30eaa 0x89411e89f10ec6))))) (q (q (q (q (w 0x16c42dd82550e96 0x714156824693f3 0x27ee3af87470326 0x6741fa80f10251) (w 0xde42b484fb09f2 0x113c25d83530b3a 0x152c17b83e708b2 0x1b9426d84dd0bea)) (q (w 0x1c1c36d87010cea 0x1c94390871d0d3a 0x1d0c243862d0e36 0xb6c09b815f0542) (w 0x77c3b0863705c6 0x13340d581c703aa 0x1d044fd87590332 0x17442fc89f9018e))) (q (q (w 0x1d540c489f10ec6 0x16fc2f98961047a 0x1d443a385b10b76 0x1d143af875d0e9e) (w 0x260412a874b044a 0xcd2002c51b000a 0x14126419d85ee 0x1612a874b044a)) (q (w 0x12c02e82fb003d 0x1b403580ed01e2 0x5c4094812d0e4e 0x1d143ae874f026e) (w 0x144d5875a803f 0x1612a874b044a 0x1872025c9ed10fd 0x103402587630c6a)))) (q (q (q (w 0x121c3ac87530ba6 0x64c0ef88e10a36 0x258411e875b0eaa 0x16c42dd85f10be6) (w 0x93411287510e8e 0xacc1568743038a 0x1d1c00282470542 0x9543a582250ebe)) (q (w 0x16dc20140059302 0x121c3aa8477048a 0x100a02ec2b30e86 0x1d443a3801507a6) (w 0x6ac31b876081db 0x69c066875b132e 0x11dc12280ed0016 0xacc3a184870eaa))) (q (q (w 0x147c0c88225047a 0x1744b081930eb2 0x1d7c15681c5000a 0x9543a587471302) (w 0x171420140ed87aa 0x1d4a078c6350c3a 0x3c43b180ed1326 0x1d5402e896103be)) (q (w 0x9543a58477090e 0xacc3a18005048a 0x26043af82ad038a 0x26dc00a40ed8e8e) (w 0x3c62018407012e 0x269426682f709b9 0x23840d380450eb6 0x1d443a3840d0ea6)))))) (q (q (q (q (q (w 0x1822096c7590ba6 0x6a400a82fb8a0a 0x3c44db848907f6 0x4b4082c755020a) (w 0x19ec36d81b30092 0x21fc025871b0e3a 0x8f40cd87510c16 0x6440ee8189044a)) (q (w 0x64c3ac85d30a3e 0x1d1c3af81c512c2 0x1afc32b862c87f7 0x1d5420683c507b6) (w 0x17dc25a875301e2 0x1874171842d08b6 0xfec3b186350b66 0x64404d87590ba6))) (q (q (w 0x8f40c981d503be 0x714112875112c2 0x6a21fdc7470ebe 0x1d5420289b7063e) (w 0x147c203c04b081a 0x17b43b187590ea6 0x16dc2e785e70bd6 0xab412280ed07f6)) (q (w 0x8943a382a10566 0x144c082550e96 0x9411c40ed93d6 0x15a428343fb8046) (w 0x18262d8824e8a0b 0x195e07682550e96 0x6a433dc5f1049d 0x1d8431b82da8d7f)))) (q (q (q (w 0x1d640cc89bf03aa 0x44c3b189030e8e 0x146c2dd85bf13e2 0xfc022875b049e) (w 0x8f401786bf034e 0x66c076865712c2 0x8944f58981000a 0x1d7c3a682550e96)) (q (w 0x1612f87470ea2 0x8840d4800f02d9 0x17d448483da81db 0x14842e8840d0227) (w 0x19ec0764657878a 0xb7431b896103aa 0x3b60b7893305b2 0x1afe44881a104f9))) (q (q (w 0x240e14587730f02 0x242641a86571041 0x9f4439865710a1 0x17cc48488910342) (w 0x240c225809b049e 0x207442186be8caf 0x68444846bf8186 0x1afc32b8839136a)) (q (w 0x224232bc637051a 0x240e41886bf938a 0x195c17081f304fa 0x2512076c0ed02de) (w 0x195e17982f5069e 0x3b44a2c16f01c5 0x265e38185f49303 0x21d24d2c5550c39))))) (q (q (q (q (w 0x71429e85370c3a 0x26d44b082e303aa 0x75448181c49357 0x5bc478896105c6) (w 0x20c435f80e2937f 0x26fe0b789bf04fa 0x271642083c51099 0x23c448186570d7d)) (q (w 0x9144df86350592 0x26040fc8225055a 0x6ac429424582de 0x212c31a863710aa) (w 0x25840ea819305c6 0xab415881c504fa 0x7d447941ab90a2 0x8f412182270caf))) (q (q (w 0x146c0d5424385c6 0x6ac2f8884c8357 0x5bc123824d0be6 0x20b444341ab844a) (w 0x182c31a89aa8d7f 0x268a479c2b1055a 0x1c0c3b287170d76 0x103402585f5090e)) (q (w 0x39a481c5d5078a 0x260607180af110e 0x240c40e49ab82de 0xacc15089ab1072) (w 0x30c05d809b11e6 0x1afc28d816f01c6 0x38c07385f1015e 0x5bc11281ab049a)))) (q (q (q (w 0x1afe4f185f48357 0x27ba479c0c307d9 0x6ac12349ab8baa 0x2676169899c8357) (w 0x14324dfc48713dd 0x7dc17049e38bde 0x17b41e588f283ef 0x27be1b484c893d7)) (q (w 0x27c629483bb0b3d 0xa4fcc37500cd 0x1224200464b8c96 0x27ec246835293f7) (w 0x24a42fa49fb8802 0x27fe15082dc93fb 0x922500c21704f9 0x6aa370c2b10dc2))) (q (q (w 0x126c26241ab848a 0xd0c1a7840508e6 0x39c443834905e2 0x2ec05782dd0566) (w 0x16dc305894504fa 0x6ac2d886e10bda 0x2602122c16f044a 0x5bc122849b9062)) (q (w 0x148428f8868848b 0x10142258908898b 0x2244178881d0ee6 0x2ec073824d007e) (w 0x38c484c2250136 0x17b412286371407 0x5bc0d585b10b6e 0x39c01f824c848b)))))))) (q (q (q (q (q (q (q (w 0x179c41c80e31122 0x91411281ab0b62 0x69c12641ab82de 0xb84158827c848b) (w 0x5bc24d8a0585c6 0x16dc2f68a028937 0xbcc4484a038b62 0x8941268909007e)) (q (w 0x242607180c301ce 0x1ce2076c0ed048d 0x2084429887d041e 0x21f41078736940f) (w 0x281c481881d108a 0x17cc07682a10566 0x2ec05780c31212 0x280c07180e70136))) (q (q (w 0x6c424d863702de 0x1cfa076c1ab040a 0x20e443b820f02da 0x126c31a863701da) (w 0x4d2076c1ab040a 0x1c404441ab80e6 0x1cde13282ba8937 0x66239fc2a5112d)) (q (w 0x8e407285eb004a 0x65411f487d847a 0x7f412449098bd6 0x93c0fc824c9407) (w 0xf41cb4a07844a 0x2642bd80150082 0x12ec25a810106a6 0x155430d845f08a2)))) (q (q (q (w 0x93c2dd861c807b 0x712504c9ad0aba 0x282e2dd8605140e 0x28240cc85550c3a) (w 0xd4a504c2250476 0x114425d84b5072e 0x15f4134861f08be 0x26dc0d380430576)) (q (w 0x894127824d140e 0x283e26684fa941b 0x2462508c5f113b9 0xccc0df82650cf6) (w 0x16842aa84e5053a 0x76c1dd89f10a52 0x8f40ed80250332 0x59411280e5047e))) (q (q (w 0x284e38085f49233 0x11c18986bf07ed 0x11e24383c5081a 0x17cc123880b03fe) (w 0xa140e28a070342 0x1e3c40a8a09052e 0x281c39b46bf8baa 0x202c2f98737849e)) (q (w 0x268a50ac26d13ca 0x17541e2840d123a 0x16742ab8198942f 0x26b40d389fb0b02) (w 0x281c4db848d096e 0x17cc078824f049a 0x285411d8a171016 0x224440486bf1032))))) (q (q (q (q (w 0x26c05f80c301be 0x89440a88071232 0x12de0b2876f02b6 0x240c4db84051015) (w 0x1afe43e809b1122 0x202415089ad142a 0x179c2f6824f1032 0x205c25b85b10b6e)) (q (w 0x89410281b1041e 0x56c403816d0e66 0x3b412d81650ede 0x1bdc32a85f4896f) (w 0x20242c685d5081a 0x114430d88ab0a7e 0x205c080851b0ad6 0xf404c88111016))) (q (q (w 0x16ec2df85f10be6 0x201c14281c5140e 0x6640b2815b102a 0x8fc0ed80e5004a) (w 0x26201ec225047a 0x994133824f0b7e 0x76c0b2803d053a 0x221c112823d047e)) (q (w 0x11a01ec80701ca 0x204440581ff0a36 0x6842f885f3048e 0x11e2ea825b140e) (w 0xf6c2c686f30d75 0x14fc2b583c5081a 0x1874408880b085a 0x16ec2f885f30c3e)))) (q (q (q (w 0x282440b8a0d0a42 0x20544038047128e 0x11e2ea825b0f1e 0x20441dd83230675) (w 0x143c290851b102e 0x66418189b083ff 0x93c4db89ad13f6 0x285c11d880b0be6)) (q (w 0x11c40c81ff142a 0x30c06f88911012 0x201c01e809b017e 0x1dbc0ad8225102a) (w 0x12dc076825b02ca 0x147c13286be807b 0x202415089ad0576 0x93c5038819101e))) (q (q (w 0x16dc2f385eb0bda 0x894403803d0b62 0x5940ad80ed04b6 0x11e4ba823e807b) (w 0x96c403803d1301 0xa84123403d81da 0xa7631782678336 0x19f4107856b0366)) (q (w 0x1c1c34e88170e42 0x2064382870d0c62 0x175420689e50bea 0xfac40888090a36) (w 0x9b439b85bf0be2 0x89411f823d0312 0x21f225bc78f090e 0x93c32ac737135a)))))) (q (q (q (q (q (w 0x1243b784b70b62 0x3940ad8165097a 0x5b4399822501c6 0x83c4e74049900e) (w 0x1c1c40b853f0dea 0x9a438286310c46 0x1cdc15d85f51032 0x7fc40884bd1206)) (q (w 0xfc0d380e71146 0x93c1268a070542 0x7fe20685d5044a 0x8dc19e84ef0a55) (w 0xbdc216862300a2 0xf741ed83990a7e 0x83c2b588b70b1a 0x1c5c40b86f50d76))) (q (q (w 0x1c1438186310e0e 0x146c50b85f51032 0x16ec2de85f11022 0x2ec3b7809b03fe) (w 0x202420683c50baa 0x147c50b41ff8186 0x179c2f58819101e 0x22443b7880903fe)) (q (w 0x12404d80bb0186 0x126403816d0e66 0x894071815b0ca9 0x12e4073416d849e) (w 0x2fc44880f1007e 0x202c2f9824d02da 0x12640382250092 0x122078c26d12d9)))) (q (q (q (w 0xf601e80ed04b6 0x12622582750e7d 0x91a076c69d0d35 0x133427e416d83e6) (w 0x12de0c9823a83ff 0x12f629f85f70c45 0x8f4503864d0e6d 0x27a43a94655844a)) (q (w 0x16fc2f9875513ca 0x118400581a88cfb 0x116c25d824d019a 0x1d8430e85b30b76) (w 0x1c9c0e2820f03be 0x5c401782ad0562 0x8f411d82db02d2 0x18d42f3828d140a))) (q (q (w 0x1186112875f040a 0x9f43a0867d140d 0x8fc11e826d0516 0x19f6112875f008e) (w 0x1d4c150805d080d 0x17b4127824d140e 0x174411285b10b6e 0x238401f812c80bb)) (q (w 0x103438e87530db6 0x121c43f804b0e36 0x64408285d10ea2 0x71411d81dd0326) (w 0xacc156827d0e86 0x93c1268a070542 0x19f4112875f0ea2 0x68447041058ec6))))) (q (q (q (q (w 0xac450b82470ea6 0x1d44145827d0e82 0x1d4a096c09b0ebe 0x5a44708741142e) (w 0xac412382d90342 0x101e096809b0ea2 0x1a6e393820f0ec1 0xb6416d81710c6e)) (q (w 0x18dc4ed46bf840a 0x15041fa8761003e 0x31c26d84fd0e82 0x193c36d86750dca) (w 0x1c7434e87070ea6 0x1c94390840d099a 0x21fc02587590e36 0x71424381c70326))) (q (q (w 0xa8415982ad0e86 0x4b411d84070d7e 0x17c42f9875b0eaa 0x17433e809b020a) (w 0x1744112875f040a 0x97c3a684610ec6 0x140d681b1035e 0x1d41cb4005807a)) (q (w 0x8fc4f383ec803f 0x17648784dc807b 0x28420783c512ad 0x1612d8004820b) (w 0x268a096c7070dc9 0x6be2e8840d078a 0x143c28f89590f7d 0x1ecc50b840d0896)))) (q (q (q (w 0x61411f809b0186 0x27920d8c1870302 0x17b43df87b30a3e 0x1da42fc81b10bd6) (w 0x9b4146828b0fa2 0x9320d8c9230f6e 0x6040d889610b62 0x143d48183030a)) (q (w 0x6c412f87468363 0xfaa002c25b000a 0x5b417041b188b6 0xa040e283978562) (w 0x1fb431a83f58522 0x1ffc12d849d11fe 0x5b2203c00504aa 0x1db44e6827f03ea))) (q (q (w 0x5b613687ff13ca 0x11cc2ab830309cd 0x24e426484c70842 0x1fec3fc83bb099e) (w 0x148428d851f1002 0x96c24e88ff0a1e 0x5b400282550fe2 0x96c24e88ff0fda)) (q (w 0x95400284071006 0x190c00a440f87aa 0x92c123822d0342 0x14844f2876d04fe) (w 0x103c31b82c91002 0x96c24e88ff0fda 0x200c13687ff0fe2 0x103e12a8005080e))))))) (q (q (q (q (q (q (w 0x38c07380b1110d 0x11ce3f987f108c3 0x11ca264c03f0029 0x96c24e88ff081e) (w 0x24d2207c255000a 0x91c3b6827f0342 0x1fc40b689e50592 0x146c239826d0ffe)) (q (w 0x200c20785f10ff6 0x127447f87ed080e 0x101e002825504b6 0x103e14882810389) (w 0xfdc31483130a09 0x131c361871f08ee 0x1fec38a83bb0e2e 0x148428d86111002))) (q (q (w 0x17e40b6844b0a1e 0x9fc3b6840f1006 0x127447f87ed0dc2 0x1412a87ff04b6) (w 0x16e42da85b104da 0xf1420684070b9e 0x5b4164824a82db 0x1412d82550fda)) (q (w 0x11cc20385b90b62 0x95412d849d11fe 0x10400a416d800a 0x17cc2e5822d080a) (w 0x6a427988d8880f 0x5404b82b1007e 0x101c125824d007e 0x17cc07180e70c86)))) (q (q (q (w 0x1fb40b684078fea 0x1fc412d849d11fe 0x26320b6c00504aa 0x1c5c2d986bb085a) (w 0x17d402587031006 0x11ce2ea840d078a 0x3a2263c5d10095 0x1fca282c0c100ae)) (q (w 0x764239846188c2 0x1e340e28521090e 0xacc15682b11002 0xb8c16e89db0542) (w 0x96c24e88ff0fda 0x1412a87ff0fe2 0x121c3c6447382da 0x174415082b30096))) (q (q (w 0x39c32184c88097 0x12c1258247045a 0x1fc424e88ff081a 0x200429086351006) (w 0x96c3f684730c6e 0x23fc230800504aa 0x9543f8825b093a 0x76430e4473800a)) (q (w 0xac402581c51006 0x1ffc17182dd055a 0x11dc24389888993 0x7cc0d486290086) (w 0x1c1c16c82470e42 0x1c142fc804b0ad6 0x18dc2fa88031002 0x175420684c90c6a))))) (q (q (q (q (w 0x17c43fd85bb0b62 0x17c43fd851b08c2 0x127447f87ed08e6 0x1412a87f104b6) (w 0x23fc3f8840702da 0x127412a825b0fda 0x2a44d1404b800a 0x6fc14f416d8bc2)) (q (w 0xf1445641b7836e 0xa7e2ee89c0837f 0x19d2203c19b133d 0x4ec4d444618d3a) (w 0x95412f874a88e7 0x12e002804b0993 0x1402582550f49 0xcfc4a586a0800b))) (q (q (w 0x26ec11f404b85fe 0xfc42e5855d0aaa 0x30c22d88ab07d2 0x11c27285648b6b) (w 0xfc42e5836d047e 0x30c22d88ab07d2 0x177429b83f08bbb 0xfc62da80c308b6)) (q (w 0x16d65028a0113b5 0x90c2e385370c39 0x90e14682dd047a 0x6622eec48710fd) (w 0x7760c0802b03ba 0xc9a2c0c5390b01 0x14e42be432785e2 0xbd617a84d08afb)))) (q (q (q (w 0x6a2188c2ef0621 0x14e42bf41a98306 0x159629b856489a3 0x6622b3c5370acd) (w 0x6040cb41998302 0x15fe0c08656832f 0x18821c8c5390721 0x14bc2a946218176)) (q (w 0x154629785508aa7 0x67a2a7c52f0a9d 0x5f4111419f82f6 0xbfe17382fe8447) (w 0xc5a18ac2e90629 0x14c42ba431785d2 0x193e2f4893c8aeb 0xc3a32bc5e312a9))) (q (q (w 0x17b4479430f8bd2 0x19f614b899a8ceb 0x254215fc40b057d 0x70c14746a18be2) (w 0xa3e20588c48387 0x26fa35dc15d13a9 0x16fc4e146bf8baa 0x1b9622289908db7)) (q (w 0x2522379c5db12cd 0x17bc09d46f58bce 0x15c629885708277 0x258a37bc15d0df1) (w 0x281c32646f98be2 0x1c162f389d88c9b 0xa323c6470005 0x191400146418c82)))))) (q (q (q (q (q (w 0x191633f81b48007 0x74a0dac6810369 0x1a3411141d38d12 0x19fe354833e8447) (w 0xcfa340c6ab067d 0x1ac419f46898d5e 0xcfe359833e8d1b 0x107a354c6c7083d)) (q (w 0x1bf42d7441f8d92 0x1aa638b86a88b5f 0x19ca2d7c7170b5d 0x1a7432f46738d3a) (w 0x74e34e81d28cbf 0x19fa322c70f0c89 0x1c44320467f8e1e 0x6d638881b48c83))) (q (q (w 0x19e2340c7110d01 0x1bfc34746798dfe 0x1a7637f86a48d1f 0x1a22001c6ed0005) (w 0x1b2c35b46898dda 0x191e36586468d4b 0x1972346c6cb0d19 0x1a64338465d8d32)) (q (w 0x198e34c86628ce3 0x52111c6990445 0xd2400a46999062 0xbce17980148693) (w 0x52177c2ef0029 0xb9400a46ab8f56 0xbc6178801485cb 0x521a1c3430029)))) (q (q (q (w 0x1f6400a434f869e 0x1ac641480148d5f 0x52359c81d0029 0x20e400a46b7900e) (w 0x1b2641a80148d8f 0x52365c8210029 0x1d4400a46ed905a 0x1bfe41280148dfb)) (q (w 0x52383c7f10029 0x1dcc00a470f8e6a 0x4e0098352802b 0xd4a388c7af06a5) (w 0x3c1a940098012 0xd4e3e48710801f 0xbd234cc7c90d31 0x5dc35542f5830e))) (q (q (w 0xb963d682e48d57 0x1ac2357c7a10d5d 0x1ecc35946b18f7e 0x1ade3d486b68d67) (w 0x1b22363c7d10d8d 0x1edc36546c98f9a 0x1bb63e186ec8d97 0x1bfa37ec7470df9)) (q (w 0x1e9438346ff8f76 0x1c3e396870e8e0f 0x19f200ac7690029 0x1a84123467d8bce) (w 0x1c462f989a88d43 0x8fc02380250331 0x3be2ec80ee8e2b 0x283a38bc5f10a15))))) (q (q (q (q (w 0x1aba14ec56b053a 0x20fa38dc0b10182 0x1fea38ec5d50ba6 0x1fe2396c8010ad6) (w 0x21aa39ac8010a3a 0x1fe23a8c5d10ba6 0x27ca3b9c5d30bae 0xb8c16e82150432)) (q (w 0x1ebe15882e08f57 0x8ea3e4c2f707dd 0x70e0e18227005e 0xb7433e81f5038a) (w 0x46a3ecc24305c6 0x136a0eec23903ba 0x176436e888b0a02 0x10fc05083de8a03))) (q (q (w 0xdc40ef856487bf 0x170430e861f0476 0x76447647f18b76 0x1f62403c5b30c3e) (w 0x6623ecc28d0bce 0x8ec11e802f03be 0x20762d9861f0b8e 0x70e11381c30479)) (q (w 0x86610c82150389 0x2442410c2a105b1 0xe7c19f482588f2 0x150c2c548298736) (w 0x20c62e28404905b 0x180c24983d101f1 0x1a34374855281f3 0x20d62f989688aa7)))) (q (q (q (w 0xb7241cc42f07ad 0x11e4255487d826e 0xf6a448c42f110f 0x1b3445c8893110a) (w 0x1bea451c4ab0d9e 0x10cc44348ab89aa 0x22b60ea8198910f 0x231a1b7c36f00cd)) (q (w 0x4c35b48b788ca 0x18a2462c009001e 0x126a25ec58b097a 0x14fc2c5449b809e) (w 0x236630082aa918f 0x12c2470c4cd1395 0xa9c31648ed873e 0x5fc26d87bc91e7))) (q (q (w 0x150426c48ff82f2 0xb9c1768827106e 0x243e2fc80ee9207 0x20a248cc69304f5) (w 0x17f430848298d0e 0x227249ac2710bfb 0x1504329489d8bda 0x7ac31549398bb2)) (q (w 0xb9c1eb493d83d2 0x7ac317494985d6 0x15a42ce41e983d2 0x1b9c2a841eb8c56) (w 0xffa2a8c52f0cfe 0x136a33fc5ef063e 0x7f44a345338a66 0x17f24a5c1830a72))))))))) (q (q (q (q (q (q (q (q (w 0xe427e426f84de 0x140e28187088bfb 0xe061c0838709f1 0xe1e146828b0f09) (w 0x25462f3828d11e1 0x136201bc0370bf9 0xa344b045fd899a 0x171c30f49558bce)) (q (w 0x14c431449578482 0x180431645358a6a 0xd8426c42a38546 0x255e2f3895686c3) (w 0x18a24acc31f0a0d 0x258e23f84af06fe 0xbba299c52f0a65 0x15740cc49678066))) (q (q (w 0x25d624084aa92db 0x24009800f0d61 0x26261e586d69303 0x26d24c6c5f3049d) (w 0x18b24c8c28d0fa2 0x6044b3499b8542 0x268e23b840092cf 0x137a462c8151189)) (q (w 0x172c20144df8312 0x26c600982f09353 0x26d61ab835b1105 0x153a194c32907d9) (w 0x26ee0e8868d0dd2 0x1422377c6ef0ae9 0x1b2a4dfc5790346 0x21440098009001e)))) (q (q (q (w 0x270e15882da9383 0x100a4e5c2b305b5 0x11c01e49cd8be6 0x17b411480b713ab) (w 0x17cc47b49d9913a 0x279e1e383d691ef 0x23c2444c8890c5d 0x17b44f4c28b018e)) (q (w 0x19fe1e5867e93e7 0x27ee293831f0675 0x1e72500c6050c39 0x17e43624a058902) (w 0x259a506c4811413 0x11e43564a15801e 0xf1c41c4a1988fe 0x2664100827c9073))) (q (q (w 0x1aee0ae86bb0dee 0x86e10d82170389 0x1bde0c281810475 0x26c23b4c7690516) (w 0x22724ccc3190642 0xc1419e49b18796 0x28762fd860c9437 0xce250fc31f0801)) (q (w 0xbd21b2c3650622 0x9c19942f58a76 0x2dc1f64a218676 0x12ac45d83da9447) (w 0x289e36a84aa944b 0x15418283b50669 0x286434e8314860b 0x22cc3144a2988fe))))) (q (q (q (q (w 0xf8c12048b38956 0x25cc4b6823a9457 0x25b62dd85c10c3a 0x12ba516c9491035) (w 0xec18a43818702 0x28c619082f2945f 0x17642a582f91105 0x13e22a5c88b1172)) (q (w 0xe061c0837f06f6 0x277a441c5d5037d 0x241c2fa49df8b56 0x12ac51ac6d11467) (w 0x11d41a2846e946f 0x11d623e878a88df 0x11c3f089090079 0x16c43d085f50a26))) (q (q (w 0x28e606185c10b7e 0x8f251dc6d50e15 0x22744ea4a3d8186 0x28fe183819893ab) (w 0x19d411f8047113a 0x102c3a487db11a2 0x17042df85b10826 0x28e43ed4a41845e)) (q (w 0x982521c5a7078a 0x1a4413687eb0e7e 0x139c323823d0aaa 0xf6c17b801d0136) (w 0x16c43eb879f07ae 0x1a4611785c10b7a 0x1dac522c0bb1249 0x1a4421e843f0fd6)))) (q (q (q (w 0x145c3ed87e10fd2 0x17d451c850f0a26 0x290c06a80d70d7a 0x34c3a485f10fc6) (w 0xfb206bca41120e 0x1f6c4688691860e 0x35c2e985d50fc2 0x16fc2d880d30e92)) (q (w 0x111444740d7845e 0x26143b587eb028a 0x139c4f4853f0aaa 0x1fa412e83070faa) (w 0x144c28b87490fc2 0xfcc2de85b11486 0x143c1e287db0b56 0x27a652085a70bea))) (q (q (w 0x27a4521c5f10fc5 0x19a406c49e9920e 0xf6c00e808f0006 0x36c51c87db07ae) (w 0x17c43f187d70f3e 0x13ec203878a8007 0x17d41fc85a501ae 0x241c4a0812d13d2)) (q (w 0x1f8c1f989851482 0x116c46444078be2 0x19a334c40d0fb6 0x8604380890042) (w 0x17042d880bb11f5 0x66c28b84fa91f7 0xa842f882470fc6 0x1b8c314862f0b52)))))) (q (q (q (q (q (w 0x15ac52149419126 0x25b24a0c7011282 0x25043f48631134a 0x25ea4a0c5bb0b62) (w 0x27a60a4897b882e 0x8f446889410fbe 0x1b5411785c10b62 0x250647d876b0e16)) (q (w 0x15c251cc42d1191 0x136c26c81c905f2 0x27c42ce87e10a7e 0x19a41fb84f50776) (w 0xb0c10285f30fba 0x16a42d586270bfe 0x3b42df87d70f3e 0x189438186dd0e1a))) (q (q (w 0x9b438088930546 0xfc43ed85d51282 0x15a43d085e70c62 0x274c00981028547) (w 0x4d409884910916 0x1e2c0ad824703f6 0xa8c31682a1054a 0xa1447d87011126)) (q (w 0x18c43f38941128e 0x143c2cf41038f42 0x252c0f983bb09f6 0x16a415082470336) (w 0x18c408186290c5e 0x251c38088930dc6 0x17c43f187a10fce 0x66c12341039282)))) (q (q (q (w 0x16a415082a389f6 0x15ac28b86290c5e 0x17c43f181030fd2 0x40e38088930dc6) (w 0xa41b9811700cd 0xa6042808903ae 0x44e20683c50225 0x38c44c801301a1)) (q (w 0x2a408987dd0c86 0x116c228876b0fb6 0x14742d9842d08c6 0x276c17187e903b2) (w 0xac4156840f038a 0x1e843f387d90fa6 0x3464e987e10ba6 0x2bc08bc0510d5d))) (q (q (w 0x27240ecc0e301ce 0x94c3e982250bce 0x1554134861c86e7 0x7d433e8221038a) (w 0x1e843f3828d05c6 0x14944e343f18bc6 0x16ec2e185c709d2 0x754403861d08b6)) (q (w 0x103c0e282e30ac6 0x178c1f882b1055a 0x1f5431a80d1125e 0x3463d087e706e6) (w 0x38c07380ad022d 0xc7c4d94117926e 0xa7c3ee871107e3 0x1c6c11680970fb6))))) (q (q (q (q (w 0x38c07380510d5e 0xa8408b876b0c86 0x118e05f80e8853f 0x7660ec848b80ae) (w 0x1f4a0dfc487037d 0x1fac14f849183b2 0x90a068c78b01a2 0x6dc49942438bce)) (q (w 0x8b412585f10352 0x39c12380510d5e 0x94c3ea81170c86 0x3443058491045e) (w 0xa7e1fa82dc836f 0x1fac1b987d50c6a 0x1e843f380d1036e 0x4cc1ca899481a3))) (q (q (w 0x1f541598131048e 0x1f4c35782530126 0x39c0ec805100b2 0x3440dbc64301c6) (w 0x112c13a889681a3 0xdce36b871083b3 0x1f6c15281d90fba 0x173c2f385ed0fd6)) (q (w 0x5bc3ea85b10b6e 0x56c3c581650ed6 0x28e43ed41d9844a 0x17cc3ee80490e7e) (w 0x18b21cac2750b7e 0x1c4c465889308ee 0x124357892d0fba 0x234405780bf0896)))) (q (q (q (w 0xa942fc83950caa 0x1e843f385d104ea 0x5943b5816f0faa 0x1f4c0ec815b0f16) (w 0xe5625a89048093 0x12fc27284e10679 0x44a1fac61f0c46 0xfd421684bb1186)) (q (w 0x26dc1ca84010fba 0x175435781c304d2 0x2bc05f82bb12c2 0x1cdc04d80df11a2) (w 0x1f9c32a8a070496 0x1f4c0ec82250f42 0x5bc0ad80490fd6 0x1554318861c872b))) (q (q (w 0x145c28987e90fc2 0x8f446885d50bea 0x80448943f58fa6 0x144c12387e90fc2) (w 0x17d40d0850f0a2e 0x2bc05f85d50d5e 0x186a248c7d311a2 0x145c3f485550c62)) (q (w 0x175408085f508a2 0xf435787db0132 0x39402b80510e2a 0xa5c4a382850922) (w 0x121c334810307ea 0x17c42f987e30fba 0x1f9c1ca85bb0b7e 0x5940b787d50f42))))))) (q (q (q (q (q (q (w 0x89409b815b0f16 0x1243f587d303b2 0x3440b787d504a6 0x34601f86ae8093) (w 0xa7a080c5550c35 0x86c3d741038566 0x5964ed8281081e 0x9120ecc4730fb9)) (q (w 0xacc16e42458be2 0x91c11680d0853f 0x1682068c6430496 0xbdc33a43958aae) (w 0x11ce02880e687eb 0x392248c0e30e36 0x1e2a25dc24d007e 0x22c41fc44bf8902))) (q (q (w 0xf2c47b44e58956 0x133429f84d88aaf 0xc1c31987e10c36 0xf9c3f587e905ee) (w 0x12bc21684450746 0x1c2c36e86d50956 0x1f8c20885f50e06 0x17cc2f884810fba)) (q (w 0x189e2d885bb0b7e 0x13641c0818f0aa1 0x1b7437186d509ba 0x17d438187010e16) (w 0x1f843f18411099a 0x23dc18385270fba 0x160c28785d70fae 0x10143ee466985ee)))) (q (q (q (w 0xf9c334871a8cfb 0x110c222843307d6 0x28da219c137085a 0x1c6c19446698bae) (w 0x10443ee88f7080a 0x11f420187dc8653 0x10cc334471388ee 0x143c31387130652)) (q (w 0x58c3b5816b0e5e 0x5643c581370bae 0xe8c51a84ae8867 0xca4219873f8fd2) (w 0x1cbc28786270e26 0x175c0b1876b02d6 0x10ce0ac878b026e 0x92c3f582c70c3d))) (q (q (w 0x1b54255842d088a 0x11f42fa870b0f5f 0x172c1e587dd0822 0x143c31384330b8a) (w 0x5ac39781590f16 0x4dc2eb81630ed6 0x28dc20881d88867 0x179438987eb088a)) (q (w 0x143c2eb85b70b72 0x175c2228a3683b3 0x1fac319873e9187 0x189c19487131186) (w 0x92a194c5d70a1e 0x10cc16783290b96 0x4dc287862703b2 0x1cbc0b1876b0bae))))) (q (q (q (q (w 0x7660ac878b02d6 0x92c16382cf0c3d 0x1fac36a84ab085a 0x4dc2fa88c30e16) (w 0x1eba194c4110bae 0x14743f44433826e 0x158c2ae873f8fc2 0x7142ee87eb0c3a)) (q (w 0xa8416381f9055a 0x1e843f3824b122a 0x172c2db85c50b7e 0x92c16784330e46) (w 0x16fc0b1876b0652 0x10442e585b70b8a 0x1e2c1e587dd08fa 0xc24357432982b2))) (q (q (w 0x92c38d822d07da 0x10ce20887dd11ee 0x177624085f90dc9 0x1c6c19c8045048d) (w 0x1aba06fc3ed01be 0x144c11687e3034e 0xc1c3f0824b048e 0x22323d7c0df0612)) (q (w 0x6842b483990456 0x18a4257824b048e 0xfac44986d50e36 0x17d421687010e16) (w 0x1e843f387af0cd2 0xca421984810bae 0x5643c5813703b2 0x230e0d08246911b)))) (q (q (q (w 0xfac30f871b081e 0x19a2468c7a10fce 0x17dc468842d0f5e 0x10cc2ee87eb111a) (w 0x1dac0ec83290902 0x5643c5813702c6 0xc1c06f46699306 0x189c3f185130fc2)) (q (w 0x1dac09b85b10be2 0x1e2c0b5872f02c6 0x1ebc2fa40df82b2 0x189e25786d1120e) (w 0x260c2eb81370866 0x1c4c33487e90746 0x5ac39785d701be 0xca40ec81590f16))) (q (q (w 0x17e4328871e8cd3 0x1946222827710fe 0xe8c3f4855d0b41 0xd7c08847af8732) (w 0x136c46d82310466 0x14742b7856d09b2 0x15742b187e90fc2 0x16a4300861d0a7e)) (q (w 0x18bc31688250bee 0x1b3433986dd1126 0x1e7c25686d90d9e 0x1fac0e387e50fae) (w 0x283a118c5d70ca2 0x14743f1812d0ad6 0x1f840cd81a70e42 0x158c126862d0fd2)))))) (q (q (q (q (q (w 0x16ec2e385f70aba 0xfac30f85b30e36 0x17943d78231085a 0x71424086510fd6) (w 0xb1c16582b1055a 0x1e843f386690542 0x5643c5832903b2 0x58c3b5816b0e5e)) (q (w 0x4dc2eb82530faa 0x8c602487df0922 0x10cc3f483a30c4d 0x1cbc09b85e50c66) (w 0xb3c06f871302d6 0xdca119c1590f16 0x104421987dd0b72 0x37c11987eb0bba))) (q (q (w 0x7641948231059e 0x58c0ac876b0f16 0x124412985d70faa 0x1b9206fc0490fbe) (w 0x1dac3c5816d0b56 0x1b120ecc16302b2 0x17840b682770b56 0x10f425586cf1172)) (q (w 0x17cc06880e682db 0x45e08b876a81a3 0x1b3c45c81d902da 0x5b621e84170956) (w 0x1e2a0ecc159097d 0x58c0ac876b0bba 0x6dc23a87dc8463 0x5b411881b781a2)))) (q (q (q (w 0x1f6c02487df082e 0x7640db416d81be 0x1842b887e2836f 0xa4408886a100be) (w 0x1f5c3cf87e704da 0x145c18f87e280c3 0x18430f86330fd2 0x22144598421054e)) (q (w 0xe3c2e385b90932 0x17cc202824b0806 0xf141e385f50fba 0x241c32d85ab0786) (w 0x1b4433988b91126 0x25ec36c86cf0d9a 0x1dac3c580a9087e 0x105c2f0816302b2))) (q (q (w 0x45a030c7df036e 0x592088c3a3051e 0x4443f481658c66 0x1fac03080d10fba) (w 0x1f7c3d087e702da 0x18606f87db0092 0x1cbc068c16b125d 0x14c074406180c2)) (q (w 0x6a403981308223 0x51c2f8878b0e5e 0x2543b5824b027a 0xfc35780ad0126) (w 0x39c0718643048e 0x1243ef8061026e 0x13405686ae80c3 0x4f40a0876b0e5e))))) (q (q (q (q (w 0x228c21f8116812b 0x38c321809b012a 0x25620b848101ce 0x1dac054843f1145) (w 0x45e2f0813702c6 0x2520b6c0b90235 0x1e2c2408417022e 0x1f7c03082a10566)) (q (w 0x37c3ed85e10092 0x25648a840480c3 0x18603082530fa9 0x38a06fc05105e5) (w 0x6de05d811782c6 0x236c32382fd13cd 0xd4035806d0d0a 0x152c095812904de))) (q (q (w 0x3ac23088b91116 0x2640e386d90d9e 0x1abc0cc84ab011a 0x1cbc1fd82390e26) (w 0xa8401f82830f16 0x39409b815302c2 0x38c125824d140e 0x179c3f5843d082e)) (q (w 0x1f9c2d885b70b72 0x1e843f287d70f3e 0x1f5405d80490fbe 0x177c03087d3036e) (w 0x89438a40358fc2 0x1f4c05d806b81ca 0xd63ed803500c2 0x1fac136843d1419)))) (q (q (q (w 0x17541128925047a 0x38c0a9878b082e 0x1f6c02487df029e 0x17ac0db87d50176) (w 0xd603087d3006a 0xd4397816101c5 0xd603087d30176 0x39a036c15701c5)) (q (w 0x18ba046c04d02ae 0x2bc35740eb8ad6 0x55e046806d017e 0x2fc0ba805301c9) (w 0x28d44bd41618c86 0x193405f86ae836f 0x261420185b707a6 0x7663d087e708ee))) (q (q (w 0x224c37a887f0fd5 0x25ec45186cd0136 0x93450382a103b2 0x175420b87e70496) (w 0xa0ecc43f044a 0x1b4401c88b9120e 0x25ec36084e50d9e 0x17cc3ee8985078a)) (q (w 0x4742ea8417087e 0x228c20089848007 0x12ec073809b025e 0x764150803f008a) (w 0x105c001824b049a 0xe21f82250baa 0xf6c1e183c50cf9 0x76625d89b70136)))))))) (q (q (q (q (q (q (w 0x38c072805902e9 0x22e40ec86af015e 0x524240897b0d9e 0x1e2c11285d5082e) (w 0x1f7c3b5843f02c2 0x35c2724161857a 0x1f744bd83c50da2 0x1e2c0b085f30902)) (q (w 0x1843e984170006 0x1f7c0a487db087e 0xe01a876b0092 0x51c3c581570e5d) (w 0x5643c540d7827a 0x55e057848101c6 0x1e2c35781590c85 0x1faa0abc48102ae))) (q (q (w 0x586136828d125a 0x5d605f83fb01c9 0x179c3f5897d10fd 0x2bc114823d0b62) (w 0x224c0b081750d5e 0x25ec36786cd1116 0x175406b843f02ae 0x58602880e482af)) (q (w 0xf140bac98d0fb9 0x1b3c15088b907b6 0x175420b897b1146 0x35c0ab81610136) (w 0x10445240d7887e 0x12044c284010f16 0x1f6c0ab80d708ee 0xd43b580030faa)))) (q (q (q (w 0x1243ef80610fa6 0xd604d88f08007 0x23c206bc96d0fe1 0x138c0cc41578186) (w 0x1b7c30941d98066 0x27640b086ae8463 0xc06187a1113a 0x28fa119c0610fa6)) (q (w 0x94072426f8612 0xf3c11f81610d5e 0x30c2f682330b96 0xe03087d30006) (w 0x9631e869f05fd 0x8fc030c0470331 0x7ec2f881a882c3 0x15bc30088da8467))) (q (q (w 0xfdc317862d0706 0x8f2141c6251126 0x133c274428f8bda 0xb3e1008a02854f) (w 0xfa217fc3cb0809 0x2dc357432984de 0x9743a4435f8192 0x27cc3e943738006)) (q (w 0x10ce001874904ae 0x10f422287db0ed6 0x12ac20386d088eb 0x1f8c21685170ad6) (w 0x17cc2f8861f0fba 0x106c43e824b0b76 0x8942f383730faa 0xc3a482570fa6))))) (q (q (q (q (w 0x12b614d84aa8923 0x16cc30e842d0bee 0x1e2c0e2813f03be 0xa8415982b1055a) (w 0x1fa225fc7a10fce 0x12442dd80d7134a 0x255420d84bf0496 0x8942f383730faa)) (q (w 0xc3a482570fa6 0x1c0437182a28923 0x18a42d185a90bea 0x145c2b584070e42) (w 0x17cc2f887dd0fc6 0x20a2151c2250496 0x18b4257856f0c02 0x224c36a862f104a))) (q (q (w 0x14742fa87010e16 0x71c0c987e10ba6 0xab43c581c5027e 0xa8c15082b30562) (w 0x255424886330fd2 0x1f943eb879f0fce 0x106c1b987d50f42 0xc3a482570fa6)) (q (w 0x1c8c09f8a268547 0xa84159887f0f16 0x1cbc10f87e8880f 0x4dc0a5858905b2) (w 0x18342fa84ab094e 0x1c8c44589070daa 0x17442fc871f0e42 0xa8c3f58475080e)))) (q (q (q (w 0x1d241b987d50836 0x87c31c44918006 0x52c16e82d90e5e 0x11d4203849d026e) (w 0x1f5420d82a30fd6 0x12fe001874906e6 0xe742a785130ae9 0x1f6a271c5850742)) (q (w 0x135c0e183df0bda 0xf7e001874909a6 0x20c04d8123021d 0x153c2f5836311e2) (w 0x1cbc27183df0fc2 0x1e843f3821f0436 0x1d2412b87d30836 0x16143f481f10006))) (q (q (w 0x166c1df81728107 0x1fa4109808305b2 0x143c2c2811d020e 0x1b9c2fa82ab04f6) (w 0x1a2c34a86eb0d26 0x1914339865f120e 0x98c36c86d1036a 0x1b14255853f03a2)) (q (w 0x7c42b484bf111e 0x101c248887f0c52 0x1fac2fc85d108ea 0x12743f2879f0546) (w 0x106c12b83730faa 0x1b12041c0030e92 0x17e42e88475028a 0xa3414587eb0ed6)))))) (q (q (q (q (q (w 0x106c3e9808304da 0x1f54001874904ae 0x73c2a8408386e6 0xf9a091c4dd021f) (w 0x9743ea41cf8796 0x9ee00187490427 0xa8e0ae821905b1 0x261424088350f15)) (q (w 0xdce4d4824a86c7 0x9ec12b83630fa5 0x20e00187490106 0x17e42fa89290c19) (w 0x17b43ed84190b9e 0x1fac2a080030e92 0x17ac3f0851d0bce 0x11dc20487dc84f7))) (q (q (w 0x26dc3c584c7090e 0x92c35782a10566 0x5a40ee80c50166 0x9ec216844b0ed6) (w 0x16c404187df0a3a 0x17ac3f085b90b6e 0x1f6c20c85e70fd6 0x31600187490bda)) (q (w 0x92c15082cb03d5 0x224c306853f0776 0x16c438187011116 0x1dac22585cf0b72) (w 0x1fa431b89db02d2 0x1f6c3d087e7018a 0x20c3ef85f90bda 0x16a0f5c5e70fd6)))) (q (q (q (w 0xc7c4fd88f71442 0x143c28987e30776 0x173c2db81eb0bea 0x1f6c20c85eb0fc2) (w 0x18dc4ed81710bda 0xc3a480c50fd2 0x20c3ef87a10fce 0x34c243888282e3)) (q (w 0x112c05081710fba 0x5a40af876b0f16 0x3143f4863713b6 0x20c3ef87a10fce) (w 0x1f6c20c85e70fd6 0x31600187490bda 0x68c3f1851313c1 0x1dac158844b0492))) (q (q (w 0x314136828b04fa 0x1f843ed87eb0832 0x16e42f585ed0bce 0x1d243d087e70b62) (w 0x6bc0ba40c58006 0xac4145876b0142 0x1f9c13e80030e92 0x184438c86bd0f42)) (q (w 0xa343f585d10bf2 0x27c43f040a184da 0x1f8c28b85130fd2 0xb3c12481a303e6) (w 0x1f820b8c0830fbe 0xf428982370c9e 0x16fc2f887e3113a 0x2843ed81710b7a))))) (q (q (q (q (w 0x9b406289e10a1e 0x89414687eb0512 0x1e843f3827d0562 0x28618383e6807b) (w 0x276444e88c30d5d 0x1f9c13e82b10b7e 0xf422587db0f42 0xa2c3b5828d0fd6)) (q (w 0x6be194823e82e3 0x5c412481a106be 0xf4216844b0fb6 0xa2c3b58289018a) (w 0x1f9c13e82b1044a 0xf614687eb0f42 0x1f8428b89fd01dd 0x16fc2f880a10fc6))) (q (q (w 0x5c611285d10496 0x1f8426783071285 0x143c28b851d0fc6 0x5c4216845913c2) (w 0x17e404187df0fce 0x1f8a0b8c7e90fd6 0x1f7428b85f313ba 0x1f6c225810513c2)) (q (w 0xf431b87e902e2 0x9b406280830fbe 0xa343f5828b0ed6 0xc3a482b1044a) (w 0xf63d087e704fa 0xac401e841502e9 0x1f9c13e80030e92 0x34c0df403d8f42)))) (q (q (q (w 0xab42bf41058fba 0x1e2c06986be82e3 0x24c28b80cd01ee 0x17c413587dd0fc6) (w 0xab412785bb0be6 0x23c431b87e90fb6 0x20c3ef822512e6 0x31401e80030e92)) (q (w 0x130c1cc858e82eb 0x18a416c8477040a 0x10b4449896f02d2 0x44c38087090ed6) (w 0x145c2b585f5142e 0x17cc2f887dd0fc6 0x176c31b87e9049e 0x106431a87eb0bf2))) (w 0x1f7c478809b0fb6 0x31400187490106 0x1bf807a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1253416),(2,1843241),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,71939277558301698171330705),(16,515044718053547161499015979150),(18,247610979993596671374374518788),(20,66800826099900788803485832),(26,134153036537877),(27,13208337187768711176199),(30,106115557138472),(35,1098977826827509908),(36,15100747816),(37,262473514794756239832709087236),(46,108505372423467962206814244),(48,73752887527039391375720580),(53,1099003665551925396),(54,87421443276945),(65,794664),(70,87421443252359),(74,135254360244390),(80,1099004217925476562),(82,810733700538114069),(90,7859258829189223260307),(98,134703127896104),(104,12953264273),(107,77380587620360827895775413),(111,7785255666367503343748),(117,1720437186975481918),(118,3547457),(119,14020088513050473963580),(120,99515734925349),(124,1139531116677685405),(128,77380587633871627650638044),(129,77380587561785990764036255),(130,4340722885079112539869892910981140),(135,307042983687519092713074475045),(136,720660062952104069),(137,4280113050045236551700),(139,106113409425556),(140,14430126278),(145,32519794234724528482963367466893020315057903927362),(150,3449191),(157,1049465721200459954),(171,1098995419684708505),(176,9003038028203050565764),(178,9335137997463043195040),(182,66497856775238581711110277),(184,1053948428496019621),(186,9482581323123134996520),(203,98967590576260),(204,125355869642884),(206,114362497957957),(207,1324083581899038726),(212,126455515504774),(213,8191210148874247463057),(215,73752592523251050238804116),(216,9335151503315465552020),(218,14499618255385133416482),(219,287233524764609941183981158429),(223,9482581323123336323112),(225,1099003666021966005),(231,1098999269787607236),(233,130870204740245898366582796),(236,128106326491301),(238,68916889132202541647634580),(244,210013029539887),(251,9445809432165856174240),(255,13208337187768912887846),(265,12885229593),(268,8633945523490613641361),(269,8892384591956164354210),(273,1842004136921817106),(280,13171538282360964087868),(281,135800894382214),(284,103366241058964),(289,77380587377131808972079252),(290,15503605895),(291,1556646),(295,16510337205),(307,516135),(311,117111210213541),(318,8633945525140149616802),(319,8633945525139679756445),(321,37726271150002992385403260855275663401089365278754),(323,9335106447525364908189),(327,959370086871089300),(333,194071990353982),(334,115465624150917801633947742),(335,1153027620096704671),(337,579414276066963901515499298961),(339,9003074085041173471396),(343,8633945526239057166495),(351,4612122915425703477313),(370,80273342496835),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,15436906723),(381,41875671944172818162484905614796710035),(383,135254360367302),(386,112713230590085),(391,8560320698775009263749),(392,1026937276964839556),(394,1468220762757849094),(395,1468229558850871302),(403,1035945575865442438),(415,15053020595190753755202),(417,923326993851793540),(420,932334193106534532),(423,986377388634980484),(425,119860593524899),(431,959366236432547880),(432,881448370657337264750505599044),(434,8560316187477793636484),(439,887303695062114436),(441,135254830145726),(448,7261974179330826700152283356323872),(451,869298644079050780),(456,131957435981998),(458,77380144830940816776732848),(459,140750441799840),(492,12544200349672429617172),(500,120960574849172),(504,15503909011),(506,959382181498789957),(509,103366240837765),(512,14899929286),(519,9335106449725394895010),(527,126941712488478997090025498),(533,76473561146694288360972484),(537,117110941655080),(560,3547423),(561,815239503753052293),(567,1135030266232471708),(569,10738671751),(581,99516540985477),(589,7674638256169192398983),(596,240188780772708476631948460052),(598,36875816589985437895344160),(603,9003042535651170205869),(605,1107983375136882823),(606,520012606275053889263090421656877483671632),(610,131956697014313),(611,563007134334910526),(612,12080840745),(616,131957436039342),(623,107600485893723258083909700),(626,240188780772721991280060792854),(629,1062977070777794724),(632,1720442135448969278),(640,126035128867289459990429732),(641,3088741),(642,117108727029893),(665,13134604256868827963428),(666,25636462686),(679,13429734148748914294828),(681,2515288693821595319438654726225964),(683,14430150791),(690,1080994217999302828),(691,1135039063399170220),(696,274853821881965740856030101538),(702,131957436235950),(703,1053947328648847525),(704,131407076245678),(727,15385134060406556999730),(729,1153060608667254972),(730,77380144839928223009882272),(766,107598678076773038438522948),(771,74357940935341591244529842),(772,16443228341),(784,9002880402216092672153),(786,3383639),(798,14351864145614343290884),(799,869298093987987615),(800,14499438098204019703812),(801,10738671749),(802,14352044302795457003554),(804,3318039),(805,15089733908562725355524),(806,74357940971349493985566868),(807,1044961022799683748),(809,1711436585663037532),(810,74357940971355542574612628),(811,9335097462319832473764),(812,3547433),(813,102762273731957281459183645),(814,3350799),(815,3547409),(817,3350805),(818,14462382474972792766470),(819,3252503),(821,117110136316040),(822,3350807),(824,3350811),(826,959382182505652377),(828,3252519),(829,15503704245),(831,127008492937429),(832,14499618272979467206722),(833,14610298719827390726178),(834,14905446625006743552034),(835,15089914065743839068194),(836,14794766178158820032578),(838,14942340130748496445506),(839,3252537),(840,1099004217455689876),(844,129202415255684),(845,8855121781692070961176),(846,3252551),(848,128658364154028),(850,3318097),(852,126035018123768025208995866),(853,80273342496803),(854,14610298737421724516418),(855,80273342496808),(856,1026900988382969956),(857,954843394345042004),(859,864771401797632064),(861,77379886400857008009109649),(864,240188780772721991280061104160),(866,2535603292888472296343975930331168),(867,1134987379439861884),(868,1080944183911415920),(869,963850593599782998),(874,3514721),(875,135255434125522),(877,126457998491782),(878,3416421),(879,3121509),(880,9445840957362442461344),(881,3383655),(886,1035908187637710950),(887,15053047628335000698926),(888,36876406957862187805950000),(889,309521886043754414385807376404),(891,134153036538019),(892,73753109113174648558026919),(893,15237560107816880586802),(894,684627416702812184),(895,1008886589873487968),(898,56497382744171945496208457852261122116),(899,810728206269186100),(903,657604719426961424),(904,126458267320498),(906,9003038028203050565769),(907,1044962122311188646),(910,15302557813),(918,1080990366486618164),(922,1080989266974941236),(923,1107991074134466718),(927,131956697014312),(936,16913301621),(948,1098984424098521116),(953,15302295669),(969,711649014467035166),(981,77379886400860856299815057),(996,9003002017000365129797),(1004,633901773306308479369782509728),(1027,5192923329947815094563755007525026),(1038,77380587606841232383770805),(1040,869298093987987519),(1042,210013231210558),(1046,111225344864159682825683021),(1048,138005219827910),(1050,118210453479583),(1052,102762974748767778006278212),(1084,1008923977160794176),(1085,123159665344601),(1087,210015110283326),(1088,12617996333166656921622),(1090,210013029818430),(1091,12986944727089064181789),(1092,197369719930942),(1093,3416445),(1095,2535603292888878138225496202870816),(1096,12986944727089064615968),(1097,3383679),(1098,37783433390980386836168764),(1099,37783211921961260960677919),(1100,15101255887),(1101,135802303979653),(1102,117112082702469),(1103,8744567407048492089396),(1104,9445872512251077689564),(1105,2352999702804366491168060356165652),(1106,106113543643272),(1107,13208364209916567396422),(1108,3137913),(1109,1022575348967357926247345201202),(1110,125356205187204),(1111,869283249036984350),(1112,2892119),(1113,36876296218843253006073888),(1114,3468379745758919294996),(1115,1139544860439232717),(1116,3416405),(1117,2892117),(1118,106389641527148872540094481),(1119,210015110414430),(1120,1108009217821393055),(1122,981897982156210240),(1123,13577871053491706593360),(1124,990909030104211609),(1125,14899929223),(1126,7121168378863580069916),(1127,689132662241525788),(1129,9445872508951536042172),(1130,139104663273524),(1131,8855126288044705611828),(1132,11732683208822041722910),(1133,2150158270771006118241827568320546),(1134,1098981675319402643),(1135,1098995419684708499),(1136,13208377720715449507910),(1137,968383332164452484),(1138,9445872513898734166197),(1139,135256373649606),(1140,1098999269787607188),(1141,9445872513898734067869),(1142,106389641527147773028835360),(1143,716158662683558024),(1144,134153036538004),(1145,1720442134173540383),(1146,9445872508949925167261),(1147,14430126215),(1148,1080989265095893016),(1150,9297843613625530097688),(1151,13135108664975164244003),(1152,135254360244403),(1153,107603696131599640461901891),(1155,3449209),(1156,1031423832416747653),(1157,123709756727431),(1158,123709488152735),(1159,1711436585461653564),(1160,210013029883966),(1162,1728678),(1163,9335052421375286984858),(1164,117268165960611931365933084),(1165,9445872513899808129203),(1166,187474518016088),(1167,869294244422164616),(1168,14429864102),(1169,1761443),(1170,139100368904340),(1171,9445872482559699689625),(1173,87971199090833),(1176,1711436585663037500),(1177,869298093920936096),(1178,14020088509750529450013),(1179,87971467567237),(1180,1711436585461653596),(1181,1008928926440472731),(1182,210014908588079),(1183,12618009843965539008582),(1185,5111771407403575510474127448834244),(1186,123708011389076),(1187,9335106447525834768546),(1188,12544308438262711230531),(1190,139100368904339),(1191,210023566794846),(1192,139101174407316),(1193,139100368904325),(1194,139101174407332),(1195,77380587498732848476881044),(1196,9076870068535266394327),(1197,1153027620096827559),(1198,117658348167263),(1199,114852565098911131373248581),(1200,134153036538020),(1201,115465402830517464468152352),(1202,1099004215777730733),(1203,108312969494662),(1204,135252883710111),(1205,1098984424098472084),(1207,3481969),(1208,3023201),(1209,1098981675319574661),(1210,12986944727638819995679),(1211,864776896871931929),(1212,841834289141892124979079913492),(1213,12986944728738130296861),(1215,29319845722928921512034336),(1216,8634103167071704154212),(1219,9224480056518695886995),(1220,135255434125525),(1221,9335151496718194024596),(1222,14429962421),(1223,20771662175342365051649850821272920093),(1224,869298644079460476),(1225,135254830145749),(1227,228706204057688),(1228,70730204196258027511496836),(1229,210019539697758),(1230,5213094309532466471032427897823368),(1231,12953370783),(1232,1720442135448969310),(1233,14430027871),(1234,77380587633871627650638012),(1235,12953444518),(1236,135254830145715),(1237,468426044132204566),(1238,105565935476894),(1239,1108009218089869510),(1240,118211795656837),(1241,14430027923),(1242,7708157486397560741648699153326157),(1243,135253286338695),(1244,16510263462),(1245,2271899778577775274351287710793789),(1246,9076870068535266418854),(1247,9076883579334148505775),(1248,981902380337037398),(1249,1153027620096835759),(1250,1035945576267300947),(1252,9002826357370088792197),(1253,1153027620096835743),(1254,14899929298),(1255,13577312604388730921008),(1256,13208422760010325221446),(1258,73752334255323219422888084),(1259,1130537659506532500),(1260,959382181498863763),(1263,37783211976007207013212220),(1264,563007134200692796),(1265,8781690634858913120422),(1266,4612154440623094988829),(1268,12986944728738130567197),(1269,968391031027835033),(1270,210564262199384),(1271,9445800442560800989344),(1273,117110941851805),(1274,579425156510034405671237361826),(1275,75564874335441879278280861),(1276,1067447680156934276),(1279,1153027620096704575),(1280,9445872510601272983739),(1282,1134993975838253151),(1283,16510263471),(1284,309520072249205632218914324512),(1285,9335183033458511675554),(1286,309520072249196622818757050399),(1287,13208364209916567396390),(1288,127006345150639),(1289,226507180802136),(1290,70730204155725630730969234),(1291,4612154440623094734868),(1292,14610298741271156064322),(1293,1044949476517675141),(1294,14020088509751603462235),(1295,15503966423),(1297,9002970490152766840979),(1298,2352999702804366491168061698342932),(1300,262472608284894998395076755462),(1301,604181540181999570305777287332),(1302,12544740797021346791491),(1303,1468220762757849127),(1304,7933050320628762165380),(1305,231454983127128),(1307,35062686128492424729395232),(1309,3088737),(1310,9002970478057132277913),(1314,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2653949,get4 s2653949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2653949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac05988cb0d5d 0x121c28087dd0896 0x17d4263870308ee 0x64c3f0851d0a82) (w 0xac415981c50f16 0x6240ba81bf0542 0x8944b088f112e6 0x1fac3f485db0832)) (q (w 0x1e843f386350c6e 0x20c3ef80030e92 0x2ce3ed803d018a 0x100c0d4848905f5) (w 0x2c2f989b3049a 0x1f9c305844b020a 0x20c3ef80030e92 0x12d4201810482eb))) (q (q (w 0x1fac2d980d7085a 0x1dac066809702ea 0xb8c0c981df02d2 0xab42bf81c50f16) (w 0x1e843f382b10566 0x8944b989610166 0xf406288f10136 0x175400187490832)) (q (w 0x41604187df0fb6 0x2c12381f30351 0xb6c2f88169019a 0x25cc082824f05ba) (w 0x1f7c001822511e2 0x2cc01e80c50106 0xb8c0b889608017 0xf406287e705ba)))) (q (q (q (w 0x33622d85b28167 0x14743f483bb0b41 0x26dc1ff41058a1e 0x121c3ee85f30796) (w 0x155c3ee417188ee 0x4140b884c7082a 0x77c3f080cd0fd6 0xab41af81c50326)) (q (w 0x8944b088f10562 0x1e843f382a10596 0xf406280030e92 0x2cc0af878b0016) (w 0x91a066c0830fbe 0x3fc13581c512b6 0x16fc0cc80a1089e 0x25cc0ea80b70b76))) (q (q (w 0x8944b088f1049e 0x2c06287a10fce 0x1f7c059815f02d2 0xf406682db0106) (w 0x91c02181348167 0x121c3c5815f019b 0x18ac31482a108ee 0x15ac2fa87011126)) (q (w 0x1f743f184150a2e 0x18dc3f485f30be2 0x18d43f585d10bf2 0x1f7c05988f106be) (w 0x31400187490106 0x4a207fc00b007a 0x140430780dd021a 0x1504230888b098e))))) (q (q (q (q (w 0x1f84392871f0a3a 0x4e40b8819310fe 0xacc156878b038a 0x3fc12782a10562) (w 0x2584478818906be 0x1744219876b044a 0x18dc3f587e90bf2 0xf400580b30c6a)) (q (w 0x1d243d087e7018a 0x2e04187df0006 0x17e422582771129 0x95c3a4403d8bc2) (w 0x2e00587d30006 0x84a041c29512c9 0xe00187490016 0x2e266851109b5))) (q (q (w 0x147448185030be9 0xc41f540b3904e 0x176c4a440c587ce 0x50445e40dd887a) (w 0x416183882681ff 0x2562086c31b0a0d 0x2417241298bde 0x116c40d41398026)) (q (w 0x5a62e885d5106e 0x105c0b8c43f1459 0x5bc0b188230ee2 0x17bc36b41759036) (w 0x7ae04d88b4837f 0x188a0f9c1bf1055 0x1012109c5e508ce 0xfb211bc403071e)))) (q (q (q (w 0x1f5a13bc3eb06d6 0x4dc095427b800a 0xa561c984d08257 0x139a167c55509d1) (w 0xba449f42fb860e 0x185c11e431b85d6 0x30c33a83e90b96 0xd7e2f486908653)) (q (w 0xd8e1e585e5116d 0xf7e2f280bd1315 0x4dc25544078796 0x40223ac42d0867) (w 0x27bc2d941018bc6 0x12d624788ca8923 0x12fe1d883030669 0x130e061830707d1))) (q (q (w 0x135e44c890b001d 0x4e213ac27513c1 0x15545004139801e 0x4e6417813889c7) (w 0x14419084bf09ad 0x135e1e7835e897f 0x4e2281c5e31349 0x2382244c489091a)) (q (w 0x2c4172448d8a22 0x7560ea86568a97 0x152a2a8c0bb01c5 0xe342cc454b8182) (w 0xe2c19a438d8b42 0x161602883488aeb 0x206a2c4c47d0955 0xc1c0e7417182e2)))))) (q (q (q (q (q (w 0x26cc2c28338839f 0x20bc3d689990272 0x16f60df87108b0b 0xf4447b82e5045a) (w 0x4bc24c45858b0a 0xd141a0824b01ce 0x8b41e985f30806 0xce41d8832105ca)) (q (w 0x16f2097c585067a 0x144172822d07a6 0xf44201412f825e 0xec409c84890b0b) (w 0x11dc2c245bd8be6 0x10fc1b484a90272 0xbc3b8881b09d6 0x4dc04d80b90182))) (q (q (w 0x16f441180e701ca 0xcf419c83990712 0x17cc173812f00ae 0x12a62e484e6825f) (w 0x1f5a2dec2550fad 0x8b412645dd84b6 0x183e1d3833c8bc3 0xfa4273837108e1)) (q (w 0x30c2e483cd12a2 0x17ac11286210cea 0xfdc36188b902e2 0x17ac310847b0ee2) (w 0x207c17582e9044a 0x1fba0b8c823025e 0x10440b883718b7a 0x1774402812f103e)))) (q (q (q (w 0x14024412f9046 0x2c426b4049825e 0xfa430c84a8825f 0x894061823d0cea) (w 0x175c41b881b0fde 0x1242e785d10baa 0x39419680948093 0xf7427e809b0336)) (q (w 0x1c0c38088b90dc6 0x9ec41184170bea 0xb9c17582e90baa 0x20ac2f9850f05da) (w 0x30417241718a4a 0xf2c09783ed11ee 0x5c602481711036 0x19d407280510db5))) (q (q (w 0x1eb412a87ef0186 0xcb602485250fae 0x38c0ba825b1009 0x1c0c45c83dd0136) (w 0x175420684d78bea 0xbac3eb832d1036 0x207c024850f05ce 0x17ac1b8404982e2)) (q (w 0x94c40240498092 0x5d60ba87ef02e3 0x17d4196c51f0fad 0x11ec1fb86250e02) (w 0x10442e982eb05d2 0x16f6024882706e3 0x152c1f685b90e21 0x173e1e588f7037e))))) (q (q (q (q (w 0x16f440f84171036 0x16f42e7881e8c33 0x7ce28981f28b9f 0x1dc4492817501c5) (w 0x37421f809b106e 0x7cc48e8a2d07ba 0x206c2e982e705d6 0x188c143877082eb)) (q (w 0x10b421f88370a7e 0x1b7451680dd09b2 0xb9c41787ad1172 0x174c4cb881b05da) (w 0x245412581f9065a 0x5d42e285b70b96 0x18642e780dd8be6 0x12441385bd103e))) (q (q (w 0x5d619688268093 0x1240f9c27b1045 0x5c60b781708093 0x103c248427b81ce) (w 0x1eb40b786350dc2 0x17941f34287905e 0x17b411f42ed88b6 0x225c41b432d8186)) (q (w 0x6c440f842d02d2 0x16fc2f982a51192 0x56c40286550f22 0x8f413680e302de) (w 0x20bc3d680c30bda 0xcac4d9415b844a 0x17cc25d80e512ce 0x6640b789ac82d3)))) (q (q (q (w 0x259c25f84b508e6 0x20bc0198169015e 0x8942f9824f0092 0x5bc39b823a8363) (w 0x23dc25a84730b6e 0x39222dc5f3044a 0x392013c0270062 0x26cc05784918656)) (q (w 0x6c422d802705ca 0x56c40d840d103e 0x12444d941b18092 0x116e024802705ca) (w 0xaec25c82650b65 0x20dc195828701ce 0x2b440d8771007a 0xdac1b6845b0a96))) (q (q (w 0xa840fc84770912 0x92c12684031182 0xb9411683d31366 0x9c2f981b10fde) (w 0x9ec3f740278092 0xfc0208094807b 0x9c01e80418be6 0x5c423940278362)) (q (w 0x152c0b880e2807b 0x207c206881b007a 0x9e0d887ef004e 0x23dc195854b01c9) (w 0x206c2f983cb080a 0x208c2088417103e 0x1262013c049004e 0x56c411403d868a))))))) (q (q (q (q (q (q (w 0x19542f9881f06e2 0x94c3f780c30bda 0x2b641787ad100a 0x11dc0adc5f31325) (w 0x147c1b88a37103e 0x4dc3eb85d9004e 0x208c0b18771088a 0x152a056c0ad02de)) (q (w 0x2b407180e700a2 0x2542056c049020a 0x114c09c41058186 0x10141f58277071e) (w 0x17942f983cb0806 0x40a09cc0ad106e 0x208c3c8816f0c6a 0xba41fb893f090e))) (q (q (w 0x9c175882f0f5a 0x4e4190854a8207 0x207c2f983cb080a 0x17d438086250206) (w 0x4143f785d7004e 0x2b441b85dd100a 0x1241838174815b 0x172c0b440ad815a)) (q (w 0x24fc04d881f037e 0x1c0445c862507ba 0xb9c17582e90e06 0x206c2ea80270092) (w 0x27d41274103815a 0x20cc3f788050af2 0x17d4290825504b6 0x9c41787ad0206)))) (q (q (q (w 0x17c4056881b0baa 0x39423d81ea8207 0xba418f832b103e 0x2b440d804905ce) (w 0x133c2f881030a0e 0x12400288228093 0x2584503827c8093 0x96c3f788050bd6)) (q (w 0x17c4417804904aa 0x135a024c7d70f5a 0x9c17382eb0a36 0x40e056881b0baa) (w 0x126024882b0fae 0x1f5c08185251055 0x9c06e40498092 0x9e0248827015a))) (q (q (w 0x209c0138371103d 0x1c5407240278092 0x9e01381f28093 0x1aca056c0550669) (w 0x92206ec0af017e 0xf8c18841038be2 0x17bc4c441398062 0x10f42fc888e82d3)) (q (w 0xcc0cb41718bb6 0x6c614c876e82eb 0x13e427e81ef033d 0x7e1d5801e83d7) (w 0x7ce21e85f91165 0x7e614986330b65 0x2400780130df9 0xec400742498ebe))))) (q (q (q (q (w 0x17a40e74277874e 0x9ee28d879e839f 0x1e7a143c0bf1211 0x1b7c30642bb800a) (w 0xb963de854111fe 0xab413e84b70389 0x1114172824f140e 0x1f140bb86210ece)) (q (w 0xba62fc85d1044a 0x1ec43b3841704e9 0x5dc32a80c30176 0x9d617487a70f8a) (w 0x10f422288cf0ca9 0x1f140bb82e904ea 0x10f41724275845e 0xb962f685eb0f62))) (q (q (w 0x11ec2fa88a91341 0x17c43da87c10822 0x174417282750be6 0xfd426e42758bf2) (w 0xb961e287bd0f62 0x1c0c36e85af0a52 0x17cc3da84110bea 0x5fc0bc817d0b7e)) (q (w 0x9d43e585f90ba2 0x30c4ea42e98a1e 0x5dc1e287b10bda 0x1c0c2d783c3044a) (w 0x5fc2fc850f0bea 0x1ed2175c17d0ba2 0x13f418982eb080a 0x1c0437182e902f6)))) (q (q (q (w 0x17d438185af0786 0x17440bf85f90a1e 0xb943da42e982fa 0xba43e0813b0a46) (w 0x1c0c36e85af0786 0x5fc0bc817d0bea 0x1f2c2fc85d1044a 0x1220bec50f04ea)) (q (w 0x1ec429485ed0186 0x9d43e5817d082e 0x1ee2024c50f044a 0x126024817d8576) (w 0x1d1413ac25f0f3d 0x96c3cf40498092 0xa8424088848577 0x1ed441a898d0f0e))) (q (q (w 0x1d9c21f811307b6 0x1e9c4a886210136 0x1c0445c88930576 0x175420b85f50e06) (w 0x1f3c2f3850f044a 0x1e9a15dc7450092 0x1ec408282e584b6 0x1e7c02487cf0576)) (q (w 0x5f43cf825f0e8a 0x1ae2d8806a8093 0x5f605780bf0d55 0x27943d8869100d5) (w 0x254414587cf0ece 0x9b42f987b50b7e 0x9ec11285b1047a 0xb94035c5f10f82)))))) (q (q (q (q (q (w 0x9d63cf82750e8a 0x9ee12382b105c9 0x26f213ac275140d 0x97c3a242bb8346) (w 0x9ee13d879e85cb 0x9ec0d0817d05c9 0x5f213ac79f04ea 0x9f4478824d034e)) (q (w 0x97c12d87450f4e 0x1f043de85f10bd6 0x1f140bb851b0a3e 0x5de13a879f044a) (w 0x10fc089c5d50225 0x26c06187670f62 0x17cc03586210f6a 0x1d140bb82250b62))) (q (q (w 0x1e9c00287b904be 0x228a035c79f04b6 0x1d9c2ea843f027a 0x414310809b0f62) (w 0x131c3e785e712a2 0xa8415987870902 0x1ee43d3806b049e 0x97c002825b0e8a)) (q (w 0x1ae0bb879f044a 0xc4c18f81ff0f81 0xcec17b805d02f6 0x174c0bf8179067a) (w 0x1d1433587b080bb 0xef43dc841b082e 0x1760bb804900ba 0x1e7c02e805905c9)))) (q (q (q (w 0xf2c47b805a80bb 0x1d1420c87b11362 0x5de1f881a880b7 0x15c028824d0d56) (w 0x17cc13a822500b6 0x2fc4db836480b7 0x894072817d0186 0x16c17285f30092)) (q (w 0x1763cf87bd00ba 0xc1c05084b30679 0x1ee43d883cb1326 0x17cc024841b0832) (w 0x1ee2050c05d0bd6 0x30c25f87b1082e 0x2843a280e502fa 0x1ec2050c05d0f8a))) (q (q (w 0x26cc20c832b1446 0x164355874507a6 0x28402d804f00aa 0x2202ac05d0bd6) (w 0x12ec35580570c1e 0x116433a85bf079e 0x11c0d7826f089e 0x1ec42f680c3065a)) (q (w 0x104420687450f72 0x1f1402a87b5082a 0x1260358049044a 0x195a02ac04101cd) (w 0xf2c1af405b8326 0x1ae267895880bb 0x13ea050c1471179 0x2fc11c412d825a))))) (q (q (q (q (w 0x5ee44484fa82f3 0x5f62fc847b0c51 0x1e7a0bfc3cf13b1 0x4fc2c441af84aa) (w 0x9d605e80e283ff 0x9ee1ba81e50ac9 0x129a172c43b11d9 0x5ac17042e988f6)) (q (w 0xaee2f882ba85d7 0x1e8a195c29311e9 0x1d3a024c049035e 0xdac09c4027804e) (w 0x37606180dc8273 0x20a0d7c6330655 0x178c27140838bd6 0xdae2f982fe8657))) (q (q (w 0x2520bfc01102fd 0x14bc2a940958be6 0xdd62e8891c86e3 0x35a1c7c5a713bd) (w 0x179c40e40d78b62 0x2ce3a880b2877b 0x26d2194c5ed0651 0x96c00143f18bb6)) (q (w 0xfc622383f087eb 0x116628d851f10c5 0x116e217843b067d 0x23aa244c0131429) (w 0x119c063829913ae 0x9ec08d44918bca 0x96024802484f7 0x8762ae821d0b41)))) (q (q (q (w 0x1d62259c6a50dd1 0x260225ac25f020a 0xa5c2d944b790ce 0x28ec25842978aba) (w 0x10d41eb44b98bea 0x1243258025067e 0x111c4af83d6804b 0x2aa223c88b1172)) (q (w 0x12ee024863d0cc2 0x38a088c0bf0221 0x18419644bf815e 0xfe2030c0c30bda) (w 0x188c31c43f98b5a 0x8c6118800a89af 0x138e39581470ec9 0x138c09e81410e51))) (q (q (w 0x24009870e89c7 0x22022a5c73d001e 0x10f420584a71162 0x163c0e583708aa7) (w 0x151446d41cb8b16 0x12426e84db06ba 0x17bc18f89ae86e3 0x17fc24186288b13)) (q (w 0x16f635383168b5f 0x236a2e7c0050005 0x17760248483090a 0xd6625783590955) (w 0x19022b8c0490ae1 0x124325460f8092 0x189e02486848c33 0x1a0a315c0490d0d)))))))) (q (q (q (q (q (q (q (w 0x124322463d8092 0x6d602481b48c83 0xa0a322c04911b5 0xc1c17640498092) (w 0x8341d242838796 0x83634086450d6a 0x5ea035c52500d5 0x5ee266856b0a22)) (q (w 0x4c004800f0dfd 0x169c51942ed90ba 0x15542d045118da2 0x188c3b146478776) (w 0x11b2325c42d087a 0x194630e85b30c06 0xa330c5c71235 0x16fc12544c98992))) (q (q (w 0xdf42c546698b96 0x1c04449856d0c52 0x1992335c70912de 0x23c25d460f8c1e) (w 0xc2406083e88ccb 0x17b406483ee8ce7 0x1a0e002885c8cfb 0x4a2342c2550fcd)) (q (w 0x14e420689c10276 0x14ec1a8834d068e 0x1f9a09dc5b90b6e 0xeec2cb45b98a3e) (w 0x1872343c5370a72 0x1a2e29b853d0bc6 0x10b421e85b310e9 0x149417d46918a6e)))) (q (q (q (w 0xbee29d85370bd2 0x14dc29e85e50c39 0xbee17d88668d27 0x17b412f81570ebd) (w 0x1a9606180e28d3f 0x76428480450a0d 0x172c11483ed12ce 0x6ec11c823d0b82)) (q (w 0x7662f6853b0a72 0x8a60d389b70a19 0x2dc34c82250be2 0x14ec29c81d90192) (w 0x76634287ff058a 0x8a629d85390451 0x8f42e680970d31 0x8e629d853d12e6))) (q (q (w 0x11dc24384031381 0x131c1a8834d068e 0x16e415987990276 0x17ac2f384b710ea) (w 0xd1c11482390b6e 0xb141508351069a 0x76442186850ffe 0x1ab434e83168277)) (q (w 0x4ee2f8813a83b3 0x26c05d8a170f01 0x1ffc112813a8453 0xfec231413b8d0a) (w 0x14f42f3861c8473 0x146c3f343fb8a6e 0x30c114884288c7 0x21d407184630453))))) (q (q (q (q (w 0xb2c16282cd07f6 0x1a6209dc13b10da 0x4ec4e084bf00aa 0xd441a683470472) (w 0x21d209dc2c50596 0x1a143ff42398d26 0x12e209dc13b058b 0x97c12442cb8746)) (q (w 0x12de12f87e6859b 0xd341a8813b0492 0x17a4273413b868e 0x143629d8537060e) (w 0x16e60a3843f0971 0xd3417684170f02 0x210c2ea8351068e 0x1a440a584b88d27))) (q (q (w 0x1a4c48f828b0492 0xbb442184170baa 0xe64343850d065e 0x139c274859702ea) (w 0x14ec29b85390376 0xd441a6821f0a96 0x9543ff4249868e 0x1ffc146861c865f)) (q (w 0x14f42e885d710ea 0x14a4124454b8a6e 0x1a94421424988c6 0x165e20d84170ebe) (w 0x210c21e803507b1 0x17d438188b9060e 0x174417b81750b2e 0xbb443a84e709d2)))) (q (q (q (w 0x18cc2ca82d305ae 0x14dc0dd82490c6e 0xd1c1a8834d0a76 0x17ac197403588c6) (w 0x135a01ac7e7006a 0x1a7c112862108da 0x97c3ff875f0bd6 0x14f4169800504aa)) (q (w 0x1f9c29b8351068e 0x1e62124c867006a 0x9b424082dd02ba 0x15ac2fc89e10c52) (w 0x1c04449843d05a7 0x210c2ea84170bea 0xa4c236861a88c7 0x118c43a868b0bc6))) (q (q (w 0xd441a3853d093a 0x4ec28c86830a6e 0x21cc0e081bb0442 0x9243f38867006a) (w 0x1a2c146832e88c7 0x127c16945958fce 0x25bc314858f0946 0x146438087091126)) (q (w 0x1f9a169c5f90ad6 0x26344e044a3800a 0x17d412a84110ffe 0x21d425182ed05a6) (w 0x118c2f4854b0b2a 0xd441a68347040a 0x7040dd82210276 0x219c01a88730a32)))))) (q (q (q (q (q (w 0x191201ac2490fce 0x12640ad42218a92 0x12741a8834d02b2 0x38a124c4171086) (w 0x15c02886990162 0x105c421824901ce 0x91c02081a88493 0x8e2020c4f30382)) (q (w 0x25ec2558843088a 0xb443cc87810902 0x229409b816305ae 0x1b5409d804101ce) (w 0x174c12485f50e16 0xb343f380350a2a 0xd341a889c10fce 0x1063f38683068e))) (q (q (w 0x255411f822910e9 0x22740304239844a 0x226c16889c88493 0x16c40dd82390332) (w 0xd1c12782cd044a 0x134c09d8351069a 0x1043f380350a2a 0x17cc2e64035858a)) (q (w 0x89429d853d0796 0x18642de40418bda 0x7044c883fa8377 0x5d427341c190ea) (w 0x4ec33d417589d2 0x1a143ff803510da 0x179c2368622806b 0x14f443a81c10c6a)))) (q (q (q (w 0x4ee29b8351068e 0xd40e0c3f51029 0x8e605880e4806b 0x24e018809305e1) (w 0x100a166c22500c1 0x19c04242d1922a 0x7340e884da80cf 0x144c2868866839b)) (q (w 0xb5e02c833a85a7 0xbb621e840b0955 0x191219dc4450f01 0x1e621a3c5450a86) (w 0x12dc3af434d8902 0xa2c19d89e086a3 0x8b405a433b84da 0x179447440b5879e))) (q (q (w 0x118e4e884f087f7 0xd42223c3c5088d 0x173c42e42298452 0x414310813a8947) (w 0xd4430585e7051a 0xcec410413b844a 0x12de2518035098e 0x15ac4d085a909f5)) (q (w 0x1b544bd884289e3 0x58c38585ed0f02 0x12dc2fa88f1026e 0x21d42e882290676) (w 0x11ec20883510276 0x8a616281c10946 0xcee0f681f109f5 0x1ffa1a8c0c101c9))))) (q (q (q (q (w 0x21443f38255131a 0x131a25bc2a10452 0x4ec4218875082e 0x8a442884a30082) (w 0x10616284b70382 0xd3209dc16304e9 0x8a442884a3106a 0x56416c40418082)) (q (w 0xcbc02081c08453 0xe0c01240418fce 0x5f4047801d0072 0x224c1eb83db127e) (w 0x1b3445c84470c4a 0x11ec25385530d9e 0x18cc43a85f9087a 0x21cc2cd85990732))) (q (q (w 0x14b429c85210a3e 0x143c01a882f0a6e 0x128c20b85d50082 0x205442887e7078a) (w 0x4a4436402587ea 0x143c29d85390a36 0x9601287e70082 0xb4c436851f05f5)) (q (w 0x10428780251086 0xe0c2c740258fce 0x7ec0d4403586f6 0xd841eb40418086) (w 0xa340d8412985f2 0x7062f889688363 0x9d643888190f3a 0xb1614686350779)))) (q (q (q (w 0x18a2169c25f0005 0x1e5a17cc6230bee 0xa3431f82e30c6a 0xcbe2fb89a085f7) (w 0x21aa1a6c99f0f39 0x111c19f436192a2 0x111e24184850bf2 0x12160d380af0dfd)) (q (w 0x1212251c0510d8d 0x23c42f8824d12e6 0xa2c0ee4485844a 0xb8a25bc0bb03bb) (w 0x1dba286c28d0c6a 0x1fb428ac819148a 0xa741c181d88a5b 0x18cc0ef876105f2))) (q (q (w 0x25544a983bd0332 0xe1c2f384d3004e 0x10b43a587630e82 0x10fc21e842f0072) (w 0x12de0b184b68a6f 0x14e61c383bd0f0a 0x1ca229dc2250c41 0x92a29ec16302d6)) (q (w 0x12431182a10b76 0x217c0e381df0e02 0x25cc31981990bea 0x179c1468955077a) (w 0x10dc224844b10c2 0x175421684b70ef2 0x216c013840d078a 0x10de11282d30eae))))))) (q (q (q (q (q (q (w 0x217a224c4d30226 0xa3446988e5065e 0x13c413380ea865f 0xcbc319885f04cf) (w 0x17d438086e31126 0x2184146848510b2 0x10342ea842d0896 0x8942f586210ef2)) (q (w 0x112442b8113065f 0xb4c3fb8757101a 0x121628a874c8893 0x7640ef838305f1) (w 0x1e0c4b9829d0332 0x18cc2f38955044a 0x14dc25b85390f0a 0x134c0138485070e))) (q (q (w 0x10f421d842f085a 0x77e01c8535087e 0xe0c06a861908b5 0xa84159862f0f1a) (w 0xd40ec40d58072 0x8143198801053a 0x58c06a82d905ba 0x1fb4401876d0526)) (q (w 0xbf401c81df0992 0x25bc1ee83f70a6a 0x22e431286e31126 0x26ac38187010e12) (w 0x10341e285d50bea 0x10ec21782d3004e 0xfd4224843f087a 0x282a01ac113000a)))) (q (q (q (w 0x1a6c2c840d5804a 0xce4199804f0732 0x69c28541df8ec2 0x155427081de853b) (w 0x1bf406a864b0a7e 0x20c4a6895312aa 0x1d643b187410bd6 0x10f421f83870e8e)) (q (w 0xbe625b877a83bf 0x162c1c1856b03b1 0xc4c02883370732 0x18cc29f84e10f06) (w 0x5406a88e50c46 0x25544b980af0326 0x1da41128a4512a2 0x14ec3c240158bce))) (q (q (w 0x77c17c80150bd6 0x14d417b83130072 0x224c4b783dd07ee 0x1c0438488b90c4a) (w 0x17542fa89ab0e06 0xb4c013840d078a 0xe1c21d842f085a 0xb4c242843d087e)) (q (w 0x112421f843d006a 0xb7200ac00507ea 0x92a0ecc61f129e 0x77e2dd85f71336) (w 0xab415881830389 0xf76012824b049a 0x1fec4e781ad09e1 0x14fc2b183dd0be2))))) (q (q (q (q (w 0x6b62f181df0c46 0x158c0e28933134d 0x171c0c2822b0c46 0x7643198801035a) (w 0x1c24371889312de 0xa4c0b185f50e02 0x200c3fc876d0bc6 0x10fc00a84c90fda)) (q (w 0x10342ea842d087a 0xd400283f50892 0x137a00ac113004a 0xd62d989570a7e) (w 0x1e1425b85eb11e1 0xe0c2c541ad870e 0xcbc21b438786f6 0x141fa8757101a))) (q (q (w 0x5bc286432f85a6 0xa8430488f0885f 0x21844f084c704da 0x141fa880d12a2) (w 0x8bc00a809b065e 0x1804479432f881a 0xe0c2ff833e886f 0x1fda19fc62f0c5a)) (q (w 0xcbe197800504aa 0x25ec053813d0c1d 0x1fb2053c08f004e 0x25443a54449890a) (w 0xdec09084ae890b 0x98c31644df867e 0x137c22d450d8c02 0x116a26fc5350876)))) (q (q (q (w 0x18a406c83830cda 0x14d40138601086e 0x7a404045158072 0x1a5c33b82ab02a2) (w 0x36425786490cce 0x137c19f837b070a 0xe429a802708b6 0x1cc2040c5150876)) (q (w 0x546242892b12a2 0x6b640181ad0ec5 0xcfe0f481ef0365 0x1be037812b02a1) (w 0x82418b84f70365 0x18bc19f862700de 0x14f40a8406f8a6a 0x82403f412b890a))) (q (q (w 0xaa409081250c4e 0x1a3434086a300de 0x1be01c8535004e 0x1bc0a0837b095d) (w 0x3cc06c81ad0256 0x20432e86710cda 0x10ec21e84490a2a 0x6c1eb8839085a)) (q (w 0x12ec00b801d0032 0x54053809b011e 0xfdc01c83f504aa 0x22e431288930daa) (w 0x1c2c32c84610cbe 0x26ac38687030e02 0xf142ea832f0bea 0x561698027081a)))))) (q (q (q (q (q (w 0x218440689550fed 0x6623d8014802f 0x1e5c45782b30199 0x254405786ff090e) (w 0x1d5c430880d0fee 0x5423b82d30032 0xa1c1fa800504aa 0xb4c3ab88570fee)) (q (w 0x200200dc00504aa 0x8ca037c7f70c62 0x8943fb407f8086 0x11ec12a80050036) (w 0x148c273401b802a 0x29e00e81ba8103 0x178c040c4cf0101 0x1fe43fd889f1002))) (q (q (w 0x36601281c4819b 0x1a82090c025055d 0x9437c4125804a 0x546012864c8257) (w 0x9f20d6c0251285 0x9413f41b3804a 0x71601285b48377 0x103a119c0250afd)) (q (w 0x944a3427d804a 0xabe012865484ff 0x1f62004c0250011 0x943d54317804a) (w 0xcfe0128806865f 0x3a10cc0250431 0x94009400f804a 0xdee01286ba8027)))) (q (q (q (w 0x59210dc0250435 0x944cc4165804a 0xa8e01282a2870b 0x122213bc02504ed) (w 0x27943bc4025804a 0x894478862104da 0x215c3fb880d0bd6 0x95416980050eae)) (q (w 0x1d0a207c0190136 0x57e457875702be 0x6a22dc96b0ef1 0x173c406440f881e) (w 0x12ee00a847b0913 0x1c1a26fc20505b1 0x1fc09a44f78012 0x89415982470496))) (q (q (w 0x17ac29d876500ff 0x1d5a17cc42d05f2 0xbe60af82f90b9e 0x1c1c16c81d702d9) (w 0x3d402181bb01b2 0x4d40c181fb01ee 0x1e3415982470266 0x57c17c874b0eda)) (q (w 0x17ac3104043885a 0x44c50b804281eb 0x103c23b825505a6 0x54243847b0976) (w 0x184a00dc3f50036 0x22aa021c50101e2 0x17e422386530446 0x22e444583d7126a))))) (q (q (q (q (w 0xf142fa87030e02 0x95400a840d0baa 0x27c00d82d3004e 0x2ac04886fa813f) (w 0x111c329866309aa 0x222c1eb82fd0bf2 0x17d438187011172 0x5420685d5078a)) (q (w 0x6c169802704aa 0x1de2048c113013e 0x1d5c3fb880d096e 0x2ae3208918813f) (w 0x10f422585cf013d 0xb4c12a8091085a 0x216a048c01b09a6 0x54048847b0b9e))) (q (q (w 0x25443fb409187ea 0x26c089409f90c2 0x1400c880d013e 0xc5a00cc09104aa) (w 0xa342f3809f8dee 0xbec01788ac81e3 0x5e4a882c5002e 0xd3409a84f30081)) (q (w 0x5c3ce82b304ea 0x60c13e401782be 0xacc1cb82dd048e 0x1fdc401878d0c6a) (w 0x121c244815f002e 0x11dc12a82d308f6 0x24400d84d3002a 0x561fa8019085a)))) (q (q (q (w 0x17d4381888b0085 0x3c27b40178a82 0x56446640198026 0xde01b81ea8037) (w 0x1060c28181047d 0x2943a080a90e95 0x18c03285648087 0x932031c11b0c46)) (q (w 0x54c3c740918306 0xadc06c401b8036 0x17ec35440a58572 0x44e15680d881ef) (w 0x46e3a684850ec5 0x4ce0c089550fa1 0x1862089c2b10225 0xb0a04ec09d0146))) (q (q (w 0x133409440a3839a 0x1d2a0afc6dd1172 0x15bc2c6416d84ba 0x7ae1cc84ae8377) (w 0x163a00ac0150005 0xf7415741fb92e2 0x2aa111c225008e 0x9d60f880ab83a2)) (q (w 0x167215bc7690f51 0x24f40dd42b98af6 0x8862a382208377 0x1fb2161c5a906e1) (w 0x9fa162c76d0526 0x117c00c42f9940e 0x26dc17842fb88a2 0xc5e136882085fb))))))))) (q (q (q (q (q (q (q (q (w 0x17e40be85870de5 0x1b3c253843d078a 0xf6c35c88b91126 0x5f623d843d078a) (w 0x19121a6c3b30b41 0x224c133418f831e 0x1d404442678dc6 0x103e03980d886e3)) (q (w 0x22f2223c11305b5 0xe8c10881fb029e 0x167c100827c829f 0x4dc1cc82e305c2) (w 0xf6a108ca25094e 0x7d419f443b8876 0x77e2e381de83eb 0x862228c0050fed))) (q (q (w 0x57419782e10502 0x76c0cb445f8566 0xa7e0ac829e83b7 0x44a242c1130249) (w 0x2ec12141d583aa 0xc0c328424382c6 0xb8a244c5e309ce 0xaea0eac2dd03aa)) (q (w 0xa4413e811303ee 0xb0a0eac4cf03aa 0x18bc316856f0ada 0xd0403341f7886e) (w 0x142a033c4970716 0x69606c8323034a 0xb0e26785550911 0xc2e185819509d9)))) (q (q (q (w 0x86c181838d0049 0x9627484e70c06 0xe363ef851f10ad 0xe32244c2550005) (w 0xb8c493816f0586 0x178c16742c38a1e 0x61c3d0851f0f7e 0x1cfa167c50f0302)) (q (w 0x14843c14497898a 0x5bc0ea44bb8ed6 0xcac2e1802489ab 0x962aa85e30a06) (w 0x9427bc51f0eb1 0x1406167850f0e92 0x14563fc851f0fa5 0x18bc3828383014d))) (q (q (w 0xe404788b91126 0x25fc51286cf0d9a 0xf1423d84e50956 0xb6c15082c30baa) (w 0xef409b821b085a 0x14542f3809f0386 0x140401282cf07aa 0x542878027059e)) (q (w 0x14843b0408f8912 0x14843e9409f8e92 0x26c4a840a79002 0x4dc167ca250587) (w 0x75623d83c503aa 0x752272c5210005 0x125c2ea850f087e 0x217a0eac2430976))))) (q (q (q (q (w 0x143c0ea84e509aa 0x27c05386f7092e 0x5404784970bc6 0x15e42cc408f8912) (w 0x29c13e85550436 0xa0414687a50a2a 0x122400a850f011e 0x10fc09e82ce811f)) (q (w 0x7561e2879b0f06 0x1164290802510dd 0xa343f187c30a1e 0x122400a808f0ff6) (w 0x89c0d286c8811f 0x69631088dd0b82 0x6940ea81210cf5 0x18d42ea885f08f6))) (q (q (w 0x178c267830b00b6 0x14842878633092e 0x122405380030dee 0x16e31984970bc6) (w 0x6963f1852110dd 0xa44146861502e9 0x178c0d284cf00b6 0x542878497013e)) (q (w 0x13c202dc08f0c66 0x1f82047c6e31126 0x143c3d087e9004a 0x18cc3f4409f802a) (w 0x145c289809f02eb 0x27e02d80150a36 0x1daa0eac159072d 0x22ec10842278526)))) (q (q (q (w 0xf1423d843f0cb6 0x2a400a850f0baa 0x1f8432387de8153 0x54287821b0152) (w 0x89c3d082810fd2 0x144c28b851b013e 0xa343e9805b002a 0x16c00a851b013e)) (q (w 0x5428d851702ea 0x14a4012405b80b6 0x97c12b87d2804b 0x16e169805a813f) (w 0x10aa054c32b0435 0x9543f641758606 0x84602d87d500b6 0x93405781a70d6d))) (q (q (w 0xbe42f88225047a 0xc2c2f8825f0e9a 0x146c4078811099e 0x5428787a90a3e) (w 0x1f5410885e700b6 0x157406c405b80b6 0x4362bb810c8423 0xa9a113c5cf0fed)) (q (w 0x17dc37842438a46 0xa9e2d9861f0a7e 0xdba167c0a50249 0x17bc035402d805a) (w 0xa1e112828680d7 0x194a00dc1070035 0x17ac18542f98ba2 0xdbe2f889be8617)))))) (q (q (q (q (q (w 0x7fa086c5270219 0x145c4e741ff8826 0xb462f982d08857 0x33225dc0270cc9) (w 0x61404840cd8c16 0x3fe24080fe8123 0x12a0a8c04102a1 0x14bc110404b85ce)) (q (w 0xb9e29783468443 0x4a2157c041055d 0x174c00b41298bbe 0x8f42e583ea802f) (w 0xa6406385e708ce 0x1fe0ac807e8533 0xcca00bc51d002d 0x181410843478626))) (q (q (w 0x167a108c61f0b66 0x39a26ac3a90af6 0x170c32b84ef0662 0x44c11985630c3a) (w 0x178c17182dd055a 0x1f8428987e28467 0x146c42c433188b2 0x146c3ad44598fbe)) (q (w 0x13dc3a444e58e92 0x145c28d87e889ef 0x10341fa805a8a03 0x1fe428987fa80b7) (w 0x13d627a83f6881b 0x1fea0b6c25302d9 0x186a129c8010a2e 0x7ec25745138c06)))) (q (q (q (w 0xa4c0a3874083f7 0xacc22f82dd0e4e 0xcba22fc1370e8e 0x5043a087270526) (w 0x4dc22f8743027a 0x85419f445f8e8e 0x24416742df85be 0x149432740918be2)) (q (w 0x32c1f5433f899e 0x180c1e68987018a 0x7d417140cb8bca 0x17fc20f41f585ba) (w 0x7aa20fc4830792 0x119400c41eb8d9a 0x231c30d453788a6 0x14ee03880848a73))) (q (q (w 0x90a29ec62b0ddd 0x17c0e942438bc6 0x16fc2e0824880bf 0x14a4254835e83a7) (w 0x9262f28555060e 0x592254c22f0991 0x24ec09a454382b2 0x28ac27741318262)) (q (w 0x152e30181008a93 0xae22a9c4890fed 0xae6140827d0436 0x66202fc20900bd) (w 0xa34112895512e6 0x15e612f87568413 0xa3428185c7147a 0x1f2401a457b8bca))))) (q (q (q (q (w 0x23942e2828d0bca 0x84613e8210806b 0xbca2bfc5810b39 0x5ac0b2459586a6) (w 0xd423a80f08b2f 0x4dc07840358186 0x97c3a645998956 0x203408285788b37)) (q (w 0xf3c06f459f8fee 0xdc21f5c3eb01c2 0xfaa1b8c21f00b2 0x4dc0b243eb8ce6) (w 0x16f60a287648b6b 0x17ee3c680350e85 0x84410b82b505c1 0x179401a81590f4a))) (q (q (w 0x17ec24885bc856b 0xdc439842e18f1a 0x1db400c8399028e 0x119c2298465094e) (w 0x4dc01a82b5085a 0x14fc0c5805e86e3 0x9b430d88870c8a 0xb6c0ef876d073a)) (q (w 0x85c15881630e62 0x8440b2859703ce 0xd42fd87a5086e 0xd6429a85e501b6) (w 0x17e255842d095e 0xd601a87a50b69 0x46c3a580c70e81 0xb8409e813f006a)))) (q (q (q (w 0x19cc16640358c16 0x10b415a805e83cf 0xa341de405f8956 0x12ac216805f0992) (w 0x3c41b8874a80bf 0xd602f8137006a 0xb340f384750915 0x97c01a87ed0e9a)) (q (w 0x1b5423d831b0912 0x1c2c36e86251126 0x17d438687030e02 0xd62e980030a3e) (w 0x203c24484b50ff1 0x1fda01ac0350fc2 0x17e2448757020a 0xd43ef880d04be))) (q (q (w 0x3c646783ea806b 0x17a01ac3f50069 0x17e01a8411082a 0x17c108c3f51019) (w 0x8201ac0350822 0x6202fc08703c2 0x21e14687a50572 0x35215ac29107b9)) (q (w 0xad43d487ed052e 0x40446986610b76 0xea400c41018aaa 0x12242aa8087051a) (w 0x12ac150829a810f 0x59410d813705b6 0x86c22341658f4a 0x5942a486f70326))))))) (q (q (q (q (q (q (w 0x170c2e385f708f6 0x179404385030656 0x114c21684110aaa 0x21e244810108ca) (w 0x104425585110d81 0x5962df835e8203 0x1fb43a680c3055e 0x1224001825f010e)) (q (w 0x21e1fa80350bca 0x1f7c01a857b0aa5 0xd60438211010e 0x82043c0c307d1) (w 0xa0413e821900ee 0x86417540778522 0x1b543c680ff0e62 0x9f4385811303aa))) (q (q (w 0x1e942fa82810522 0x1dcc26488010fda 0x3a20eac489092e 0x1b54043842d0866) (w 0xcb438a870b0066 0x89416680c30bea 0xa34407874d0ba6 0xc12f847b03aa)) (q (w 0xd424b84110bca 0x1cc40b582de810f 0x20043d288bd0992 0xa8438586d50912) (w 0x17d438088930c5a 0x11ec24b84110ee6 0x7562f2861f0bee 0x224c0ea813703b1)))) (q (q (q (w 0x10443b985f50e02 0xef42f2847b092e 0x20020eac035010e 0x13640c683570092) (w 0x636449888509b6 0x634434839f0091 0x187429f8565038e 0x209444285f70b52)) (q (w 0x14d4312831b0c5a 0x4dc4ff847b1126 0x1b7436a84ab094e 0x17d438187010e16) (w 0x63623d84110ee6 0x174c1b080c30eb1 0x1c9a0ecc5f504be 0x1662140c741028e))) (q (q (w 0x6340ec870b0daa 0x182c0ea842d08ca 0xc24b84110bca 0x63601a808708f6) (w 0x75624483bd0fd9 0x15941f685c50c39 0x22401481d7005a 0x1e3c02c8075010a)) (q (w 0x4f41cc874d0e66 0x231409b8977028e 0x119425584a70ede 0x754216846708a6) (w 0x174c2fa870b0daa 0x21c23d818d101e 0xd424b84110bca 0x6c4162402d87ea))))) (q (q (q (q (w 0x21e02c833c810b 0x63607588d91341 0x91a0d8c21505d5 0x7ec39681d58346) (w 0x6c439883a3041e 0x1e94053811304fa 0x104424484c91002 0xa34148800308f6)) (q (w 0x9f40d8873083af 0x2143d28113028e 0xa340eb84890992 0x88a0d8c0350522) (w 0x1fb43a680c302ca 0x1ea42f2848904be 0x59601680030362 0x6c640081050ec1))) (q (q (w 0x133c292853f09cd 0x7ec4b7872d0b22 0x22f41d1820f0da6 0xc1c119816b0e62) (w 0x11ec20885e50f4a 0x41412f81b10a42 0x40e0d3810283af 0xe6427083470201)) (q (w 0x7ec30e842d07c6 0x92c2b585bb054e 0xb6c10281030eb6 0x89437e81930226) (w 0x46c05b80c912aa 0x14840eb84c90e8e 0x1224001825f0362 0x104401a85e50c16)))) (q (q (q (w 0xb60b2847b005a 0xcbc14f846709c5 0xd609b85e503ea 0xd4080c6f70f49) (w 0xc12f845f0bca 0xb60b2802d0912 0x97c3f681570e99 0x59401687d50912)) (q (w 0x17c4283402d8bca 0xb61fa802c806b 0x1f7c244825b0b3d 0x75413e402d805a) (w 0x17141ef41578592 0x2f40b1827b0426 0xa8a05ec29308ce 0xacc0ab824b0456))) (q (q (w 0x1cc43c687fb0be2 0x5960dc82a282af 0x6e61cf8443094d 0x7563a082990991) (w 0x23c07581ed0319 0x594092418d9126 0x1e940ab41258566 0x19f42df82ae82af)) (q (w 0xcb406180610066 0x8f430b8249044a 0x179412f874d0186 0x18cc3f68003044a) (w 0x12241fa849d005a 0x18608287fa8067 0x59645e80d10e61 0x5940a3813d02ad)))))) (q (q (q (q (q (w 0x1c0438582670daa 0x10443b9876d0bea 0xc12f84890362 0x1274016863b017a) (w 0xb431d81050066 0x12205ec033093a 0x40c1508825110a 0x99c36a875b0372)) (q (w 0x1c2c0e386fd1126 0xbc11a80b70e02 0x25540ec820903aa 0x1d343ae811b0ec2) (w 0x179430580bd0992 0x9c1fa84890822 0x126019800304be 0xc4c26785250069))) (q (q (w 0x18a41fb80610ad2 0x17d42d185a71342 0x1b443128893120e 0x141438340358d9a) (w 0xd40b2813708e6 0x10443f68801025e 0xfd423d80490066 0x41431d40358912)) (q (w 0x12740168033006a 0x23c0f58336806b 0x91c0cd8045007e 0x99c366406189c2) (w 0x184311842d0956 0x10a403340618822 0x864038813504d6 0x4f416c804f0e86)))) (q (q (q (w 0x35403081370502 0x44c081875b060e 0x25543a086fd0326 0xa3406480b7044a) (w 0x1d1c08d87610532 0x12401a84c90e9a 0xcc2f283f30c16 0xfd4001825f08f6)) (q (w 0x205a01ac49d0912 0xcc01a85210362 0x12241fa800304be 0xd61338a128067) (w 0x16ba024c5d30be9 0xbca030c3c909ea 0x11c13740678012 0x1794061832d0652))) (q (q (w 0x1d5c24487f7044a 0xc12f8033005a 0xce0ed8622805b 0x1bf2016c5cf0059) (w 0x15e43ef40bd8192 0x35648881f68193 0xd4208dc8cf01d1 0x11dc201415780ae)) (q (w 0x5962f9824b0b96 0xb4415084770c5d 0xc7c3fd41b1848e 0x16ec2e089f68373) (w 0x7561e889cc838f 0x75e0c281870b99 0x7663f9805b0fe9 0x76e016805b0d65))))) (q (q (q (q (w 0x4b6390819b0259 0x212a03bc29300ed 0x22820f5c7dd0a3e 0x175c3f941f58b62) (w 0x16ec41841f78baa 0x7d4473861a83f7 0x109424c41f583f6 0x1cc20fdc401080a)) (q (w 0x8b404c420980b2 0x54405409987a6 0x8661cf882c8427 0x8ce02d802d1079) (w 0x8d60c181870a15 0x9263db85ef063e 0x7663fa802d03b1 0x18f2133c3e101c9))) (q (q (w 0xe1c0e483150d3a 0x278a005c00b0856 0x90a0e4c1870306 0x17940eb42438aaa) (w 0x248c365426b8796 0x72618f81c884df 0x1ada140c0150f65 0x614196429187ea)) (q (w 0x105c4bc42978302 0x158427742998baa 0x178c0c381810606 0x124c24a83528537) (w 0x604294864e853f 0x146c3d04187830e 0xcb43d9826f002a 0x1d1c3d281850302)))) (q (q (q (w 0xa8e008800d000e 0xa8a153c38f07b5 0x179c08042a38912 0x22fa080c7a5051a) (w 0xa5433f42b593da 0x1b2c35987c30392 0x106c20884170546 0x6f400680070022)) (q (w 0x7241c9867e852b 0xa562c182948393 0x22cc36885a31465 0x17fc17342b98956) (w 0x18a4075843703da 0x1b74449808f09b2 0x133402487030e02 0xf9c35882f70ba6))) (q (q (w 0x4fc15c842d039e 0x1eb423b829f0f26 0xa8c1bc83cb052a 0x724376856b0a2e) (w 0x72600680070022 0xc640e485f307fd 0x1b2c1e585e506c6 0x34008800703b6)) (q (w 0x180c2f9826a8393 0x1b2c1b181c906a6 0x34008800703b6 0x1f1c3d68a288393) (w 0x179c12b870683db 0xf4430185f303ae 0x4400381db0d96 0x6320ebc2a3001a)))))))) (q (q (q (q (q (q (w 0xe0434a814d027e 0x2c2a282e7036a 0x1b7415187c70f5a 0x25bc38586d50e06) (w 0xcec30085ff0e12 0x16a427c803b01d6 0x15ac37188930c52 0xa542fa8701011e)) (q (w 0x27421d400b8a2e 0xc5434e86a70d5a 0x1efc14d835306f2 0x17fc27c803b0016) (w 0x18a404785a90b56 0x340ed87c70f5a 0x22e415180070022 0x1c0444986e30e06))) (q (q (w 0x175414a85170bea 0x72a005c1d70ad6 0x1c3c1d1814b05ca 0xa6c1a98319003e) (w 0x3400380110f7e 0x7e30582950f5a 0x864507803b03d9 0x11fc3c4801f091a)) (q (w 0x2c23b848108f2 0x160c2be856b03ae 0x1c0ed86cb037a 0xa8c279800d0022) (w 0x1c2c36a87010dc6 0x145c2fa870912de 0x13e2005c5d5052a 0x25200fc4fb145e)))) (q (q (q (w 0x1ecc00587c3063e 0x60c0ed86cb0392 0x2e0068011000e 0x149419f82810491) (w 0x10c450e403b8302 0x25612f86ae811f 0x2760068011000e 0x1f0c01d85210d5d)) (q (w 0x1c3df809d0546 0x9ba01dc00d0022 0x1e9419687b3002a 0x61400887470912) (w 0x2760c0800d000e 0x3ae01d851d04ba 0x111435985ed056d 0x1c0c44582f9087a))) (q (q (w 0x27412b87a50092 0x1f4401d851d0a82 0x3400880070016 0x1bf2005c0eb052a) (w 0x1754153403b84be 0x2c2e787ba813b 0xbcc17884048017 0x462075c5f30016)) (q (w 0x13420a6c2f305e2 0x616285850703fa 0x636356869d003d 0xea0dec2550d5d) (w 0x1abc17982ef0cea 0x6f438380150d66 0xd0c1a480eb1382 0x1abc290800b069e))))) (q (q (q (q (w 0x9e40dd86448077 0x3bc226843904e2 0x15042fc82f90cd6 0x1c0444987031116) (w 0xa3a075c70912de 0x13436540ef8186 0x13c29d405380a6 0x6f628f85f48377)) (q (w 0x7261ee822b01b1 0x288a0ebc5750801 0xd320edc3cf0bda 0x14438341ed8abe) (w 0x8c26480b103fb 0x86623d8a088047 0x9261c283190011 0x10841c583670031))) (q (q (w 0xee41d7801884bb 0x28642ff89a084d7 0x9be351869d0d02 0x66c189890104a1) (w 0x632140c4fb09f2 0x6c20c6c2e50702 0x1e320d8c4f10336 0xedc00c428f8902)) (q (w 0xf145124295875a 0x1fea14dc43d0bb6 0xa7e189831f091a 0x12043c682b306e5) (w 0x9bc00f42a788ee 0xb161d98394856f 0x2a610b827d0151 0x19fc18f825d0665)))) (q (q (q (w 0xb3628d87d2842f 0x73c10b82d18ff6 0x103210bc50f060e 0x85e1e58217037e) (w 0x65c216802f07dd 0x200c29f855905f2 0x134c066808109da 0x160c26784f30bd2)) (q (w 0x10040ec402f8a46 0x65e1c4825d019b 0x640ec825d03a9 0x12e20cbc19706ce) (w 0xe425d41d5828a 0xf5c1fb8881003a 0x1b3445c862507b6 0xf1423d84a70d9e))) (q (q (w 0xe44e687f48073 0x174412e842d0732 0x1fdc20b81971006 0x108c26480db020e) (w 0x65c237836708d6 0xeec05340398fe6 0x162400c40398072 0xe9c00c42d9874e)) (q (w 0xb7e01c8367089e 0xc1c2f484cf0359 0xba0d6c50f0e6a 0x1b3c4458515060e) (w 0xefc39881470962 0xd9c2168399035a 0xb7c3fb8411032e 0x1db41e682170fea)))))) (q (q (q (q (q (w 0xbe168803908aa 0x641d481ad04a5 0x65c1b38039005e 0x1c2c36a82e8805f) (w 0x1fdc01cc4110bea 0xe6400c83a7035b 0x200c2e88367085a 0x19fc3fa802f032e)) (q (w 0x113c0d6425384ba 0xe6433f87f504a6 0xbc2e8825d085a 0xffa0d6c1971006) (w 0xb6418f846b0846 0x1fcc00a87f50bde 0x65c1b3825d035a 0x9740ad41ad805e))) (q (q (w 0x104420b87f50fe6 0x108c4e6415b844e 0x9741b387a50492 0xa52129c25d0802) (w 0x81c2ee425d889e 0x1cc44d085470b1e 0x9ac400872d126a 0x1174227825d0eda)) (q (w 0xbe40e882e90fee 0x222c44986d512de 0x1c0c380870b0e12 0x1fcc2fc89e10bea) (w 0x56c12987f5002a 0x174401781ad0ff6 0x1ff43f781971006 0x202017c42d0732)))) (q (q (q (w 0x224c23140818ab2 0x2720adc56b0dc6 0x161c087409d86ea 0xf9c17b84d909ba) (w 0x12ac1ac837f085a 0x85c3b6813d095e 0x1fbc2f284070796 0x200c0ec87730ff2)) (q (w 0x18cc13e8024821f 0xbc2a58018832f 0x65c16285a109aa 0x143c3d286330152) (w 0x6b605385150aaa 0x6b4103c3f50fd9 0x124c24a8018835b 0x2a631980a8842f))) (q (q (w 0x12a129c7a5040e 0xbc289401d803a 0xb142d084d50032 0xfd43f68633032e) (w 0x1e942aa852904a6 0x85c0d5404b8bc6 0x10fc25c813d0f1a 0x18d43fb83c1082e)) (q (w 0xb5413e82c9010a 0xd1430186230c36 0x1fb40ec87a50696 0x10020cbc02f0732) (w 0x1e9400c82490716 0x16e404241ab83b2 0x1fdc3988623082e 0x5d41d883b50b86))))) (q (q (q (q (w 0x178c0d681970356 0x7dc3f983990096 0x65e0ec802f039e 0x1ae2b4806b0e59) (w 0x1c24449896f097a 0x1e3424085f50e02 0x6b43b6808501f2 0x1fcc20b81f70bc6)) (q (w 0x12c40081d9039e 0x162c0df872c84a7 0x7642fa870912de 0x12c20b8801035a) (w 0xf440e781f70fe6 0x6ac113825d83b2 0xbc0cb853f06d2 0x85c20041978732))) (q (q (w 0x200420b80ff0f1a 0x1022135c1d90096 0x178c31185bb0b8a 0x163409084de852b) (w 0x1dc14a853f0ac6 0x7643d2821702ba 0xb162fa870912de 0x1634105c20b0fa5)) (q (w 0x21431186450a7e 0x18bc4bd85f70552 0x1e3424084370c52 0x1fbc1728891058a) (w 0x1ac38088930ffa 0x25bc1bc826b0e62 0x17d438586d50e12 0x6b420b804b1002)))) (w 0x173c3fb85e303ee 0x7640e787f30fda 0x2a9832e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,40),(2,1843241),(4,119860593524869),(5,1335409),(7,119860593524871),(9,119860593524883),(10,6980034645),(11,54709354136819870789763160),(12,981897982156111924),(13,725165861937610782),(14,32040223973969267557703701),(15,886463599641382996314285588558),(16,515044718053547161499015979150),(17,959365686676758580),(18,77380587593330981445533858),(19,548888),(20,66800826099900788803485832),(22,16980287575),(23,121510062096436),(25,626473226745202411863056621700),(26,4280153589040026468440),(27,886453928013460644046087454743),(28,4280113052794351181904),(29,80273342496881),(30,1008928925903593630),(32,134152566628500),(33,810733705034899477),(35,1098977826827509908),(36,206715166171224),(37,1139543212245286964),(41,7895895594564756512854),(42,118208238657671),(45,16979255381),(46,125908511531156),(47,515044718533180521813973803150),(48,945889557045887758741147418711),(49,344407298648360227072717044857660658319505),(51,65894242622850079749456006),(53,8855468597904833110068),(54,87421443276945),(55,9482765963555997745204),(59,5131964675349653641390788703420561),(63,999905232296337561),(64,9003096602489420021933),(65,125906229502109),(66,1139514613868953628),(67,1044949475913834641),(70,87421443252359),(71,14020088509751603503195),(72,15503556767),(73,7342691439533838475398),(74,80273342496793),(76,118207835963539),(78,37782769200104043230756884),(79,1474585),(80,106389641527148872540069905),(81,484615261968264804687519521416206908497952),(82,105014904504479),(83,131953475788852),(84,9335137994714264248482),(85,269902967459890680502558244892),(86,936857587298738309),(89,1135032458006954051),(90,117108659953811),(94,64381978300462753186365464),(98,1098999269653364869),(100,15033630816),(101,5132058764535627386378313981460632),(102,1139532764804448308),(104,12953264273),(106,4259926914285942550046510957856204478539399199),(107,9445872512250003554485),(108,102266259734690),(110,815235655193903188),(111,7785255666367503343748),(117,933444572722481283835892351005),(118,3547457),(119,959370086871089305),(120,4949452701289570510983029032648732),(122,8449478080004806123673),(123,126035128804232467466305562),(124,1139531116677685405),(127,12987016787981636984849),(128,139101174259764),(129,127006345150599),(130,1139527816666587289),(134,1108018014988288207),(135,2182537068692885665307554787113137530556251009324574736415),(136,815239503753126021),(137,106115691282594),(139,106113409425556),(140,14430126278),(141,5903647229102472462364),(144,869299742987010207),(145,32519794234724528482963367466893020315057903927362),(146,8523265060146861301905),(148,7221379649562506723196548432937037),(149,9003051563743091982503),(150,14130958122079407104098),(151,125908376821907),(152,67707742032728769053319310),(153,106115020120188),(156,125359158239381),(157,117110941655193),(166,968362990125498500),(167,279807698175895012607900786705),(168,1108019660899737748),(171,14295441541),(173,15237519568823499931710),(175,8458052038247732569181269674049613),(176,9003038028203050565764),(178,14429962335),(180,15503909077),(182,12080840769),(184,37782916796577929780437024),(186,9335151507164830122189),(187,968369588604657798),(188,846776246755074181),(189,4169428086951623770150),(190,309520072839514951177411928084),(191,14295670931),(194,74357793388417197140459718),(195,132506520821923),(198,2194797022514121168749109955614809964309220575333992382496),(199,17614319690372888063741565640496234533),(203,76473118411314722245181492),(204,125355869642884),(206,114362497957957),(207,1324083581899038726),(210,131956831232102),(212,126455515504774),(213,9335034400928456671284),(214,139100301369396),(215,1139543210634780829),(216,945894396807494958267186864222),(217,869298644079460514),(218,1769972931565568044),(219,287233524764609941183981158429),(220,968383333372051508),(221,7674566198024459092103),(222,1693417238344433705),(223,15503909074),(224,127006546501791),(225,1099003666021966005),(226,9445818439364506828960),(227,9113547359708362563741),(228,1107991622883573922),(229,500916249433740747871160036878566971506754),(230,107598678058756990325727277),(231,125908847091925),(233,1112514466581749913),(234,287233524764600933984390848537),(235,968387732627292296),(236,139102583685172),(237,117111143178387),(238,68916889154720539784487060),(239,25637642334),(243,1026941675615199385),(244,210013029539887),(245,125358687723606),(246,9445818460806594298029),(249,37782990583554224618643488),(250,9445872506202152952006),(251,14228553845),(252,9335137998564367016093),(253,9076807008792956420254),(254,6641516997551970091060),(255,12986944727638752878617),(259,12886376500),(260,810732054760554512),(261,810710058823721005),(262,152464114477142015958780054190553332850734),(264,15033958496),(265,963875880353570880),(267,8228216242956611608628),(268,309520072249196622820569219104),(269,1085473625552068770),(270,77380587593332631719485585),(272,309519165997544756919495245870),(273,1108019660899762324),(275,12080382004),(276,7121298999746992791705),(280,2535588436701712375976671587041316),(281,139103254085719),(282,1108013067185733795),(283,135254360342735),(284,117108257218696),(289,1139543212379906212),(290,15503605895),(291,1556646),(292,981902929958592674),(295,16510337205),(297,42041480583257013328565963788894240796),(302,5132016672760865884840760831508532),(307,995412629798461576),(309,58491163831204222795610635752547188753),(311,7748690115536696318428627797114946),(314,2251617368972795316747496375877660),(315,123709689569415),(317,594282856124500891624589729940),(318,1139516821281816738),(319,1139514621721690274),(320,886439424999194272626444656738),(321,1139536614907371733),(323,125906229338245),(327,810734800855621684),(328,105562915258500),(330,626468994951368388057224495292),(331,117110136397977),(332,12544222866021097381908),(333,309514329740854973941332312084),(334,9076843046387410583687),(335,108206793851776295720755252),(337,10939588632),(339,74356870875545079990968372),(340,344404307581084043008205735981393568497696),(343,1108019661638115476),(346,4612208496464282501208),(347,34897343578491753037054479002074088904417111277634),(348,33249297399070480967335968),(349,1071984270167023791),(351,4612122915425703477313),(353,139101174407189),(357,287236245105972004129664663569),(358,98963093774388),(359,127005137059999),(360,126455917649972),(361,25),(363,1044949476048052369),(370,106389641527145573804253216),(374,106390084249006641502658592),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,15436906723),(380,208915598770268),(381,9335065932723052249140),(382,9076694398458353827972),(383,135254360367302),(386,112713230590085),(389,1044961022799421573),(391,8560320698775009263749),(392,1026937276964839556),(395,869291495843684413),(403,1035945575865442438),(406,959366238378950809),(408,15436906601),(420,932334193106534532),(428,12986944728738331992096),(431,125908377288852),(433,139102651064525),(434,8560316187477793636484),(437,14430150854),(439,1085495069049110703),(445,9445602259984048185489),(448,7261974179330826700152283356323872),(454,125359358812256),(456,131957435981998),(459,140750441799840),(478,9445872501804106219701),(492,12544200349672429617172),(504,114860497212358231730036813),(506,65),(508,12618018854463395782678),(509,1139531666433941652),(512,14899929286),(519,6862963503626974273679),(527,1891562427138105370),(535,9335065917328211706009),(539,210013029621791),(548,7084108205846123741208),(552,98962489376809),(556,126458870440032),(557,73752740007131645353918492),(560,3547423),(569,10738671751),(578,127006546428066),(580,53),(581,99516540985477),(587,16107995241),(589,7674638256169192398983),(593,9297848144166145523836),(596,1245237),(598,36875816589985437895344160),(601,2990417),(603,8412706195644597117081),(604,35062686128491324949266464),(606,520012606275053889263090421656877483671632),(607,99516540985491),(609,1031445275242569881),(610,131956697014313),(611,563007134334910526),(612,1474712),(619,636376747059503477259805360316),(625,711654512695975969),(626,126454038601752),(629,1062977070777794724),(635,125354526973976),(640,16106987623),(646,210013029638203),(650,125356406022196),(662,7084238843221471821852),(665,13134604256868827963428),(666,25636462686),(667,9335047913926496256052),(668,61149680729437891726333950709673558096),(669,62870046294216368882516103),(670,277332120402588641210264829996),(673,9335137974920974426265),(679,13429734148748914294828),(680,99516541018265),(683,14430150791),(691,1135039063399170220),(696,33551491928950896100589612),(703,633898146602645627224366383278),(704,131407076245678),(706,135254830178519),(714,65894242622850078675615876),(715,9335137974920974377105),(717,105563317338153),(729,1153060608667254972),(732,287233524764582917936613924881),(743,225),(752,16510140563),(766,107598678076773038438522948),(771,74357940935341591244529842),(786,3383639),(798,1783483730447679532),(799,869298093987987615),(801,10738671749),(802,262470492037476332793191841836),(808,5192923329947888899567644306800796),(820,1728702),(821,13909394532861196697679),(825,120960574496901),(826,959382182505652377),(828,3252519),(829,15503704245),(832,14499618272979467206722),(836,14794766178158820032578),(838,14942340130748496445506),(839,3252537),(854,14610298737421724516418),(857,954843394345042004),(859,864771401797632064),(864,240188780772721991280061104160),(866,2535603292888472296343975930331168),(867,1134987379439861884),(868,1080944183911415920),(869,963850593599782998),(874,3514721),(877,126457998491782),(878,3416421),(881,3383655),(894,684627416702812184),(895,1008886589873487968),(899,810728206269186100),(904,126458267320498),(907,1044962122311188646),(910,15302557813),(948,1098984424098521116),(953,15302295669),(1042,210013231210558),(1050,118210453479583),(1052,102762974748767778006278212),(1084,1008923977160794176),(1085,123159665344601),(1087,210015110283326),(1090,210013029818430),(1093,3416445),(1095,2535603292888878138225496202870816),(1096,12986944727089064615968),(1097,3383679),(1102,117112082702469),(1105,2352999702804366491168060356165652),(1106,106113543643272),(1107,13208364209916567396422),(1113,36876296218843253006073888),(1116,3416405),(1118,106389641527148872540094481),(1119,210015110414430),(1125,14899929223),(1127,689132662241525788),(1129,9445872508951536042172),(1130,139104663273524),(1131,8855126288044705611828),(1135,1098995419684708499),(1137,968383332164452484),(1143,716158662683558024),(1144,134153036538004),(1147,14430126215),(1148,1080989265095893016),(1150,9297843613625530097688),(1155,3449209),(1158,123709488152735),(1159,1711436585461653564),(1163,9335052421375286984858),(1166,187474518016088),(1168,14429864102),(1169,1761443),(1173,87971199090833),(1176,1711436585663037500),(1179,87971467567237),(1180,1711436585461653596),(1186,123708011389076),(1192,139101174407316),(1194,139101174407332),(1198,117658348167263),(1200,134153036538020),(1201,115465402830517464468152352),(1202,1099004215777730733),(1203,108312969494662),(1207,3481969),(1209,1098981675319574661),(1210,12986944727638819995679),(1213,12986944728738130296861),(1215,29319845722928921512034336),(1219,9224480056518695886995),(1222,14429962421),(1223,20771662175342365051649850821272920093),(1230,5213094309532466471032427897823368),(1232,1720442135448969310),(1233,14430027871),(1236,135254830145715),(1240,118211795656837),(1244,16510263462),(1245,2271899778577775274351287710793789),(1249,1153027620096835759),(1250,1035945576267300947),(1253,1153027620096835743),(1264,563007134200692796),(1268,12986944728738130567197),(1269,968391031027835033),(1273,117110941851805),(1276,1067447680156934276),(1282,1134993975838253151),(1283,16510263471),(1286,309520072249196622818757050399),(1288,127006345150639),(1293,1044949476517675141),(1295,15503966423),(1304,7933050320628762165380),(1307,35062686128492424729395232),(1314,139100368904345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2653949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa542b181210269 0x1dc3c6821700ea 0x1d2c1548137027e 0x924135873105ae) (w 0x1b540cb87a50032 0x1fdc20b85f50e16 0x7dc0d687f30b9e 0x1d63f681d9039e)) (q (w 0x170c275802b0065 0x15840ba830306ee 0x4f415c402b8bc6 0x1cc02f40338902) (w 0x25ea02fc21502ba 0x17c3c6813d0902 0x1e94149827d010a 0x105c2fa870b0daa))) (q (q (w 0x73c0fb81ad0fe6 0x191202fc7ed03b2 0x120421b81e90416 0x103a039c7ef0ffa) (w 0x57448b802101fa 0x1cc3c6821701f2 0x16341cf839b040a 0x14fc2b1806b04ba)) (q (w 0x224c3d2805f0c46 0x17d4384896f0e02 0x1fcc20b804b1002 0x1fb40e781f7035a) (w 0x7641e8841d0bc6 0x16e412940218c06 0x1d401087310746 0x173c3fb84170056)))) (q (q (q (w 0x7640e787f303ee 0x65c0258801035a 0x1e3402c88a48043 0x51c09e874b0e62) (w 0x1fb40d684b903aa 0x7dc22b876d085a 0x8422987f3082e 0xa6400e83d68057)) (q (w 0x133c0c2405f882e 0x7c3fd85ef063e 0x6b40ec83f300d6 0x1a04351834b0096) (w 0x16b43f787fd083a 0xe6c45c86e300be 0xac3818701073e 0x1fcc0fb84170bea))) (q (q (w 0x107422b84530eda 0x10b426981ad0ffa 0xae02588010042 0x1b8c44982b70ff5) (w 0x5d438084cb099e 0x175420b846d0bea 0xfcc3fe87ef07aa 0x1ac24e85e3035a)) (q (w 0x20041cd839f03b2 0x924199405f8096 0x1cc2039c363060e 0x7540a3874b010e) (w 0x11b402f83030972 0x127421681ad020e 0x1cc3f9841703ee 0x132202fc7a503b2))))) (q (q (q (q (w 0x924135873105ae 0x1b5402f876d08d2 0x1fcc20b85f50e16 0x76403981f7035a) (w 0x741ed405f8f4a 0xac02f401d87ae 0x861138021032e 0x11b415c8155051d)) (q (w 0xd043fb83d5082e 0xae21681370696 0x17418380230669 0x6b401580238fe6) (w 0xd2c0d583190b9e 0x12c03587ed0682 0x16a40c6402b83b2 0x224c36a86291122))) (q (q (w 0x1c2c2f982a70dc6 0x7dc20b85f50e02 0x1ac01581cf0fe6 0xfcc3fe87ef026e) (w 0x14943fd87ed035a 0x20042e787f70042 0xada015c1d90096 0x18a425e85a9073e)) (q (w 0x129c1ab826e80bf 0x16ac216801f07ae 0x268c314805f0b52 0x25bc135873100ee) (w 0x22e437188930daa 0x1c0c380870b0e12 0x1fbc2ea84170bea 0x6b41f987a50ffa)))) (q (q (q (w 0x8429287fb0bc6 0xde440085cf0fee 0xd041a581ab0632 0x12c035802b0fda) (w 0x76418c802303b2 0x7e1a0834b0356 0x1c0437188930361 0x1fcc0fb84170bea)) (q (w 0x73a011c1ad03b2 0x72015c1d90a6e 0x6340e585ad093e 0x1b4021401d85ca) (w 0x641ec80f90136 0x83c1aa835d0e62 0x12842c7858b0396 0x1b544b7801d094a))) (q (q (w 0x1c2c38488b90dc6 0x17d43c687030e02 0x105c23c847f0902 0xac3f981f70046) (w 0xfcc3fe87ef003e 0x1fec3e984d3035a 0x173c3fb80210a4a 0x764025806b1002)) (q (w 0x74314401f8c16 0x22440c685a912c6 0x12c03581d8803b 0xec02883348043) (w 0x4bc01780c10492 0x1741b1830708a6 0x106c3f9874b039e 0x1e942e787f7082e)))))) (q (q (q (q (q (w 0x176025880103b2 0x149418380230ff5 0x1cc410482d7066a 0x6b40ec89a3029e) (w 0x8400f804b1002 0x12944d0402380ba 0x74160858f0b52 0x56c36a896f09f2)) (q (w 0x1c2445c86e31126 0x17d438187010e16 0xac3fd87f303ee 0x1fbc1898319063e) (w 0x6b40ec83f30ffa 0x12c400801f09a6 0x7602e860b0042 0x1c24301896f0a71))) (q (q (w 0xeac1da85f50032 0xbc1b5873103ee 0x268c011814f0732 0x20042f181ad03b2) (w 0x12c31d805d0042 0x1fdc00e801f057a 0x100200ec01f02da 0x123c2f982810372)) (q (w 0xa8415285a90f1a 0x942011c62f0c52 0xa840cd85f31352 0xc7c3fd815b09fe) (w 0x11dc20086e30626 0x1c0437188930046 0x7414181f70bea 0x200400f802100ba)))) (q (q (q (w 0x760d681d90096 0xa6200fc4770199 0x37a010c76d0086 0x1e94073802380ae) (w 0x4dc015c1d907a6 0xc140dd82f2805f 0x100410b8065076a 0x12438086e3053e)) (q (w 0x52c3b6878d0e62 0xbc3a58145027e 0x743fc81ad0f4a 0xf2c3f9841707a6) (w 0x382017c13703b2 0x1e940ec83d30046 0x2e418881d68087 0x7400c82490086))) (q (q (w 0xf4c01183cb07a2 0x1fb40b187a503b2 0x28c419a404387ea 0x9ec1b683690172) (w 0x58c02184690c46 0x1fb42c1801d0526 0x8c2db85c507ea 0x10e3d281d907a6)) (q (w 0xac0b582cb0e61 0x6b4021876d087e 0xfd43f6801d0ee6 0x7641e587f3082e) (w 0x2474010402b805e 0xf0c00e8773035a 0x7641e587f3082e 0x11a4124801e8043))))) (q (q (q (q (w 0x12ac0b3809b00c6 0x12e41d1873107b6 0x17142c187730f4a 0x1fb414983d10786) (w 0x1c2c36a87031172 0xbc01580210092 0x1fe40d683f50b6e 0xf2c3f98417003a)) (q (w 0xa7c4d1401f83b2 0x6b402487010dc6 0x7641e587f3082e 0x2b2021c01d0ff2) (w 0x59c03180cf0062 0x22f425787310732 0x7c216829f0086 0x1c0438586e30daa))) (q (q (w 0xac01082930092 0x1fe40d68417005e 0xfd43f68583003a 0x1fcc1e985b70b8a) (w 0x7e11381d90796 0x1c04371829f0231 0x1fe40d681d90092 0x762010c01f003a)) (q (w 0x1c1a00fc01f0232 0xae33983fb0162 0x7c18c83210a6e 0x105c20d87f30e96) (w 0x173c3fb81d90042 0x861a0803c803f 0x1bc1dd82fb0981 0xbe00f88010fee)))) (q (q (q (w 0x1d2a01ec093122d 0x105c20d87f30056 0xf4124402b83b2 0x23541e5836307ce) (w 0x76419087a50fe6 0x1fb42a184c8807b 0x7c40087a507ea 0xac29b87f28087)) (q (w 0x7641908319082e 0x10b401e83fa8097 0xf64bd84ab0fe6 0x25ec3f9810f0195) (w 0x133417a860b0eda 0x17620e87f90ff6 0x403480f3024d 0x627e819f006e))) (q (q (w 0x136c29f81f9040d 0x17408380010316 0x1a24356866f0cf2 0x10dc1ac85730ae2) (w 0x224c36a88a70702 0x1c2c23086dd0dc6 0x108438687030e02 0x50424c85f5083a)) (q (w 0x1ff43f7849d0096 0x7c4008773035a 0x1fec26683190626 0x1cc400e87f9063e) (w 0xff423b80430f1a 0x28a000c22703b2 0x12bc4128571041a 0x1204152843706b2))))))) (q (q (q (q (q (q (w 0x229c1c084fd03de 0x1b7437188930daa 0x1c0c380870b01da 0x1ff43f785f50e1a) (w 0xc4c00f8773035a 0x1fe418f87fb099a 0xbc0a0804b003a 0x1e340ec83190002)) (q (w 0x80a01bc7310086 0x13f42b4819b0226 0x17d438086e3114e 0x3ec2ae821b01b2) (w 0xf4422b89170b66 0x41c04281af0492 0xc4c3b981ad0f4a 0x1fe418f87fb099a))) (q (q (w 0xc840218079003a 0xc64000802f0096 0xdc3f6863303b2 0xf201bc01f1002) (w 0x17d438586d50902 0x12c00e8773035a 0xc64000802f0282 0x1cc4021878d03b2)) (q (w 0x1322000c0370eda 0x200400087a50b2e 0x1002000c207003e 0x23dc015402f8926) (w 0x105c3f983cb0a6e 0x7ea015c22703b2 0x40ec811d0be6 0x85a01bc227093a)))) (q (q (q (w 0x76420081f50ab6 0x4e4000801f1002 0x1d2c10480e1066a 0x25ec09b8145028e) (w 0xd8c0d787f30eda 0x1e3401780190766 0x18cc00081d9006e 0x7c40083f50fda)) (q (w 0xac2fa870b0daa 0x743b981ad044e 0x6600081d91346 0x640ec85f3046d) (w 0x20e409185fc8057 0x1324011833505ee 0x1c0c45c86dd02be 0x1fec20b84cd0bea))) (q (q (w 0xf4c1e5810d0fe6 0xac2df83c30b92 0x89c00c83790752 0x1dcc00f88010002) (w 0x1fbc0d6801d0ff2 0x630581d90f4a 0x22fa00cc04d0a75 0x222c449860d04ea)) (q (w 0x2784381870104c6 0x762fc85f5098e 0x200a00fc5f30bc1 0x8b4388402b8002) (w 0x155c02b81bf0e0e 0x87c045402f8796 0x96c3f6403782d6 0x3042ab82f0807b))))) (q (q (q (q (w 0xbc3d2823901ca 0xbe1e585f3080a 0x10e3b688cf11dd 0xaaa025c02f0991) (w 0x7c4286864504e6 0x1a5c2fc862d117e 0x1744498404d8d1a 0x17e2ec808e80bb)) (q (w 0x18e2f883230539 0x64c27481e30475 0x17ac11284cf00cb 0x80412840698a4a) (w 0x1ae2f881a30576 0x25c33d826511e1 0x9a433d406f8bd6 0x133c2f8806f0b9a))) (q (q (w 0x362037c5eb044a 0x89426781a300ca 0x26e403780110bd6 0x78c12040658be2) (w 0x1be2f5819309d2 0x142c0c281a70691 0x133c2f8830b05fa 0x1bfa039c065044a)) (q (w 0x1b2c35b86c7057e 0x133c18582450d66 0x18a03ac065044a 0x90c3e64077899e) (w 0x139a03cc1810016 0x1cc03b855505de 0x17ac26780790616 0x21603a807780ca)))) (q (q (q (w 0x142c0d3830b0521 0x133c2f880850626 0x44c081408580ca 0x19409980690d8e) (w 0x21e26782250616 0x258417981930255 0xdbc28581b3034e 0x17ac2f8807305fa)) (q (w 0x133c112830b00ca 0x21ec09e81f280e7 0x1da43d987bb090e 0x21c03987890f6e) (w 0x1ce2f58077010a 0xbf428581a70521 0x89426785f10616 0x1de03981c100ca))) (q (q (w 0x1d403b83130469 0x1cc0e085f10c16 0x1de03c87d080eb 0x1d403b8069059d) (w 0xc2c178406980e6 0x14242838183034e 0x1ce03284cf0be2 0x13b4018806305dd)) (q (w 0x894267819300de 0x1a2037c0650bd6 0x1a603985690b9e 0x1ce00581870f99) (w 0x1d6276830f05dd 0x141c0d382f1032a 0x1942f584cf0a12 0x1de2f8806900e6)))))) (q (q (q (q (q (w 0x65403cc03b0d91 0xe4203ac5eb00ea 0x1d40d3871700d6 0x1cc0328225099e) (w 0xcca035c07700d2 0xc1c17884e70b26 0x1dc03580630616 0x17ac267806900e6)) (q (w 0xc9414e406980ca 0x15dc2b3406b8be2 0x9042748009050a 0xbbc0188967061a) (w 0x6fa018c5eb099e 0xc4276819505e6 0x68c03780d90c0e 0x17c42858507046a))) (q (q (w 0x1ac03285eb044a 0x1a418f84cf00d2 0x2e00587cc8063 0xc2032c25f0ec1) (w 0x6cc4b240318a4a 0x1d32034c5eb0226 0x543fa406b87ea 0x10d407b406f8fe6)) (q (w 0x2dc05e4075878e 0x17a4183808080ef 0x21613180aa8103 0x237a045c5010349) (w 0x30c03b408f8bda 0x1a6158806880ef 0x79a012c6330049 0x147402440938986)))) (q (q (q (w 0x25e2e981bc8093 0x14f2042c52f0109 0x10411140a38a62 0x2ae205829a8083) (w 0x132056c51d01d5 0x14cc06a404d8a6a 0x18624180608163 0x2de435851f0fd5)) (q (w 0x1f6a05cc00900f1 0x88205ec8410a36 0x214131810b00ea 0x15bc25682190d9e) (w 0x10f405582ed0ada 0x2ae2fc817103e6 0x7c42c3837f0145 0x131c45f84a70ae2))) (q (q (w 0x16c01688408183 0xdfc1be88be8197 0x16406180e8819b 0x9b4222898e819f) (w 0x8944f980ef0efa 0x74413180a281ab 0x283425681f10706 0x11ec05581f3111e)) (q (w 0x24aa051c43d0bf2 0x5043be873b0176 0x2ae42c8137027a 0x2ac05189c50d81) (w 0x174406a8841087a 0x32c20888710bf2 0xaf4117882b07e6 0x200a055c85908f6))))) (q (q (q (q (w 0x146c43880870912 0xfd440c87eb016e 0x2de00a80878a1e 0x32e05f80af0d8d) (w 0x206206ac0570945 0xecc19940df87ea 0x5fc06a40e18606 0xbf206ac0c301ca)) (q (w 0x3a611280bf015e 0x2482075c13d12f5 0x15442a40ed844a 0x3ce06a8847016e) (w 0x32e07980cb01c5 0x105c21f8a05146d 0x5640b188610f0a 0x175404380df02de))) (q (q (w 0x35442380cb026e 0x9b40c48230810f 0x32e2a0823d047e 0x7ac3fa80311099) (w 0x17206fc2550a36 0x222c36e854d039a 0x2784084801c80bb 0x241c218841f0956)) (q (w 0x11ec208870b0daa 0x1fcc01787f481e7 0x106c20b84110e96 0x1d2c10480e681f3) (w 0xecc50d40e7827e 0x8c19082490e0e 0x100c200858507a6 0x21430840fb8f4a)))) (q (q (q (w 0x3f62fc85d105f2 0x34e069848707f1 0x1cc400e81470955 0x10f436a80d1054e) (w 0x25c03788030e16 0x1ff43fc85150002 0x1fcc22880f90be2 0x1d2c12d87ed03ee)) (q (w 0xa843344103813e 0x200c03784c7037e 0x85c0fd410b8002 0x127418f80fb01c2) (w 0x149404f874b08a2 0x17c408184cf021a 0x504051897e81c3 0x4c2051c3c5087a))) (q (q (w 0x28c3c681590566 0x12743f7873100f6 0x1ee3fa87ed01f2 0x1f404881e10249) (w 0x87c02c80370112 0x38403d83bf02d6 0x13cc3d2810d06de 0x7dc3f984510be2)) (q (w 0x27c3a5825b0fda 0x40c29284cf00c6 0x268a01bc0011006 0x29c037810b063e) (w 0xde22880f9006e 0x18e0d381570e0d 0x77c1508987048e 0x1fd423d85f110fe)))))))) (q (q (q (q (q (q (q (w 0xbc0ec880308a2 0x17a4267809f0e96 0x204053406f806e 0x1c04449806e80f7) (w 0x114407c807b0bea 0xbc0ec88030ba2 0x1be04f874b006e 0x92c123822d00c5)) (q (w 0x1bc28a84c70542 0x3e42f887a5090a 0x200c22887f508f6 0x1d2c01b802f03b2) (w 0xbe3e9803d013e 0x54c021893703f9 0x1fcc3b680b50eda 0x129c1ad860c806f))) (q (q (w 0x82408d403d8882 0x1d2c09b8141027a 0x11f407c81ff0956 0xfd409d87ec8087) (w 0x10f422287f30eda 0x18e1f981d91006 0x18c02182cd0029 0x10e264802f0ff6)) (q (w 0x17d4031c02f05a1 0x10c368890700df 0xfcc0ec88030ba2 0x10f44ba404381f2) (w 0x1ee38586d50056 0x3e40a080630bea 0x1fd402581f70fe6 0x39c25540638086)))) (q (q (q (w 0x1fcc21e806301f2 0x120402187f50096 0x7dc07c806e80c7 0x1be02187f50096) (w 0x1c2c36a80630055 0xb342fa402b80de 0x4dc03d806e80c7 0x1fd402587f30056)) (q (w 0x126a015c0f90086 0x1322021c21f077e 0x200c222843d006e 0xde015878d0002) (w 0x1844026806101e5 0x1ff406685f9007a 0xfd401787fb0fde 0x1894381888b0056))) (q (q (w 0x200c2e887011126 0x1c2c36a84a70002 0xde01b847b01f2 0x21408483c701ed) (w 0xbe43088573009a 0x3342fc88bf10fe 0x1fbc25584a707e2 0xac07c802f0ff6)) (q (w 0x224c381888b1172 0x174438586d50e02 0x1fd402587f3087a 0x440183f5006e) (w 0xacc01b87f502ca 0xfd43f6802b0f1a 0x200c2e880628057 0x1fec01580f90002))))) (q (q (q (q (w 0x27e2000c227005e 0x2574075402b83ca 0x2bc365402f8f2a 0x10c26b40379256) (w 0x1c40d9802b0052 0x14c36581a10032 0x2bc05f85b10b76 0xacc4958247049e)) (q (w 0x6ca00cc7b706f6 0x23401b4029933a 0x643ca402b8222 0x4f41cc87550e72) (w 0x202c09b8145028e 0x1b544f484ab094e 0x21243bb843f082e 0xae0ac802a8033))) (q (q (w 0xde05481c30435 0x10e2f3828d085e 0xde14685e7006d 0x4dc15082c31145) (w 0x2124171815912ba 0xa3401b82db0086 0x212420b87b70c66 0x20ea021c7b70086)) (q (w 0xef2021c043020a 0x94425404b91a6 0x10b43db80430ba6 0x10e14686330096) (w 0x21ec029c0df13c1 0x14c1af887a80c3 0x14e2df80610186 0x2030c1b30001)))) (q (q (q (w 0x97c3f54063851a 0x1c6043806f8ec6 0xcb203dc43f108d 0xdc171407d844a) (w 0x16c4224081851a 0x15403c4085805a 0x6da02ac48b097e 0x211424b8079882e)) (q (w 0x93c163848101de 0x411281370be6 0x21a42e981630f06 0x241c04b87e88113) (w 0x21dc22284ab0da2 0x214c208808508fa 0x1e0c09b88690112 0x99c1af408982c6))) (q (q (w 0x5442288d70126 0x23600080310116 0xd7a048c98d10a5 0x211446b80510db6) (w 0x22c0488015011a 0x2c044803100d2 0x1943f440898002 0x122442f808900cb)) (q (w 0x1a426280148113 0x3bc16e88450fd2 0x21431c83970366 0x894005805510a6) (w 0x122400080650017 0x122400040558112 0x1e6c03281590016 0xfc19a400b80aa)))))) (q (q (q (q (q (w 0x173c005403f808a 0x8942f68160808b 0x86c2af857e80ab 0xd0415681130562) (w 0x30408f807480cb 0x131c28684ab007a 0x1c0444985f90902 0xbe40e8870b0daa)) (q (w 0x17542fa87031116 0x203ac43d082e 0xa34025408593e6 0x12cc2a7404b8c66) (w 0x18fa044c35b074a 0x93a045c28b02aa 0xa2c045821b038e 0x1dfc00e408b8566))) (q (q (w 0x22c3be876b0a36 0xaf401885eb0ed2 0x1e2045c5d10002 0x21c3b1408d8baa) (w 0x1d5441a87428123 0x7400a8481013f 0x105c3ae85d1057a 0x1d044f98753087a)) (q (w 0xc4272401d8002 0x76000801d09ee 0x27e240847b013d 0x1b5417c803d0181) (w 0x1c2c079888b1126 0x9e413887030e02 0x174420889e10bea 0x1d52051c4450bf2)))) (q (q (q (w 0x1a427280a3131a 0x1d1c01382bd0062 0x404f801d0eba 0x23dc03b8040814f) (w 0x1e43a985ed0796 0x17cc41a8743027a 0x29c27b80a30eaa 0xaf43ae801d013e)) (q (w 0x762e880270002 0xc4203bc1770299 0x1dc465803f0042 0x17cc1268a071246) (w 0x6440bc4021844a 0xc841d481fa80f3 0x281c49180770042 0x8611285f3049a))) (q (q (w 0x27e09b855109c5 0x1a407780790041 0x281c12781c90366 0x17cc41a89230043) (w 0x146c0554079844a 0x1a5413082ab01be 0x18f40da85f50d1e 0x7c40e8867b120e)) (q (w 0xa8413186d10a62 0x12ac459888f0d8a 0x174400082bd095a 0x14c02a40a78bf2) (w 0x30c0ab826d0082 0x21ec3ee85ed01de 0x1e411280a70822 0x1dd2020c001003a))))) (q (q (q (q (w 0x233c07181630126 0x104216843d088a 0x1e44ae80d1013e 0x772020c001003a) (w 0x233c3ba816301ea 0x4216843d088a 0x131c18b89e080a7 0x16401482288127)) (q (w 0xa60ac821f077e 0x146c04581470e75 0x22204fc0030662 0x22c0e880cd028e) (w 0x70c17c84a709a6 0x86c44588930daa 0x1c0c380870b04da 0x27c2fa89e10126))) (q (q (w 0x93c2d885d1008a 0x415982470306 0x38c23980dc8113 0x3c4029408b882e) (w 0x564216843d088a 0x19ec04480a680a7 0x56404581c50052 0x16c4123818300a6)) (q (w 0x1e402082b3049e 0x41128045003a 0x11dc03f40298b9e 0x400e80410052) (w 0x1dd200ec0450b9e 0x242014c43d088a 0x7600082d3003a 0x20f4061815700a9)))) (q (q (q (w 0xd7a020c38d002a 0x542df883d0186 0xc40348459049e 0x82020c7bb0082) (w 0x10442485f3106a 0x52010c7bb044a 0x84064404188b2 0x42e78045003a)) (q (w 0x7b42938064803b 0xd242c040218766 0x87419a8527009e 0x5cc17e83bf0b3a) (w 0x843288105011e 0x4e406b81990aba 0xb6c4e189cb022a 0xdc0258973004a))) (q (q (w 0xa344aa89510102 0x7408086330bce 0x173c0228001044a 0x106c20b8752803b) (w 0x96244801c8043 0x2fc05782450075 0xac45084037844a 0x1162ed817c8077)) (q (w 0xec41d3827700cd 0x2600485948097 0x4e009800f0171 0x4a004c00f0011) (w 0x2007c45308ca 0x1d44f040138516 0x2027c417087a 0x32c0004053818e))))))) (q (q (q (q (q (q (w 0x19605d800080ab 0x2033c24f0001 0x30c00040758512 0x1fe057800080f3) (w 0x2040c0bf0001 0x17ac00040898bda 0x24e11280008117 0x204fc1930001)) (q (w 0x54400040a792c2 0x2ae33a80008153 0x2057c9eb0001 0x9fc0004047808e) (w 0x2e61578000816b 0x205dca070001 0x254400040bf931a 0x30e4aa80008183))) (q (q (w 0x2063c8f10001 0x20d400040c982fe 0x33644e80008197 0x2068c4c30001) (w 0x41400040838106 0x37606e800081af 0x206fc9b10001 0xa1c00040e1897e)) (q (w 0x39e522800081c7 0x2075c4b70001 0x3d40004017802e 0x3ce22d800081e3) (w 0x2077c0ef0001 0xa5c00040f583a6 0x3e60ed800081ef 0x2047c08f0001)))) (q (q (q (w 0xc4000406980d2 0x33e06780008063 0x2076c0ed0001 0x3540004087810e) (w 0x3a6074800081ab 0x203ec07d0001 0x640004037806e 0x24604880008033)) (q (w 0x2021c0430001 0x1c4000402b8056 0x60f3800080e3 0x14740588129031d) (w 0x1c0c36e88b90baa 0x15b431685a9110a 0x1c04449862f0ade 0x276225809c81f7))) (q (q (w 0x2022080c5cf1091 0x16c05b410384b6 0x364115824a80b7 0x36609e8974816f) (w 0x402082c5cf10f5 0x8c0724109887a 0x1edc03c812f06be 0x43603480668217)) (q (w 0x2134290856b0065 0x10fc0828031003a 0x202c2e788491076 0x1f743ca810b07ea) (w 0x24ac03287770056 0xce1fa880b02d6 0x17e417c89bb0c21 0xe84429804310aa))))) (q (q (q (q (w 0x11fc23c84b10746 0x1ddc00c843f028e 0x21242ea881f109e 0x1c2c36a87031116) (w 0x17d428b801c821f 0xc4078884d021e 0x20ec2ea84d30126 0xfd440581050b9e)) (q (w 0xce01987390216 0xcd418e815705e1 0xc1c09780730046 0xc9c01f824c821f) (w 0xcf419a8525021e 0xf2c2e585bf060e 0xfe09780730046 0x842087c36708e1))) (q (q (w 0x43c2e880f10072 0x10b41cc802d01aa 0xe2419c850f0216 0x122406883670012) (w 0xf2c011803f0096 0xc1c03985cb079a 0x12240554009825e 0x1aa004c3070012)) (q (w 0x9b4063402385a6 0xfe03482468073 0x10da025c47b0145 0x1224034406b8902) (w 0x12a403440738e8e 0x17cc11b800e8147 0x3e01687550796 0x7c3ad819b02f5)))) (q (q (q (w 0xf9c06282ef02d2 0x3c1e5874711ee 0x12042f2802d0eaa 0x624061400f8ec2) (w 0x1ac41280b101f6 0x1c0c38086dd1126 0x9c3b088f90092 0x1d642ef84810eba)) (q (w 0x9200fc5cf0eae 0x1d5c010801f0b06 0x3a00fc7530b9e 0x173c3ab80250b06) (w 0xa84039801f0eb2 0x1bf2007c2b30e86 0x23c06f83cb11ee 0x1044254875500c2))) (q (q (w 0x1c844838003012e 0x173c3ab848110fe 0x1d0c15882a10e8e 0x1d6400787630566) (w 0x13a00fc7470146 0x1cc2e7875709ee 0x3c3b1801f0ea6 0x3e01382b30e86)) (q (w 0x7e014807b0f09 0x44c02a8a111099 0x11c42a842d00c2 0x24c06b8001018e) (w 0xcc42585d30f6e 0x202c08280790112 0x7aa000c80b003a 0x24e400e40218066)))))) (q (q (q (q (q (w 0x17d438181091116 0xaf400085d30042 0x278202ac0331096 0x22401080010072) (w 0xaf402a883b00f2 0x111407587768073 0xe601c8033085a 0x1ddc4ae80a10e71)) (q (w 0x1560b1815902d6 0x15401780cf1075 0x1b543ca80ff0e72 0x174c01085f50e16) (w 0x10c42980331096 0xaf4000803910aa 0x1560738776805f 0xbe01c8855005e))) (q (q (w 0x129c1d1802b0e71 0x1c2c36a80eb085a 0x8415e80010bea 0x214c019884b0ba6) (w 0xbc01c88550086 0x1ae06b883a805f 0x215424e802f0032 0x842fa870b0072)) (q (w 0x4019884b0ba6 0xac4ae4019857a 0x10fc03540198032 0x1ce41d181470972) (w 0x215402188530032 0x212c2e980210072 0x15415e80010066 0x6080803910aa)))) (q (q (q (w 0x334177832105fd 0x3dc00480f50192 0x2fa00cc3cb015e 0xac403b402180d2) (w 0x14449180ed017e 0xd92015c00100ae 0x1e407480370a56 0x39403485830102)) (q (w 0x248c2f980bf003a 0x21a000c02b0002 0x7c00b402b8182 0x7e41e883f108a) (w 0x7c017c4970029 0x3bc04583f310f6 0x182c0008093018e 0x7e4a281170056))) (q (q (w 0x7c015c5830039 0xde07b87b2803f 0x10201cc5210029 0x1eec41e80610076) (w 0x106049801f0002 0x18401d80bd13c1 0x1044049826d006e 0x18c04380290002)) (q (w 0x72009c01f0026 0x10400180130072 0x3d403340138002 0x3dc03a81130012) (w 0x4e4a2801f0026 0x1c744d0812d007d 0x11ec01a85a30b4a 0x15ac00a883d10f6))))) (q (q (q (q (w 0x4c03c83f30a32 0x173c00080db0546 0x146c00a401f8006 0x7600f801c8053) (w 0x173c00580390005 0x912000c02b0002 0x406e88410126 0x600e801300f2)) (q (w 0x2e0a481430ec9 0xad2009c0010a59 0x174c02e401d8ba2 0x96c00086b6803f) (w 0x25437e402b84aa 0x203c0048808806b 0xd40158002806f 0x37c07c86fe8057))) (q (q (w 0x17341f28098806b 0x8b412484270852 0x100c37f82ff05ea 0x1eec184830102d2) (w 0xe61e588f70be6 0xd201dc8cb0351 0xf2c47b80210072 0x20343dd84151092)) (q (w 0xd612b8419107a 0x1d5c01cc4890001 0x203201ac80d006a 0xfd401a403f8072) (w 0xfe1fa803e806b 0x2022020c07f0171 0xfc3ab40438426 0x203c0008758807f)))) (q (q (q (w 0x97c000875280a3 0x34015405584aa 0x1e3a003c011000e 0x2e005876f027a) (w 0x3600380a5016d 0x2d2008c8fd0ea5 0x1c17e4057800e 0x18600388e280bb)) (q (w 0x82031c0070219 0x104c01a4007800e 0x19e11988608043 0x1ba00cc4890031) (w 0x1c01140698012 0x1d52035c4890012 0x1a4016806b05a6 0x122400340098012))) (q (q (w 0x1a62448030800f 0xce24480330ea9 0x17cc00c80630e99 0x1224001803304b6) (w 0x134c000803680c7 0x1d0201bc48907aa 0x1d6c042851b0096 0xfc01b875d0046)) (q (w 0x18c12d80050062 0x122400480270006 0x4405400985a6 0x14a000c4890eaa) (w 0x122403f40238912 0xde24480808063 0x22a01fc4890111 0x122404940538912))))))))) (q (q (q (q (q (w 0x1ae244809e80c7 0x2a2037c489014d 0x122402340738912 0x15e2448056808f) (w 0x20a03ac4890175 0x122407040778912 0x1fe24480e280f7 0x4a040c4890891)) (q (w 0x122400b40138912 0x20e24480f2802f 0x3b2043c4890171 0x122407e40898912) (w 0x1f6244807c8117 0x1c2047c4890121 0x122402540718912 0x21624480848097))) (q (q (w 0x192048c4890195 0x122403c40658912 0x106244804080f3 0xaa028c48900a1) (w 0xae239864300f6 0x1d6a03dc4170069 0xa600180690052 0x2440480390ea5)) (q (w 0x2c046409387ea 0x120402780650026 0x1e3c40680870a36 0x1a402980391022) (w 0x24c01383f50006 0x2c003874c8017 0xcc00285f307ea 0x146c02140058006)))) (q (q (q (w 0xfcc01480391022 0xfd400180690012 0x27440c40078126 0x2434136805700f6) (w 0x17404d806f0ede 0x104039806b00ee 0x1d428d807f001a 0x1404888110e9a)) (q (w 0x24c00380330be6 0xc034806300a6 0xa002c2d307ea 0x202440580190b36) (w 0xfd4405400787ea 0xf64030819c8013 0x16404d8031006e 0x51c1cc873300da))) (q (q (w 0x2e21f84ab094e 0x1d450f803b0111 0x6c015400d8be6 0x20140838081009e) (w 0x2c3c740138e9a 0x32005c43f01b2 0x4c3b7800b08ee 0x1c0c38588b90daa)) (q (w 0x1d34001851f012e 0x20341698005101e 0x24003807b07ea 0x17cc007824a800f) (w 0x1c01c825f00c6 0xb4c00040098006 0x60048007057a 0x1e000802d011d))))) (q (q (q (q (w 0x1c12c802d1031 0x16c08180030002 0x662003c0010006 0x18c03e80470ce6) (w 0x7c4445808b085a 0x131c025801d0e06 0x21e428f809700f2 0x96c40788130e9a)) (q (w 0xc23d83f3004e 0x1401f80070002 0x10a003c00304be 0x96c002880f0a3e) (w 0xc00083f3000e 0x260168070800f 0x7a005c025000d 0xf4322804d01a6))) (q (q (w 0x14c4487805f0a1a 0x189444986d503e2 0x19ac263801d1116 0x147438187010e16) (w 0x182c23d80b30092 0x142a085d90bf2 0x260048000801b 0x147402580850e81)) (q (w 0xaf401380510eba 0x1dea007c0050072 0x219424b80850096 0x3400282bd104e) (w 0x160c000800f0042 0x2600480070016 0x402d80550005 0x5a001c009000e)))) (q (q (q (w 0x4420580450136 0xe415e80510ea6 0x20fa007c0050c16 0x160c0068005005e) (w 0x24001800f0042 0xe000800b000e 0x1e00180670001 0x94004c0030421)) (q (w 0x8c04180088017 0x14742fa80ad0ef2 0xfc42d8823006a 0x215c003800b0bb2) (w 0x52003c0050006 0x1c41e800b0a3a 0x14000800310ae 0xb9e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h60 h63 h64 h75 h84 h91 h100 h108
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2653949 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),(R (R Z2218 u75 75) u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z376,Z1530,(R u63 Z2392 63),Z3519⟩,⟨(R Z668 u69 69),(R u100 Z1749 100),Z2627,Z3858⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),(R Z2858 u127 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1231 u84 84),(R u101 Z2304 101),Z3208⟩,⟨Z472,Z1553,Z2439,Z3635⟩,⟨Z730,(R u100 Z1800 100),(R u60 Z2665 60),Z3883⟩,⟨(R u91 Z979 91),Z2026,Z2911,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1339,Z2343,Z3319⟩,⟨Z500,Z1614,(R Z2482 u108 108),Z3716⟩,⟨Z786,(R u101 Z1889 101),Z2764,Z3918⟩,⟨(R u85 Z1068 85),Z2061,(R u121 Z2938 121),Z4003⟩⟩,⟨⟨⟨Z262,Z4139,Z262,Z262⟩,(R u28 (R Z1415 u27 27) 28),Z2370,Z3412⟩,⟨(R (R Z613 u75 75) u108 108),(R Z1657 u92 92),Z2580,Z3780⟩,⟨Z814,(R u37 Z1913 37),Z2796,Z3936⟩,⟨(R u85 Z1110 85),Z2150,(R u57 Z2956 57),(R Z4026 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1194,(R Z2222 u75 75),(R Z3155 u127 127)⟩,⟨Z404,Z1537,Z2409,Z3534⟩,⟨Z674,(R u100 Z1753 100),Z2642,Z3862⟩,⟨Z883,(R u101 Z1985 101),Z2871,Z3962⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4088,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z478,(R u63 Z1573 63),Z2457,Z3661⟩,⟨Z747,(R u100 Z1847 100),(R u100 Z2685 100),Z3896⟩,⟨(R Z985 u84 84),(R u100 Z2043 100),(R u57 Z2923 57),Z3988⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R (R u91 Z1389 91) u92 92),Z2347,Z3326⟩,⟨Z505,Z1636,(R Z2487 u108 108),Z3737⟩,⟨Z793,(R u101 Z1894 101),Z2768,(R Z3922 u84 84)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨⟨Z305,Z4144,Z305,Z305⟩,(R u85 Z1488 85),Z2375,Z3427⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 (R u1 Z1672 1) 37),Z2589,Z3816⟩,⟨Z819,(R u101 Z1934 101),Z2806,Z3942⟩,⟨(R u21 Z1131 21),(R Z2165 u108 108),(R u121 Z2980 121),(R Z4030 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,(R u60 Z2229 60),(R Z3181 u64 64)⟩,⟨(R u1 Z414 1),Z1541,Z2417,Z3586⟩,⟨Z697,Z1763,Z2648,Z3868⟩,⟨Z926,(R u101 Z1996 101),(R Z2885 u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1299 28),Z2332,Z3304⟩,⟨Z489,(R u91 Z1584 91),(R Z2461 u64 64),Z3668⟩,⟨(R Z771 u75 75),(R u100 Z1860 100),(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R u28 Z1007 28),(R u100 Z2048 100),(R u121 Z2930 121),Z3995⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4128,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u91 (R Z1393 u75 75) 91),Z2358,Z3331⟩,⟨Z510,Z1646,Z2537,Z3760⟩,⟨Z798,(R u101 Z1901 101),Z2777,Z3927⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R u60 (R u57 Z2947 57) 60),Z4014⟩⟩,⟨⟨⟨Z331,Z4152,Z331,Z331⟩,Z1510,Z2379,Z3449⟩,⟨Z622,(R u101 (R u65 Z1698 65) 101),Z2593,Z3826⟩,⟨Z823,(R u101 Z1939 101),(R u63 Z2823 63),Z3947⟩,⟨(R u21 Z1144 21),(R Z2169 u108 108),(R u121 (R u91 Z3040 91) 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4077,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1222,(R u60 Z2239 60),Z3204⟩,⟨(R Z455 u75 75),Z1545,(R Z2432 u127 127),Z3613⟩,⟨Z721,(R u100 Z1796 100),Z2654,Z3876⟩,⟨(R Z932 u84 84),Z2011,Z2907,Z3976⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1335 u92 92),Z2339,(R (R Z3311 u124 124) u127 127)⟩,⟨Z496,(R u91 Z1596 91),Z2471,Z3707⟩,⟨Z778,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u85 Z1062 85),Z2052,(R u121 Z2934 121),Z3999⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4134,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u28 Z1411 28),Z2366,Z3339⟩,⟨(R Z533 u27 27),(R Z1653 u92 92),Z2562,Z3764⟩,⟨Z809,(R u37 Z1907 37),Z2792,Z3932⟩,⟨(R u85 Z1106 85),Z2139,(R u57 Z2951 57),(R Z4021 u84 84)⟩⟩,⟨⟨(R Z348 u69 69),Z1520,(R u63 Z2385 63),Z3501⟩,⟨Z648,Z1729,(R Z2615 u59 59),Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,Z2839,Z3952⟩,⟨(R u85 Z1166 85),(R Z2193 u59 59),(R u63 (R u57 Z3106 57) 63),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,(R (R Z2219 u75 75) u108 108),(R u121 Z3137 121)⟩,⟨Z377,Z1532,(R u63 Z2394 63),Z3521⟩,⟨(R Z669 u69 69),(R u100 Z1750 100),Z2630,Z3859⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z2859,Z3957⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4085,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1256 u27 27),(R u101 Z2307 101),Z3209⟩,⟨Z474,(R u63 Z1557 63),Z2440,Z3644⟩,⟨Z738,(R u100 Z1801 100),Z2674,Z3885⟩,⟨(R u91 Z980 91),Z2031,(R u57 Z2915 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1340 u92 92),Z2344,Z3321⟩,⟨Z501,(R Z1630 u64 64),(R Z2483 u108 108),Z3718⟩,⟨Z787,(R u101 Z1890 101),Z2765,Z3919⟩,⟨(R u85 Z1069 85),Z2064,(R u121 Z2939 121),Z4004⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R u21 Z1449 21),Z2371,Z3420⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z1658 u92 92),Z2583,Z3784⟩,⟨Z815,(R u37 Z1915 37),Z2797,Z3938⟩,⟨(R u85 Z1111 85),Z2161,(R u121 Z2977 121),(R Z4027 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,Z2224,Z3158⟩,⟨Z405,Z1538,Z2412,Z3546⟩,⟨Z677,(R u100 Z1754 100),Z2644,Z3863⟩,⟨Z896,(R u101 Z1986 101),(R Z2880 u64 64),(R Z3963 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2325,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z480,(R Z1574 u27 27),(R Z2458 u64 64),Z3663⟩,⟨Z748,(R u100 Z1848 100),(R (R Z2695 u84 84) u124 124),Z3897⟩,⟨(R u28 Z991 28),(R u100 Z2044 100),(R u57 Z2924 57),Z3990⟩⟩,⟨⟨⟨Z153,Z4125,Z153,Z153⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2348,Z3327⟩,⟨Z506,Z1640,Z2488,Z3756⟩,⟨Z795,(R u101 Z1895 101),Z2770,Z3923⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),(R u121 Z2944 121),Z4009⟩⟩,⟨⟨⟨Z308,Z4146,Z308,Z308⟩,Z1496,Z2376,Z3428⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z2590,Z3820⟩,⟨Z820,(R u101 Z1936 101),(R u63 Z2811 63),(R Z3943 u84 84)⟩,⟨(R u21 Z1133 21),(R Z2166 u108 108),(R u121 Z2981 121),(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1204,Z2230,(R Z3184 u64 64)⟩,⟨(R u65 Z437 65),Z1542,Z2421,Z3598⟩,⟨Z702,Z1765,(R u60 Z2649 60),Z3873⟩,⟨Z927,(R u101 Z1998 101),Z2888,Z3968⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1302 28),Z2333,Z3305⟩,⟨Z491,(R u91 Z1585 91),Z2463,Z3670⟩,⟨(R Z773 u75 75),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3903⟩,⟨Z1012,(R u100 Z2049 100),(R u121 Z2931 121),Z3996⟩⟩,⟨⟨⟨Z178,Z4129,Z178,Z178⟩,(R u60 (R u28 Z1407 28) 60),Z2361,Z3333⟩,⟨Z519,Z1647,Z2541,Z3761⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),Z2778,Z3929⟩,⟨Z1102,(R u121 Z2106 121),(R u60 (R u57 Z2948 57) 60),(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z334,Z4155,Z334,Z334⟩,Z1515,Z2380,Z3458⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),Z2594,Z3827⟩,⟨Z825,(R u101 Z1940 101),(R u63 Z2824 63),Z3948⟩,⟨(R u85 Z1156 85),Z2170,(R u121 (R u91 Z3041 91) 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1223,(R u60 Z2242 60),Z3205⟩,⟨Z459,Z1546,(R Z2434 u127 127),Z3619⟩,⟨Z723,(R u100 Z1797 100),(R u60 Z2656 60),Z3880⟩,⟨Z936,Z2019,Z2908,Z3977⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1336 u92 92),Z2340,(R (R Z3315 u124 124) u127 127)⟩,⟨Z497,(R Z1603 u127 127),Z2476,Z3708⟩,⟨Z779,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨(R u85 Z1064 85),(R u100 Z2054 100),(R u121 Z2935 121),Z4000⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4135,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u60 (R u28 Z1412 28) 60),Z2367,Z3341⟩,⟨Z565,(R Z1654 u92 92),Z2563,Z3775⟩,⟨Z810,(R u37 Z1908 37),Z2793,Z3933⟩,⟨(R u85 Z1107 85),Z2140,(R u57 Z2952 57),(R Z4023 u84 84)⟩⟩,⟨⟨(R Z349 u69 69),Z1521,(R u63 Z2388 63),Z3508⟩,⟨Z654,Z1731,(R Z2616 u59 59),Z3833⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z2842,Z3953⟩,⟨(R u85 Z1167 85),Z2207,(R u57 Z3111 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R (R Z2220 u75 75) u108 108),(R u121 Z3138 121)⟩,⟨Z401,Z1533,(R u63 Z2399 63),Z3524⟩,⟨(R Z670 u69 69),(R u100 Z1751 100),Z2636,Z3860⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z2860,Z3959⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4086,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2313 101),Z3210⟩,⟨Z475,(R u63 Z1563 63),Z2444,Z3645⟩,⟨Z741,Z1811,(R u100 Z2676 100),Z3886⟩,⟨Z981,(R Z2034 u36 36),(R u57 Z2916 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1385 91),Z2345,Z3323⟩,⟨Z502,Z1634,(R Z2484 u108 108),Z3719⟩,⟨Z790,(R u101 Z1891 101),Z2766,Z3920⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u121 Z2940 121),Z4006⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,(R u85 Z1475 85),Z2372,Z3424⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1659,Z2586,Z3787⟩,⟨Z816,(R u101 Z1932 101),Z2802,Z3940⟩,⟨(R u85 Z1112 85),Z2163,(R u121 Z2978 121),(R Z4028 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u60 Z2226 60),(R Z3179 u64 64)⟩,⟨Z406,Z1539,Z2413,Z3561⟩,⟨Z681,Z1757,Z2646,Z3864⟩,⟨Z898,(R u101 Z1987 101),(R Z2881 u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2329,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z486,(R u91 Z1580 91),(R Z2459 u64 64),Z3665⟩,⟨Z749,(R u100 Z1854 100),Z2700,Z3899⟩,⟨(R u28 Z994 28),Z2045,(R u57 Z2926 57),Z3991⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2349,Z3328⟩,⟨Z507,Z1641,(R u57 Z2490 57),Z3758⟩,⟨Z796,(R u101 Z1896 101),Z2771,Z3925⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R u121 Z2945 121),Z4010⟩⟩,⟨⟨⟨Z309,Z4149,Z309,Z309⟩,Z1500,Z2377,Z3430⟩,⟨Z619,(R u37 (R u1 Z1678 1) 37),Z2591,Z3823⟩,⟨Z821,(R u101 Z1937 101),(R u63 Z2814 63),Z3944⟩,⟨(R u21 Z1140 21),(R Z2167 u108 108),(R u121 Z2982 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1216,(R u60 Z2233 60),Z3199⟩,⟨(R u65 Z440 65),Z1543,Z2426,Z3608⟩,⟨Z710,(R Z1787 u36 36),Z2651,Z3874⟩,⟨Z929,(R u101 Z1999 101),Z2903,Z3971⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4096,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1322,Z2335,Z3306⟩,⟨Z492,Z1587,Z2465,Z3690⟩,⟨(R Z775 u75 75),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3905⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2050 100),(R u121 Z2932 121),Z3997⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4131,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u60 (R u28 Z1409 28) 60),Z2362,Z3335⟩,⟨Z525,Z1648,Z2547,Z3762⟩,⟨Z806,Z1905,Z2790,Z3930⟩,⟨(R u85 Z1103 85),Z2117,(R u60 (R u57 Z2949 57) 60),(R Z4019 u84 84)⟩⟩,⟨⟨⟨Z335,Z4159,Z335,Z335⟩,Z1516,Z2381,Z3467⟩,⟨Z645,(R u101 (R u65 Z1704 65) 101),Z2600,Z3828⟩,⟨Z827,(R u101 Z1941 101),Z2829,Z3950⟩,⟨(R u85 Z1157 85),Z2179,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,Z2276,Z3206⟩,⟨Z463,Z1550,Z2435,Z3620⟩,⟨Z724,(R u100 Z1798 100),(R u60 Z2658 60),Z3881⟩,⟨Z943,Z2020,Z2909,Z3979⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1337 u92 92),Z2341,Z3317⟩,⟨Z498,Z1606,Z2477,Z3710⟩,⟨Z781,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3913⟩,⟨(R u85 Z1065 85),(R u100 Z2055 100),(R u121 Z2936 121),Z4001⟩⟩,⟨⟨⟨Z258,Z4136,Z258,Z258⟩,(R u60 (R u28 Z1413 28) 60),Z2368,Z3390⟩,⟨(R u28 Z575 28),(R Z1655 u92 92),Z2565,Z3776⟩,⟨Z811,(R u37 Z1911 37),Z2794,Z3934⟩,⟨(R u85 Z1108 85),Z2141,(R u57 Z2953 57),(R Z4024 u84 84)⟩⟩,⟨⟨(R Z352 u69 69),Z1527,Z2389,Z3515⟩,⟨Z660,Z1732,(R Z2618 u59 59),Z3835⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),(R Z2854 u127 127),Z3954⟩,⟨(R u85 Z1168 85),Z2213,(R u57 Z3112 57),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1192,(R (R Z2221 u75 75) u108 108),(R u121 Z3150 121)⟩,⟨Z403,Z1536,(R u63 Z2401 63),Z3525⟩,⟨Z671,(R u100 Z1752 100),Z2641,Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),Z2862,Z3961⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1268 121),(R u101 Z2316 101),(R u63 Z3226 63)⟩,⟨Z477,(R u63 Z1569 63),(R Z2456 u64 64),Z3651⟩,⟨Z746,Z1817,(R u100 Z2679 100),Z3895⟩,⟨(R u91 Z982 91),(R u100 Z2042 100),(R u57 Z2917 57),Z3987⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4122,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2346,Z3325⟩,⟨Z504,Z1635,(R Z2486 u108 108),Z3735⟩,⟨Z792,(R u101 Z1892 101),Z2767,Z3921⟩,⟨Z1076,(R u57 Z2070 57),(R u121 Z2941 121),Z4007⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4143,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1481 85),Z2374,Z3425⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u37 (R u1 Z1666 1) 37),Z2588,Z3810⟩,⟨Z817,(R u101 Z1933 101),Z2803,Z3941⟩,⟨Z1129,(R Z2164 u108 108),(R u121 Z2979 121),(R Z4029 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,Z2227,(R Z3180 u64 64)⟩,⟨(R u1 Z408 1),Z1540,Z2415,Z3583⟩,⟨Z693,Z1758,Z2647,Z3866⟩,⟨Z901,(R u101 Z1995 101),(R Z2884 u64 64),Z3966⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,Z2330,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z488,Z1582,(R Z2460 u64 64),Z3666⟩,⟨Z760,(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37),(R Z3900 u84 84)⟩,⟨(R u28 Z1000 28),Z2046,(R (R u57 Z2929 57) u59 59),Z3992⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4127,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2356,Z3329⟩,⟨Z509,Z1642,(R u121 Z2516 121),Z3759⟩,⟨Z797,(R u101 Z1898 101),Z2776,Z3926⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),Z2946,Z4013⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4150,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1504,Z2378,Z3446⟩,⟨Z621,(R u101 (R u65 Z1692 65) 101),Z2592,Z3825⟩,⟨Z822,(R u101 Z1938 101),(R u63 Z2815 63),Z3946⟩,⟨(R u21 Z1142 21),Z2168,(R u121 Z3039 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4075,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1217,(R u60 Z2235 60),Z3200⟩,⟨(R u65 Z441 65),Z1544,(R Z2429 u127 127),Z3611⟩,⟨Z715,(R Z1788 u36 36),(R u60 Z2652 60),Z3875⟩,⟨(R Z930 u84 84),Z2009,Z2906,Z3972⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1331,Z2336,Z3310⟩,⟨Z495,(R u91 Z1591 91),Z2470,Z3694⟩,⟨Z777,(R u100 Z1867 100),(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨(R u85 Z1060 85),Z2051,(R u121 Z2933 121),Z3998⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4133,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u60 (R u28 Z1410 28) 60),Z2365,Z3337⟩,⟨Z530,Z1652,Z2553,Z3763⟩,⟨Z808,(R u37 Z1906 37),Z2791,Z3931⟩,⟨(R u85 Z1105 85),Z2138,(R u60 (R u57 Z2950 57) 60),(R Z4020 u84 84)⟩⟩,⟨⟨⟨Z336,Z4163,Z336,Z336⟩,Z1519,Z2382,Z3471⟩,⟨Z647,Z1712,Z2613,Z3829⟩,⟨Z830,Z1957,Z2838,Z3951⟩,⟨(R u85 Z1159 85),(R Z2191 u59 59),Z3105,Z4041⟩⟩⟩,⟨⟨⟨⟨Z61,Z4083,Z61,Z61⟩,Z1228,Z2299,Z3207⟩,⟨Z466,Z1551,Z2437,Z3632⟩,⟨Z727,(R u100 Z1799 100),(R u60 Z2662 60),Z3882⟩,⟨(R Z957 u27 27),Z2025,Z2910,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1338 u92 92),Z2342,Z3318⟩,⟨Z499,Z1609,Z2481,Z3713⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),Z2753,Z3916⟩,⟨(R u85 Z1066 85),(R u100 Z2056 100),(R u121 Z2937 121),Z4002⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,(R u60 (R u28 Z1414 28) 60),Z2369,Z3399⟩,⟨Z602,Z1656,Z2567,Z3778⟩,⟨Z813,(R u37 Z1912 37),Z2795,Z3935⟩,⟨(R u85 Z1109 85),Z2143,(R u57 Z2954 57),(R Z4025 u84 84)⟩⟩,⟨⟨Z374,Z1529,(R u63 Z2390 63),Z3517⟩,⟨(R Z666 u69 69),(R Z1735 u36 36),(R Z2619 u59 59),Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),(R Z2856 u127 127),Z3955⟩,⟨(R u85 Z1169 85),(R Z2217 u108 108),(R u63 (R u57 Z3117 57) 63),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
