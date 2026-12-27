import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2724502 : Store4 := (node (node (node (node (node (lf 1106053) (lf 195719848296484) (lf 1106053) (lf 1106053)) (node (lf 1859747) (lf 3547567) (lf 1859747) (lf 1859747)) (lf 35738221977629) (lf 14027448519)) (node (node (lf 1122439) (lf 16980484269) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 15436316700) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 15101206673)) (node (node (lf 14429708439) (lf 2007251) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 1597622) (lf 1450033) (lf 1450033)) (lf 9445602263833815416992) (lf 16846151899)) (node (node (lf 35736342749213) (lf 208915598639164) (lf 35736342749213) (lf 35736342749213)) (node (lf 855785096552530086) (lf 2080982) (lf 855785096552530086) (lf 855785096552530086)) (lf 127008023109831) (lf 140202833862871))) (node (node (node (lf 1597587) (lf 1071984270166999206) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 3522869) (lf 125905424130181) (lf 125905424130181)) (lf 106115557187765) (lf 16040714439)) (node (node (lf 1122437) (lf 16040911055) (lf 1122437) (lf 1122437)) (node (lf 1925293) (lf 1597603) (lf 1925293) (lf 1925293)) (lf 140200551866551) (lf 14698602707)) (node (node (lf 118209782145159) (lf 2056371) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953460905) (lf 16912924796) (lf 12953460905) (lf 12953460905)) (lf 1613893) (lf 15101305051)) (node (node (lf 123708011454623) (lf 1153061709118554334) (lf 123708011454623) (lf 123708011454623)) (node (lf 855784546461073558) (lf 138553498501216) (lf 855784546461073558) (lf 855784546461073558)) (lf 127556637982856) (lf 140202699612375))) (node (node (node (lf 13221601413) (lf 15638257833) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 3449251) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 14027448465)) (node (node (lf 86321394720901) (lf 140203773452495) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685025453) (lf 1925283) (lf 12685025453) (lf 12685025453)) (lf 1441187619047702560) (lf 14765670596)) (node (node (lf 12349341846) (lf 2007269) (lf 12349341846) (lf 12349341846)) (node (lf 12550856883) (lf 1753283) (lf 12550856883) (lf 12550856883)) (lf 1613957) (lf 16980386013)) (node (node (lf 123708011454621) (lf 17249067261) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953526455) (lf 16913318012) (lf 12953526455) (lf 12953526455)) (lf 1794255) (lf 141302345474209))) (node (node (node (lf 11208417415) (lf 1958123) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 14362476560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 15101206733)) (node (node (lf 945853788618670227) (lf 1153052362329948336) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 15436415016) (lf 12819243183) (lf 12819243183)) (lf 106115557105825) (lf 122060220809414)) (node (node (lf 981886983952629915) (lf 17114816731) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 15302574180) (lf 846777897163571364) (lf 846777897163571364)) (lf 14430101703) (lf 9298167940976811278492)) (node (node (lf 8265006124671624773776) (lf 17249067201) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12819341499) (lf 15906513101) (lf 9445746397716005126304)))) (node (node (node (node (lf 1335429) (lf 9003056068993060733092) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3424553) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 14966989007)) (node (node (lf 9731907717) (lf 15906480301) (lf 9731907717) (lf 9731907717)) (node (lf 8560118009301034107016) (lf 123155906297886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117047) (lf 1761491)) (node (node (lf 12282159239) (lf 2007219) (lf 12282159239) (lf 12282159239)) (node (lf 35737416572945) (lf 1753270) (lf 35737416572945) (lf 35737416572945)) (lf 1614019) (lf 9224371956933029675162)) (node (node (lf 35736342732817) (lf 141304224522429) (lf 35736342732817) (lf 35736342732817)) (node (lf 855785096552530070) (lf 125359358771296) (lf 855785096552530070) (lf 855785096552530070)) (lf 8486466157489704943750) (lf 123710025162911))) (node (node (node (lf 873787397950718084) (lf 1071984270166769830) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436549) (lf 3408193) (lf 125906229436549) (lf 125906229436549)) (lf 106115557187741) (lf 13893165199)) (node (node (lf 11342520453) (lf 16040911023) (lf 11342520453) (lf 11342520453)) (node (lf 1532079) (lf 1753251) (lf 1532079) (lf 1532079)) (lf 140200551833775) (lf 14430134419)) (node (node (lf 10805764233) (lf 1728691) (lf 10805764233) (lf 10805764233)) (node (lf 11879653521) (lf 2080950) (lf 11879653521) (lf 11879653521)) (lf 1679557) (lf 16980353243)) (node (node (lf 10805813393) (lf 1153061709118554302) (lf 10805813393) (lf 10805813393)) (node (lf 106115288719541) (lf 17047486560) (lf 106115288719541) (lf 106115288719541)) (lf 127557309087880) (lf 140202699579599))) (node (node (node (lf 13221798021) (lf 1908965) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 3416479) (lf 127005875314855) (lf 127005875314855)) (lf 106115557073053) (lf 15101206735)) (node (node (lf 918828891648401540) (lf 9372022478413690945710) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992677) (lf 2080931) (lf 12684992677) (lf 12684992677)) (lf 1441187618913386528) (lf 16376365266)) (node (node (lf 12349259912) (lf 16443547829) (lf 12349259912) (lf 12349259912)) (node (lf 12282388627) (lf 15033983072) (lf 12282388627) (lf 12282388627)) (lf 15369609413) (lf 15101304989)) (node (node (lf 15100813457) (lf 141304359002337) (lf 15100813457) (lf 15100813457)) (node (lf 12416639145) (lf 2080998) (lf 12416639145) (lf 12416639145)) (lf 1794243) (lf 1153045214564942032))) (node (node (node (lf 13355901063) (lf 1925347) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 14027432081)) (node (node (lf 12282159251) (lf 1153052362061512880) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 12215287860) (lf 12819226791) (lf 12819226791)) (lf 9445602264933595545776) (lf 122060220809366)) (node (node (lf 121508719763613) (lf 17114816699) (lf 121508719763613) (lf 121508719763613)) (node (lf 1098981675520925874) (lf 1884374) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15503843527) (lf 123710025195735)) (node (node (lf 1351843) (lf 141304358772929) (lf 1351843) (lf 1351843)) (lf 12685107379) (lf 14832738501) (lf 1153045214564843680)))) (node (node (node (node (lf 1597573) (lf 128108608413863) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 16040730831)) (node (node (lf 9731907717) (lf 9298226494919463764140) (lf 9731907717) (lf 9731907717)) (node (lf 1433773) (lf 12080930868) (lf 1433773) (lf 1433773)) (lf 140200686117039) (lf 1794259)) (node (node (lf 14429642887) (lf 2056419) (lf 14429642887) (lf 14429642887)) (node (lf 12953460911) (lf 15033876576) (lf 12953460911) (lf 12953460911)) (lf 1630403) (lf 1810525)) (node (node (lf 53330676293649) (lf 9445872513900345131196) (lf 53330676293649) (lf 53330676293649)) (node (lf 828762948696850582) (lf 15436873824) (lf 828762948696850582) (lf 828762948696850582)) (lf 127557309087940) (lf 140202833862863))) (node (node (node (lf 11074084997) (lf 15638257893) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 3440961) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 8781650092566125265038)) (node (node (lf 1187977) (lf 17114718415) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430754) (lf 15033720928) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 140200551833759) (lf 14698569875)) (node (node (lf 12416376969) (lf 2072821) (lf 12416376969) (lf 12416376969)) (node (lf 12282405043) (lf 14362869824) (lf 12282405043) (lf 12282405043)) (lf 13758931077) (lf 14832853149)) (node (node (lf 12953329821) (lf 1153061709118423230) (lf 12953329821) (lf 12953329821)) (node (lf 12416639157) (lf 15436906596) (lf 12416639157) (lf 12416639157)) (lf 127557309071496) (lf 140202699579551))) (node (node (node (lf 11208302727) (lf 1908905) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 3441021) (lf 100617059360903) (lf 100617059360903)) (lf 9298023808194401697964) (lf 15101206733)) (node (node (lf 783713206245908614) (lf 1153052362330144944) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906349229) (lf 12215189544) (lf 15906349229) (lf 15906349229)) (lf 106115691421873) (lf 16376283332)) (node (node (lf 12349341832) (lf 2007221) (lf 12349341832) (lf 12349341832)) (node (lf 1482805) (lf 2080963) (lf 1482805) (lf 1482805)) (lf 13758931077) (lf 16980353229)) (node (node (lf 15101075617) (lf 141304359002305) (lf 15101075617) (lf 15101075617)) (lf 106115288703145) (lf 1053962173398220994) (lf 1013431976714698912))) (node (node (node (lf 13356032135) (lf 2056427) (lf 13356032135) (lf 13356032135)) (node (lf 1333091880732508196) (lf 14362574876) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 106115691405495) (lf 1843409)) (node (node (lf 14429642899) (lf 1153051262549885104) (lf 14429642899) (lf 14429642899)) (node (lf 16040452263) (lf 14362771508) (lf 16040452263) (lf 16040452263)) (lf 9445602264933595545760) (lf 118211594469526)) (node (node (lf 990879889489084556) (lf 2072701) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1098979476296319140) (lf 1925334) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15503909063) (lf 140202833862875)) (node (node (lf 1368227) (lf 17249050849) (lf 1368227) (lf 1368227)) (lf 12685107355) (lf 13758931085) (lf 1153045214430625952)))) (node (node (node (node (lf 1597575) (lf 1071984270166999238) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 3424565) (lf 95119098552453) (lf 95119098552453)) (lf 68723570810909) (lf 14966972615)) (node (node (lf 11342520453) (lf 17114718439) (lf 11342520453) (lf 11342520453)) (node (lf 1532077) (lf 1491107) (lf 1532077) (lf 1532077)) (lf 105015911309471) (lf 1728659)) (node (node (lf 14429905047) (lf 2056403) (lf 14429905047) (lf 14429905047)) (node (lf 12953460909) (lf 1884342) (lf 12953460909) (lf 12953460909)) (lf 1728707) (lf 68725987057693)) (node (node (lf 12953329823) (lf 9445872513900345000124) (lf 12953329823) (lf 12953329823)) (node (lf 855785096552431766) (lf 15772418144) (lf 855785096552431766) (lf 855785096552431766)) (lf 114362498449544) (lf 123710025097375))) (node (node (node (lf 13221568645) (lf 1908967) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 1712335)) (node (node (lf 1384585) (lf 17114718383) (lf 1384585) (lf 1384585)) (node (lf 11879686309) (lf 1884323) (lf 11879686309) (lf 11879686309)) (lf 9371810785588751483038) (lf 134155184259268)) (node (node (lf 10738647176) (lf 16980549813) (lf 10738647176) (lf 10738647176)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (lf 1876165) (lf 15101305037)) (node (node (lf 15100813469) (lf 1153061708313116862) (lf 15100813469) (lf 15100813469)) (node (lf 106115288719529) (lf 1925350) (lf 106115288719529) (lf 106115288719529)) (lf 1695949) (lf 1843297))) (node (node (node (lf 13355786375) (lf 1941739) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 3539325) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401632412) (lf 1712333)) (node (node (lf 7674566190327676371080) (lf 1071986469257216176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702695) (lf 14362673192) (lf 11879702695) (lf 11879702695)) (lf 106115691323553) (lf 16376365252)) (node (node (lf 120407060603027) (lf 17114833147) (lf 120407060603027) (lf 120407060603027)) (node (lf 169328817643556) (lf 15034138720) (lf 169328817643556) (lf 169328817643556)) (lf 15369543813) (lf 14832738461)) (node (node (lf 123708011454609) (lf 17249067233) (lf 123708011454609) (lf 123708011454609)) (lf 12953526453) (lf 14832771277) (lf 1153045214564941984))) (node (node (node (lf 9731907719) (lf 1941613) (lf 9731907719) (lf 9731907719)) (node (lf 8560118005452542083208) (lf 123155772080156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 1712273)) (node (node (lf 12282224791) (lf 2056437) (lf 12282224791) (lf 12282224791)) (node (lf 16040583343) (lf 15436513332) (lf 16040583343) (lf 16040583343)) (lf 9445602264933327044768) (lf 14832853147)) (node (node (lf 990895282853224588) (lf 208915598770236) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1098981675520925860) (lf 16913186940) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14430036103) (lf 123710025162959)) (node (node (lf 1466531) (lf 17248821441) (lf 1466531) (lf 1466531)) (lf 1548349) (lf 15906611405) (lf 15504023779)))))
set_option maxRecDepth 65536 in
private def p2724502 : Prog := (q (q (q (q (q (q (q (q (w 0x36606c824301bd 0x2b206fc0cd01c5 0xca08fc11f024a 0x7ac0dc403382fa) (w 0x69412681b2824b 0x6dc12081b082fb 0x6de02081ba8363 0x8fc17ac1510369)) (q (w 0x9d413342f7848e 0xa4c145426784ae 0xbee0ce81f285f3 0x38a143c291050d) (w 0xbe4142412d825a 0xbf60ae81bc85f3 0x99217fc14b035d 0x9540d9426584ae))) (q (q (w 0x6de0f681b68603 0xa12057c0af0159 0x75c0d841ed8526 0x4a405642858296) (w 0xa4e037804e8253 0x70a181c1890465 0xa9a02bc1ad00ae 0x6b603e807f01ca)) (q (w 0x70e13082870529 0x5b2101c14f0405 0x35a130c14b032e 0x41c0e381c38386) (w 0xa5612b8268850f 0x2b2141c2910505 0x37406d81270166 0x4f2093c0cd01be)))) (q (q (q (w 0xbe40984291823a 0x60411181748263 0xbe60a2823b046a 0x4ea182c25b0159) (w 0xa22183c0bb016e 0x42405642818502 0xc2605980da8513 0xc12185c12304d5)) (q (w 0x95c135421d843a 0xde011803684af 0x6ea098c13101ad 0xc401b43058346) (w 0xde07e81148063 0xa2207ec0c30265 0x2cc08b4115821a 0xa260d181b48167))) (q (q (w 0x5e611d81790469 0xc3609181e104d9 0x42e08581130159 0x392089c0c70159) (w 0x5b200ec01b003a 0x2ec04c430f833a 0x6f407280e3003a 0x3406e401d808e)) (q (w 0x484085431180aa 0xa42189c13f0282 0x31c06280ad0216 0x6540fe410b8626) (w 0xa460c981fa832b 0x6b20f1c1e303f5 0x15200ec01d008e 0x3e405941ad8052))))) (q (q (q (q (w 0x44a059c0dd01b6 0x4f40a0811d0242 0x4f609180e08227 0x2ba0a0c27b0619) (w 0x95414440af8172 0x8fe11f830a84f7 0x262144c0f9025d 0x9ac070822f044e)) (q (w 0x4a609581288617 0x38208bc0ab022d 0x2ec072412b817a 0xa2405dc0cd01be) (w 0xc2406e428981be 0x2ec09382888613 0x37a05dc0cd01b6 0x87413540df8246))) (q (q (w 0x2940558118824f 0xa2600781b48157 0x9bc136822f0439 0x33401f812c843b) (w 0x460088032825b 0x58a019c2190465 0x1f404c4163828a 0x85e10b82248133)) (q (w 0xc0a046c07b0119 0x3ac06f42258432 0x4b6076812c81bf 0x80a057c07b015d) (w 0x1ac018420384a2 0x8be12a81b48063 0x2a054c0a905f1 0x50c0054147828e)))) (q (q (q (w 0x5160a2800a8287 0x2a0b9c1730015 0xb44005423385aa 0xb06160800a84db) (w 0x5d2005c2d30015 0xaa40ba40098012 0x1600281748553 0xaa2003c00702e9)) (q (w 0xacc11941758562 0x9b6155826c8467 0x2a153c2a70581 0x21406b400b855a) (w 0x84c0a7816c8553 0xb060f682a88563 0xb46021803b0285 0x5a2169c12901c5))) (q (q (w 0xec02182d1028a 0x7940c981f285ab 0x20c047809c85f3 0x23e0ac81248107) (w 0xa8204ec1d505fd 0x95417a42a182ba 0xc0e0ae81b885ff 0xc3606680eb01b5)) (q (w 0x872189c2710529 0x3ac091813b021a 0x444186431584f2 0x89c11d4111849e) (w 0x1ec00981428477 0x6d40bd81d8849f 0x8ac04b8208861b 0xc54063821c812f)))))) (q (q (q (q (q (w 0x6f210ec2790246 0x49a024c15f0092 0x9e406380c5023e 0x49e0d18302823f) (w 0x57e114815b0415 0x31e06380c50159 0x5b2105c1a305fd 0x3c0b2414d829a)) (q (w 0x7a40dc400f82d6 0x8a6081825e82d7 0x47a115c18702c5 0x54029411f844e) (w 0x840a3425f81ca 0xc0e12a80da8043 0x6f205fc0bf0255 0x6404c412b8346))) (q (q (w 0x2de05b8098862b 0x7ea11ec19d0479 0x33c12741fb833a 0x6c206cc0d901b6) (w 0x68c0db424f82a2 0xc5e0f2826e836f 0xc66128814f0369 0xa3a18dc02f00a5)) (q (w 0x6840fe428f8502 0x6cc0bd81b48343 0x6d618681b282f7 0x6c20b0c1610249) (w 0x6c0dd430d839e 0x98c06d401b8372 0x36e11781b10496 0x2760d1824d0139)))) (q (q (q (w 0xc020a7c14f0361 0x6ac01c422f8346 0x6ca01cc03d019e 0x68c17e40cf834e) (w 0xc760d3831884c7 0x6160c1818504dd 0xbf200dc1a90035 0x68c04741ab8356)) (q (w 0x6ee0d481ba811f 0x97a182c0470609 0x9340d7425f8086 0x95406e41af83a2) (w 0x33412980dc863f 0x96012816684a7 0x6f20b5c1a902d5 0x92c06e41a9808e))) (q (q (w 0xc8e11382568643 0x9e01380870145 0x72043c18303f9 0x6aa0c1c2410486) (w 0x9c419141ab807a 0xbe613b82f88647 0x36a0bec1cb02f9 0xa3c10040db84aa)) (q (w 0xa3e10781688403 0xc96022803d0465 0x92043c08703ed 0x5440b4402582a2) (w 0x84e109820283ef 0x2400280070015 0xc5407142e785ce 0x10402840e381c2))))) (q (q (q (q (w 0x57416e404180ce 0x86c10c820f040e 0x6740b2406785de 0x83c0b24219841e) (w 0x146078805082cb 0x86e03f807d01c1 0x9ce13a8273059d 0x452056c0670159)) (q (w 0x19c057411580ce 0x4a60338128815f 0x2ea089c0670225 0x19c16940bb80ce) (w 0x16033800484eb 0x22003c067000d 0x19c063400980ce 0x47e033811e818f))) (q (q (w 0x372033c0670215 0x9a2085c07f00f6 0x61e0b181870312 0x476090811d0159) (w 0x19e038827f00cd 0x5a40b6818102c5 0x6060c5816680e3 0x62e070830701c5)) (q (w 0x88619182210251 0x13a05dc10b0175 0x89c10440238046 0x9a603e80810566) (w 0x80e0ff820d0405 0x6ba05cc0b90159 0x240ba81470286 0x5f40cc8007000a)))) (q (q (q (w 0x9f40e881fd010e 0x32407a813a810f 0x21e03a808681eb 0x5f60e581d505cd) (w 0x5b20bac175028d 0x65c00241af805a 0x11c17e41cb831e 0x81c05480ac83ab)) (q (w 0x91412c825b012e 0x9e4113811f04d6 0xa402940978246 0x2b60d181b88153) (w 0x5ea0dcc04701d1 0x31a0fec2430496 0x38c09f80c781a2 0x90e1078268840f))) (q (q (w 0x1ec1094245855e 0x73c0ca40818102 0x1ec03f831e832b 0x6c203dc2a501ee) (w 0x1a40f1407f83a6 0x37c00c813c80d3 0x9b200cc0cd01d6 0x3f201dc03b0086)) (q (w 0x4c0d8406580ca 0x3f6081813081bf 0x4c60eb81cd0009 0x37c0e781c90009) (w 0x17401b805e83af 0x4140318132806f 0x34c17a823280bb 0x1240ea801d0306))))))) (q (q (q (q (q (q (w 0xb2c023831b0346 0x1340fb401d85c2 0x57410782fd064a 0xb8400e82f30346) (w 0x5bc0b881d8803b 0x17e0a9830c8093 0x682031c1e50521 0x604018407380e6)) (q (w 0x4ea018c0290322 0xa401040c7818e 0x8b40f583128043 0x41602382ba81a7) (w 0x68c0de815d057d 0x2c405c4105820a 0x9d405d40b181f2 0x2ba05cc0cd0612))) (q (q (w 0x30c02e40af81a2 0x5140a1828e80bb 0x3460e8817c8177 0x2e201dc0470075) (w 0x4401b40b98216 0x9fc03a81fa8023 0x3e61228128806f 0xa9a085c0a5022d)) (q (w 0x45e0a281470352 0x2e01e80450015 0x58a01ec0890145 0x92c1884089841e) (w 0x9e411d40a38512 0x6940e483008253 0x54e0e58166828b 0x954144800d0641)))) (q (q (q (w 0x41608282bc801b 0x7fc10180830411 0x5540d84083841a 0x2fe05f80e282ab) (w 0xf20a6c02b0299 0x3b405c402b8056 0x73c0aa403d8482 0x95402580a282ab)) (q (w 0x334076831e8097 0x58e0f481ba8147 0xac0a68027042d 0x3bc0648215047a) (w 0x9e0ce827f010e 0x2ac08c80fb01c5 0x2ae063818a8057 0x77c0ed81550009))) (q (q (w 0x38e0bf8216818f 0x83c05f80cd0055 0x21c09c823d0472 0x3a07dc19d04fe) (w 0x2b2007c20f02ba 0xce019822503be 0x2b60ac81df0319 0x140ed81c903e5)) (q (w 0xcc11c8223015a 0x4740918121006a 0x44c0558077026e 0xc13f80690002) (w 0xd6013819d001e 0x4d405a80330471 0x67413f811d0242 0x31409c820680d3))))) (q (q (q (q (w 0x3ec052803280ef 0x9fc09f819d0472 0x38c06382fa8067 0x2b6043827f016a) (w 0x9fc03480770065 0x92405f403380ce 0x48c0f0814104de 0xac045825280ef)) (q (w 0x2ac01980b5015a 0x1dc0018067010e 0x9fc013819d001e 0xac03480348057) (w 0x9c001827f00ee 0xe078819d001e 0x3e00281c9049d 0xda013c15b0431))) (q (q (w 0x3c01380010456 0xa40b3400f82a2 0x5540ce8151001e 0xec02840038006) (w 0x2da001c00300ea 0x3e09d80f5023e 0x8fc12381c10369 0x3ac13c821d0616)) (q (w 0x43408e810f019a 0x45405e80950122 0x72013c01d00fa 0x3340758027027a) (w 0x4f410d800e804f 0x7409182790032 0x3340758003004e 0x3e0828111020a)))) (q (q (q (w 0x13c011801f028d 0x7e11883168033 0x8e003800502e9 0x35c14082970451) (w 0x74c06740278206 0xae0a880708053 0xa52019c10f0209 0xd60f581250312)) (q (w 0x41201bc131049d 0x114131406781ee 0x1c606e810480d3 0x41203ac1090209) (w 0x3b4082407784aa 0x21e066810480fb 0x412045c3010209 0x9ec0824091825a))) (q (q (w 0x2ae1848104812b 0x412056c0b30209 0xbfc08240b38622 0x2de06d8104816b) (w 0x41205ec0d90209 0x82c08240398072 0x3161178104817f 0x412063c3030209)) (q (w 0x35400840b98172 0x3360a281048023 0x412006c00d0209 0xf408240a38146) (w 0x12e0258104807b 0x162001c00305ad 0x6b401d4059837e 0x95c0588234819f)))))) (q (q (q (q (q (w 0xaac10780968163 0x25e16182cd05b6 0xc7404080210561 0x5dc0c780228043) (w 0x53c18e81a50042 0x74416b40218632 0x69c0d280228103 0x15c00d81728047)) (q (w 0x6e0e681e904b2 0x68c15a81d50571 0xb4401e4057856e 0x28c04580df0362) (w 0x22e04b82e0807b 0xe2007c00f0585 0x50c019807500b2 0x31403b807b017a))) (q (q (w 0xce0338041012a 0x11402980170255 0x32402b401780ce 0x5c00680328073) (w 0x3a006c00f00ce 0x3c0228033017e 0x5e12180ba801f 0x34007806700a5)) (q (w 0x3e04f8056801b 0xb1200bc1ab002d 0x61417340338246 0xab408f81790252) (w 0x89c019826b04b2 0x15a019c20f04f2 0x1340254041842a 0xf6006803c808b)))) (q (q (q (w 0x2c200cc06b0031 0x84402b404b84e2 0x1660778056809b 0x15a033c0cb00ad) (w 0x3cc02b402f805e 0x1ee049805680eb 0x26202bc0a100ad 0x26c04640938136)) (q (w 0xe601c8056811b 0x9b204ac02f02d1 0x31a04bc245022e 0xe204cc08700fa) (w 0x19c03c403980b2 0xc3c02a8131007e 0x1d412780a900ae 0x8da01cc03902a2))) (q (q (w 0x4015403f8336 0x23c01b801a8003 0x6c04782e68037 0xcc167401b855a) (w 0xa1400d82d68057 0x5ac0ae82e48037 0x99c01a80d08067 0xba4167824d04e6)) (q (w 0x68c07f81070202 0xa6c060803e806b 0x89c02e8133043e 0x214160828b004e) (w 0xb9c0da825105c6 0xba4162804702c6 0x1840d18161006a 0x6dc151829f0056))))) (q (q (q (q (w 0xd606881b2804f 0xcc013809d05cd 0x6c17282d7011e 0x46c04280fc804f) (w 0x7f412881b905c6 0x4ac17381b5040a 0x184162804702c6 0xba4172802b02c2)) (q (w 0x68c013801b053e 0xd2013c1b70546 0x68c013824d01a6 0x24c070402785ae) (w 0x26412f80ad0216 0x1dc006807d010e 0xd606980d08057 0xd40d180330369))) (q (q (w 0x9c16b8077018a 0x54404a401b8036 0x134131815d0016 0x2e00d82d705ca) (w 0x2bc02b401b85d6 0x3e00780e701ca 0x140038009012d 0x7240ee81f8800b)) (q (w 0x260c98004800f 0x9c4110804b04c9 0x40c0e14027844e 0xc1409382c68067) (w 0x1dc0d1817a806b 0x1040178260807f 0xd40f581e9000a 0xb240ea82f08097)))) (q (q (q (w 0x7a400281a3013a 0xaa202ac03503d6 0xa1a02bc0850402 0x6f415082ed010a) (w 0x840d182c7008e 0x7ac0f48005050a 0x59202ac055006a 0x52c0cb805502ba)) (q (w 0xd40f581e9000a 0x7a4002803f0096 0x784005803503d6 0x91416a400b806a) (w 0x661228018806b 0x9a01ec2450079 0x2240d74027848a 0x93c0a880250092))) (q (q (w 0x2c1654025833e 0x664004403f8586 0x9e10780268013 0x3c01d815f0071) (w 0xb0c03d8075005e 0x54400b400f809a 0xbc0ae8069012a 0x14a007c00f009a)) (q (w 0x1d40178001006a 0x6161800f0082 0x4007c00b0039 0x93401382da8003) (w 0xb7c01f82e1001e 0x20c16c4017801e 0x7b414182a9044e 0xa2c14682e105b6)))))))) (q (q (q (q (w 0x3c00080c300ca 0xda013c0170206 0x13c01d81510062 0x9c14c806b005a) (w 0x9e007829d007e 0x1b407880cf00a1 0x9c14e82cd007e 0x4ba013c01b001e)) (q (w 0x29405380e903ce 0x64c008801503ea 0x9b400c829305f2 0xa401d824b0046) (w 0x94402f81570366 0x3c0f7800300de 0x2008c1d300fe 0xb6200ac10300ae))) (q (q (w 0x1fc0a480150022 0xb3414e801704ba 0xfc01381ef0006 0x2140194003801e) (w 0x40e3802105b2 0x460018017001e 0x1740e280730531 0xb84145803304ee)) (q (w 0x8416c80850582 0x5c00181070002 0xe00780110036 0xe001800f0115) (w 0x18c0ca80070009 0xc038400584ee 0x3e0018076800f 0x242008c003010d)))) (q (q (q (w 0xc05540158006 0x6600180b2802f 0x2da00dc0030169 0xc00640238006) (w 0x9e00180b8801b 0x112014c0030145 0xc066402d8006 0xc6001807c805f)) (q (w 0x262019c0030079 0xc01540358006 0x1c00b808c8007 0x8c0c340078042) (w 0x1e40b68205004a 0x69402d81cb02a6 0x6c0d6824f05ee 0x11c01680f901c2))) (q (q (w 0x1c00b80130086 0x5401a8029004e 0x44007800d0062 0x3601f801d0002) (w 0xbc03780090009 0xc0f8801e800b 0x2040eb801901f2 0xa40198007002e)) (w 0x2c01f80110062 0x740f78005001e 0x1001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2724502 : (runProg 5 (evenMask 217) (s2724502,get4 s2724502 0) p2724502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h59 h60 h74 h76 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u65 := Z2
  have u85 := Z1043
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u64 := (R u60 (R u59 (R u44 Z3058 44) 59) 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u69 := Z3894
  have good : Claims4 f s2724502 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2565 u49 49) u52 52) u58 58),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3339,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1512,(R u101 Z1985 101)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u120 Z2794 120),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1040,(R Z3954 u51 51),Z1040,Z1040⟩,Z1584,(R u120 Z2057 120)⟩,⟨⟨(R u76 Z545 76),(R u121 Z2933 121),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1182,(R Z4052 u27 27),Z1182,Z1182⟩,Z1658,(R u101 Z2316 101)⟩,⟨⟨Z780,(R (R (R Z3181 u58 58) u61 61) u64 64),Z780,Z780⟩,⟨(R Z1389 u123 123),(R (R Z4132 u43 43) u63 63),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z1808,Z2414⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2642 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3570,Z925,Z925⟩,Z1527,(R u101 Z1996 101)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u120 Z2838 120),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 Z1064 85),Z3992,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1592,(R u121 Z2102 121)⟩,⟨⟨Z558,(R u121 Z2941 121),Z558,Z558⟩,⟨(R u120 Z1226 120),(R Z4063 u27 27),(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1712,(R u106 Z2356 106)⟩,⟨⟨Z813,(R Z3258 u123 123),Z813,Z813⟩,⟨(R Z1393 u123 123),Z4139,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R u100 Z1868 100) u108 108),Z2420⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z2680 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z3861,Z967,Z967⟩,Z1539,(R u100 Z2044 100)⟩,⟨⟨Z284,Z2849,Z284,Z284⟩,⟨(R u85 Z1104 85),Z4008,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R (R Z1629 u28 28) u64 64),(R (R u106 (R Z2165 u74 74) 106) u108 108)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R u121 (R u106 Z2980 106) 121),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u121 Z1274 121),(R Z4084 u43 43),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u106 (R u100 Z1753 100) 106),(R u106 Z2367 106)⟩,⟨⟨Z819,(R u120 Z3292 120),Z819,Z819⟩,⟨(R u76 Z1426 76),(R Z4152 u51 51),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u101 Z1895 101),Z2477⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z985,(R Z3908 u43 43),Z985,Z985⟩,Z1551,(R u120 Z2051 120)⟩,⟨⟨(R Z455 u74 74),(R u120 Z2909 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1157 85),(R Z4027 u51 51),(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1646,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R Z668 u69 69),(R u121 Z3143 121),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1335 u74 74),(R Z4125 u43 43),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u100 Z1796 100),Z2379⟩,⟨⟨Z827,(R u120 Z3299 120),Z827,Z827⟩,(R u85 Z1475 85),(R u101 Z1934 101),Z2485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z3510,Z883,Z883⟩,Z1513,(R u101 Z1986 101)⟩,⟨⟨(R u76 Z178 76),(R u120 Z2795 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1041,Z3972,Z1041,Z1041⟩,Z1586,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u76 Z546 76),(R u121 Z2934 121),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1199,(R (R Z4055 u27 27) u43 43),Z1199,Z1199⟩,(R u101 (R u65 Z1692 65) 101),Z2325⟩,⟨⟨Z791,Z3200,Z791,Z791⟩,⟨(R Z1390 u123 123),Z4133,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z1817,Z2415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2645 u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3615,Z929,Z929⟩,Z1529,(R u101 Z1997 101)⟩,⟨⟨(R u100 Z183 100),(R u120 Z2839 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u85 Z1066 85),(R Z3998 u43 43),(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1597,(R u121 Z2106 121)⟩,⟨⟨(R u76 Z596 76),(R u121 Z2944 121),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u120 Z1227 120),(R (R Z4064 u27 27) u63 63),(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R u106 (R u100 Z1749 100) 106),(R u106 Z2361 106)⟩,⟨⟨(R u76 Z814 76),(R Z3259 u123 123),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1421,(R Z4140 u63 63),Z1421,Z1421⟩,(R (R u100 Z1869 100) u108 108),Z2425⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 (R u100 Z2685 100) 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z3875,Z971,Z971⟩,Z1540,(R u120 Z2045 120)⟩,⟨⟨(R Z296 u69 69),Z2858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1107 85),(R Z4016 u63 63),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R (R Z1632 u28 28) u64 64),(R (R u106 (R Z2166 u74 74) 106) u108 108)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R u121 Z2981 121),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u121 Z1277 121),Z4086,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u106 Z1755 106),(R u106 Z2368 106)⟩,⟨⟨(R u76 Z821 76),Z3293,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u76 Z1428 76),(R (R Z4153 u51 51) u63 63),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u101 Z1898 101),(R Z2482 u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u101 (R u85 Z2745 85) 101),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z3909,Z989,Z989⟩,Z1553,(R u120 Z2053 120)⟩,⟨⟨(R u76 Z541 76),(R u120 Z2910 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u85 Z1166 85),(R Z4034 u27 27),(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z1654,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨Z713,(R u121 Z3144 121),Z713,Z713⟩,⟨(R Z1337 u74 74),(R (R Z4126 u43 43) u51 51),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u100 Z1797 100),Z2409⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3300,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u85 Z1478 85),(R u101 Z1936 101),(R Z2486 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2630,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3564,Z898,Z898⟩,Z1516,(R u101 Z1987 101)⟩,⟨⟨(R u100 Z180 100),Z2804,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1060 85),Z3984,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1588,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u76 Z547 76),(R u121 Z2939 121),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u120 Z1217 120),(R Z4056 u27 27),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u101 (R u65 Z1698 65) 101),Z2329⟩,⟨⟨Z797,Z3206,Z797,Z797⟩,⟨(R Z1391 u123 123),(R Z4134 u51 51),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R u100 Z1865 100) u108 108),Z2416⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z2676 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z3616,Z932,Z932⟩,Z1537,Z2009⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u120 Z2840 120),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4000,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1598,(R u121 Z2109 121)⟩,⟨⟨(R u76 Z599 76),(R u121 (R u106 Z2978 106) 121),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u121 Z1265 121),(R Z4069 u43 43),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z1751 100),(R u106 Z2362 106)⟩,⟨⟨(R u76 Z815 76),(R Z3260 u123 123),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨(R u76 Z1423 76),(R Z4141 u51 51),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R u100 Z1870 100) u108 108),Z2427⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 (R u100 Z2692 100) 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,Z3876,Z979,Z979⟩,Z1548,(R u100 Z2048 100)⟩,⟨⟨(R Z347 u69 69),(R u120 Z2907 120),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1111 85),(R Z4018 u27 27),(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1634,(R (R u106 (R Z2167 u74 74) 106) u108 108)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u121 (R u106 Z2982 106) 121),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1288,(R Z4102 u63 63),Z1288,Z1288⟩,(R u106 Z1756 106),(R u106 Z2372 106)⟩,⟨⟨(R u76 Z822 76),Z3294,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1431,(R u101 (R Z1904 u69 69) 101),(R Z2483 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u101 (R u85 Z2746 85) 101),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z3951 u43 43),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,Z1580,(R u120 (R u100 Z2054 100) 120)⟩,⟨⟨(R u76 Z542 76),(R u120 Z2911 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u85 Z1168 85),(R Z4040 u43 43),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1655,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R Z719 u74 74),Z3158,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1338 u74 74),(R Z4128 u43 43),(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u100 Z1799 100),Z2411⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R u120 Z3304 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u85 Z1481 85),(R u101 Z1938 101),(R Z2487 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2641 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3566,Z921,Z921⟩,Z1519,(R u101 Z1995 101)⟩,⟨⟨(R u76 Z181 76),(R u120 Z2837 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1062 85),(R Z3986 u27 27),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1591,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u76 Z548 76),(R u121 Z2940 121),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u120 Z1223 120),(R (R Z4058 u27 27) u51 51),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u101 (R u65 Z1703 65) 101),Z2345⟩,⟨⟨(R u76 Z809 76),Z3207,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R Z1392 u123 123),Z4136,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R u100 Z1866 100) u108 108),Z2417⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 (R u100 Z2679 100) 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z3783,Z936,Z936⟩,Z1538,(R u120 (R u100 Z2043 100) 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u120 Z2841 120),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u85 Z1103 85),(R Z4004 u51 51),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1603,(R (R u106 Z2164 106) u108 108)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u121 Z2979 121),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u121 Z1271 121),Z4070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u106 (R u100 Z1752 100) 106),(R u106 Z2366 106)⟩,⟨⟨(R u76 Z816 76),(R Z3262 u123 123),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1425,(R Z4149 u51 51),Z1425,Z1425⟩,(R u101 Z1889 101),Z2435⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,Z3879,Z980,Z980⟩,Z1550,(R u120 (R u100 Z2049 100) 120)⟩,⟨⟨Z401,(R u120 Z2908 120),Z401,Z401⟩,⟨(R u85 Z1156 85),(R Z4024 u43 43),(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1640,(R (R u106 (R Z2169 u74 74) 106) u108 108)⟩,⟨⟨Z651,(R u121 Z3132 121),Z651,Z651⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z4124 u43 43),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,(R u106 Z1758 106),(R u106 Z2373 106)⟩,⟨⟨Z823,(R u120 Z3298 120),Z823,Z823⟩,(R u76 Z1432 76),(R u101 Z1933 101),(R Z2484 u108 108)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z2753,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1039,Z3952,Z1039,Z1039⟩,Z1583,(R u120 (R u100 Z2056 100) 120)⟩,⟨⟨(R u76 Z544 76),(R u121 Z2931 121),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u85 Z1170 85),(R Z4043 u51 51),(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1657,(R u101 Z2311 101)⟩,⟨⟨(R Z723 u74 74),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1340 u74 74),(R Z4131 u43 43),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u100 Z1800 100),Z2413⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R u120 Z3310 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1500,(R u101 Z1939 101),(R u121 Z2516 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2724502 ok2724502)
