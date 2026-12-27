import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2716612 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 125357211287616) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 1794255) (lf 140203907735727)) (node (lf 26939175854089) (lf 12148170899) (lf 121510330671253) (lf 7852433461)) (node (lf 119857237680274) (lf 68723570860085) (lf 8265136760400524181660) (lf 140204578824415)) (node (lf 99517413499013) (lf 106115691389089) (lf 9076870068535266164902) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 123158724870216) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 14027448463) (lf 508966138500743216)) (node (lf 14161207443) (lf 9002857885867424759972) (lf 122610110881943) (lf 7986798679)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1144036915530088654) (lf 141304224686305)) (node (lf 100617059377319) (lf 125908377215173) (lf 57731139051561) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605713) (lf 114912858284177) (lf 1007733)) (node (lf 117110136283269) (lf 105015642841239) (lf 123159866671304) (lf 17114816731)) (node (lf 532513) (lf 9298023808193998979228) (lf 9445746397715736690848) (lf 3178789)) (node (lf 26940786647049) (lf 127007083520135) (lf 1080992019110461608) (lf 116559507521576))) (node (node (node (lf 112710479126669) (lf 139654083887216) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 14698586323) (lf 2056403)) (node (lf 117659959222406) (lf 4228358203) (lf 123709890978005) (lf 9445872513900345131196)) (node (lf 123708011454609) (lf 140200686117047) (lf 9003074083391570215076) (lf 3227955)) (node (lf 8560118009301034107016) (lf 119310502125765) (lf 139104127590573) (lf 105565330604086)))) (node (node (node (node (lf 9463472261) (lf 139650862661696) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 15906513101) (lf 131407143362735)) (node (lf 97317584773257) (lf 837769598330101906) (lf 9003002018649834406036) (lf 16443547861)) (node (lf 1286173) (lf 35738221912093) (lf 69825498701911) (lf 9445881521099734106334)) (node (lf 810742502202318980) (lf 106115557105825) (lf 7047274597) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 16040845519) (lf 132507057856721)) (node (lf 1220629) (lf 9002857885867424645268) (lf 122609976533143) (lf 17114783959)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 53332622835744) (lf 1157564759124345056)) (node (lf 127004935774343) (lf 117111747289221) (lf 7047028777) (lf 116558702215196))) (node (node (node (lf 110510650499205) (lf 126458870415456) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446929) (lf 123709085556937) (lf 1007667)) (node (lf 954862087049461892) (lf 9076653869361651925158) (lf 14832853147) (lf 2072701)) (node (lf 6510092321) (lf 35738356211759) (lf 1876069) (lf 3211559)) (node (lf 468400752277356552) (lf 963883583378350214) (lf 68727060930661) (lf 126455112319016))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 14698569875) (lf 1728691)) (node (lf 17593662603272) (lf 12819341499) (lf 121510733455517) (lf 9445872510601273245884)) (node (lf 1351717) (lf 864796144299327662) (lf 531485236149411878) (lf 3211601)) (node (lf 1532079) (lf 114912455614601) (lf 1080994217999302828) (lf 117659958689846)))) (node (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 13758931085) (lf 1144045712428351662)) (node (lf 7674638256168252850316) (lf 522450545680990244) (lf 1761367) (lf 2023543)) (node (lf 103914654638235) (lf 68723570810925) (lf 123710025195735) (lf 9445881518900173848766)) (node (lf 1026919682631049348) (lf 9445602264933595545776) (lf 7047274569) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 62128917192777) (lf 141303419314353)) (node (lf 46732801187861) (lf 531458844581576726) (lf 9076770979996205891734) (lf 16577650871)) (node (lf 279240770828025870) (lf 103915996946589) (lf 123710025179297) (lf 1157563658807279808)) (node (lf 819750800968704134) (lf 954875284611965060) (lf 132506789404873) (lf 126454307012636))) (node (node (node (lf 900799099506311300) (lf 126459138850916) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318524493969) (lf 132505178579089) (lf 2007267)) (node (lf 712727) (lf 9076653868811560468630) (lf 14698569883) (lf 563017031416119388)) (node (lf 53330676293661) (lf 69823350956079) (lf 63778922995748) (lf 3195179)) (node (lf 97318121808009) (lf 1646665) (lf 1639378441600868396) (lf 100067638165556))) (node (node (lf 1171471) (lf 8855234388183685070992) (lf 63777849122836) (lf 958565)) (node (lf 2147647496) (lf 12819325083) (lf 123709890928797) (lf 572024230805094462)) (node (lf 1315106069726691365) (lf 35738221944865) (lf 131407277777095) (lf 3195245)) (node (lf 4094042157) (lf 8560262142083443769540) (lf 69826572574823) (lf 131953610063926)))) (node (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 8707854109071898083468) (lf 62129722695729)) (node (lf 10403094675) (lf 103916265447589) (lf 7919558678) (lf 974903)) (node (lf 103914386186381) (lf 106115557187765) (lf 140202833862863) (lf 141304359002305)) (node (lf 56628540203047) (lf 9445602263833815416992) (lf 62129454227529) (lf 131951059927056))) (node (node (node (lf 4899086345) (lf 139652204838996) (lf 4899086345) (lf 4899086345)) (lf 35737416622097) (lf 1513271052884049936) (lf 9445818464107209818288)) (node (lf 117110136283283) (lf 105015777091751) (lf 119311441764553) (lf 8523833403)) (node (lf 270365) (lf 7084401006900703232156) (lf 9445746397716005191888) (lf 3326221)) (node (lf 26940786663461) (lf 127007486189767) (lf 132506789388457) (lf 98967321215016))) (node (node (node (lf 147337511043085) (lf 131956831289446) (lf 147337511043085) (lf 147337511043085)) (lf 132503030849681) (lf 132506252353681) (lf 2023651)) (node (lf 118209782145159) (lf 106115288703145) (lf 68725987057749) (lf 563013732344234044)) (node (lf 53330676293649) (lf 8523341871) (lf 9003074085041039229124) (lf 3326251)) (node (lf 8560118009301034123428) (lf 6979919880) (lf 139104396091597) (lf 116560312827956))) (node (node (lf 95667176464518) (lf 3959873587) (lf 117112149942421) (lf 8389566549)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 139103053717709) (lf 141304358985919)) (node (lf 125905692598437) (lf 35738154827808) (lf 9076870068535266394310) (lf 3342703)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 140203907735783) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14631420108) (lf 132507191861423)) (node (lf 44531361898505) (lf 12550856883) (lf 134704470204565) (lf 16980549861)) (node (lf 119859250954395) (lf 35738221977645) (lf 9298167940976811278492) (lf 140204578824383)) (node (lf 125906229502117) (lf 106115691323553) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 14966972615) (lf 132507192107241)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 119311441649815) (lf 7986798647)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1843297) (lf 141304224686273)) (node (lf 127005338443943) (lf 117111478853765) (lf 7584161865) (lf 105563585773596))) (node (node (node (lf 110510650499207) (lf 138552827412566) (lf 110510650499207) (lf 110510650499207)) (lf 35737416572945) (lf 132506252353743) (lf 958515)) (node (lf 810733704834072708) (lf 100617327796375) (lf 14967087323) (lf 17114816699)) (node (lf 794657) (lf 1564735) (lf 9445746396616225063072) (lf 3227941)) (node (lf 468400752277372964) (lf 127008023109831) (lf 1049465172316979368) (lf 117659019165736))) (node (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607917) (lf 14295916691) (lf 2056371)) (node (lf 1543675913) (lf 4094124083) (lf 139103322218715) (lf 9445872513900345000124)) (node (lf 105563922071696) (lf 140200686117039) (lf 9003074085041038983332) (lf 3244349)) (node (lf 163831125229612) (lf 128106595147973) (lf 130307497500845) (lf 1490998)))) (node (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 14027432077) (lf 1144046262788341966)) (node (lf 6493974569610265067656) (lf 1482805) (lf 9002984002601856041108) (lf 16443547829)) (node (lf 2213753419977885646860) (lf 68723839311917) (lf 6510338135) (lf 9445881521099734106302)) (node (lf 1026919682631073957) (lf 106115288670369) (lf 57731273498697) (lf 1179664))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 16040714383) (lf 141303419347153)) (node (lf 3557007381) (lf 1499191) (lf 9076798002144061571270) (lf 17114783927)) (node (lf 4228128791) (lf 106115557073053) (lf 53332488618016) (lf 1157564759124345024)) (node (lf 100617059360903) (lf 125907840311429) (lf 132506789404901) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 131956428636256) (lf 110512261111941) (lf 110512261111941)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 67078129090610)) (node (lf 954862087519248516) (lf 9076653869361651925142) (lf 14967070931) (lf 68727732019293)) (node (lf 2214830097) (lf 4362592311) (lf 63778923020389) (lf 3227943)) (node (lf 101716168335525) (lf 1035941177416278150) (lf 62129722662957) (lf 131952670539816))) (node (node (lf 918828891648401540) (lf 132503030800529) (lf 981902380739747986) (lf 9224480056518695862450)) (node (lf 2147663892) (lf 12685107379) (lf 139103053766813) (lf 2089087)) (node (lf 55528894308389) (lf 1144019871287689390) (lf 60480119693350) (lf 3293521)) (node (lf 12483674284) (lf 128106595147913) (lf 1135039063399170220) (lf 123157516910646)))) (node (node (node (node (lf 11074117765) (lf 1867876) (lf 11074117765) (lf 11074117765)) (lf 3288719375) (lf 15906611405) (lf 1974385)) (node (lf 7674638256168252850312) (lf 522450545680990228) (lf 7919616087) (lf 1040503)) (node (lf 86322065875085) (lf 68723570810909) (lf 140202833862875) (lf 9408965512754617893054)) (node (lf 1368103) (lf 9445602264933595545760) (lf 7047274537) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 126458065109076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 53331750363153) (lf 9445818464107210014928)) (node (lf 1243039680132513813) (lf 531454995955236886) (lf 9076798002144061472918) (lf 2056315)) (node (lf 423355958903881742) (lf 139100905971885) (lf 141302345490593) (lf 3350935)) (node (lf 1035923583082487942) (lf 1026932878649892996) (lf 132506789404841) (lf 131951865233436))) (node (node (node (lf 900812294115631238) (lf 131956697071716) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849705) (lf 132506252353737) (lf 2007251)) (node (lf 5838921751) (lf 106115288719541) (lf 16846119067) (lf 563017031416119356)) (node (lf 4362346513) (lf 8523358271) (lf 130307497681093) (lf 3244331)) (node (lf 101716168319113) (lf 57729796874249) (lf 139104396091621) (lf 105565196386356))) (node (node (lf 148437156888591) (lf 1466419) (lf 7785324564) (lf 958549)) (node (lf 1269787) (lf 16845889723) (lf 139103322218701) (lf 572024230804963390)) (node (lf 1315106070263595045) (lf 35738289143856) (lf 128108608413863) (lf 3342701)) (node (lf 7315267629) (lf 7969930299079227113608) (lf 69826438291503) (lf 138550679928886)))) (node (node (node (node (lf 13221798021) (lf 2080894) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 14027448519) (lf 62129722499121)) (node (lf 12013707411) (lf 103916265447573) (lf 64877494984726) (lf 8523800679)) (node (lf 121506572230797) (lf 106115557187741) (lf 140202699612375) (lf 141304358904033)) (node (lf 1324087980348211239) (lf 117111747322053) (lf 62129454227497) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 1513271053890756624) (lf 9445818464106941382832)) (node (lf 99516339626117) (lf 105015777091735) (lf 123709622509769) (lf 17114833147)) (node (lf 4362346525) (lf 9298023808194401697948) (lf 8302034753247350751392) (lf 3211535)) (node (lf 22542605918217) (lf 113812943986823) (lf 128108474212521) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 8855446076609906966728) (lf 2023635)) (node (lf 100065692762246) (lf 101717040857256) (lf 53332555767837) (lf 139105067180253)) (node (lf 106113677893777) (lf 106115691405495) (lf 9003074085041039229092) (lf 3178801)) (node (lf 8560081976655523119240) (lf 57179973951496) (lf 139104396091565) (lf 117659824472116))) (node (node (lf 113259362508934) (lf 1378133375436881971) (lf 121510599237829) (lf 8389566517)) (node (lf 120409073885339) (lf 1548349) (lf 121510330736797) (lf 141304358887647)) (node (lf 99517145063557) (lf 106115691421873) (lf 9076870068535266394278) (lf 3252619)) (node (lf 12685025453) (lf 8560262142083443753096) (lf 132507192058063) (lf 116561118134336))))) (node (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 14027432133) (lf 140203773452495)) (node (lf 44531361882121) (lf 12282388627) (lf 9003002018649834406084) (lf 16980549845)) (node (lf 981886983818403986) (lf 35738221977629) (lf 9298154428528259072156) (lf 140204578693311)) (node (lf 125905692565637) (lf 141300197744801) (lf 1908841) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 16040714439) (lf 141303419363565)) (node (lf 14161240211) (lf 9002839869819446395028) (lf 122609976631495) (lf 7986667575)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 53332622934096) (lf 141304224555201)) (node (lf 100616656707719) (lf 125907571875973) (lf 7584161833) (lf 1277980))) (node (node (node (lf 110512261111943) (lf 139652339056726) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446953) (lf 123709085573265) (lf 1007735)) (node (lf 954848892909928580) (lf 105015642742935) (lf 14832853203) (lf 16846119099)) (node (lf 4362346513) (lf 4362592315) (lf 15504023779) (lf 3309861)) (node (lf 468396903785332744) (lf 127007486173319) (lf 1080992018976014504) (lf 123156577386536))) (node (node (lf 112710479093893) (lf 132503030833297) (lf 14698602707) (lf 1859795)) (node (lf 2214764553) (lf 8254890043) (lf 123709890977949) (lf 9445872513899808129212)) (node (lf 123156108116112) (lf 140200551866551) (lf 1892455) (lf 3277117)) (node (lf 1433773) (lf 110514274869385) (lf 139104127393965) (lf 109963377180726)))) (node (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14832738501) (lf 1080995317645164718)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 9003002017000365523092) (lf 16443416757)) (node (lf 3394345040695296950284) (lf 68723839311901) (lf 8523620447) (lf 9445881521099733975230)) (node (lf 1026915284316102788) (lf 141300197695649) (lf 57731273498665) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 117661971955796) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 8781650092566125265038) (lf 141303419347121)) (node (lf 5704491029) (lf 279253416822489110) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 6375612439) (lf 139101174472877) (lf 123710025212065) (lf 1157564759124213952)) (node (lf 127005875364007) (lf 125908377182341) (lf 128108608659657) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 138553498501216) (lf 110512261177481) (lf 110512261177481)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 2023669)) (node (lf 1237015) (lf 9076626847213796245654) (lf 16846151899) (lf 68727731888189)) (node (lf 4362346525) (lf 69823350956087) (lf 522476937383026724) (lf 3326247)) (node (lf 92919941079177) (lf 1035945575462789254) (lf 68726792429613) (lf 138549740404776))) (node (node (lf 918828892453732493) (lf 132504104607889) (lf 1744981) (lf 2007157)) (node (lf 1476558856) (lf 12685107355) (lf 123709890928845) (lf 69827243532351)) (node (lf 55528894341157) (lf 1144019321196298414) (lf 64878166204454) (lf 3342673)) (node (lf 1417261) (lf 119311039013061) (lf 1135037413527748780) (lf 125356540198966)))) (node (node (node (node (lf 13221601413) (lf 1884262) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 14832738445) (lf 62129856946257)) (node (lf 7674638256168252833928) (lf 522446697188851732) (lf 6308945942) (lf 974951)) (node (lf 103914386186389) (lf 95507501207548606221221916) (lf 123710025162959) (lf 141304359002353)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 57731273269289) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 62127843385361) (lf 9445818464107210014896)) (node (lf 99516339626131) (lf 531458844581478422) (lf 9076798001593970114710) (lf 8523849851)) (node (lf 423372451980984342) (lf 139100905971869) (lf 123709890961569) (lf 3293449)) (node (lf 1035927981531652230) (lf 1026937276964839556) (lf 128108608430249) (lf 138548935098396))) (node (node (node (lf 900812294115631236) (lf 138553766936676) (lf 900812294115631236) (lf 900812294115631236)) (lf 106114751783057) (lf 123709085524113) (lf 2007219)) (node (lf 5838921751) (lf 101717107974313) (lf 9224371956933029675162) (lf 563017031415988284)) (node (lf 6509830161) (lf 8523341883) (lf 130307766132933) (lf 3260715)) (node (lf 128105521160329) (lf 6979977289) (lf 132507057823949) (lf 1474612))) (node (node (lf 96216999387271) (lf 3691421747) (lf 63777849122836) (lf 958517)) (node (lf 155035032059931) (lf 12550824091) (lf 123709890863261) (lf 572022031244836926)) (node (lf 99517413531813) (lf 35738289143840) (lf 131407143526599) (lf 3211631)) (node (lf 7315234853) (lf 8560226109437932765320) (lf 1648379043718676526) (lf 139650191573046)))) (node (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 14966989007) (lf 508967238281003056)) (node (lf 14161191059) (lf 101716973625493) (lf 119311441748167) (lf 8523800663)) (node (lf 103914654638229) (lf 139101174472891) (lf 140202699579599) (lf 141304358904001)) (node (lf 1324114368627277863) (lf 125907840344261) (lf 7047258185) (lf 92369446043676))) (node (node (node (lf 4899282953) (lf 125358687682646) (lf 4899282953) (lf 4899282953)) (lf 35737416605737) (lf 123709085573321) (lf 9445818463007429755056)) (node (lf 117108525670533) (lf 101717107859607) (lf 123709622493385) (lf 16980599003)) (node (lf 6509830173) (lf 9298023808194401632412) (lf 9445746397716005191840) (lf 3227925)) (node (lf 26940786663433) (lf 127008023060679) (lf 132506789159081) (lf 1376296))) (node (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 8855378520966094717072) (lf 2023603)) (node (lf 117657878806662) (lf 105565532897448) (lf 68725987057693) (lf 139105067180221)) (node (lf 123705863938193) (lf 140200686117051) (lf 8707908163813707907236) (lf 3309873)) (node (lf 8560118005452542083208) (lf 57179973951496) (lf 132507057627309) (lf 123157382692916))) (node (node (lf 113261375774854) (lf 12282405043) (lf 121510599237781) (lf 7852564565)) (node (lf 120409073868947) (lf 35738222026805) (lf 139103053717661) (lf 141304358887615)) (node (lf 125906229469349) (lf 106115691421857) (lf 8781695141208057757862) (lf 3187075)) (node (lf 15906250925) (lf 1695949) (lf 132507192058031) (lf 117660629778496))))) (node (node (node (node (node (lf 9798992004) (lf 138551351017536) (lf 9798992004) (lf 9798992004)) (lf 15906349229) (lf 14832771277) (lf 140203773452463)) (node (lf 88520417992841) (lf 12550824083) (lf 8117540287063797563540) (lf 16980549813)) (node (lf 119859250946194) (lf 68723839311925) (lf 1826911) (lf 140203773386943)) (node (lf 125906229436549) (lf 106115557171361) (lf 62129454243941) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 131954818023496) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 13893165199) (lf 132507192107217)) (node (lf 7748434236364146507923) (lf 9002857884217955877012) (lf 118211661586583) (lf 17114783975)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 53332622934048) (lf 141303419248833)) (node (lf 127005875314855) (lf 125908377247941) (lf 62129453998121) (lf 109961632350236))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 132505178595473) (lf 974899)) (node (lf 954862087519248530) (lf 7010591510958326464662) (lf 16846135515) (lf 1144052860663316666)) (node (lf 6509830161) (lf 69823350956091) (lf 15436906723) (lf 3326245)) (node (lf 468400752277372936) (lf 127008023044231) (lf 1941613) (lf 125355600674856))) (node (node (lf 112711552835717) (lf 106114751733905) (lf 14430134419) (lf 1859763)) (node (lf 17593662603272) (lf 4228341811) (lf 139103053766869) (lf 9335178535360133824700)) (node (lf 123158188531868) (lf 140200551833775) (lf 64878568865895) (lf 3350935)) (node (lf 1532077) (lf 128107132035271) (lf 1135039063399366828) (lf 116560447045686)))) (node (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 15906480325) (lf 1144046262788145326)) (node (lf 7674638247921714299016) (lf 270245118056103956) (lf 9003002018649834291348) (lf 1135041811574325428)) (node (lf 88521223397525) (lf 33538661785629) (lf 8523604055) (lf 9445881521099197104318)) (node (lf 1026919682362613892) (lf 7121298999747529801888) (lf 7584161895) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 1712209) (lf 132507057660081)) (node (lf 5704687637) (lf 531458844581576742) (lf 9076798002144061571222) (lf 16577781943)) (node (lf 6375858199) (lf 139101174472861) (lf 141302345490649) (lf 1157564758318907584)) (node (lf 127005875298439) (lf 1026937276964864197) (lf 128108608659625) (lf 125354795368476))) (node (node (node (lf 756683911430455428) (lf 139653010145376) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751783081) (lf 123709085556881) (lf 2056437)) (node (lf 450583) (lf 9076653869361651826838) (lf 14967070875) (lf 68726792364093)) (node (lf 6509830173) (lf 4362592303) (lf 63778654560292) (lf 3162411)) (node (lf 101716705222823) (lf 1035945575865442438) (lf 1639371844329701420) (lf 139649252048936))) (node (node (lf 918828892453707908) (lf 8855301943827497320616) (lf 7785381973) (lf 1024117)) (node (lf 2147663880) (lf 16845873339) (lf 139103322218709) (lf 572024230805094494)) (node (lf 1315079681447624741) (lf 1581121) (lf 531485236149411878) (lf 3318163)) (node (lf 3288703013) (lf 114912455598217) (lf 1957999) (lf 126456051843126)))) (node (node (node (node (lf 11074183301) (lf 1966192) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 15906480269) (lf 62129856716849)) (node (lf 10134659219) (lf 522450545680875540) (lf 64877494984726) (lf 974935)) (node (lf 121506572230805) (lf 95509714816837451367415836) (lf 140202833862871) (lf 141304359002337)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 7584161893) (lf 126453501706256))) (node (node (node (lf 2751602697) (lf 138552693194836) (lf 2751602697) (lf 2751602697)) (lf 62125695688745) (lf 62128917192721) (lf 8892402629997261095088)) (node (lf 117108525670547) (lf 101717107957911) (lf 123709622509781) (lf 8389615675)) (node (lf 1318945) (lf 139100905906333) (lf 141302345474209) (lf 3244301)) (node (lf 1384489) (lf 118211393167559) (lf 132506789388489) (lf 139648446742556))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (lf 132504104607919) (lf 132505178546321) (lf 2056439)) (node (lf 118209782145171) (lf 106115288719529) (lf 1810525) (lf 563017030879117372)) (node (lf 6510092321) (lf 8523341879) (lf 130307766132901) (lf 3309867)) (node (lf 6789194545579406164104) (lf 5369307144) (lf 132507057823917) (lf 109963242962996))) (node (node (lf 113809185431687) (lf 3959857203) (lf 121510330785989) (lf 8389566565)) (node (lf 102814874558611) (lf 16845856923) (lf 139103322218653) (lf 141304358985951)) (node (lf 95119098552453) (lf 35738289045536) (lf 131407143297191) (lf 3285391)) (node (lf 7315365933) (lf 8560262138234951729288) (lf 1648386740367253550) (lf 1572928)))) (node (node (node (node (lf 9597689991) (lf 117661166649416) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 16040730831) (lf 508967238012370992)) (node (lf 10403111059) (lf 6936804533563976614036) (lf 122610110881991) (lf 8523800631)) (node (lf 121506840682645) (lf 103916399665309) (lf 1008928926708973774) (lf 141304358772929)) (node (lf 1324114369164197927) (lf 112713432342661) (lf 7047258153) (lf 98966515908636))) (node (node (node (lf 1188989886728896521) (lf 126458199326806) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 62125695672361) (lf 132505178595529) (lf 974965)) (node (lf 117110136348821) (lf 135802102669479) (lf 119311374647496) (lf 16980598971)) (node (lf 270353) (lf 9298010295745849426076) (lf 9445746397716005126304) (lf 3293467)) (node (lf 57727649128487) (lf 118210990497927) (lf 1080992019110461640) (lf 109962437656616))) (node (node (node (lf 95118293082253) (lf 138554572243056) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 14430150867) (lf 2056419)) (node (lf 117659959222418) (lf 1531963) (lf 68725718556701) (lf 9445872513900345131228)) (node (lf 123708011454621) (lf 106115691372719) (lf 9003056068993060733092) (lf 3326257)) (node (lf 8560118009301034123400) (lf 114912455614661) (lf 139104127590605) (lf 138550545711156))) (node (node (lf 1187857) (lf 12550840499) (lf 134705007206597) (lf 7852564533)) (node (lf 102265051635858) (lf 68723839311931) (lf 139103053652125) (lf 141304358756543)) (node (lf 125905424130181) (lf 106115691389105) (lf 9076843046387410583718) (lf 3219847)) (node (lf 12684992677) (lf 1794253) (lf 140203907735759) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec432c34b06e9 0x1fbc2c787f090cf 0xb1c32e82ce90d3 0xb3e28d8402858f) (w 0xaa2435c0af01d5 0xcc414fc29f0caa 0xb2a0c0c0bb0302 0x5ec14f486d84fa)) (q (w 0x1ad4379486f8176 0x1a7c439c35710e3 0xd741b181ea90eb 0x21de38f854286bb) (w 0x1b9243cc41100d5 0x1252372c6e90c9e 0x2bc14946e98a16 0x12aa43dc2750d02))) (q (q (w 0x21d243ec6a90a3a 0x1034093487f8a1a 0x19442b148818822 0x199c2bd455d8aba) (w 0x198438445638cba 0x641d948838cb6 0x1b7c24284890ba6 0x221623086850d7a)) (q (w 0x221e087809901fd 0x48409482ed020d 0x222e32482b09113 0x121a24bc647092d) (w 0x1222243c48f0ca6 0x123e34286df0cc2 0x223634286bb0dbd 0x1b52447c6a9095d)))) (q (q (q (w 0x35424c48918d6a 0x12ca44ac6a51127 0xedc256c4ad0cb6 0xe8c24544b38a2a) (w 0x2ac14948978182 0x1ba606886e89133 0x226e11382b90369 0x227635d87190dc5)) (q (w 0x1b8a44fc4530a71 0x1a1c44e48a18d76 0xef425848a38652 0x1bbe35a86ee914b) (w 0x11d214ac2750529 0x229e26d84758ce6 0x11ca454c39b0909 0x1aec37048ab8ce6))) (q (q (w 0x22be1df84ac915b 0x22ba458c34d0de5 0x1c5c45048b38a2e 0x22de35f82f8916b) (w 0x1bc245cc589108d 0x96c0f548bb8d26 0xa5633a8294917b 0xe6245fc39b090d)) (q (w 0xd0c1bb48c184d2 0x135c2e386e69187 0xa5c321828e918b 0xa5e2e986e4851f) (w 0x231e34386850fb1 0xb32464c6930de5 0xa0415148cb834a 0x1a467c0b9119b))))) (q (q (q (q (w 0xd0c16548d1877e 0x235619486e291a7 0xbec37148d78d0e 0x42e086810b09ae) (w 0x1cce0f187330eb1 0xb2a3acc45f0911 0x1a1c37148d98d56 0x1afc0f548db866a)) (q (w 0x13f4342848891bb 0xfdc20283f891bf 0x238e283852891c3 0x1b92472c1f903d5) (w 0x23a627f88e78bb2 0x121a475c3bf0961 0x23b61cd84fb016e 0xa8a477c285000d))) (q (q (w 0x68416348f1866a 0x23d61b281ea91e7 0x23de0be826903c1 0x1b92299c5330dc5) (w 0x144445748f98b8e 0x23f62e9863291f7 0x23fe32d86690599 0x14e2480c6bd09a9)) (q (w 0x1d5c0f1490389e6 0x2416264853c8eaf 0x241e2da81a903bd 0x1842484c4f711b5) (w 0x103c319490b884a 0xf0447782cc921b 0x100a487c1a70d5e 0x195436f4911881a)))) (q (q (q (w 0x11a407c84d49227 0x245e2f88566922b 0xb3248cc269072d 0x1a1c478491b8d62) (w 0x9a40ef48f184fa 0xee440f491d8b7a 0x5ac147491f8786 0x248e263866a9243)) (q (w 0xfea492c4fb117d 0x1b52493c42f006a 0x9241bc492989ae 0x24b61d0855e9257) (w 0xdda497c6c50cd5 0x24ce0a4893186a6 0x17aa49ac6bb0e11 0x24de2ac855f0406))) (q (q (w 0x123249cc33303d5 0xc8449c493b89ae 0x124a49ec2a31273 0x24a284c69d0a12) (w 0x177c2ac493f826e 0x250e17d82a29283 0x7aa4a2c275055d 0x29a191c323066e)) (q (w 0xa0c33549478502 0x23324a5c6c51293 0x5ac0e148cd816a 0x253e14181ea929b) (w 0x1b424a8c0bb11e1 0x1af433549538d6a 0x136c058847092ab 0x16842a749578d02)))))) (q (q (q (q (q (w 0xd6c1c9495982d6 0x106c2ee840292b7 0x18ca4aec63b0c6a 0x17b44afc63b03fa) (w 0x1b0c0f549618c66 0x25962d381c692c7 0x1e7a4b3c0cd01dd 0x10bc2954969815a)) (q (w 0x25b62e386d092d7 0xe424b7c6790da9 0xe524b8c227043e 0x17b24b9c227043e) (w 0x25d631a863b0812 0x24ba4bbc5a107b1 0xf44bb497988ca 0x25be183896e92ef))) (q (q (w 0x18da4bdc7330ef1 0x334075497d8b8e 0x250e054894292ff 0xf6a4c0c27d0541) (w 0x260e01e84310b4e 0x25bc18386490525 0xf524b7c0af0cf2 0x1d4c0f149858862)) (q (w 0x1efc0d387e48ea7 0x262609b80f0930f 0x7aa4c5c31903d5 0x1e8c4c6c331063e) (w 0x264633182a6931f 0x1e9a4c9c03501e1 0x2b43d94995815a 0x26660ff82a2932f)))) (q (q (q (w 0x25a2435c0cf10d5 0x28c1444969815e 0xf401c87828513 0x26762f0855a9337) (w 0x267e34f80cf0569 0x26860ab814f0f45 0x267a4d1c6490de5 0x136c293499f86ae)) (q (w 0x269e0a78526934b 0xbe24d4c3610e15 0x2a407549ab8506 0x1c2a4d7c0cd135b) (w 0x191c15649b18d76 0x81c19c42ad856a 0x26ce01a80ee856b 0x24f60d8827d1279))) (q (q (w 0xcf24dac3ad0abd 0x7124dbc20705de 0x121a2d0c16b0b42 0x2a424649b9875a) (w 0xf42d049bb8526 0x118c142866a8b43 0x22c634f88b0937b 0x12ba4dfc34b1289)) (q (w 0xbd433549c188be 0xc944c549c385ee 0xcf24e2c2a31317 0x79c1a041ff83fe) (w 0x117c245433b8676 0x271e0a683788683 0xd4c37949c9861a 0x11c24e6c50f1397))))) (q (q (q (q (w 0x273e33d80b109be 0x274631d84090c69 0x71a4b2c03d12c9 0x143c24a49d3807a) (w 0xe4c12a898a93ab 0x2b43d049d7872e 0x276e04b80c493b3 0xe4c1cc826106b9)) (q (w 0x277e333856093bb 0x1b8433181f90541 0x10d41ed49e183fa 0x7940f3836a93c7) (w 0xc00080dc93cb 0x27a630381ea93cf 0xe4c11281fb04e1 0xba419e49eb872e))) (q (q (w 0x27be28a84aa93db 0x27c623285110955 0x35c4f9c4670961 0x145c38649f58d62) (w 0x12c24fbc6b106c2 0x1e324fcc4b50a62 0x7aa4fdc03d006e 0x11ca4fec31b0656)) (q (w 0x63415049ff8cfa 0xe62500c1e704fe 0xc41664a0382be 0x5a414f4a05805e) (w 0x28262828538940f 0x15ea505c4250c1d 0x17c42b44a0d8a8a 0x284612b8396941f)))) (q (q (q (w 0xe5c1cc835f13f9 0x7ac4fe895a9427 0x256e509826304ae 0x13cc50ac4490a85) (w 0x110c28a8540942f 0x1444272853c9433 0x28762e486d29437 0x287e25885730599)) (q (w 0x28860c980cd0599 0xa9415182e903fd 0x288e01d89e283ff 0xa8a512c21f072d) (w 0x135c05486e30cc6 0x7aa513c46f08e6 0xe641ad835f04c6 0x6b41644a298726))) (q (q (w 0x28b62f785669457 0x312517c66f1121 0x1c9437184ef09ee 0x28ce1ad81ea9463) (w 0xb2251ac69310e1 0x12ba51bc6ab06c2 0x12dc4e04a398a6a 0x2c006829e9383)) (q (w 0x281e0548a069477 0xfe24fbc71f13ed 0x19bc2384a3d809e 0x164c4124a3f89be) (w 0xb40d84a418b52 0x291611382c51487 0x2422523c5d30dc1 0x8844724a498e4a))))))) (q (q (q (q (q (q (w 0x292e012857e91cb 0xa8c154827f11c9 0x17c437742a98732 0x160c32f870a949b) (w 0x114c31d4a4f8d4e 0x105c0374a518b6e 0x295628b84ac94a7 0x15142d586ad0afd)) (q (w 0x296612b898a94af 0x28961af8a250591 0x26a6327864d1351 0x296e2d2859f10a5) (w 0x262a52ec1af0599 0xe641cb8a5f86be 0xdae174836a94c3 0xa9247ac36711e9))) (q (q (w 0xb22531c68b030e 0xd9c3858a658456 0xb32533c6ab0d76 0x29a613e886d044e) (w 0x29ae32b86bf03d6 0x21b2515c6af1455 0x29a41b54a6d8d5e 0xf041fc436b90da)) (q (w 0x26664cc82a494df 0x1872538c517111d 0x90c3cc4a738be2 0xbbc3354a75848a) (w 0x29e61a182c894ef 0x273253dc8f510d9 0xa8a4e6c69d0d6a 0x29ea1b5c27d06d6)))) (q (q (q (w 0x1aac4364a7b8d56 0x299c49c4a7d86c2 0x258c3854a6784fa 0x2a061d0818c94ff) (w 0xfe2541c2a50916 0x1e32542c4530b62 0x37a543c827048e 0x31206fc0e1000a)) (q (w 0x1222070c0050002 0xe742ac4a8989de 0xc740f54a8b8baa 0x7a419f4a8d865a) (w 0x198c3854a8f83ca 0x2a4e2a285789523 0x2a563c482471009 0x258a542c3c11509))) (q (q (w 0x2a5e388870d0c02 0x2a6642d830d0f61 0x2a6e414830d0f4d 0x1acc15883430e19) (w 0x16944134a9d8c92 0x29645144a9f8b52 0x98c1cc4a5994c2 0x197c2b04a61864a)) (q (w 0xe4a551c6df1543 0x1c42154c3290552 0x632387c70f0cae 0x21e2388c0130402) (w 0x12ec2594879802a 0xa2617a82888967 0x29f24dbc6dd136d 0x12ec4594a7d85a6))))) (q (q (q (q (w 0x241e02289069167 0x2672496c6891259 0x1a244da499d8d06 0x256633f8958936b) (w 0x2a8a4eac0d113a9 0xccc4f04aa38d06 0x2a962c38a0e93c3 0x269a553c69f0de5)) (q (w 0x1a1c49e4aa989ba 0x2a763228a9c927b 0x1262513c687144d 0x1d3c0f146a18d42) (w 0x1d463a881e28e9f 0x9ea0f1c75503c5 0x1df43a7427b8ec2 0x1d563bf87708e9f))) (q (q (w 0x1cf23a8c77f0ea1 0x1dec3a1473d8ef6 0x1d2e3bd874a8e87 0x78a13dc77b04f5) (w 0x1dbc39a41e38eee 0x1cfe3b7873e8e6b 0x1d1a3b0c76f0ed5 0x1d9c3a647478ece)) (q (w 0x1ce63b387388e9b 0x27823afc7670ebd 0x1a6c55247678d0e 0x1dbe1ff88848ed7) (w 0x15322d3c5a71445 0x5ac2a7477182d6 0x1dee28c84028eef 0x1df618283070f69)))) (q (q (q (w 0x1dfe2d4859f1045 0x114c2db83a107f5 0x1dde33f8776910b 0x16dc22983a507f5) (w 0x2a9633d8a1c93c3 0x15fa50ec6771439 0x2ab60d38aab8d5e 0x9f40d381ff0591)) (q (w 0x1dee289877a83ff 0x17a4557c2070dc5 0x121c20786611563 0x13bc24786850912) (w 0x266419e82a2891f 0xa4a559c6630d86 0x23d446c4ab584ea 0x2ae61a98374956f))) (q (q (w 0x19c44184abb860a 0x17e431a4abd8ce6 0x8b41b44abf8b66 0x2b0635d89350e1a) (w 0x2b0e2cb85a31045 0x2b163f6859d0fc9 0x2b1e418859d1039 0x20d2559c64f1565)) (q (w 0x2162564c8310b2e 0x1a565c5890b2e 0x1b7a566c8ff034a 0x19c442a4ab19562) (w 0x110c29c4acf8cde 0x2ac2569c51915a3 0x239256ac485081e 0x77c0ee82c906ca)))))) (q (q (q (q (q (w 0x1aac2fc85b30ac6 0xc344334563834e 0x219e182886695af 0x2b662fc81a70af5) (w 0x2b6e12380370391 0x2b760b5867f0521 0xe4c12a82611465 0xd7c1cb4a338732)) (q (w 0x28cc546825515bf 0x2a943248adc95c3 0x2b8e13982b0954b 0x12c2572c4b90915) (w 0x5c1504ae7819a 0x2806500827f15d3 0xe4c3b3822103d6 0xf72154c2a90732))) (q (q (w 0x5a42a747678862 0x2bb633e846e95d7 0xa8420982030bd1 0x195c32e86e10dc6) (w 0x1b8c0fe88dc95df 0x1aec38648dd8dca 0xca434382a895e3 0x2bce0678ae28553)) (q (w 0xa8c00b82030319 0x1b9437186630542 0x5a40c981c295eb 0x9fc50082a295ef) (w 0x98412a81ea9403 0x2bee286852695f3 0x3aa57ec0cf0561 0x65c2b44aff819e)))) (q (q (q (w 0x2c0e05a80069603 0xa9c2f486630dcd 0x4a4388805f00c2 0x198425847118d0e) (w 0x2c1e0de82ac960b 0x231629588c50c41 0x11c2584c24506f1 0x1c443d24b0b815a)) (q (w 0x11bc05480ad09ae 0x184c0db878b08e6 0x33c05680ea8e23 0x2c3e38c881a961b) (w 0x1b9a571cae3054d 0x135c05489919322 0x11bc23981690b8e 0x2af4409854f0a96))) (q (q (w 0x2a42394b118d0e 0x1694588880c9627 0x70c51080ea9623 0x2c563548af09443) (w 0x22b258bc4d711f1 0x204c40d854b0b8e 0x2c6e16989809633 0x153a58ec4130bd1)) (q (w 0x281e4098473140e 0x159a58fc2ab05ba 0x5a41534b218d2a 0x153c13e80a91647) (w 0x2c9640987e308e6 0x1d92593c6bf0dc5 0x1ba0f1c31703c6 0x33c077406f8822))))) (q (q (q (q (w 0x1d96338854a862f 0xa8c0b480a91441 0x1ac413e82d31302 0x2ca61a583769443) (w 0x15b2595c0c1000d 0x2b9c0754b2d832e 0x12ac1de8814965f 0x187c32b85070be2)) (q (w 0x1bd230fc8c50a52 0x187c30a83570a1a 0x202c25c845f0d0e 0x2c3c58c461f9306) (w 0x28843f186990c3e 0x204c338854b0d0e 0x231605c8b2a8c3f 0x23aa510c34b0fed))) (q (q (w 0x3040758007019a 0x9f415380a90172 0xddc51087e30d62 0x12e40b4861f0fee) (w 0x260c338880b0a9e 0x50c343845f1026 0xfca30fc5a51622 0x187c40748eb8776)) (q (w 0x260e20986e28c3f 0x22a2510c3b710f9 0x3042444b0f89f2 0xbec1bc87f69623) (w 0x187c19483351342 0xabe32482ae8c3f 0x2bc24d0c03d07b9 0x135c2384b198e32)))) (q (q (q (w 0x2cc616982ca9657 0x1ae428683550de5 0x2c963438b2486ab 0x2c5a388c2470e21) (w 0x1fdc237854b071a 0x1c441228813140e 0x2af440685a50c3e 0x1c4419487f68e23)) (q (w 0x2602388c61f048a 0x153c1698a0782d2 0x1a1c55ec8130fc6 0x9143fb4b178b4a) (w 0x24ee054893a9667 0x1ec23b3c03d0ecd 0x3ba59ac7a7077a 0x70435683bd15ce))) (q (q (w 0x245c2a784b9102a 0x117c3b388131016 0x33445741c18d32 0x2e406080eb000e) (w 0x20ac25c84890152 0x14a426b8507113a 0x22be22f86870a56 0x2b9e2a382810cd5)) (q (w 0xefc42e80db0d76 0x12e425584af077a 0x3ba59bc45f0d0e 0x2bc40678343160e) (w 0x2c0459b882b0e32 0x2a45974b078556 0x12e442e8489077a 0x135c44e882b1602)))))))) (q (q (q (q (q (q (q (w 0x1a1c58385070a4e 0x2c0442e4b0788be 0x185c58386a90d5a 0x2c5c34c81c1115e) (w 0x12aa0e0c5a50ece 0x7045994617859e 0x70433888128383 0x50c388861f101e)) (q (w 0x7041948b328383 0x17242a541c18c3e 0x14aa30fc8131032 0x12e4244471189b2) (w 0x192a583c0bf115f 0xd3c1bb4b1784f2 0x1ade35b86d4965f 0x187a599c6a90e25))) (q (q (w 0x7042d28b37959e 0x225e34688968383 0x2ce610882150de1 0x1bd610882150de9) (w 0x18e259dc7191159 0x2cfe3788b3d8bde 0x2cec2ed835d1629 0x9f416e4b418e46)) (q (w 0x2ce25a1c29f054e 0xabe108820f055e 0x12aa5a2c74f0eb5 0x17425a3c6ad077a) (w 0x1d543b28b4983e6 0xf443b4c4390ed2 0x2d361db84029697 0x2c3c24484ad09ce)))) (q (q (q (w 0x1a1c3f3845f0972 0x9f416982a2969f 0x2d440678b4e96a3 0x3c407780a9019a) (w 0x141c1948b4b006e 0x2d3e343852b0a4e 0x2d4e22f84b9095d 0x2d4a5aac7151269)) (q (w 0x20240668b578d52 0xdc12180ef0ff6 0x7045a7850d1696 0x149c283852b15da) (w 0x2d043f84b4b8286 0x19c455e4b4f8fea 0xc5a55ec3290d0e 0x2af43b4c769007a))) (q (q (w 0x2a1c5a0882a957b 0x143455e807f0866 0x149c283852b0652 0x10cc3fc407f8d0e) (w 0x17e42a34a878486 0x1c5449a827d0cd6 0x2af622f86bb0d52 0x209c40e882b0fca)) (q (w 0x1c5458a4b418d0e 0x1f8455e880896b3 0x2af634387fb100a 0xb9c5adc27b0ea5) (w 0x7044bb8b4085cf 0x200a5a0c50d0a0e 0x24d42f785f91602 0x201440487150d52))))) (q (q (q (q (w 0x2a1c3b48b4096bb 0x2bb40e08b4b00fe 0x1fe0a1852b0a4e 0xd841c88325152d) (w 0x1a3b4c71d05a6 0x2d2e06c8b4181ae 0xab203fc07f1031 0x1b625afc211041e)) (q (w 0x1ada5b0c5cd03e2 0x25dc21c46b785fe 0x9343ae8b638ec2 0x936295867116c2) (w 0x20542e385f90c71 0x206c2b5854b0e3a 0x10bc2b5c8170fee 0x85410786710a56))) (q (q (w 0x9360a18233049a 0x1adc2958b630ead 0x93411a875d8ce2 0x936338814316c2) (w 0x1fec4048b57150d 0x29f43f14a878486 0x2a1c5abc0cf1036 0x93401b80ef019a)) (q (w 0x50c295850d15da 0x1fe03f81c10a0e 0x1fc126c1430a4d 0x854107856880ff) (w 0x2af655e8806950f 0x2d8619483270f69 0x2d8e343832916a1 0x22b25b2c5f90c75)))) (q (q (q (w 0x26025b3c6870652 0x2da616986870652 0x130c209851d0805 0xca444e88ad169e) (w 0x1fcc3f087f50d0e 0x1f8439187f0969f 0x1c8c3fb4b6b8fe6 0x22ba5b6c819102e)) (q (w 0x7045b648af88be 0x2dc633186e296df 0xca447c4b73854e 0x20643fb8b758a96) (w 0x1fc26b867116de 0x2dde399877296df 0x1ae44644b499692 0x2d2428686b9868e))) (q (q (w 0x2dbc11a823d0a96 0x2012464c6710382 0x21825b7c7150e32 0x2dbe5b788090e46) (w 0x217c403871d10c5 0x2d8414f4b6f96de 0x1a1c5b94b6185a6 0x2de62fc870e96e7)) (q (w 0x15e25bdc68d106d 0x17e42d88b7d877a 0x2e0622f848c96ff 0xdd25c1c6950ad9) (w 0x171c36f4b8585f6 0x152c34387150d76 0x232440c88171036 0x1fc26b86710382)))))) (q (q (q (q (q (w 0xd1e1a383749193 0x1a34583c45f160d 0x1e945c4c80b170f 0x192a5c5c977101a) (w 0x9f459846cb8d96 0x2e3600d80069663 0xdd25c7c03d01e1 0x4c25c8c2ff068a)) (q (w 0x10cc1ee42138426 0x2e5626e8b8a9727 0x1fc26b88c909b2 0x6b4168407f9026) (w 0x2e5e2ed818c9193 0x2e525ccc0a9054d 0x12e44524b9589ae 0x2ddc2e84b9b88be))) (q (q (w 0x2cbc5c5854b0612 0xb8426b8671172a 0x2062184c37906ee 0xde417d8671164a) (w 0x70403f830909b2 0xde417d8309163e 0x1fc0e081b706de 0x143451a43098ce2)) (q (w 0x2c963438b7a963f 0x16025bdc6b11661 0x2bfa5c5c6a90bf2 0x2e7e2448b9d8152) (w 0x2dd25d0c4b908be 0x2dd63fb881916da 0x135c33881c1172a 0x13645ba4b958612)))) (q (q (q (w 0x19c40e08309172a 0x2a4091430989ae 0xc260a1830896eb 0x2e5616880310969) (w 0x1d725d1c6b30e25 0x1d942e687f7165e 0xc2403f81c1006e 0x4bc1bb87f68ebb)) (q (w 0x1fc3ae852701de 0x1ce43b6475d8612 0x2d0a21cc0590872 0x4bc07580a915d6) (w 0x6dc1bc837705f6 0x2d7239ccb250ce2 0x1ce44038abd0d32 0x141c03f81c10a1a))) (q (q (w 0x1fe3ae83090a4e 0x1c740dd8b3d0ad5 0x1e2c40d854f04da 0xdc3b288170b8e) (w 0x15ae1b7842f0ce2 0x15ac07780cd16ad 0x15ae29585270a1a 0x1fa39cc0cf0565)) (q (w 0x1fe18481c10ad6 0x706245840d0a05 0x22b22b5c5ff1269 0x1d7634383330bb6) (w 0x1fe03f830915d9 0x1fa184c037062d 0x1c54450407f8286 0x204a3b6c6870ecb))))) (q (q (q (q (w 0x1de42fa407f80fe 0x17c2ed820a8beb 0x2af62e3863c9143 0x149a59ec59f1025) (w 0x2cf403f4b5789b2 0x2cf61ae870a80ff 0xdda17fc2ff068d 0x6b42bd434786a2)) (q (w 0x1fc4074b5d8bfa 0x2c0634c8b0080ff 0x2a5a5d2c7150eb9 0x1aac1b0876904c6) (w 0xd7c1c847698e3a 0x2ea603e808e974f 0x17e425a86650af1 0x1c4a5d5c5b1077a))) (q (q (w 0x26645414bad8cbe 0x225c34682810172 0xefc06c84b09507 0xe6c1f94baf8d62) (w 0x1d7447a870c9763 0x7123aec6bb0e2a 0x1afc3734bb38326 0x2ede39d8072976b)) (q (w 0x2ee615886491161 0x2eee38e835d152d 0x19dc0f981ef0a99 0x95c1ae8a7e8a9b) (w 0x2d4253fc71d04c6 0x2ef63468327017e 0x2efe2d885f913a1 0x2f0638e85f914fe)))) (q (q (q (w 0x2d1e25c845f168d 0x2f0e2d883bd07f1 0x1224245840d0765 0x2f1e35f86e0978b) (w 0x36a5e4c5db0dc1 0x122a5e5c4ab005e 0x1602488c4891222 0x2cb248fc5fb123e)) (q (w 0x95c0f54bcd8d46 0x10cc2944bcf84c6 0x2ece5d982cc97a3 0x1c3a5e9c6630549) (w 0x13643f94bd58c0e 0x19f426c846e97af 0x143434f8bb897b3 0x117c44b4bb98696))) (q (q (w 0x2f761cf83fa97b7 0x6c25efc30b06f1 0x2f862bf85790456 0x1ec45f1c4e90805) (w 0xfe400783f097cb 0x2fa61da83f097cf 0xa8a5f5c0b90915 0x2fac0034ae995d2)) (q (w 0x2f6c22f83bf07c6 0x2fbe116860c97db 0xfca5f8cb15126a 0x2f2c4474bf38042) (w 0x2fd62f785689797 0x12b25fbc4c70d8d 0x1a5fcc3bf01b2 0x17fc4b04bfb88ce))))))) (q (q (q (q (q (q (w 0x176427c888c97fb 0xc3435986d497ff 0x2b43d54c0189ba 0x2ba45cb82a09807) (w 0x2e5e32b865d0dc2 0x2e4a602c2d50f79 0x18045d14b938072 0xcc44c686d511ea)) (q (w 0x1fc6024ba385f6 0x8441254c058fc6 0x1734367837906ea 0x12e45f684aa980f) (w 0x8e45974bed88be 0x15362a68bde8473 0x1ef2597c0ad147d 0xbec5cc4c098b7a))) (q (q (w 0xd0c1ba80eb1733 0x1aa45d58713019a 0x25ec2fb4bab8bf2 0x20542b685670332) (w 0x1a64375854d0d6e 0x1cc430987f70cee 0xdda0ccc5230e5a 0xd263518349150e)) (q (w 0x6624bdc46f1019 0x148c39885850b66 0x66660282ab05ba 0x17bc2fc85671029) (w 0x152c13585c70c6e 0x19dc21786990f16 0x2a1e405852b0866 0x1cc24bec26b12f9)))) (q (q (q (w 0xb74291872d150e 0x6660cc8c050556 0x2a1e067834b0561 0x204c0cc859d1015) (w 0x302e2d988148333 0x17e43c5897d0a95 0x25f6219842f0cee 0x2052606c40f0765)) (q (w 0x1de24becc0b12fa 0x152c2fb8c070ebe 0x10cc4be83490ace 0x1a6433b86eb0c26) (w 0x76a3afc07f07aa 0x16743af497d82d2 0xb74291872d0e62 0x1fdc0cc8c050556))) (q (q (w 0x2f920ccc8131016 0x12e45a384fb1442 0x141c4bd810908be 0x25ea3afcacf0a4e) (w 0x1d7e567875f160e 0x1ccc3bc85f70acd 0x1a642a686b70692 0x153656b87b08693)) (q (w 0x72c32f86671755 0xef42fc8b8b0af2 0x204a0e5c5bd0d52 0x1bac309875f0692) (w 0x2b5c3d7475f959e 0x184c3af854d0692 0x149c28381cb0dd6 0x16244094349959e))))) (q (q (q (q (w 0x141c0e58349102a 0x1a8c2b341cb8a4e 0x1cb40e587f68693 0xb7429187310332) (w 0x92a0e5cc050556 0x2e84406454d968a 0x6640e584d709b2 0x1ef20ccc143180a)) (q (w 0xd42b141cb80fe 0x1d7e40587e307b2 0x1f8c2a78ba3140d 0x281e35485270a0e) (w 0x36447a8181000d 0x69c16682c901ae 0x16742c4827d104a 0x281c5a2c6a9158a))) (q (q (w 0xdd413989429743 0x33c1a58a8701d6 0x2b3c5d089438d32 0x2a44bf8a7a9743) (w 0x2e8c4c082a302ea 0x29ee13e85270a0e 0x250c3f64ba38d52 0x2e865678ba11746)) (q (w 0x9f405f81690549 0x2d143f1880d0a9e 0xf544054b4589b2 0x2b3c4a18b449747) (w 0xa8a5a2c8131742 0x199c4c6886f1606 0x2e2c2bc81a30352 0x16f435483bd0bf2)))) (q (q (q (w 0x2eae12083789743 0x281c2c48a7b0fdd 0x1fb2503cba10d52 0x250c3548a0714f6) (w 0x2c1c4064a07959e 0x281e50384d709b2 0x2d1253dc1a10591 0x26bc4364a07940e)) (q (w 0x25ea583c6f91566 0x151c583866b08be 0x9f456786a90ebe 0x2e401080068ebf) (w 0x7fc2b182cd0182 0x16245638825130e 0x1fc13e875f0b3a 0x204c4a187e30d52))) (q (q (w 0x1e920ffcacf08de 0x72c50381ff09ba 0x148c398872d0332 0xef40d38b8a83ff) (w 0x117c40645638b7a 0x9f43548b070cd6 0x2f2a3afc5630a8e 0x141c6008b4715ce)) (q (w 0x1e8422f84b90a4e 0x250c56786a90fce 0x2b3c237475f8ebe 0x146c255475f8ebe) (w 0x23141df86169287 0x288424284890736 0x13743d4845f0972 0x1d7c35484d709b2)))))) (q (q (q (q (q (w 0x6640e58a0703fe 0x1fdc291872d0e62 0x1aa45bf41998286 0x7fe2d98ad88397) (w 0x185e067834b0559 0x1b543598bf50e25 0xc1c369475f8d2a 0x281e21283ca930f)) (q (w 0x13b456cc4e10805 0x2c1e04f810695cf 0x1be637c82f30d8d 0x2f425a2c0a108d5) (w 0x5444d24b7f82aa 0x2e8606682c69717 0x29325e5c43d0a81 0x108c1e74a4d8d36))) (q (q (w 0x2f9635589b097a3 0x1b7a299c52d0a65 0x13bc2434c018e42 0x301e2e986de980b) (w 0xc745468bcf15bd 0x1abc52e4c0b9452 0x172433b854a94bb 0x1a9c2fc8a7e981f)) (q (w 0x24a617d892894ff 0x292a608c0250795 0x175431e4a4b8046 0x30562e3854a9827) (w 0x305e3e385970f95 0x6ca60cc50d1551 0x306e018822b0aee 0x302a60ec7191361)))) (q (q (q (w 0x10c42944c0b8e46 0x12bc21183ca983f 0x308e1ae83929843 0x16443e44c2594c2) (w 0x2e5c5774c278f7e 0x2a061d18a8095df 0x2e5e15289990319 0x156a539c58f14e5)) (q (w 0x28ba614c5d70306 0x15142ad4c2b89b2 0x1a7634e8870985b 0x12c2438c22d14c9) (w 0x10bc31c4a6588be 0xb40d94c2f8b8e 0xcbc27e889c9863 0x30d60fe83909867))) (q (q (w 0x258a61bc45f0909 0x23d4387870d10e2 0x12f41d084849873 0x1d6625b87589877) (w 0x23924f1c03913c5 0x87c0d94c3d86b6 0x2602620c2c7187f 0x13bc3724c3d987a)) (q (w 0x3116229863c9887 0x298a570c16115c1 0x3645324c478176 0x2c0e05d8b029893) (w 0x12ca45dc6b51175 0x13b4201843d17e6 0x312e1df84e10902 0x10f429c838d0a75))))) (q (q (q (q (w 0x114c2a0438d8a2a 0xe43c54c4d8976 0x10bc22c83d7189f 0x313e62780ee98a3) (w 0x1532629c13702ba 0xdd40de80390616 0x1fdc0a0837701de 0x3144629853f0e4e)) (q (w 0x1cfc07a4c55902e 0x20412081310eae 0x3bc3c587f706ee 0x1e9409b815d02be) (w 0x204c2cb861e81eb 0x1c9c0af8a588483 0x136426f88110f4a 0x2064339846f05a6))) (q (q (w 0x19cc05784728e7f 0x1d5c39f87d48eaf 0x1c8c1948a268e7f 0x1f5433982d30e7e) (w 0x1544409473f8eae 0x1b940b485c70ba6 0x2302513c72316e6 0xbc447248c185b2)) (q (w 0xc5a472c3990726 0x9b43c58037027e 0x9e462a880a96e7 0x33c325850714a2) (w 0x21d44cf820d045a 0xd7440d81eb0d6a 0x1c9c1008013031a 0x31124cfc343102e)))) (q (q (q (w 0x152c40585c70b62 0x1a2c409859f12ee 0x9cc0cb82a7102a 0x267c06782b1055a) (w 0x2dcc1ca834305e2 0x4a409188c10f7a 0x1364408872702be 0x1e941938a271032)) (q (w 0x11cc26b80a9015a 0x205c39f87e312f6 0x1d5c3ea867308da 0x206c35a8818855b) (w 0x14f439fc71f0e4a 0x289e2a2866a933f 0x192a5b9c34d1035 0x642444c558d6a))) (q (q (w 0x53c0754c57890a 0x99c3c54c59815a 0x316e01a803903be 0x19e626c867908dd) (w 0x53c62ec0ab01d5 0x31860ab80ea98bf 0x126a631c8c50911 0x2b4453449b8a1e)) (q (w 0x319613a864a8a1f 0x206a633c6010e1d 0x1ad440d4c698a12 0x90440b864b0e3a) (w 0x2032635c66f0d92 0x16242b34c6d8cf2 0x1c242f785f9102a 0x205c32586b51036))))))))) (q (q (q (q (q (q (q (q (w 0x204c33786c90482 0x31c628589a698df 0x205a4cfc99f0c95 0xd43de881311ee) (w 0x16142d4859d0b46 0xa9a1ebc3d507ae 0x5434585eb13be 0x4a412080630026)) (q (w 0xc9c0af8a49000e 0x2a405687a501f2 0x19cc156861308e6 0x1a6426484d307fe) (w 0x23de44a880e80c7 0x1a3424489df896e 0x1344031880d118a 0x27c06d40638992))) (q (q (w 0x114c25d853898e7 0x26400c80c298eb 0x13242688489090a 0x31e6449880e98ef) (w 0x57c3d280cf18b9 0x277c13a899f026e 0x19d434c8757101a 0x2f41d1848698f7)) (q (w 0x18c63d87d498fb 0x18e3f184c9099e 0x2f4257864d0911 0x134407c800701b6) (w 0x31ba63dc4c9099e 0x1a14344881918d6 0x31ec63b4c7f8c9a 0x26162d1898498f7)))) (q (q (q (w 0xa4c640c0ab0f49 0x2db437182fb065e 0x2a72641c36f1032 0x1c74642c6a9019e) (w 0x320c643c6b51036 0x12e44058985102e 0x203c3258c7f18f6 0x19d43ab8895101a)) (q (w 0x133c269828b04ea 0x20443f186990992 0x321440d4c7b80c6 0xb644cc4c7f8d6a) (w 0x206c01e8bbb0f7a 0x3216067887f01de 0x21fc64286a91035 0x50c267864b04e6))) (q (q (w 0x202c4c28817190e 0x231434684890972 0x19e444a880d101e 0x132426784d10cde) (w 0x143409a4c878d32 0x206c06783571913 0x1f5464388191146 0x1f8c26480f318f6)) (q (w 0x18e03188110286 0x15442a786191691 0x83c0f882fd051a 0x5244df837706ea) (w 0x204c3ea84730696 0x1a143418687101a 0xa3640c86990cda 0x1d5c543827903c5))))) (q (q (q (q (w 0xddc1ba81f10476 0x25ec26d834b0292 0xbf634c880d0ce6 0x202c30cc4b918f1) (w 0x31ee34c8985137f 0x31ec63b4c878912 0x2644628007017a 0x132426882fd190e)) (q (w 0xc143d242fd851a 0x2f413a86750526 0x26446280070faa 0x2dcc1ba4c778152) (w 0x1b7c17d871516e7 0x16742a54c8b8dce 0x171c2e988130ce2 0x32344df8488991b))) (q (q (w 0x26fe34c8c8b18ee 0x12c0d1825303b5 0x3e407d800703d6 0x5a43d288150f7a) (w 0x202c2c285890b3e 0x32342a5855109b6 0x174c2ed881312f6 0x20343398c8b0b8e)) (q (w 0xbf440b8149137e 0x132426884d3051a 0xbec43240f99032 0x1c8417ec6e3051b) (w 0x152a432c4c909a6 0x4c263bc6710b2e 0x1d4439d8073019e 0xa9a039c0f305be)))) (q (q (q (w 0x1f5404c80a302fa 0x1cee084830501fe 0x19d44068c630fa9 0x1c5c5b94c8b8ce6) (w 0x2dce37386df05f6 0x115440585a31745 0x5f45714c8f885e 0xf643ea80a901c6)) (q (w 0x202c3ab84730b46 0x1a6425b84bb101a 0x57439d87a495c7 0x203c6478ae30a76) (w 0x1ef4039878b112a 0x7c4122823b0492 0x206c1a6837706ea 0x31dc409828d116a))) (q (q (w 0x133c2698b730b8e 0x204443288170992 0x31e2039c81901f2 0x322c406823b896e) (w 0x132426880730ce6 0x1ce07c88110d32 0x1c8407cc4590a7d 0x1ce0a08072851b)) (q (w 0x1f5239dc4531015 0x1a1c571c80d0eae 0x20640398b738d0a 0x1ce03187f70fc6) (w 0x2032645c5c918ed 0x2045db4c8f8eae 0x3bc098830b0ea2 0xddc1ba8b9116be)))))) (q (q (q (q (q (w 0x20606781410696 0x1fdc03980f30fc6 0x3cc040406380c6 0x1f540c382a680e7) (w 0x2ede33886751026 0x1a1464389bf102d 0x32461dc8578937f 0x153a649c6a70c0a)) (q (w 0x17e43844c958b3e 0xcd40824c978d4e 0x22543f14c9985da 0xb961728b169937) (w 0x14ea58bc0651111 0x2df264ec515087a 0x35424d4c9f8d5a 0x126e28c870e81ab))) (q (q (w 0x110c2014ca18bfe 0x329626b846e9947 0x13c440c8ad70f49 0x3296652880d09de) (w 0x19cc40c84ef1019 0xc9c0824ca78cde 0xbb40814ca985da 0x32b62d483d89957)) (q (w 0x3252657c6ad0961 0x2f82658c67502d6 0x204c35683bd0a8a 0x164c2cf880b102a) (w 0x32ce3de85850b52 0x62265accb11025 0xcbc3724cb78406 0x32ee26d897a9973)))) (q (q (q (w 0x229265ec499101d 0xcbc37148a58d5a 0x33062268ca2997f 0x40a472c8e5053d) (w 0x239647282ed064e 0x330e0be82d9053d 0x122a656c03d1959 0x32b440583a10c32)) (q (w 0x19c4409866d0d32 0x1c0528673101a 0x231466187bd030e 0x20641948673101a) (w 0x331633888130cde 0x1c27e83ad0919 0x19a413f8281020a 0xca44628cc5054e))) (q (q (w 0x19cc40c8813101a 0x3316336866f0ce2 0x2cb42af85ad1029 0x203c4058cb3074a) (w 0x1f8c34c8895195a 0x224c03f4cc78f7a 0x1c5248811198e 0x9fc14087bd020a)) (q (w 0xa9c16c86630cce 0x1f8c0318699053e 0x1ef2524c3290d0e 0x1c0bd8cc7992a) (w 0x331a665c1691993 0x332c05182a305b2 0x5a419486871026 0x332e1d0848a998f))))) (q (q (q (q (w 0x16b45f04ccd9016 0x20542a286ad077a 0x203c4058cb3165a 0x330c3de8895195a) (w 0x1a641948a49198e 0x29263f18063198a 0x202c25c8a810915 0x2254656880d101e)) (q (w 0x2f525f0c7bd0cf2 0x7ac38f835d0a2e 0x1ab433589c30d8e 0x32cc59688150a8a) (w 0x1ef43f1869900c6 0x2f8440888f717ab 0x5f400380a50146 0x1f8c34581870306))) (q (q (w 0x205a5f0ca491032 0x32aa659c7271916 0xb6447282a302be 0x31ac63f4cc79966) (w 0x203c28386d50c92 0x13740a788950a4e 0xc9c3d28cc71022 0x204c34c82a305f6)) (q (w 0x2c343d24c6b85b2 0x32cc472813702be 0x1a3440686791022 0x32543de82d918d6) (w 0x204c66488130146 0x18c662816917c2 0x239652488190fc6 0x12ec1de845317cd)))) (q (q (q (w 0x205440585b11022 0x25dc40b880f00fe 0x167c30f8893165a 0x32a414f82d90f7a) (w 0x204c6628699000e 0xb642de81d8961b 0x205c3de819304d2 0x162430f8b2d1706)) (q (w 0x20425f0c8130d32 0x229425d84b918da 0x31ae40c8be1102a 0x16cc0c98b831029) (w 0x9a416c81e103ae 0xf6440b87bd006a 0x204c2ce861f12ee 0x202c63588f698db))) (q (q (w 0x2c34052809f18da 0x32a41534b0d998a 0x41a635c66908ce 0x32a41538c9584fe) (w 0x29244728b0d0d16 0x2b92654c7e300c6 0x32b4406880b0742 0x1ef45ea88110cf2)) (q (w 0xa9415382d9064a 0x20646358ca90146 0x29244728b0d0d16 0x1f8c47b87e300c6) (w 0x2926239880c91cb 0x331447280a9118a 0x10e2472c7e300c6 0x434646852b010a))))))) (q (q (q (q (q (q (w 0x53c14a816d01e2 0x171c40885e918ee 0x1b8426b84ef09f2 0x1d5c40688130dc6) (w 0x2054452880a82db 0x3ac48b8985019a 0x206c2cb814f18f6 0x1c9438c8b6d1022)) (q (w 0x204c1b786c902da 0x203444a880f08be 0x22920b6c6990eae 0x202c40a84b918e6) (w 0x10e622f859d0b12 0x15c408814f0219 0x96c105872509ae 0x5a40b686e10dce))) (q (q (w 0xc4c40c8685052a 0x20340558ab505f6 0x9d432586b30eae 0x152c2e38cb10f7a) (w 0x15e40986750d32 0x43634284fd0dcd 0x141c28b824d1021 0x205c40d871d18fe)) (q (w 0x206430f86b50d96 0x1acc44a880f021a 0x192c409854b0b8e 0x1aa459e410d8d32) (w 0x205c40d86010e3a 0x27f440c861f0d6a 0x1e94086832f0656 0x10e432586b300ae)))) (q (q (q (w 0x22543ab880f101a 0x1f8c13a869901e6 0x204c47287d50cea 0x5b65f38be880af) (w 0x311422984bb0bb2 0x1aec19686e08873 0xd0c1584b0d8d06 0x17845864b3d819e)) (q (w 0xbb427c86e2961b 0x2c5428e81030806 0x1aec5868c3306ba 0x1b8a58ac6890e32) (w 0x1d5c40686891956 0x2fa6359864a97ab 0x1cdc0dd874302e1 0x2143768059128a))) (q (q (w 0x42c293852b061e 0xa5432580f10526 0x135c2778811029e 0x206c2a480f317aa) (w 0x2ac44a880f162a 0x20343448be90f4a 0x1a6413a86750eae 0x17c42c7856680b3)) (q (w 0x202c4528085902a 0x31ec0758985019a 0x1c945b68811029e 0xdbc3d280ab00b2) (w 0x2c5440d86c908be 0x203c34c8757101a 0x2f40034059912a 0x1acc641410b8132))))) (q (q (q (q (w 0x12dc408864b190e 0x16427e810b0912 0x117c34482750d92 0x203c34c8757101a) (w 0x24a02cc675112a 0x1ef43c5826902b6 0x1c40418035085e 0x4cc0778529032e)) (q (w 0x141c06781430e72 0x1ad440d871d18fe 0x31ec4c28ccc8107 0x117c34c8083102e) (w 0x145c63f41978d12 0x20540cb88110e3e 0x206c354866b0a8a 0x42c32586b30d6a))) (q (q (w 0x117c344869901e6 0xa4a0cbc895101e 0x1e940ddc0ab0626 0x203402c8819032e) (w 0x9d433a80570eae 0x18c47287d50512 0x9d444c40578fc6 0x65e03987f680b3)) (q (w 0x1f54144c275150d 0x1bb6628873a861f 0x20643f18057032d 0x7c42cb8b48832f) (w 0xdd42a7855105ca 0x1546338869906ee 0x5f40f58813041a 0x5a40ba834b0282)))) (q (q (q (w 0x3dc15182a705ba 0x1b243fb87e3066a 0x83634380a30132 0x203433980ad08e5) (w 0x1ab40424737896e 0x154410983768e73 0xb740b4817d1026 0x33c17682a3054e)) (q (w 0x1f8c07981030696 0x1e940a680a30132 0x18c343820d0fee 0x8360cb86c900ae) (w 0x2a22109c4b7101d 0x83418745518d0a 0x15c3fb87e30d32 0x1a6411d8c56841b))) (q (q (w 0x2edc64c87d48477 0x117c63c473b8cea 0x1a14277823b11cb 0xb7211dc0070d32) (w 0x2c5615182a702f6 0x2b43d28335192a 0x1f5434384730152 0x8ec40686730eae)) (q (w 0x65c02b87e300c6 0x157a11dc20d000e 0xa9c5a186670b76 0x202c4098187074a) (w 0x205c2e3898518ee 0x1a1c35d876d0dce 0x25ec26b84730152 0x143c3d2833508da)))))) (q (q (q (q (q (w 0x2d0e3ab87d50ce6 0xb945a4c1f103c5 0xddc1ba82af176f 0x2d0c40d8bd5869a) (w 0x1a6433987570a1e 0x2d0e3fb81570d92 0xabc13c82751691 0x1cec1bb864b06ea)) (q (w 0x13f44df86630d66 0x1c36487a50216 0x1424407845f0d0a 0x2c52157c699069a) (w 0x219c3ea4509918a 0x41417a82ed0a12 0x1a143fb80630212 0x8ec4088b43101a))) (q (q (w 0x1f8c02b820d000e 0x117c47b473b832e 0x13f440d86bb137e 0x1cec3d282af0216) (w 0x20440ab8b43101a 0x65c10680070476 0x18c3f180570fee 0x192c34f881a80af)) (q (w 0x1502031c6b30d76 0x108c258410b888a 0x9d457e4197895e 0x1224206848a841b) (w 0x7060e084888477 0x2cb2157c3c310f9 0xdda2cac6a30b2a 0x28b440a46a38486)))) (q (q (q (w 0xbdc178870c8e77 0x206c35a88b085ef 0x26fe1de880e9163 0x1a7c57ec3570419) (w 0x2c560af853e8d3f 0x2cb6255802f095d 0x4025a1c40f0bd1 0xdda5f4c00509ee)) (q (w 0x174c2ad4c518292 0x174c2ec83b298d7 0x325601c80ee98e7 0x2fbe3848bef0e19) (w 0x18ea64cc4d712f5 0x17bc3c5881704d6 0x159c21784330862 0x117c5724ca987aa))) (q (q (w 0x19cc409880d0742 0x332a572c66d0ce2 0x143440d4cab8d12 0x149c2018a21198b) (w 0x8ec24484d70992 0xc3a663c4b908be 0x55c663830f8d1a 0x332e1a581349993)) (q (w 0xddc1ba82191691 0x2a1c1a5813104f2 0x2d7c5db41318c2e 0x4c210cc37706ea) (w 0x203433c8c590eae 0x203c34c80f31992 0x318405481571936 0x261412541318fc6))))) (q (q (q (q (w 0x7c413c874f0eb6 0xddc1ba82b116be 0x202c65680390696 0x1f8c34c80ef0262) (w 0xd5c40d413182ae 0x2064158c7190497 0x2c3a3adc7f70cde 0x2c3e22f84b90d0a)) (q (w 0x32ac26781170201 0x1a241d08b2d090a 0x1aa4406845f0972 0x206439482410cf2) (w 0x148c00286130562 0x205c38e824a8563 0x1d6c3fb82b10497 0x202c4c2824a8563))) (q (q (w 0x206a125c7f70562 0x2db4158c71d10fe 0x1ca63fb8985102e 0x2cb428381430269) (w 0x12e443f881b0d52 0x1d6e33c880d08be 0x222a5a4c1431911 0x2d2440d488b8d32)) (q (w 0x202c3ad88190e32 0x4c43fb824b0e52 0x326c407805701e6 0x134c08241318fc6) (w 0x33c09841058d7e 0x132408041318fc6 0x1ca626781008497 0x31923adc9851015)))) (q (q (q (w 0x10fc1fd4b498d32 0x316633c8818976f 0x319626884c90911 0x2e040ad832500dd) (w 0x135c1cb8391011e 0xd0c038842f0f16 0xf5c5bf8527006a 0x203c07781350266)) (q (w 0x261440b8269112a 0xb6407980cf0286 0xbb4178839080df 0x9a405f807181fe) (w 0x1ef440b82d900de 0x203a037ccad130a 0x3ac44980a9198e 0x202c34c80cf0286))) (q (q (w 0x1be002800100de 0x1212099c89500fd 0x2254407845f0972 0x322629384d7026b) (w 0x32ac08bc1170185 0x204c25c83a1090a 0x1f546568cb11016 0x45c2454cc988be)) (q (w 0x10bc2924117890a 0x20641fc8ccd8d9a 0x45408686e30b0a 0x2a406184810526) (w 0xe845a486b304ea 0x203c22f84b9022e 0x4363ea8675112a 0x43408bc143198d)))))))) (q (q (q (q (q (q (q (w 0x33243de83bf008a 0x40378895101e 0x24fc293410d800a 0x100c26b844700ee) (w 0x1de63284890476 0x43c6418ccd0129 0x30c24082930226 0x43e35987d50152)) (q (w 0x100c0ad80611111 0x206c267851d0202 0x11ec64186b518fe 0x4002810f00ee) (w 0x117c35987d504ea 0x46c3d24077902e 0x10bc09b814f012a 0x43e26b85250a4e))) (q (q (w 0x2a414986cd0499 0x1dc0878b811906 0x205c3c582690082 0x434405898516fe) (w 0x1acc4078cc90f7a 0x40028b49112a 0x1bc3ea867504ea 0x1c2c2fc881480df)) (q (w 0x83408083430106 0x133c35a880f1036 0x31bc5a48895102e 0x204c40c82751916) (w 0x1a3434486850faa 0x3cc326864f0cda 0xbdc07f40778d32 0x206466286a91866)))) (q (q (q (w 0x1dc33a8b4918fe 0x1e2a041c507000a 0x23041eb815b0866 0x26143de881705b2) (w 0x2fc08b880b195a 0x9a4038410d864e 0x26143de881705b2 0x26bc2564071995a)) (q (w 0x202c1df84b9198e 0x4343d2814f00e2 0x1403b80830faa 0x1dc03788f70a0e) (w 0x134c083406f800a 0x11bc26b88db0d7e 0x19cc00287570faa 0x1e92038c6791032))) (q (q (w 0x1bc40680710a1e 0x19e4187880c80df 0x1c634c8b731032 0x206203bc5911951) (w 0x15c03787f70102 0x2063f180f30262 0x134c00286bf020d 0x1412586e28107)) (q (w 0x43417680fe821b 0x1c40408083000a 0x1f8c098806f0fee 0x326446d410d80ae) (w 0x203433987570faa 0x43c27e82fc821f 0x1c40ab8083021a 0x4c402b806f0fee))))) (q (q (q (q (w 0x206a037c0810fc6 0x301a038c71701aa 0x1a1464740818d06 0x242406ac6e30faa) (w 0x1c9427b832f0106 0xbb45b986e2821b 0x14082872501fe 0x44e2648be8820b)) (q (w 0x402082c10d020a 0x21440b410d800a 0x22d443286ad1036 0xbb439b8b73165a) (w 0x1e940a680050e52 0x1fdc08684d10226 0x1407f8699020a 0x214041810e810b))) (q (q (w 0x1bc4088c9b101e 0x862041c7e300ae 0x168c1ec80e501c6 0xd340418721102e) (w 0xcd445a84731036 0x19cc5b987570faa 0x12dc25d880d1016 0x4143fb86c90d32)) (q (w 0x203c04284f70212 0x20443f180571936 0x5045ea408380de 0x38e34c86730eae) (w 0x203422f87391659 0x1c8440d881701c6 0x1b2440886990e2e 0x2cb2086c109101e)))) (q (q (q (w 0x352087c6570cc2 0x13dc29e89090222 0x1fdc041810f021a 0x326c4078085020a) (w 0x1f8c02b806f1022 0x33c0a08cca8107 0x4143fb80830a0e 0x20443f1805701e6)) (q (w 0x924594408380de 0x3560a68374810b 0x205a039c0731031 0x10bc3768ba30b46) (w 0x6a452b40f39016 0x164440b8815078e 0x20c03941058b46 0x16543de40738fc6))) (q (q (w 0x44e2678904821b 0x21dc29e84490ef5 0x4e407541178e3e 0x334098c0ad0237) (w 0x32cc44f88168497 0x193461d88131916 0x117c39484c9165a 0x92c40680df0202)) (q (w 0x206403987f7000a 0x15c03788110106 0x23ec47b42f78f4a 0x204400282f70202) (w 0xbde3f1805700de 0x12b440d850710e5 0x225440783bf1166 0x112429d42fd8d32)))))) (q (q (q (q (q (w 0x1f5434f881a861f 0x57c2788b87022e 0x11241ce83f2869b 0x11bc26b8c9d0806) (w 0x206433782ad0482 0x57c34c834d101a 0xf5e2f888ba869b 0x206c40b881506ae)) (q (w 0x2cb408b87270d5a 0x134426784c90226 0xbc0af80df069a 0x1fdc17b82fd0042) (w 0x2044041881900e6 0x37e02b87e300de 0x132426780f30a75 0x44c0b08c4e8227))) (q (q (w 0x202c3d281010272 0x135c278897a8227 0x141c43a881a822f 0x3cc08b853b10ee) (w 0x37c067811302be 0x1cc3fb866f000a 0x1bc40880831032 0x330a02bc7e300ae)) (q (w 0x9043ea80a9064e 0x2034156875708e6 0x1a6465689df0f7a 0x37e40588190cde) (w 0x37c089c4bb11ed 0xbde39b84be81bf 0x37c3d289df0226 0x20c03987f700ae)))) (q (q (q (w 0x15e3f1806f1022 0x1be0af83270245 0x2032039c1130fc5 0x22d425b881b01c6) (w 0x22543438335101e 0x20e08487e31032 0xdd206fc0cf18a5 0xbec071c34b0282)) (q (w 0x15c06f81138246 0xbf6039880b0fc6 0xbf405480bf1491 0x277c40687570faa) (w 0x1f5217ec1170fc6 0x19bc33a8ca70106 0x277c17b408385fa 0x1cc3f180830f4a))) (q (q (w 0x1f5403787a480e7 0x1d5c26b80a9015a 0x1be406897b08e6 0x1fdc3f1805713be) (w 0x277c406407380e6 0x1ce3f180730ce6 0xfc42318025000d 0xe8461d892d001a)) (q (w 0x32b44058453110a 0xbde01b80f08107 0xd2c35142fd815a 0x57c0ae87f70f16) (w 0x33c07580ad0f4a 0x20e09b8083101a 0x21e41a58b85024d 0x1e940af815d0fee))))) (q (q (q (q (w 0x33c07580a9015a 0xd363f1813700ae 0x37e56b80df0f49 0x7840ec802300a1) (w 0x1fdc134816105b2 0x24b44da880b01be 0x175c2af834d101a 0x5f42ad85d31032)) (q (w 0x1f8c03980830f7a 0x22c440c40838d16 0x1c9c390871b0fee 0x37e29d85430a0e) (w 0x1f8c041834d8dda 0xb9407a408380e6 0x33c07182390696 0x2b43d2815d0f16))) (q (q (w 0x15c03784730fee 0x11b409b87e30d32 0x1cc1a680f58ce6 0x2e7c40642398fc6) (w 0x19941a681370472 0x1a2c03987e30106 0x8e6656880a8107 0x16e440a810d1015)) (q (w 0x20c086c5ab0b6e 0xb7c0f540838fc6 0x1d0412f82530e9e 0x17bc10d816f0c6e) (w 0x159c2b685c703ea 0x1ef42de854f0a96 0x2f0c40a8589179a 0xa2c34c8895101e)))) (q (q (q (w 0x12221a6c4530ce2 0x1a34462843388c6 0x11ec07a880c88f7 0x37c022847b800e) (w 0x204c1a6800f08a6 0x13263f180730106 0x334407845f1149 0x3d40778893101a)) (q (w 0x1ef42cf8bcd102a 0x1a641a680350992 0x37c09b80831026 0xd363f1807308a6) (w 0x16c41f88893137d 0x1ef42cf8bcd102a 0x11ea264c4530d32 0x16f41fd80450096))) (q (q (w 0x114c06f834d0992 0x20c40980730fc6 0x1d8401c843a869b 0x5ba21dc5230e8a) (w 0xf640fa843b0472 0x16742a7854b1746 0x204c338834d1016 0x20e309828b0106)) (q (w 0x32921a6cad70fed 0x2d1c40a443b994e 0x31b44058be108f7 0x5a4407843b0fee) (w 0x25ec2a7889309de 0x14b465384d70d32 0x2d1c40644c98a92 0x14b444a880f01ea))))))) (q (q (q (q (q (q (w 0x162440588150fc6 0x1f8c04184c90b3a 0x1f8c21d80828993 0xe4442880a8a4b) (w 0x3d440680ef006a 0x1e2c067813700e6 0x204c29287f702c2 0x1ef2264c7e30992)) (q (w 0x2f1a292c815179a 0x286420145958ba6 0x15042838493101e 0x25ec27084ed1982) (w 0x132421d87f70e4e 0x135c03987e30d32 0x18e2041c083194e 0x16ec292443b8442))) (q (q (w 0x17aa264c5850b5a 0x118c65545258412 0x1fdc08987a48cdb 0x3d4239806f015a) (w 0x19cc23687e300ae 0x19cc236806f9932 0x1212089c6731626 0x231463c845f1896)) (q (w 0x132449b46a38d32 0x32ac60284ed0cca 0x20341d086a3090e 0x1cc3f1868b0226) (w 0x1c424741138106 0x117c4078c8b1032 0x1c640988170d32 0x1c45448c8b1031)))) (q (q (q (w 0x1c63468813102e 0x2052247c5111201 0x28845a3881b122e 0x206424784030a2a) (w 0x11e444a8c8b101e 0x1c4351839b0902 0x1f8c34c80570d1a 0x44c409859700e6)) (q (w 0x204a038c083102e 0x1c4406811313fe 0x2143c546a38152 0xcd409140858fee) (w 0x3d607a87a509ee 0x11cc64580ad1032 0x19c4038880d0d46 0x205c02b81131026))) (q (q (w 0x2b407a40718106 0x3d602b867308e6 0x3d440688e51511 0x1f8c03986990d0e) (w 0x21f41e1881481eb 0x28bc30a881b0ace 0x1fda089c66f0db2 0x44c17d830d1986)) (q (w 0x138427884030f4a 0x117c244823b09ae 0x1bc40641138d16 0x203c3de8ba30226) (w 0x19bc44a8cad0482 0x1f8c34c80f51032 0x1c440585a300e6 0x2352037c083102e))))) (q (q (q (q (w 0xa404940f58e4a 0xb640b0826703ae 0x1e2c0be80f3069a 0x32b401a80390f7a) (w 0x1b24337824107b2 0x2bfa014c80b0b46 0x99c1cc40f3829a 0xca439282d902c2)) (q (w 0xe43c580f30fee 0x206465687bd07b2 0x231405f87a50052 0xa640580a90b46) (w 0x2a401488ab1019 0x20c40b807100de 0x1a0c52340298fc6 0x1c60148ae280df))) (q (q (w 0x203c28b8afd1035 0x267c041c5070926 0x13c433a82750d32 0x1fdc34c828881e7) (w 0x1f8c039807101e6 0x212079c0290faa 0x3cc09b815d02be 0x2a1c3fb40858fc6)) (q (w 0x203a079c69902be 0x141c28881138926 0x15c5a486b309aa 0x37c66084610d32) (w 0x9d433a80f309e2 0x1f8c03980290faa 0x2160388085102e 0x37e20e841f0e1d)))) (q (q (q (w 0x2a420184611511 0xbec1ae829301be 0x223445a82070812 0x6ec40c40f38d0a) (w 0x19d413a80f30513 0x1b8c17d889881e7 0x206c35a88190d0a 0x1acc33a827501e6)) (q (w 0xd3643387f681e7 0x3ce33a8b4901e6 0x1a6407980830a71 0x20c39f834c8107) (w 0x2143d2807100e6 0xa43ea86751692 0x13bc14440738fc6 0x1c404287a500e6))) (q (q (w 0x1f5433a87e304ea 0x2cb400340298052 0xbec03186e680e3 0x18e33a8275156a) (w 0x1214039c6610dbd 0x20e34284050812 0x2cb2042c2070bd5 0xc1c14840f388ca)) (q (w 0x204c2cd861e8513 0x166e19a8296869b 0x185635d833500dd 0x1f8c34c86130559) (w 0xcd43b6881a8c3f 0x25ec3d28bd509ae 0x19cc23681570a1e 0x1f8c34c86791032)))))) (q (q (w 0x1d5c3ea80291022 0x1a8c30f87f68d47 0x1aa428381128c3f 0xd742ff89b10e1e) (w 0x13e427385db0806 0x1f8c34c889d115a 0x53c57d41138d0a 0x135c27e87a50d47)) (q (w 0x187c40681131036 0x18ea089c0291022 0x202c3018585087e 0x100c5e781eb0a96) (w 0x171c2ed85d9191a 0x1b9440986bd0d7e 0x1a1408982970dc6 0x89c61f101a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(20,1843382),(43,1491099),(44,522450545815232541),(49,76473561164703727591268372),(55,9445872513900143747260),(56,74357129233564152391417988),(57,9445872510601273245907),(59,77379812505759683537805385),(63,1026920227353051177),(64,9445872513900143747292),(65,77380587498748243787522253),(66,1135039063399170237),(106,35738289143837),(111,1153061706366836926),(112,116558702747783),(113,4362567735),(121,9076798003793396162695),(122,76473782561664168978030773),(124,77380144799411771899379857),(130,8449577152596652400713),(133,77379554490087314904318097),(134,132506789388343),(135,1130525566757953671),(137,77380587593311189900640372),(139,123709890470004),(141,1946337300),(152,5704491030),(153,1026920227352797225),(154,9003002016999761543223),(182,574473094970082798742581878982),(192,828761848849604741),(203,9076770979996205965462),(204,42706561135994198513929986870315065430),(221,563013728652902429),(224,5111771402567281864138860839272596),(229,9408924972110828986569),(241,37478951172067865758367772),(255,77078097884011393944314025),(262,64875347238965),(265,123709622493270),(268,20605427546221163373539988419622699030),(284,1638441),(285,9002984002601856114836),(288,138553766871153),(293,10134134813),(294,6510329948),(317,1787960941527597107),(324,4612208471721847963684),(326,76473450434700800018350225),(327,32988905898004),(330,30240126828564),(331,9445872508951536042172),(335,846777897163456660),(340,633901773084789919550507647136),(342,106110791843925),(343,9408879927867479834831),(344,9482711927508167303223),(346,8744621485983115149468),(355,855785096552431766),(359,1148540514956067020),(370,531488531798253623),(371,2324532976258006761516),(379,22542136016913),(382,382828510462582801),(383,572025876515348512),(388,30239321489425),(391,68010268698602297154412704),(395,3691249672),(401,139100905914525),(413,1135012671898681500),(416,9002984003701568995476),(419,571992890025566240),(420,60480119693367),(422,1135032458208485417),(426,69826908004411),(430,140200686117036),(437,5152341179578412069757485218709652),(454,557139516568461755884569632953),(491,572025879736934462),(537,9003002018649833898131),(540,348491185451042872126330890784766632181936),(541,77380144857966262831538351),(570,6174711828),(573,999917329072070758),(579,990910679573102740),(583,76472860116370793573269658),(587,51682885394454),(589,9445881514501254799550),(598,999917878962077846),(601,1013428127551529110),(612,128108474212407),(644,4949435363783119292468801448231045),(647,6510256157),(658,1135039063399170189),(665,76473782561664169179316385),(678,33852062992223840661471248),(680,9335065929974743187604),(686,1062977070777794724),(689,77077913371525862804349097),(693,77380661434359820882526415),(714,77380587606848379813331131),(717,77380587593330983257415837),(720,454903698095939622),(723,62127306252305),(762,1837530228068237358),(778,77380661434357071297814685),(779,4362526758),(780,977398230617604151),(783,16174727253),(822,8449581680389965119635),(828,8389402709),(846,572025878461734974),(847,8523276341),(848,6912925718),(849,69825498677277),(859,563013731270271035),(860,69825297129531),(869,4612217506962407661618),(882,1153060608667254972),(884,794711),(887,572025880072536158),(890,572022030170726447),(892,1157563659545428159),(903,1153061708313116862),(904,563003285440167968),(921,224854020571180),(922,3318025),(925,131407075524712),(926,3252501),(929,3252517),(931,3350821),(933,3252519),(934,3350823),(935,213858904293420),(936,216057927548972),(937,217707194990636),(938,3219821),(939,696373),(940,9003024538847128756372),(941,13422698593),(942,77078356160951921304592565),(943,347128892523393005904545146281513244393510),(946,9408979022454189686972),(947,508963939007668265),(948,9408924967160811806901),(949,572019281996062758),(951,633901773564526881900697657544),(952,4280131071041755062313),(955,57181383073833),(957,140202833862860),(958,1134992872366907445),(959,125357748199465),(1076,1080990366620786742),(1077,46732935602208),(1078,9076653869361651949718),(1079,6936804533563372576901),(1080,9076874545743393079471),(1084,108313439240333),(1085,46733271162933),(1086,9408812373322977894598),(1087,69827377766455),(1088,7564052382712138514580),(1089,1153061708313116883),(1090,72846230253995844460683400),(1091,102265387180181),(1092,66498963579883003948712076),(1093,67624126308374),(1094,9445881522748330311893),(1095,9408839395470833500310),(1096,572025879938170940),(1098,712759),(1099,7969952822025367494789),(1100,522450545680990237),(1101,1035932930072174726),(1102,9408979022452780179644),(1104,626470504595802700874704461969),(1105,1148557007965921461),(1106,8523368657784919367830),(1107,53332018438164),(1108,73752592536779443454714057),(1109,696340),(1110,9445881522748867313852),(1111,9003002018100078518420),(1113,9408852905719019782279),(1114,9408979022453115945148),(1115,9334908288592877338778),(1116,1026943867390058592),(1117,69827377872958),(1118,869296994543583401),(1119,8117540287063462060180),(1121,105007722922016),(1122,117110136283270),(1123,139104663273524),(1124,74357461157846294518423702),(1125,74355727132375419045724295),(1126,9002857885867424587923),(1127,9002970478057333629075),(1128,968384434159108228),(1129,9076626847213796114495),(1131,9445872513898734166197),(1132,9408695262688423854230),(1133,9445872513898734067869),(1134,77380587606836832189685934),(1135,9335025395928627650708),(1136,8560262140434176327816),(1137,122602056712224),(1139,9445872508950931939516),(1140,9445872508949925167261),(1141,65289669037080275546341511),(1142,7969952819276588228755),(1143,100617327526020),(1144,9334881264245931221140),(1145,7010591510958125162646),(1146,140200551833772),(1147,1753143),(1148,1153060607593250925),(1150,77380587593335931865440464),(1151,950360688727212182),(1153,77380587521269540660576461),(1155,8523301086745796616327),(1156,9445872513899069612189),(1157,1144045712428294318),(1158,77380144857964063808397509),(1159,571989054014914226403918659716),(1160,73752518749803148616515732),(1161,9445872513899808129203),(1162,9224371956933029240979),(1163,572022031446245479),(1164,77380144655278989221634208),(1165,7932928714643804045462),(1166,72845197092194933510815880),(1167,609139345669368572183893950536),(1168,454896551270359060),(1169,74357940935342691024781490),(1170,7969952819276588228756),(1171,8560262138234816569353),(1172,995399429887311988),(1173,508942496047562769),(1174,8560320698775009566884),(1175,74357940935341590908985522),(1176,69823350833184),(1177,69825498456112),(1178,9445881522749001547998),(1179,623995533130310267332200071364),(1180,139100905971886),(1181,9002970490152766119957),(1182,626453277144609765429198618758),(1184,76473561146694288360972484),(1185,77078097784923955066978502),(1186,531458844581601318),(1187,7748447747163028619411),(1188,75566940623001156505264311),(1189,74357940935341590908985527),(1190,3837377660034230853670),(1191,100617327853740),(1192,9334881264245931221125),(1193,572025879938302044),(1194,76473634987712128990462130),(1195,53332018634781),(1196,55530236583977),(1197,77380144655275690619568285),(1198,633898146676441616215547707565),(1199,9445818464106941382829),(1200,633901471333153050184327495884),(1201,140204578291884),(1202,508946893288841254),(1203,10133700616),(1204,98966516178965),(1205,114905475416096),(1206,1067421839351775324),(1207,563000536660975669),(1208,9445602263833815408807),(1209,9445602263833211363488),(1210,633901471333153050184327233708),(1211,6778593321),(1212,74357940935341591244529842),(1213,14228029532),(1214,8560081976655522889765),(1215,10133700628),(1216,9002857885867559002276),(1217,77380587633871627382005948),(1218,7584096329),(1219,4612235521360849805365),(1220,10804690952),(1221,106115557138606),(1222,103915996954781),(1223,7084401004151520624668),(1224,626471413061253009553784864916),(1225,9194176532),(1226,900805693085909013),(1227,1080949679992774677),(1228,9002839869819446468756),(1229,92368641007625),(1230,9335097462319832473764),(1232,57179973951529),(1233,572022030170832947),(1234,436900846605959197),(1235,53332622934045),(1236,9445881518350417797303),(1237,9224227824150620070042),(1238,9999482902),(1240,9445881522749001547966),(1241,9194176534),(1242,8560320698775009263749),(1243,1130533811484336284),(1244,8449599696438547349637),(1245,4949452701291341560523349159223346),(1246,75566940623001156706558099),(1248,9076811516241478590614),(1249,9076897086833086128283),(1250,73751596268466680729288852),(1251,35738154827805),(1252,68723839205405),(1253,572024230804963393),(1254,69827377684545),(1255,68725181423645),(1256,9445818464106941358256),(1257,468414496642506790),(1258,1040471),(1259,77378373754333815486283921),(1260,819740899793092629),(1261,954848893044170884),(1262,77380661164111953577377937),(1264,72846230253995843654844549),(1265,62129386889233),(1266,139650863194285),(1267,14362534021),(1268,1148549312122667180),(1269,5192891141994123632034088530215056),(1270,9298023809294114586780),(1271,74357239914028594649227462),(1272,9076811514592278274246),(1273,9076770979995400192147),(1274,972895730301067411),(1275,9408965501208202059959),(1276,74357239909522245437104278),(1277,109960826789897),(1278,106115557081245),(1280,73752887558569537844977832),(1281,77379554359467531004412061),(1282,9076694401758298259591),(1283,1076486768202145926),(1284,42540407589477549259031706479166587036),(1285,1144046262788087982),(1286,9076870068535266418854),(1287,4686004481607642964006),(1288,77380144655278989221683360),(1289,77378373727311667630702749),(1290,77379554481080115515695264),(1291,77380587521266241387438240),(1292,77380144799408473029337248),(1293,77379554476576516559077533),(1294,563017031214735420),(1295,40878487243817402008151532576206897302),(1296,9408812373322977894601),(1297,508963937396793361),(1298,633899656173292975843179880608),(1299,75566940623003906559590578),(1300,77380144655277889710121120),(1301,8523251547150365376687),(1302,131399559217255),(1303,69827377725500),(1304,5132068673496292208019745268711556),(1305,77378373745326616365760657),(1306,69827377741886),(1307,9408708773487305965734),(1308,609134509597110200597730304150),(1309,846777897163235461),(1310,4706053881015717925517961905356932),(1311,68725181227028),(1312,126457259827241),(1313,819750800968704151),(1314,105014636109975),(1317,9076843046387410083975),(1318,572025879736934494),(1319,77380661366797577248817318),(1320,77380144857962415681773744),(1321,1067447680156934276),(1322,9408852906269715513494),(1323,8892371100950437871782),(1324,77380144655275690619740320),(1325,131956697014313),(1326,8523224525002509566087),(1327,869299744128032949),(1328,77380144655275690485457056),(1329,8449437547608159715461),(1330,9076770979996407218326),(1331,77380661434328480975610037),(1332,9076626847213997645974),(1333,76473819184913246393303190),(1334,8523251547150365401238),(1335,70126220906302428157116551),(1336,9408852906269715611798),(1337,572019282331623472),(1338,1080943079768596521),(1339,74357940935336641697374386),(1340,9076626847213796245567),(1341,74355948497810652570968233),(1342,1148524020133961878),(1343,1148550411634352305),(1344,7859218307238809895077),(1345,534854480019716593410305753235),(1346,72846304040972138493051015),(1347,64875548565554),(1348,76473561115161943271424148),(1349,73753367372096930460573897),(1350,139101174472878),(1351,1135011022027219100),(1352,9445881518900173586611),(1353,9076870068535266418886),(1354,8855301925678172479529),(1355,77380661402831873436532908),(1356,9298194926832661831741),(1357,9298059818841827450941),(1358,77380661402821421431185430),(1359,131954817966121),(1360,9261364533069014925476),(1361,77380587570812985120686244),(1362,4612194980714644938793),(1363,572024229194088503),(1364,68725987065885),(1365,8560329705973257527462),(1366,8560329705973257527465),(1367,77380587633871627382128813),(1368,633901773896676373164203933900),(1369,631425591623309979134427627668),(1370,522450545815232532),(1371,9408668240540568223894),(1372,69823350931488),(1373,571992890360987677),(1374,9445818460806795624557),(1375,77380661380311127124476073),(1376,633902378470275642222282490038),(1377,125357748265065),(1378,1026930678417924150),(1379,1026937276695650388),(1380,1080989269122424916),(1381,131956831232101),(1382,63777626210742464689619076),(1383,16913301621),(1384,77380144799411771899838671),(1385,77380661380305079072653519),(1386,348491185633614272747359012979740235178194),(1388,1013431426489106636),(1389,508963935249268753),(1390,454896551270432809),(1391,77378373727311667630825632),(1392,77380587521253595594285201),(1394,118210990080117),(1395,123709890928846),(1396,9002857885867424759941),(1397,90717494771813),(1398,6778749013),(1399,5192923330854878430184998568370344),(1400,9445881522749001416894),(1401,98414210039863),(1402,5192923329947593733634870962725032),(1403,752191854459879465),(1404,106115355779217),(1405,69825498677280),(1407,3691249684),(1408,495453140528062505),(1409,99516339626118),(1410,9261373529272213880982),(1411,119859250946199),(1412,508942496047636512),(1413,63777849122845),(1414,9445881522747860328621),(1415,1139528917520589001),(1416,73752592536779443454517381),(1418,77379554490089513994952861),(1419,544759511306622050728527675525),(1420,9408979023552426025150),(1421,9002880406064719110308),(1422,1080994217999442092),(1423,69827377766462),(1424,7382827111),(1425,9002857884217955745829),(1426,134702322122836),(1427,9445872510600199241915),(1429,121503820193812),(1430,9076798002144061571207),(1431,8389304349),(1432,9076667383459068944534),(1433,9408965508355497582782),(1434,7932996253789706584092),(1435,138553766846568),(1436,572024230804594735),(1437,9408979022453853921468),(1438,105011279749170),(1439,5192893616968061177324143782051902),(1440,968374535333134468),(1441,1080994217999245484),(1442,981902380739747991),(1443,1040453574143418569),(1444,67077994373173),(1445,118209782145156),(1446,981902929958609095),(1447,5192829227764523423390743545774134),(1448,9002880406064719110292),(1449,9076798001594171465878),(1450,9408979023553701462238),(1451,563003286044188704),(1452,9408979020803647135934),(1453,2140065535520911245356),(1454,74357830281905344559374511),(1455,30239858483222),(1456,58337423119978537816129564),(1457,1139516820879220884),(1458,77380661380308928101482672),(1459,9445881522748330090677),(1460,1139516820879220900),(1461,9482446177196128600118),(1462,141295566585920),(1463,1157494381789184064),(1464,9445872510600199241907),(1465,2072821),(1466,8117414157133615939605),(1467,200664764760108),(1468,9445881516150925017278),(1469,7932969250889076744342),(1470,74357719601440902302326985),(1471,53332622778385),(1472,9003002018100078477460),(1473,6980165670),(1474,103908211408928),(1475,8117535783463566090397),(1476,8117535783462223716424),(1477,436900846606229533),(1478,108312969494662),(1479,40134926139412),(1480,68723839295520),(1481,57181114802193),(1482,4990022472863264925714901640593543),(1483,604183654732200676539210301572),(1484,9002826357370356473877),(1485,9076838533990817800342),(1486,9999671328),(1488,855785096552431639),(1489,13422624848),(1490,1148557009375109293),(1491,77378373745326616365891759),(1492,515045322516465967765447049350),(1493,292766964148076561),(1494,9408947493957323702462),(1495,7969961829224622252167),(1496,65289853509026811628535944),(1497,4989928379747691908088833499234312),(1498,9335151509363249086651),(1499,72846340893922941463986312),(1500,572010483352526870),(1501,9408947495606255362220),(1502,959372835784401053),(1503,77380661380308376600780976),(1504,77078097884011392535175361),(1505,72846304000439192561197192),(1506,604183655912936430039030988932),(1508,77380587633871627650302125),(1509,77379554490087314904653984),(1510,57181517307945),(1511,132504104681649),(1512,1035950524204638342),(1513,9261364504478491115668),(1515,9297978721614351212598),(1516,68726255525973),(1517,7969961830873889677445),(1518,70125667467949770584162437),(1519,562985690770808864),(1521,995412629463335069),(1522,9445881522748464283831),(1523,8560262142083443769477),(1525,73752444949314404689027219),(1526,609140252400586243307749318837),(1527,633902378359595187678180262094),(1528,5192928284428498142170624588177614),(1529,65289669010057028514799751),(1530,1076425189107752998),(1531,1144052860663341242),(1532,8191327264457543311495),(1533,118211661054084),(1534,5192928284126082183796332728803532),(1535,9445881522748665798861),(1536,76473782561672966145056988),(1537,963856087936311317),(1540,132506789158952),(1541,9335137974922451017888),(1542,1067478469435760772),(1543,68727060889701),(1544,1035941177416278153),(1545,77380144830940816776732848),(1546,130299913371749),(1547,1080989266169634856),(1548,69827377766429),(1549,131404995559591),(1550,9408979023553499766974),(1551,508960090515644448),(1552,4990042280206309504225034221305990),(1553,77380661164111953577476256),(1554,633902378027315074980768030880),(1555,1035937876733141032),(1556,73753367372096930460377261),(1557,572025878663045180),(1558,9003074085041173471396),(1559,9445818464103182475345),(1560,1035923583082487959),(1562,77379997081326399813779629),(1563,9003002018649968648388),(1564,633902378211913117907966902444),(1565,73752924618709015365042377),(1566,604173076889564994062798725297),(1567,1035925232349929606),(1568,569509848836932696514374058118),(1569,9445872506202488479932),(1570,77380144848956865694474416),(1571,8449437547608159789189),(1572,74356907868130567932797063),(1574,77380144799411771564171424),(1576,53330676531248),(1578,572025880072585266),(1579,9003002018649834406021),(1580,16912228437),(1581,70124818809616195329269769),(1582,29139205857302),(1583,53329870954518),(1584,53330676203540),(1585,73752592536779443454517382),(1587,9445881516150320775343),(1588,17046446167),(1589,76473561187228334476247204),(1592,53332488675357),(1593,9335137999112780685444),(1594,77380144799411771899830473),(1595,7584186469),(1597,977398224711852087),(1598,8117540287063193264261),(1599,9445732883062456279095),(1600,10469416981),(1602,22473308692945944807025873456461788318894945394720),(1603,604181237950603191448842805303),(1604,604179121887633929645152722976),(1605,8389533797),(1606,139104396091465),(1607,1736757),(1608,74357719601440902302261449),(1609,9408884439714182586569),(1610,40134322077713),(1611,9445881521099398504670),(1612,14832795764),(1615,8781695141208057897161),(1616,9445881516150522241214),(1617,1085491219885859020),(1620,633895424047183328091860377673),(1621,8449581680390569533588),(1622,598057),(1623,8523368657784919343254),(1624,6778429481),(1626,15301255209),(1627,1067452079008948356),(1628,9445872506202152771741),(1629,954826899187212317),(1630,14362263574),(1631,77380587633871626241056925),(1632,132506252427473),(1633,8449478083853298245780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716612,get4 s2716612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e42db82390f79 0x18f420f86348d9b 0x13e45e784030d9a 0x1bc14b85950d7a) (w 0x44c33888130ba6 0x44e30f880d0d0a 0x1e9413a86751131 0xbec194832f0faa)) (q (w 0x1f8c40c8b6d0226 0x14a2089c7f70c26 0x1acc0a186d3185e 0x18045dd870b0a0e) (w 0x1aa40f2825706c6 0x1643d246ed9036 0x1bb44c589fd0faa 0x225440787f705f6))) (q (q (w 0x44c33780291022 0x141c63f40598fc6 0x13740a786d50a4e 0xa44088895101e) (w 0xbe2376c7e30cde 0x258c0f5835d0caa 0x49c44080691702 0x100c07584fb0152)) (q (w 0x146c28e8143019e 0xa440887e300ae 0x32145c447299036 0x1f5413984d70d1a) (w 0x2a45a4864b0daa 0x50c06780eb153a 0x203437687a50e52 0x1aa434c87f70c3e)))) (q (q (q (w 0x204444a880f1036 0x1f8c089866f0052 0x1cf43b146ed80b2 0x2a745a480b3062a) (w 0x7b40a180cf01d6 0x20343d287291776 0x206c35487f70c3e 0xb9402c8895101e)) (q (w 0x19bc01488110dda 0x2ce3f186990226 0x321431e8bed1015 0x192c36882730b8e) (w 0x14ac21780cf153a 0x98c30f880d0d1a 0x1a6429385071776 0x204444a880f0d52))) (q (q (w 0x1f8c089866f0052 0x1bb418987d50fee 0x206c059814f09ba 0x2e7408980291022) (w 0xa440880b3029e 0x105c09340b38fc6 0x3ac3d286390152 0x100c26b84dd085e)) (q (w 0x4dc2938529019e 0xe54283851b0a3a 0x95c1b186011776 0x1aa402c80b303ca) (w 0x203c3fb80571036 0x44c0148811112a 0x2044089887f0fc6 0x44c15887e30052))))) (q (q (q (q (w 0xa440887e30fee 0x9cc5c2850880b3 0x1f8c34c834b150e 0x204402c815706de) (w 0x187c406868d0052 0x17dc2c483488167 0x1d243ba8813033a 0xa9c3a887bd02fa)) (q (w 0x3bc17d81f1037a 0x9e41bb8b5f01c6 0xd2c5dc8a870c2e 0x1c14080a7019a) (w 0x1a6402b88c50166 0x1640ab86130fc6 0x117c34680291022 0x100a059c61f101a))) (q (q (w 0x122411d891f0986 0x18643568b470352 0x16742c4880b102a 0x5f4409854f0b0a) (w 0x124434687e30d32 0x32aa089c16908be 0x4cc656880b0c32 0x1f8c34c81130f7a)) (q (w 0x203422f80291022 0xfda089c0b30c3e 0x202c5408619077e 0x4cc656810d0306) (w 0x20343f186990f7a 0x2cc01488110c3e 0x205430c88a4833b 0x153c2ce85891016)))) (q (q (q (w 0xd40ce817d1026 0x2a463080f1019a 0x1f8c34c81690226 0xa4408805902ae) (w 0x44e30f880d08be 0x135c283810f09a9 0x10fc29585290806 0x11447083f9085e)) (q (w 0x15c30c83bf0b7a 0x1f8c34c80291022 0x16cc39d419d88be 0x1b240cc863d0c72) (w 0x9ac3a387730ba2 0x10bc3c581f502de 0x2e8c5c9854f0b8e 0x1a64409859d0a96))) (q (q (w 0x184c01488110fc6 0x1a34145805906de 0x6dc248861f101a 0x15b440a41999016) (w 0x9ac0ed81930352 0xf645c980350f16 0x202c0cc810d020a 0x20343f18699033a)) (q (w 0x204402c81570c3e 0x41608980b30052 0x322432c85071659 0x202c30c83a1125a) (w 0x1ef40998cad021a 0x1f8c34c8113020a 0xa4408805902ae 0x187c406845f0d1a)))))) (q (q (q (q (q (w 0x190c54340b38166 0x1643f186990166 0x162059c7e311ee 0x2cc3ea8275150e) (w 0x14aa02cc7e30d32 0x50c059c0f1124e 0x32ac24280a909ae 0x31ec34483a108be)) (q (w 0x2254264880d101e 0x205c4c2880b0cf2 0xa440887e300b2 0x117c27e8484820b) (w 0x26144058c7b0742 0x203c082881916e6 0x204402c8817112a 0x2dd2086c7e30052))) (q (q (w 0x20344bd847309ae 0x1fdc3d2832f021a 0x15c09b8157029e 0xa440881051032) (w 0x1ef4184878a821b 0x862089ccc302b6 0x44c3fb80cf0696 0x2a43d283350246)) (q (w 0x11cc28784d70faa 0x15c406897b0eae 0xa440881051032 0x15e08687e30d32) (w 0x121405484d70165 0x31ec1d0845f0916 0x1324407810d00ae 0x2dcc4c2880b112a)))) (q (q (q (w 0x16440b81051032 0x15e3f180291022 0x135c1d0896b07e5 0x11f427e87a5029e) (w 0x19d43ea88c50776 0x206427c84e70806 0x15c339880d020a 0x16440b89851016)) (q (w 0x2a44c980291022 0x203427e87a5029e 0x41440c80570ce6 0x23da086c0291022) (w 0x202c02b810d15ca 0x1f8c02c8817130a 0xe8409a80291022 0x2dcc02b8673101a))) (q (q (w 0x261440581051032 0x20443f18059102e 0x10dc47140578052 0x1cd4066803f095a) (w 0x53c3a280eb01e2 0x23143d2816f077e 0x1f5463d8b8700fe 0x2a42398063101a)) (q (w 0x172c2e389851016 0x2dcc44a880f18ee 0xa4408854f0482 0x16440b85970fc6) (w 0xfe02b88130ce2 0x2254407845f190d 0x204c338824116e6 0x204402c881700ae))))) (q (q (q (q (w 0x18e01f87e30052 0x1f543d283351321 0x18c40687570a1e 0x2dcc63b85c7007e) (w 0x20442a781690482 0x16440b85970052 0xfe02b88130ce2 0x149c48b850708f5)) (q (w 0x1e94510814f1036 0x117c27384fd0806 0x135c4bd8c7b161e 0x2254120880f007e) (w 0x15c40986710b2e 0x16440b89851016 0x1f8c34c80291022 0x16dc1d083f08053))) (q (q (w 0x170a01fc3b7087e 0x5441ba4057836e 0x18e2ff863a80b3 0x152a082c3cb0955) (w 0x5241ba410d8b12 0x4ce1d08c368227 0x156209ac465095d 0x1aec4fb416f8cca)) (q (w 0x157c65b85588333 0xfea0cec6530cca 0x1a5c24c41bd88a6 0x9e612289c68433) (w 0xb42158c721052d 0x1c5436f42e58d62 0xc2634186bb0ba6 0x205418ac1a70f79)))) (q (q (q (w 0xd2601485890b3e 0x121223dc3d91015 0xb32264c4ef0d0a 0x9cc1494509834e) (w 0x170e61a88ac8a1f 0x172e13e868b0549 0xde22b5c5190ad5 0x8040c446178292)) (q (w 0x20542c8856c8c33 0x187e0148193034e 0x186c0ed85b3102d 0x186e01481a70466) (w 0xb9c1ba82e316b5 0x1262171c0290556 0x1bb6407864381a2 0x7ac20186c51379))) (q (q (w 0x15640bc83a7171a 0x1ca634480290ab6 0x17540f5894b0805 0xf1c2fe87290bae) (w 0x1a2452b857b0786 0x16cc22f86b10a8a 0x25f2394c029034e 0xe43c5854f04d6)) (q (w 0x19c42ce83d9006a 0x16cc0d387291026 0x1cd665687bd0052 0x18e42e886c90e59) (w 0x4342a785c703ea 0x1cb22e8c8170ce2 0x1b346548637191a 0x17dc37585d11026))))))) (q (q (q (q (q (q (w 0x1d243a687550ef2 0x17bc10d842f0336 0x159c2b68ba304d6 0x16441ec80390f16) (w 0x205c3de8735102a 0x20444058985195a 0xa415584b70972 0x172a2e8c6ed06de)) (q (w 0x1e2a2fbc2d502fa 0x8f412c81c9006e 0x7ac1f682e30c6e 0x1acc35f85590c96) (w 0x1b342e986e70cbe 0x5a40ab897b09ae 0x206419a82a70306 0x202c25d88110cf2))) (q (q (w 0x1bb42fb87bd195a 0x11cc05480ad0f4a 0x1a2c014827d0ce6 0x174440687570faa) (w 0xb44250871287db 0xddc40d83430d76 0xfb440b8245122e 0x204433c81571032)) (q (w 0x12ec0c981950bde 0x164c405856d0ace 0x1ac42fb87bd195a 0x1d5c3ea827d0dda) (w 0x19cc23980a90052 0xa9a0cac5d1101a 0xa413e8b73066a 0x12ec072847a87db)))) (q (q (q (w 0x19e4365881105c6 0x5a410d83ed1032 0x4342a7856703ea 0x65440985891706) (w 0x25ec3ab87d50dda 0x11cc05687a50152 0x4362e8880d0ce6 0xd4072861b06f1)) (q (w 0x2e8c65683d90f7a 0x1b3c40884bb1016 0x5a41f688190cf2 0x1f54376854f0a96) (w 0x1e94054897b0eae 0x20343398473015a 0x39608688150ba2 0xb5440888f118b1))) (q (q (w 0x167c40587bd0976 0x1bb401480e50b3a 0x1e9405487570faa 0x20343398473015a) (w 0x3dc17c40e58ba2 0x61c0f580070d7e 0x24f41f682b90306 0x6b40d78819131a)) (q (w 0xef4408857f0cf2 0x32b440584bb0b5a 0x204c2a285f70f7a 0x1e94086881501ca) (w 0x9f423980a9015a 0x203433987570faa 0xa437686b10ba2 0x228c634881081cb))))) (q (q (q (q (w 0x12e423e84bd101e 0x32b440588ab101a 0x2d8c0be80a90f7a 0x3943fb802916d2) (w 0x203c3748810821b 0x20520cac4b9097a 0x2db439a86cd00ee 0x12dc4088985102e)) (q (w 0x202c65687bd0d92 0x3943ab880d032a 0x1de376810d0faa 0x205462d859107b1) (w 0x261440b87290b72 0x187c40784b71022 0x32b43de82d70c86 0x43607287f70052))) (q (q (w 0x434171c1951015 0xa8c19387a4821b 0xb4c13e80a9015a 0x1f5434584730052) (w 0x19bc086880d0eae 0x3943fb80771032 0x9045758b6880ef 0x1d5c15687d50b2e)) (q (w 0x43640986710052 0x241a1f6c6710a9d 0x202c3de881704d2 0x16742cf8597102a) (w 0x5a446283ed0b12 0xa41698b6916c6 0x23141af89c48a9f 0x247435780450592)))) (q (q (q (w 0xd2440a880b0f7a 0x9f42c4859d0b3e 0xd2601482d30d1a 0xb1c06680d91979) (w 0x262c462835f0356 0xfb40b48981054a 0x153c12088170692 0xa413e868d05a6)) (q (w 0x43440688130ce2 0xd42de847a8693 0xb5c13481d703b2 0x84c408447b8052) (w 0x65440589850c86 0x3943fb810d101a 0x5a423d419580ee 0xb8c2ce861f07da))) (q (q (w 0x32c43de8195102e 0x43440683490faa 0x3943fb80771026 0x1f5465a87bc80ef) (w 0x15e453e81ff0b56 0x1c2c24f84a10cbe 0x1a4438e85f90e1e 0x1a5440a8697101e)) (q (w 0x1a4c40d802906c2 0x228c3ea40e580ee 0x1d5c26b8819021b 0x2034408897b0cf2) (w 0x32b440584b90976 0x206c34b880f0c7e 0x1d6a0cac0770d26 0x27dc55688110b6a)))))) (q (q (q (q (q (w 0xb1c33186670946 0x1ef416b81a70592 0xd840728817032a 0x1a5c40786910052) (w 0x1a5440a86931036 0x12dc64740e580ee 0x1a5c40789851022 0x12e4647419580ee)) (q (w 0x1a5c40781951016 0x12c0ee419580ee 0x9743c542138b6a 0xf6401a803903ae) (w 0x1c109880b0b46 0x23d406c80d702ea 0x9f416a82c9059a 0xa40d381950faa))) (q (q (w 0x206c34b880f0d22 0x1dc34a88150d26 0xa9c57b857e832b 0x1fc34185450b5a) (w 0x2a43ea881904fa 0x11cc3ab867905f6 0x2034408815706f2 0x202c25c84bb077a)) (q (w 0x1ef465685a5048a 0x18fc3488029032a 0x1a5440a8697101e 0x65607287f700ee) (w 0x20443de854500fd 0xa425d85630396 0x128c1664213901e 0x69c2d982d50b02)))) (q (q (q (w 0x84c4058cad0f7a 0x203c348802904fa 0x65440b85f90d2e 0x1a5440a86931036) (w 0xc1c1ba421380ee 0x1c5440c814105c7 0x127c38987090686 0x7fc2d9865f0b02)) (q (w 0xa465687bd034e 0x1fdc34b880f0d22 0x65440b85f901ca 0x1a5440a86931036) (w 0x39610987d500ee 0x72c3de85451969 0x1f54072880b0ac6 0x20540ca88170426))) (q (q (w 0x1a4c34a880f1036 0x1de01480770d2e 0xed2072c04907e5 0x6561f88be7081e) (w 0x1c6c1fe844317f9 0x84e24b82b283ff 0x12b425783c717f5 0x18409042b38d5a)) (q (w 0x93c45e434989ea 0x11ce35782c887db 0xfec2128025079d 0x12041da447b87e2) (w 0x1a9c2bc44818032 0x15f435683c8892f 0x1ab45cd454f8af6 0x165e35789488ac7))))) (q (q (q (q (w 0x66a2e8c3350f45 0x86e2b3856d0436 0x17de0f583231769 0x186e23180b9128d) (w 0x123e2718465091d 0x187e21e84490805 0x18fe2c885a310b1 0x7aa321c8f517c9)) (q (w 0x1b8c36f820705d2 0x1b2e09c8c5c8d23 0x75a366c4fb17c5 0x4ca004c0130012) (w 0x11944a141338d12 0xc4436a46ed8d52 0x1cb62f185608e53 0x289239ac4ed1151))) (q (q (w 0x36446547378cc6 0x1cee09d80ea8e73 0x2ae239ec4b917b5 0xdc0e2473f85f6) (w 0x1d1e01a81e08e8b 0xbe40d2809f01b9 0x6b450647498592 0x1d460a08ab88e9b)) (q (w 0x269a3aac14101d5 0x136c351476189b6 0x1db60a180ea8ec7 0x2bfa3b9c5450395) (w 0x60c4ce4775826e 0xd5c4458aa68ef3 0x32aa1abc0cf0a1a 0x26c23f1c45f0972)))) (q (q (q (w 0x1b9a432c5f90d4e 0x135c2e3886785f6 0x564295862106f2 0x12d20acc249086e) (w 0x2df221bc66b0aea 0x5d40ec48738a8a 0x21de20783b090eb 0x2a0a43fc4d908e1)) (q (w 0x106c2a7488188c6 0x52c078454f8afa 0x262c1ae8a108297 0x2462445cc2514c2) (w 0x5dc0f0489386c2 0x227e14182c89133 0x17a2454c2fb11f1 0x1232458c4170412))) (q (q (w 0x180454648bd8cc2 0x107620e85429183 0x232e22984bd0a85 0x1d3246ac1430a51) (w 0x10bc294474d8d5e 0x238e2c48b8291c3 0x1b92472c01b0761 0x113431e48f78bb6)) (q (w 0x12dc54448f98bb2 0x23a247dc45f0d0a 0x1acc3864901865e 0x149620b8524920b) (w 0x2c32240c40d0901 0x1c5443249078e32 0x4ce25c813290cb 0x2212480c7231201)))))))) (q (q (q (q (q (q (q (w 0x1c6c5694885897a 0x247e3448c3a9233 0x1652041c4070105 0x1ac462445958d06) (w 0x3d634380f4924f 0x1ce249ec68d1621 0x1c5430a47398d62 0xd260ae83488c2b)) (q (w 0x245a01fc4b9007d 0x139c3b7493f8d36 0x161e2c389168edf 0x2aca33fc67f0ee1) (w 0x12ec1c647718d76 0x245e1698a58871b 0x1d724a1cb6b169d 0x1a9c5e0475d8d56))) (q (q (w 0x252e3548bf09293 0x2bd24b5c64d15dd 0x1c74445497d8d0e 0x90656782409117) (w 0x2b824c8c69318a9 0x1abc50f499d8e4a 0x269e3558c38933f 0x10da109c6a50425)) (q (w 0x1c8421c44378d5a 0x1a96337875e8873 0x14e029800100a9 0x15606380030195) (w 0x31e2be86590b01 0x2ad2065c69b0b0d 0x19bc4c8457d8cea 0x164c2cf88508b03)))) (q (q (q (w 0x1d7e04b89f28b0f 0x166a4c8c17516d1 0x2904613459b89ee 0x26fe2c48776935f) (w 0x1b94458c8b10251 0x271e33a8292938b 0x24d24efc2ab0051 0x1c6c07c49f38e2e)) (q (w 0x27fe2a3866a81f3 0x150a506c40f0dc9 0x10344724a1188aa 0x2896355866a943f) (w 0xccc3724a478d76 0x13cc2014a498bb6 0x14e252cc4e314af 0x150a530c453097a))) (q (q (w 0x114c25e84f102be 0xf842444a818e4e 0x12d2541c8c5091a 0x5ca543c6a908ca) (w 0x34c109417383de 0x1434285884481a7 0x142e2858c1e8427 0x2b0c429859d104d)) (q (w 0x4f40a387809513 0x1a9c4f48582827b 0x107620e853c93d3 0x2a7635485170969) (w 0x1134553c4f50a7d 0x2ad625b84c89567 0x12b2561c1531755 0x27c2569c021004a))))) (q (q (q (q (w 0x39256bc6ad077a 0x111420140e58746 0x178436f4ae1889e 0x5040774ae39562) (w 0x268a575c0d115cb 0xd4c08946478c8e 0x21ce2d688729347 0x1352577c431103d)) (q (w 0x41c0934af58132 0x49e00180170026 0x7e610181f90c6d 0x66e3a9874b0335) (w 0x2bde2ec844b0c65 0xe52501c9fd1405 0x35c2574afd82b6 0x18f2586c4670d62))) (q (q (w 0x10345064b118ba6 0x1b9435e8500941b 0x230460e4b138dc2 0x77c00681d89183) (w 0x244e33189129653 0x2d26349869510b9 0x4a25a7c0ab0f51 0xe525adc209040e)) (q (w 0x3aa5afc20703fa 0x7a419c4b6b81a2 0xb544c04b6d83ca 0x2adc0d0894e96eb) (w 0x23d43894b7d858e 0x142635785089707 0xe8c243800b07e5 0x2e6e05784749713)))) (q (q (q (w 0x14aa5cec5ab0af5 0x4fc57f4147828e 0x2e8e09f80ee973f 0x2eae1648c310595) (w 0x150a5dac037038d 0x1a9c3854bb982c2 0x2f1e0c989649783 0x1a5eac6a71839)) (q (w 0x24c25edc0190132 0xf45754be18282 0x2ad622f8ab495d7 0x13bc342845f18ad) (w 0x2f960a0837697c7 0x2f925f4c27d0591 0x3345724bed8686 0x2fee32a82c897e3))) (q (q (w 0xb425fecb2d0209 0x722602c343019a 0xd0c5d04c07807a 0x307601883ca9743) (w 0x25ba4b3c9670959 0x1ad4369496f89b2 0xae01583ca984b 0x22ba613c3070ea1)) (q (w 0x9145f048af8d0a 0x30c622a853a985f 0xb8a619c5090795 0x2a45b542e382ae) (w 0x1c9427b8cb8986b 0x26e605e89b8986f 0x15a261cc4590c71 0xa4210bc217043a)))))) (q (q (q (q (q (w 0x9d41b989450372 0x30ee25485828373 0x12d2624c42f07e5 0x1c5c5784c339866) (w 0x313e06882189897 0x1742629c5cd0da5 0x83c0cf45d18652 0x100a0cfc1c50392)) (q (w 0x316e2728c5589ea 0x2d8c5b480170189 0x2d865b087f298c3 0x3196194872512f9) (w 0x1fd22cdc7210b35 0x1fb43d087f10c2a 0x7140b981c68feb 0x926124862082e7))) (q (q (w 0x18860b58305051d 0x195c46e897305a1 0x1a0c39286e3072a 0x314e1858c5292e7) (w 0x31a62d8845307e1 0x31b62e985b70c79 0x31be4318a7d0fe5 0x7aa63bc1af0afd)) (q (w 0xb2c63cc35b06be 0x1e8438b890898f7 0x2dc263fc6bb0fd6 0x125a4b9c9730d06) (w 0x2dc62d585f90a8a 0x1f82641c6ab05a1 0x1d4a642c7a1065e 0x320a11bc23f046e)))) (q (q (q (w 0x13dc3d7423f91ea 0xd3c3a94c87908e 0x228c4264345868a 0x100a3eec84f0fba) (w 0x1c8c3ff48a38d7a 0x4c30c4c898e42 0x1aac1b08b188c33 0x32363f688011633)) (q (w 0x1ffa64dc725109d 0x202264ec7190e2e 0x2f0264dcc9d1936 0x17e45ce4ca58bf2) (w 0x1c325cec6a70a8a 0x1562653c6ab06c2 0x181c4f94ca98cbe 0x16ac2ac4cb38d4e))) (q (q (w 0x1c9c48b4cb78a8a 0x32f626c84749973 0x330e33984df0db1 0x11ba3eec7dd0ffd) (w 0x1c74425446f8ce6 0x93c4fe4cc58e3e 0x3326192835c998f 0xd72665c5d706b9)) (q (w 0x33361c9839904b6 0x16e40bc85d70ab9 0x1aac47a8a96999f 0xd741f6839699a3) (w 0xe4c1ad83ec99a7 0xfb456f4cd58732 0xc7666a831d151a 0x2b7e32e827f1581))))) (q (q (q (q (w 0x1a0c4f986271389 0x1aec37186e50c9a 0xa0c3a44cd78a7e 0x1d263558b7d03d6) (w 0x1b54148c6490521 0x336e2de8c4499b3 0x86266ec4eb0805 0xcac6694cdf819a)) (q (w 0xc6e38f8ccd0636 0x333638b832319ad 0x11be23784d91021 0x46a669c0d10d95) (w 0x5f45ba4cd781a2 0x96c3a44b758d16 0x1d261b08391049e 0x1f7a624c0351891))) (q (q (w 0x109438447df98de 0x2df647a8b7c98df 0x1b8431e82251271 0x1a1c2ec844b15ee) (w 0x33862ef840295ef 0x338e34389390dc5 0x230a672c71b192d 0x16f431d48c38466)) (q (w 0x32cc6664ce788a6 0x199c5564cb389ee 0x11ca556c5b50a12 0x25c0034ccd834e) (w 0x16f423d8ce699d3 0xbe40f54ceb84d2 0x77c2dc819099db 0x24e44c04cef83ae)))) (q (q (q (w 0x33ce0f7837899e3 0x33d639084430a7d 0x201a4adc72712b5 0x76267bc7270e42) (w 0x2ab267ccb290322 0x331c509490f921e 0x282c2bd4aad99aa 0x33561b38690998f)) (q (w 0x1eb267dc0ad0f6d 0x1eb267ec4df09b2 0xe7c1f94cff815a 0x31ec1b54d018892) (w 0xfd2681c27d1332 0x17f42bd4d05879e 0x341e39080808bfb 0xec2684c5e103d5))) (q (q (w 0x56c1c74d0b881a 0x157c43b855a871f 0x156c00c88769a1b 0x5d40f548778abe) (w 0x343e151829f04fe 0x1f4e3cf832f0fa5 0x3252688c331054d 0x57c5564d1382a6)) (q (w 0x181435389f2955b 0x17541ce855c9a2b 0x346626f87ac9a2f 0x346e32686590abd) (w 0x173a68eca05000d 0x54c49545cf96ee 0x347e226854296ef 0x2ab2690c44b0c79))))))) (q (q (q (q (q (q (w 0x57c18d4aad85ae 0x97412881ea8637 0x13dc19188b484a3 0x349622684029a47) (w 0x177c1ce8ca90dbd 0x31e41c84ca98d06 0x349e16b82690bb6 0x1d2616b86bb0e91)) (q (w 0x3372694c3230dc5 0x88446e44ff89fe 0x241e483835c99bb 0x10a45784d2b8e1a) (w 0x25f2696c6bb0e16 0x34be19482a90a6a 0x8da698c15505ed 0x67e0cf81c90e96))) (q (q (w 0x8de16489711755 0x19fa699c22b058d 0x191a454c28f1152 0x23d2323c27314f2) (w 0x18ea53cc8650bb6 0x61c2af4d358bf6 0x93c1c84d37874a 0x100c21f863c9a73)) (q (w 0x156435e8bcf073a 0x31ae3418c6a9a77 0x11ca52dca5b182d 0xfb40ef4c178506) (w 0x165432f8d3a9a7b 0x34ee2e9868300de 0x15fa5eac60717a9 0xd745ea4cc7998e)))) (q (q (q (w 0x52a5eaca8d065a 0x16dc69d4d3f806e 0x35064c88c789a77 0x142636c45318d9) (w 0x335c3d94d438042 0xb5c0d08cf89a8b 0x214c2c7885099f3 0x16562ca8bce90a7)) (q (w 0x34d24a0c39d1281 0x176431e4d35887e 0x35262ed81ea9a8f 0x194c32780fb09a9) (w 0x32462fd8c909a97 0xc8c19b86010c85 0x35360a687ac8c87 0x197c35f8b5d03d5))) (q (q (w 0x30b62d58c2c9a9f 0x9ba6a8c60d1361 0x9be04a808d0446 0x354e01b815301e1) (w 0x2ac2684c6bf1a11 0x34243724d558812 0x3542684c3230dc6 0xba419c4d519a5a)) (q (w 0x35566aa86de9aaf 0x1d32684c4f71a11 0x13442354d598c0e 0x165c17c80a5814a) (w 0x12ec56b44d18506 0x2a1e28d8a8695af 0x2f8a439c6ad10e5 0x16dc68b4be3896e))))) (q (q (q (q (w 0x15ae38b856a9a2f 0x1bba47cc72111f1 0x19bc4a94d5b8d26 0x34de3458d3692a7) (w 0x2d72636c72118d9 0x16c46484b5d8d5e 0x30f61bd8c3c9923 0x2e0a394c67b0e51)) (q (w 0x57c4ad4b838d56 0x224e38e889292b7 0xc724c3c67b130d 0x1c54321431d85ae) (w 0x34263418d088c87 0x11c2541c68d1505 0x9f456f44718d02 0x349e3918d2695bf))) (q (q (w 0x10e2507c69b141d 0x19bc36a443998da 0x16362c6894c9abb 0x1d224a6c7251a5d) (w 0xcd446647498e32 0xb4c61e48cd8d0e 0x224e16b8892987b 0x34be19a84f712f9)) (q (w 0x1b8c37286bf1a91 0x18ea6afc3231a93 0xc22301c43f0c06 0x3c26b0c56b14b2) (w 0xb420a9c1530072 0x22b26b1c6570cc6 0x12041f949839306 0x884261870e9acb)))) (q (q (q (w 0x16dc57b86350a02 0x180430a80810ba6 0x1c5435d806f1272 0x354417483688c2b) (w 0x2b43d84af796da 0x35462f2840296db 0x1f226b3c77f0f7d 0x35a62c387c70b12)) (q (w 0x35ae5d288f510c9 0x1dfc6b3859d0f8d 0x324664884028f8f 0x359e1ef84050761) (w 0x114c49c86010c65 0x1aec38a861500de 0x22e442446158ba6 0x35b62c487ae9173))) (q (q (w 0x1a1c49c8b2703d5 0x16742c48824964f 0x208c2c888509adf 0x2b2c4294d6f9ade) (w 0x197c32886e290a7 0x209c2c788249597 0x22a60b588a89ae3 0x35ce27384f90805)) (q (w 0x35d605b846311bd 0x22726bbc3611a59 0x5c2434d7997aa 0x35f61d689b51af7) (w 0x35fe1ca825511b9 0x2abc4464d8186be 0x1eba557c6850d76 0x19fc42b4d838cfe)))))) (q (q (q (q (q (w 0x361e0d681ea9b0b 0x19fa1a3c235068d 0x12f45084d898b3e 0x15142d6892c9423) (w 0x363606184889b17 0x33761c98cdd0731 0x76459482030321 0x88611081ea8323)) (q (w 0x53439d8c0506e9 0x3016182850f1653 0xeca6c7c04b000d 0x50c60f4d91880a) (w 0x365614182d09b27 0x1a13bc2770525 0x33cc1474d97816e 0x13f46944cf38606))) (q (q (w 0x5741464d298d0a 0x366e1d384029b33 0x3ba66ec15f19b9 0x31e46bf4d9d826e) (w 0xcbc0948b5b10f2 0x57c61b86e3117a 0x21e627e832f0e4a 0x22f6197872519b9)) (q (w 0x147a5adc64311d1 0xad266ec3fd07fe 0xb4437186df0506 0x10ac01942b59ac6) (w 0x22a019c3c50b06 0x107c201407580ea 0x1ccc2fa4d7f880a 0x1cce1d984c88beb)))) (q (q (q (w 0x2b726cfc6831859 0x176c63c4add84ea 0x35da6d0c3910c7a 0x5bc6554d778d56) (w 0x1a142e983a10b6e 0x139c230848482df 0x34462e4da38d0a 0x9a416c83909b4b)) (q (w 0xb640ba82a09b4f 0x7940f3836c9b53 0xcb41ae88c086db 0x1a1427e8cbe9183) (w 0x10743b78d24997f 0x13bc1c388cb0a86 0x36ae2148638883b 0x325a6d6c44319ea))) (q (q (w 0x10bc1ed4daf8a26 0x36ce09b89ac9b63 0x36826a4ca8d1a91 0x368613485bd087e) (w 0x16f44f38d4319dd 0x31e467c81a111e6 0x79413482d7133a 0x1a1462b873299df)) (q (w 0x18fc6b8473389de 0x33e621e85388c7f 0x310a6a1c0970185 0x198c1948da90bd2) (w 0x2ac634284ef1562 0x35c625e84490a71 0x1cca6d4c2d318c9 0x310c37185d90cc2))))) (q (q (q (q (w 0x10762778685083a 0x35541c3c3870a85 0xe1c5064db58dc6 0x198439984850106) (w 0x13bc342841d1b6a 0xe1e30886388107 0x366c67080730991 0x1f9a039c4ef0d0a)) (q (w 0x146468a441d8d56 0x29265248b268993 0x3ba68ac95f11e9 0x32b43de4db58272) (w 0x1661a180589b6f 0x7aa69ac5b11a69 0x2d7c2f4425984b2 0x17462e887d29b73))) (q (q (w 0x283a3e9c1af08e5 0x33446c4a0f8326 0x11842014dbb84e6 0x16ec1d083f49b7b) (w 0x35043918da69b7f 0x5f45b44dc18652 0x20042ce87f89b87 0x1ec42c787b29b8b)) (q (w 0x30160558c049b8f 0x30a6e4c0cd18b9 0xd6c60b40998132 0x4c0c44c179a7a) (w 0x28460b08a108027 0x34f61fd802507e1 0x196c546837d14f5 0xc1406a4a7b8cd2)))) (q (q (q (w 0x10fc22584029b97 0x30c60ae8c309b9b 0x36d26e7c93f102d 0xd6c4d54db581a2) (w 0x37460a68b8e9357 0x2fa2524c1e91491 0x2fa60d382d50d5e 0x15826e9c139171d)) (q (w 0x1f826eac187075a 0x10943064dd793be 0x145c25d84aa9bb3 0x15e44ae81ea9bb7) (w 0x197c36086c316ba 0x1c742fc8a7f1782 0x19846ed495d86c2 0x14fa5e0c6b113ee))) (q (q (w 0x16d42bf4ddd82ba 0x3045314ddf877a 0x378e26c8d5c9bc3 0x379622f84b70955) (w 0x2c52549c5fb1525 0x194c2554b158e4e 0x37a62e389869bcf 0x15ec2bc80310361)) (q (w 0x37b638b894a9bd7 0x27c176811101fd 0x80c443801c9bdf 0xfa400381e70412) (w 0x12ac59685e907be 0x1b8c372864d0d06 0x11721f4c09f1bde 0x1dbe1ff84010ede))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc229891f1aa9 0x1a1423084e30d7a 0x37c657f87e88edf 0x1f426f9cc4f101d) (w 0xbec0b4828f15fe 0xf9c3718d550abe 0x193432c86b107be 0x235c25784ad12d2)) (q (w 0x14f409b816307d2 0xf9e29c845508a6 0x1b8c1f4864d095d 0x119424783e70222) (w 0x14f435e83ff1be6 0xf9e271853908a6 0x3fc25680050795 0xf2a1f4c2ed1bde))) (q (q (w 0x19345fe47d1965a 0x3c21f4c3e90dc6 0x1f6c01c8bfd815e 0x7aa6aac791103e) (w 0x2cb406d83cb16ba 0x176c31481350956 0x2b2c37186e50c9a 0x119424780fb0222)) (q (w 0x245429c853d0802 0x35526fac4e30d7a 0x58c46d8df5189e 0x1af41f3853d026e) (w 0x3556271853908b2 0x189c1c882bd0af5 0x1b941ad862f0c52 0x37bc06d80ff1596)))) (q (q (q (w 0x1ab409a8b2d013e 0x1004232848f07d2 0x14f40af85390d7a 0x16741ee462989c6) (w 0x1e4441e881f0072 0x341c22c8d550c52 0x138c29c842f0d7a 0x17a26aac3e7189e)) (q (w 0x1b8c37281e70d06 0x4d404f8def01fe 0x119424783e90d5a 0x355422e815d1be6) (w 0x1af41ff840107ce 0xf9e271853d0a72 0x17a422c862902c5 0x1b8c37281e70d06))) (q (q (w 0x4d404f8def01fe 0xffc20083e90d5a 0x138c29c853d0d7a 0x11721f4c48f08ca) (w 0x10041f4815d1bea 0x138c29c853d07fe 0x20740688c9487d3 0x18a63b7878f105a)) (q (w 0x221a64acc4f0ff9 0x15443ed84d50642 0x138c35e8c4f08c2 0xd2c20e8af0910f) (w 0x27541ba88390686 0x1b8c17d8887105a 0x58464a86bd118e 0x14f429c81370c52))))) (q (q (q (q (w 0x10761f383e909c6 0x221e4168da50f51 0x154462b809909a9 0xa2c443868508c2) (w 0x1af4314815d083a 0x138c29e81370a72 0x1fea04cc3e907ce 0x1e3c09b83e99256)) (q (w 0x20b458687e6883b 0x1f640558cd30afa 0x1ea407f841d11ae 0x14f426a82ed0222) (w 0xf9c22a876f106a 0xbec29c809908a6 0x107635e84e30dc6 0x58c46b8cd30fb1))) (q (q (w 0x57c1f4457d8f52 0xbec3c781370afa 0x107423283e9905a 0x20d429e86bd0dc6) (w 0x26422984550ede 0x10761f384e30a72 0x14f46f7813507d1 0x194c26a864d106a)) (q (w 0x1dbc20e84530d7a 0x138c29c809908aa 0x4d441643e987ce 0x1ea407f8cd3013e) (w 0x57c12487fa8afb 0x171c2f481e70afa 0x135456483e90dca 0x19343298683118e)))) (q (q (q (w 0x1dbc3c78835083a 0xf9c04c845308aa 0xffc29e8539085e 0x22a04cc4e30d7a) (w 0x1d4003424980fa 0x1f0c1d6879104a2 0x268441e80350072 0x20fc2c8854b07ba)) (q (w 0x10bc55c88451966 0x171c0a0853f091a 0xbb408881150232 0x3254694867505f6) (w 0x1f6c37186df09aa 0x118425b8cbf103e 0x20346278685097a 0x138c35e891511b6))) (q (q (w 0xb5c47940758132 0xd7c01e87c3022b 0x4e404f8df101e2 0x7ac40f87ab01fe) (w 0x1b8c17686df040e 0xbb410383390d0a 0x2ac37186df09aa 0x1f6c34284bd08c2)) (q (w 0x138c35e882d0f56 0x46662780750132 0xd4c3f48a471089 0x30342a983750696) (w 0xc05c80a3091a 0x11840a684d501fe 0x313c41687ab097a 0x1b8c36f82fb0642)))))) (q (q (q (q (q (w 0x46407a8b25192a 0x26427186bd0d92 0x12dc406407580ea 0x36e203ac09900ea) (w 0x3d637186e50d06 0x4663fe80ad0e75 0x9460a0813f0f11 0xdf45468def11e5)) (q (w 0x1e140b0831c8673 0x3c401e80390f72 0x1c943eb879f0272 0x3fc04f8c3287bb) (w 0x1a0c39c85e903ce 0x1b8c3728d270caa 0xce616b86b10672 0x2e521f3c03105a1))) (q (q (w 0x62c00e800701b2 0x1b43718683075e 0x79c17882ed05ea 0x1ac435e83ff01fe) (w 0x23240f5406d88ca 0x266c07842f598f2 0x1e3417b87be87d3 0x1d44b483e987d2)) (q (w 0x4dc0b0815f0672 0x138c46b83ff0802 0x12ec23286bd091e 0x1d639285110132) (w 0xce62ed832d0dc9 0x28c25a83cb05ea 0x1b4002809f01fa 0xffc200845d00a6)))) (q (q (q (w 0x235c02a84650d62 0x153c1e540538d7a 0x1a0c00282b90b8a 0x183c07f8acb072a) (w 0x79c196826115c6 0xbd41e5406d83ca 0x100400280fd0146 0x1b944b98db88147)) (q (w 0x31e405180ff05da 0xffc20084a300da 0x267435e89f70d62 0x14fc18e8053051a) (w 0x123c04c84b70976 0x1b628884e30e4a 0xaec07f82ed01e9 0xa3403684b501ae))) (q (q (w 0x1af41ff8053133a 0x12dc23286b1091e 0x138c29f80990976 0x14e392831d0a22) (w 0x2f3c2ed8c790729 0xd7c000824880db 0x17c57c80c90016 0x11744588db90bd2)) (q (w 0x3ec371868300da 0x14c48a832f186e 0x1af446b83ff0802 0x26425d84b7091e) (w 0x144427187250a7e 0x29ec371405380ea 0x19345fd405f8ca6 0xe0c0c886e480db))))) (q (q (q (q (w 0x16d40d3847306fa 0x37ca03ac6830caa 0x334073405380a6 0x3262898ca68147) (w 0x39e3c780391039 0x3d618e82d30551 0x1c946e08cef1a91 0xe4207dc68509de)) (q (w 0x25c51840fd87da 0x25c416482c70cae 0x31e41c8859504e2 0x9f419487250306) (w 0x26745b18b69002e 0x2c34630424985a6 0x13bc296882d051b 0x3d46978c65129a))) (q (q (w 0x1b2459282d30492 0x71207acc4f0e4a 0x1f6401b816b0b3e 0xaa63c787c11062) (w 0x2ad462185631819 0xcb40c981b30552 0x35c63d82cd03ca 0xc07a87250d62)) (q (w 0x22a2176c285000a 0xbd63d5859f0156 0x1f0c41e84ef117a 0x1c9417687db105a) (w 0xbb64ce80f5189e 0x35c16681930551 0xbb43268685105a 0x267407a8c4f050a)))) (q (q (q (w 0xdc2cf8bb28553 0x20c43e0816b0f1e 0x10761db84aa85db 0x20d44ad8c5d0f51) (w 0x33409f845d95b6 0x20c42cf816b05da 0x1a14463878f0f82 0xbb64ce864d0caa)) (q (w 0x5ac4ce845d0f1d 0x1e3c066813f0b3e 0x2f2463c445d933a 0xb34163866306fa) (w 0x71441a81931816 0x5ac2cf845d15b6 0x20c43ec86b1006e 0x1c94416878f0f82))) (q (q (w 0xbb44ce80f5189e 0x2f8c061855088bb 0x20f2251c45f096e 0x128c3ed87c305ea) (w 0xbb422e84ef117a 0x3d462787250552 0x2d344fa80068553 0x2f8c0418b0f175e)) (q (w 0x14c392845f096e 0x2ac43c87aa8107 0x20fa176c6850152 0x1a4c34a88451af2) (w 0x167c17688a885eb 0x20c3ed87c3107a 0x33d2041c72509de 0x117620b84030a2a))))))) (q (q (q (q (q (q (w 0x3d415480831019 0xcb40094083989e 0x177c20c86e51546 0x4e3928449073a) (w 0x3c2154c51519f1 0x153e09b815f169e 0x1cc28a8b0d00e1 0x1ac422f84b717c6)) (q (w 0xcbc6c08d0880e7 0x4e409f87ab0f22 0x2624341872501e2 0x1cc3ed82ed09de) (w 0x207a176c72500a6 0xdc01e87911422 0x14c03987c305da 0x20c406872509de))) (q (q (w 0x23ca041cc4f01ea 0x3d61be8a8d1b92 0x4dc55687ab05ae 0x370c3ed8725063a) (w 0x1afc63c80fc85db 0xbb462186e30bc2 0x313c029872500e6 0x1a14277808305ae)) (q (w 0x20fc6e4850880e7 0xe441a186f10be2 0x198c35986bf07da 0xb5c3a486e3108a) (w 0x1eac277868505ea 0x1c9418e8137155a 0x1cc04180fb1082 0xb5c3ed80f5189e)))) (q (q (q (w 0xc7409b8aad0f56 0x3d662780830e4a 0x26446a08d39164d 0xb5c39280f50652) (w 0x2ac207ac4ef0106 0x1c941948dc1141a 0xdf4506840281f7 0x35c58682cb0a2a)) (q (w 0x2ab418e84a3050a 0x1ac425b8ab501f6 0x14c392807301ea 0x1b82039c08305ae) (w 0x12ac3308653182a 0x368425d83b71592 0x283420183af0a2a 0xb5c35880530e4a))) (q (q (w 0x2fe46c740f59062 0x2c3421e83b707e6 0x39c2a740fb8a2a 0x1d4539883285db) (w 0xe44119824f11ba 0x349c2f2883518f2 0x100c52c86e50b8e 0x3d417684bb01f6)) (q (w 0x2674392831d00a6 0x1f6433a81991072 0x177c372407585ae 0x3c207ac40314b2) (w 0x2c3400342ed81ce 0x12ec07d83a517f2 0x1d407a851505da 0xc7409b899d00a6))))) (q (q (q (q (w 0x1ea43ec80ab05ae 0xb2203ac725155a 0xdf454681a10a1e 0x19d4055807505f6) (w 0x2ab43d486b10fb2 0x1d616b8725063a 0x264463080d718f5 0x2ab403a80f584fa)) (q (w 0xb5c039882d0d62 0x1ce3928c4f0106 0x1d635882d701e9 0xb2c053835b0205) (w 0x1ac4142846701ae 0x14b46a886e48107 0x3d625d84b3095e 0x16fc07882030e8d))) (q (q (w 0x14d437285e11a4e 0x27e460e8515095e 0xb5c358805301ea 0x2ab44b4831d026e) (w 0x264c0f040f58e4a 0x349c20184b30b7e 0x1b840bb84f30bc2 0x19843298acd00be)) (q (w 0xb341be838301ea 0x1ac428482cb18f6 0x20c4b4831d026e 0x14c16b8725155a) (w 0xdf44798a8c80bf 0x28e437140f585ae 0x195433480f50a66 0xc74358805f0cc6)))) (q (q (q (w 0xb0407e405f8e4a 0xfb207ac2d70506 0x3a207dc39105f2 0x3f610181d7006a) (w 0x3ec63c8383058a 0xc7409b82d70dc2 0x3340298aad0202 0x82a160c72501ea)) (q (w 0x2600381770012 0x3f437242ed8db6 0xe4463c82c505da 0xb5c16086bf07da) (w 0x2ab44b4831d026e 0xb0606c80cd0e4a 0xc7409b82d701f9 0x243928aad12d2))) (q (q (w 0x3ec63c8383058a 0xc7407a82c10c9e 0x2ab416b80830202 0x36406680530e4a) (w 0x1094118400980be 0x14d42558403084e 0x100a041c4f30a5a 0x12ac29c841b0812)) (q (w 0x3ee4e3878481eb 0x3ec01c89c70fad 0x182c6ef80e981d2 0x1ec20182310bb2) (w 0x25a409b80f50a2a 0x12ec074407b8106 0x199c041891300f6 0x29ec0d082c904e6)))))) (q (q (q (q (q (w 0xbec1be8389151a 0x17c06680d90012 0x4dc03a805512d2 0x1c94556831d133a) (w 0x1ac4039846d00a6 0x18e2004c2d70332 0x246f9405f884a 0x1d634988448013)) (q (w 0x107203dc4d708e1 0x1b92041c5150976 0x2f9c00340e98712 0xedc5fc8b0d01eb) (w 0x3ee28a84bb087a 0xa3207ec96908e9 0x1cc23682d3129a 0x145407e8df30012))) (q (q (w 0x13dc26b8df300e6 0x3f602984f30806 0x36a44b488a907b9 0x2403987c701fa) (w 0x374c3d741998e4a 0x36a44b481991046 0x666004807301fa 0x1cc0cc87570f71)) (q (w 0x66600480fd1b52 0x2712146c8ab00e5 0xa34054812908ba 0x6641978c3702be) (w 0x37cc029872501fa 0x177c029840281fb 0x440354199986e 0x12d458381250246)))) (q (q (q (w 0x145429f84450836 0x178433086bf0332 0x30dc0af86e30bbe 0x1ac40298725065e) (w 0x1e02035c6831be6 0x48e075813f0d96 0x6662a28d870b05 0xa364cd89fb0f7d)) (q (w 0x25a41ee875700e5 0x3f4341824900d6 0x11d2035c0730012 0x13dc4b482c189ae) (w 0x3f4341824900d6 0x4a035c0730012 0x2cac154401389e6 0x4c07ec4030976))) (q (q (w 0x1c94341824912d2 0x19cc6f9800900a6 0x4e0af807300d6 0x25a207ec67301f9) (w 0x1e12124c0a916c6 0x1ef417b87951152 0x92407e84f31b52 0x4dc0b0815f0026)) (q (w 0x1ac00480530e4a 0x2f2a009c0731be6 0x2e8a039c4bb0a2a 0x29642a140fd806e) (w 0x285c03984028493 0x12ec02987250026 0x23e2009cdf300d6 0x32a452d85d901d2))))) (q (q (q (q (w 0x3ec20184f3142e 0x2402987250b0a 0x4c6f9806b0976 0x12ac33285828013) (w 0x199425540138d5a 0x1ae35489f280a7 0x262039c5150215 0x19346f340998a22)) (q (w 0x42e3548dda81d3 0x2c12176c96901d5 0x36143e742f58cae 0xebe00080da863b) (w 0xf7636b86410db1 0x107630283c3092d 0x111635485171895 0x1b9437386bb0e5d))) (q (q (w 0x125e0b0809288bb 0x128e5b880311739 0x142632a86690475 0x143e34680bf0eb1) (w 0x119c14280d7014d 0x197433484aa8a67 0x153e62787e88a6b 0x2f3a2a9c3071345)) (q (w 0x2eac1cb857d8506 0x19246f4855c8bd3 0xc1c147829302d2 0xa2633782888c53) (w 0x190616c898b1a1d 0x42a36bc51d059d 0x367a36cc5171106 0x145c03547478ba6)))) (q (q (q (w 0x1d262ef856080d7 0x1d6635d871500dd 0x3792187c4f5061d 0xf2c25a476f8796) (w 0x1e3e20d83ca8f0b 0x1a823cfc4ed1429 0x27021ebc3d71742 0x36c25746a18a2e)) (q (w 0x1004288876e8f73 0x1f1e2e389528edf 0x143a3aac0cd0ea9 0xd84387450f89e2) (w 0x1aa41e587b9084a 0x121a3dcc71f0a2e 0x183a3ebc4d7135a 0x1f662bf85790456))) (q (q (w 0x28923edc68d0909 0x19246ae483184fa 0x2ac443c9c710f3 0x69c2e248b18626) (w 0x2cb22e2c5830af2 0x134c20148bd8a22 0x231e2a283c30cd6 0xa64464c9b70ac1)) (q (w 0x186c23189c291af 0x1c9c22c8bb891b7 0x29f40168a3691bb 0x2a4a479c27d05a6) (w 0x6c6bd49138786 0x24ae1d0819c8037 0x56c04a84210115 0x10862ea855882b7)))))))) (q (q (q (q (q (q (q (w 0x32aa12ac25513f9 0x192450e492b9256 0x253e4a78c7a929b 0x25ce21284290959) (w 0x27ba4c4c1370115 0x20aa4c8c6ad0786 0x12cc2014993971e 0x26863468bea933b)) (q (w 0x23ba4d1c4ed1a3d 0x7cc1bc48ef878e 0x151455541f383ee 0x2ac189828e936f) (w 0x268623189a09383 0x21124e2c14101e1 0x16a460349c7989e 0x27e6288813493df))) (q (q (w 0x12224fdc4e90911 0x284634684630172 0x348250ac71b16c9 0x16e431e4a178bba) (w 0x10042814a1d8baa 0x13d458b4a2587fa 0x8bc03e4a3187fe 0x27ae4f5870a9473)) (q (w 0x351a539c22d03d5 0x40614a7b88a2 0x2a8e6a18bc49527 0x14f42a185111981) (w 0x18ec1038a729563 0xf5a539c2e90c7a 0x2b621ebc56f0326 0x12dc5588a191346)))) (q (q (q (w 0x268e0968a348adf 0x2ac631982570c21 0xe52493c3c7124d 0x15f41c84ac993fa) (w 0x91e1238bb48afb 0x28ca558cab10c79 0x356a12aca1304aa 0x304a097c8bb025e)) (q (w 0xd6c6ca4a138896 0x2a342ca4acb8d62 0x1334335459584ae 0x2b3604b809b095e) (w 0x32da489c6ad1225 0x100c6cd8ad98baa 0x1bb407983ca95c7 0x5460a88b8481e7))) (q (q (w 0xeca215c42b1471 0x122420283ef0d12 0x128c1e443ef890e 0x2b5c2014a3996e2) (w 0x2be63558bba95e3 0x21f2582c71d192d 0x2c1e20f841b1106 0x2c5e37386250dc5)) (q (w 0x34b22cac7230b29 0x34aa593c6a9120e 0x932595c7190d52 0x2e5626b824d8a1a) (w 0x23525d9c719164d 0xb0c25a48d58a1a 0x8ac2bf42c38cd2 0x1ab41de85450b5a))))) (q (q (q (q (w 0x37b2305c60b0c1e 0x19420c4bb58a2e 0x1aa45aa4065873e 0x2bf61368afc96ab) (w 0x2ee62ff851d16a9 0x1842489c5ab1225 0x2f2631b863d0e3a 0x32ba5e5c6a91775)) (q (w 0x35c1664beb878e 0x36fa5fdc6b1050a 0x30e2609c0450776 0x365a60ac26d0e4e) (w 0x85c3784c1d817a 0x1bc60c988e2842f 0x1352549c0051525 0x30925edc48517b6))) (q (q (w 0x1b045f74c258cde 0x1a241d68b809867 0x2de638e8b78986f 0x24d25ffc71517fd) (w 0x1aec3868691045a 0x30e60ae853a8d23 0x312e34287150d21 0x158a630c22d0c1d)) (q (w 0xec2632c3a31696 0xb22208c0150822 0x329e35587130cc6 0x88617481fb0441) (w 0x12ac52a846701b5 0x3042654c6a90a2e 0x30460cb84b107d6 0x1d2146c28d01d9)))) (q (q (q (w 0x2ac3d540758d2e 0x1abc1e08c76995f 0x17ac2638c909967 0x15640c1848d0826) (w 0x362c23180b9137a 0x1c34586af0742 0x334e2a28cb31a6e 0x22aa491c4691245)) (q (w 0x156c10382a70152 0x1a2c13e85450306 0x334e2d68cd3106e 0x15ea497c469125d) (w 0xa8c15c88f518c2 0x33be13e86af09a2 0x9f415182bd128d 0x60c6698d0c99eb))) (q (q (w 0xb42669c68b0a8a 0x6b43a68cf9845a 0x2a2c6774d098d5e 0x109417484030792) (w 0x15143578aab05a2 0x79c002868b04fa 0x27423384630cc2 0xa8a677c4690142)) (q (w 0xae613e82e90572 0xec4686cc910bd5 0xa642af855b081e 0x1abc2688a6d0642) (w 0x79c001868b0a8a 0x28423384630cc2 0x33bc2bd446988d2 0x1abc04e84690572)))))) (q (q (q (q (q (w 0xf2215cc68b0a8a 0x282c06b84031516 0x2aac2bd82d1084a 0x258c17986c5000a) (w 0x151413e82b90cd6 0x79c0f4868b0d5e 0x156c2078d0c88d3 0x29b414e88770abe)) (q (w 0x11a467a80b9012e 0x1afc17786c505e6 0x79c15c866b1386 0x1a2c13e85450d5e) (w 0x100464986c68573 0x1fec18687a888d3 0x19bc36986d119fa 0x1f641f083df0a72))) (q (q (w 0x131c26686c10e56 0x19ac35984690806 0x2e404e887719a6 0x175c1538b1b016a) (w 0x156c20785c7040e 0x7ac0c187790abe 0x9f42a286af035a 0xf7e15c80030d16)) (q (w 0x1c0c2ad85d718c1 0xb3433581eb053a 0x25c04e8d0905a2 0x109415c868b04fa) (w 0x15141ef857b1556 0x81c15344698d5e 0x134634581830ab6 0x2112362c9411145)))) (q (q (q (w 0x84e1098d5b092a 0x213c3ff89cd1075 0x86442142138426 0xf8429c82138426) (w 0x133454189371ace 0x1cac3638bf707fe 0x2841e4866b0d8a 0x342416980cd01ae)) (q (w 0x7ac6ac85fd10e2 0x10942f7846909a2 0xae41ef8aab0af6 0x15143578003000a) (w 0x298a050c68b04fa 0x1a2c0c38d3710ee 0x15fc0d780068433 0x151435782191a3a))) (q (q (w 0x29da10cc0a104fa 0x100415381eb08d6 0x156c1e488770bae 0x1a2c00081871a6e) (w 0x2c5c68585588573 0x183c49c85d31a9e 0x15ec01783c51a12 0x1abc65981af1556)) (q (w 0x15143bc868b04fa 0xa9a1e2c0a1000e 0x279c43b8d091272 0x15141e281871a6e) (w 0x203a1e2c68b04fa 0x84e1e2821301a2 0x84e10982d30431 0xa9c2f5832103d5))))) (q (q (q (q (w 0x156c43b83ab09a2 0x61c69b82b90abe 0x15e43a681af000e 0x9f42a286af0af6) (w 0x33b210cc0a10d16 0x181c47a80a51272 0x1de41e28a470d76 0x864345827d0a8a)) (q (w 0x2e3465983b0814b 0x17ac49b855b030e 0x258c335846b07fe 0x1a2c13e85450d5e) (w 0x8642fc80a50142 0x21dc65980068573 0x60c268855f0032 0x284345827d0a8a))) (q (q (w 0x18943138538878b 0x13141ff83b10ab2 0xbcc335846b0996 0x282c16884bf0426) (w 0x32cc0d78aab005e 0x1a2c13e85450d5e 0x1c10c85ef0142 0xf1415c81eb0142)) (q (w 0x132c262853887bf 0x1894313866b0806 0x12fc2f582ef0bf6 0x21dc1d582a70426) (w 0x61c69b855f0ab6 0x1abc0f582b907be 0x17bc345827d0a8a 0x2961e280a50432)))) (q (q (q (w 0xbc0038d370791 0x6b43048d091556 0x28413e8545014a 0x1a2c61440a58432) (w 0x366c21084028427 0xb44179866b08c2 0x9f42bb83c9005e 0x2d7410981eb0d16)) (q (w 0x17ec35780a50a8a 0xae60c380068433 0x26d400343df835e 0xf7e0d783df0843) (w 0x151405082190afe 0x108210cc6af014a 0x15ea210c007030e 0x294050854507be))) (q (q (w 0x11e42af43df8d5e 0x23d4335818309a2 0x34241688a0b0e06 0x10840d78aab005e) (w 0x284345827d0a8a 0x2961ef86af014a 0x8646598d37000d 0x2842a283df014a)) (q (w 0x15140508420814b 0x1abc1e38c768433 0xc842fd85ea87bf 0xeac153855b0806) (w 0x15140038019171a 0xae42af43218d16 0xf140f589790642 0x1abc2bf8579035a))))))) (q (q (q (q (w 0x864050868b04fa 0xae62a280a507be 0x6b42fe86dd0bd5 0x25e423281eb0cd6) (w 0x21dc1d582a70806 0x1c0c3855f0ab6 0x1a2c13e86af078a 0x15141ef82190142)) (q (w 0x29415c83c3077a 0x177c47a86c68143 0x2961ff82f30bc6 0x1f2a10cc29d0a65) (w 0x16ac41385af195a 0xb4215cc0a10b5a 0x11944aa432197e2 0x100c1d58748878b))) (q (q (w 0x20aa210c68b030e 0x36dc3df87f9185e 0x2fec23382d3148e 0x1abc1e28421000e) (w 0x16b4345827d0a8a 0xf1c05085730b5e 0x2dda234c2b90786 0x2c6a235cd531732)) (q (w 0x5a423587f9064e 0x11ae13e87bf15b6 0x11ac21a899b07b5 0x2fec6238d1c87b7) (w 0x2ec00e443584fa 0x1e34656878288d7 0x161434583db87b6 0x11e605085af0b5a)))) (q (q (q (w 0x1b1c47a81831a21 0x251c172866b01ee 0x1abc06b8467016a 0x3de345827d0a8a) (w 0x201c3ff8c2b1011 0x22241a4813706ea 0xffc1a188f5020e 0x224118410780c2)) (q (w 0x104c0838889010e 0xbec198898d063e 0x2ec23582a70ac2 0x3dc00381870756) (w 0x10d4169847900c2 0x1a2c13e85450d5e 0xf1c05085730ae2 0x9bc146406187fe))) (q (q (w 0xa9c054800b1b66 0x235c29285e30812 0x19ac0c383ab0ac2 0x33406b84a7000e) (w 0x1abc16482d105a6 0x16b4345827d0a8a 0x2842b985ab0b5e 0xae42348061078e)) (w 0x10f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,139103321989303),(9,71939609662750368669941926),(13,990910679572848773),(20,182),(21,1035941177416278159),(25,609136323133350497794323972231),(31,8892362086054467592393),(41,9076820523440800456902),(42,116560313417877),(43,1049465172316979241),(44,860240859504279581),(47,77380144848943670346965168),(48,343043011959888436034827825971544873377877),(49,77380661380308926557970608),(50,71334740861516989435453573),(53,1148557009174143191),(54,1103486374659940518),(55,9445872513900143747260),(56,74357129233564152391417988),(57,77379554463065167384281233),(58,17047404663),(59,217),(61,121501739556884),(63,1026920227353051177),(64,9445872513900143747292),(65,9076811512392852299977),(66,1135039063399170237),(67,4685803659968855437775049636356181),(76,9445872500154771898583),(80,1044962122512392373),(81,83015275544584),(82,9261333004021721981111),(89,574469467639149514019320365076),(99,1071984270166769830),(100,77380661420837475651690679),(101,69826572509285),(105,51682885427238),(106,35738289143837),(111,1153061706366836926),(112,116558702747783),(113,4362567735),(114,65289853509024612403519621),(115,954873081829687305),(116,1103503968993730758),(121,5172623584951930333818784113606856),(122,70125667467947571359662214),(124,77077913344508114605703313),(125,8560302678328783478967),(126,2751643665),(130,4990042282019735149658621567631494),(133,9408852905719624179910),(134,1148557007965921332),(135,1130525566757953671),(137,53330676531260),(138,7121298996998146695318),(139,123709890470004),(140,7896071201960847712278),(141,1946337300),(145,702640710263947284),(147,66498963705999737574629509),(151,69827377872919),(152,5704491030),(153,1031445275377049801),(154,9076798003793396162710),(158,85771571437601),(163,53332488618001),(165,15944260919304),(168,851233660249554973),(169,40136536653841),(172,626473226744648405331644784657),(173,62569032400989367489888392),(182,574473094970082798742581878982),(183,76473450452711899523522708),(185,88255422205023814131433480),(192,828761848849604741),(200,586853704731351957705168593062),(202,586853704731496090487578239174),(203,9076770979996205965462),(204,609138438938101360918879723692),(205,2140065532221906550823),(206,70126147096801536703266948),(207,279805884713202951990446161928),(220,292188910518474554870438731817),(221,563013728652902429),(222,72846340934460285912645768),(224,5111771402567281864138860839272596),(229,9408924972110828986569),(241,37478951172067865758367772),(249,59927746158624),(252,8892402627796626940069),(255,77078319244940828349309135),(262,64875347238965),(265,8892375604550803300525),(267,38387896309803697576927279),(268,64986588923851839359893651),(269,10847216997278763368488),(272,12819341489),(283,42540285907390561996526975170991505576),(284,1638441),(285,9002984002601856114836),(287,9408663734191759081622),(288,16913301617),(291,508963935249285137),(292,77380587521266241588805792),(293,10134134813),(294,8523620444),(296,12886081569),(298,77378373727311666556936337),(300,1085469776657350801),(311,4868293345967529398097962876371080),(315,522450546083667988),(316,508942496047636509),(317,1787960941527597107),(324,562985691106394148),(327,32988905898004),(328,554006529867948068),(330,30240126828564),(331,9445872508951536042172),(335,846777897163456660),(340,77379554481080116186833097),(342,106110791843925),(343,9408879927867479834831),(344,9335137994716412084412),(345,8523395679932774531204),(346,2854839792045954074922703708873050319756689558),(348,1040457420286369904),(352,14831755284),(353,74357129229051205103542439),(355,855785096552431766),(359,1148540514956067020),(369,563003284097843253),(370,7932955736241568268438),(371,2324532976258006761516),(374,810733700538171414),(378,1130522268155822230),(379,22542136016913),(382,382828510462582801),(383,572025876515348512),(388,1148557009375502556),(391,68010268680581851062206621),(394,127005875298344),(395,3691249672),(397,9408852893623251181725),(398,76775202017500578028781621),(400,74355948493304303358320648),(401,139100905914525),(412,9445872508950931841197),(413,1135012671898681500),(416,9002984003701568995476),(418,217707664891948),(419,571992889958408224),(420,8301958157414907936913),(422,1135032458208485417),(426,69826908004411),(427,8523620407),(430,140200686117036),(437,5152341179578412069757485218709652),(438,139650796011693),(451,5192925804921273132636621099106478),(454,68010194889103056108527801),(455,58337681405931764137042065),(471,100065692762245),(482,76473634987712128990503090),(491,30575955898485086596765260352987127895),(493,4949403174621756460968115289596008),(494,68726725247036),(495,8560329705974398378119),(499,74356280566225577106915463),(500,900812294114770964),(502,106115355779241),(503,544758907139085357161963921540),(520,116561655931021),(526,9408884439714182652111),(528,76473007717344430653874309),(533,16040190086),(537,9003002018649833898131),(539,5071206587893929989214439466221718),(540,5132046386948807711423298992128176),(541,77380144857966262831538351),(546,1148557008301646014),(558,626471413208899039531325980860),(564,76473081517829874637004981),(567,15033409621),(568,50583239565332),(569,8523251547150365376678),(570,6174711828),(573,591805464962424588981524570308),(576,125359158239381),(579,990910679573102740),(583,1139534415481462938),(587,68009752068149049088393352),(589,9445881514501254799550),(593,1148550411634647175),(598,999917878962077846),(601,1013428127551529110),(612,1148557008704381135),(639,139103053660317),(644,972894631259168916),(645,508960090045882400),(647,1013428127954018461),(658,138554573168781),(665,968374535534575763),(666,999917878962077875),(678,33852062992223840661471248),(679,14362787894),(680,9335065929974743187604),(681,572025878662881333),(686,1062977070777794724),(689,1040449725718405270),(693,9408979023553701355727),(695,9445818456958974992544),(702,633898145016045481903657509043),(704,8523849778),(707,126459138875433),(710,3800484171886811750438),(714,1139543212245393585),(715,75566866777478066511241399),(717,9335137994716411764893),(720,454903698095939622),(723,62127306252305),(737,5192928284428424143503154749046957),(738,4990067045656777596600438381658295),(741,8449437548707872800916),(743,4132561619849797025836),(744,1139514613868953628),(756,348490022376541597985392625091791163818144),(762,4132570628148563394604),(763,76473561164703735578198173),(766,74357830281905344559308966),(769,77380144830928721678827695),(773,76775645059170552631640265),(778,631425893486010170043717460149),(779,53330676514864),(780,98967322140813),(781,959366236768223379),(783,123709689569481),(784,3726535066004918345748),(788,574473396463276075697048035348),(799,131956832010345),(800,9002880402215824334996),(801,9408979020801432281245),(803,74355727132368819156926515),(822,8449581680389965119635),(828,8389402709),(831,486445941139087401),(840,77380661434359821083853020),(846,572025878461734974),(847,8523276341),(848,9408947486809692741782),(849,69825498677277),(850,42374132388109497791028127430919815206),(859,563013731270271035),(860,69825297129531),(869,3557007382),(870,121510330744989),(875,140202699579596),(876,77380661366794279854874822),(882,1153060608667254972),(884,794711),(886,1148538315999994054),(887,572025880072536158),(888,11208024165),(890,572022030170726447),(892,1157563659545428159),(903,1153061708313116862),(904,563003285440167968),(916,563017029805056045),(918,73752924623204367514050724),(921,626466576952128180762808254664),(922,73752777004220180550230217),(923,633901169285962898889598427296),(924,7932928714643804070023),(925,35736074240020),(926,968391031363379333),(927,103912372183072),(929,3252517),(930,468396903785332753),(931,1139543212379906212),(933,3252519),(935,213858904293420),(936,8523358268),(937,217707194990636),(938,10133970964),(939,696373),(940,1148557009375502524),(941,13422698593),(942,9408979020803646873781),(943,9076770979995400183955),(944,53332622876701),(945,69825498619933),(946,9408979022454189686972),(947,508963939007668265),(948,9408924967160811806901),(949,572019281996062758),(950,6509740052),(951,609136020865056176127402901638),(952,77078282130749907755303060),(953,9408924972111030313161),(954,10804977684),(955,57181383073833),(957,140202833862860),(958,1134992872366907445),(959,125357748199465),(962,4990042282019698233650276585357446),(967,1035942826683719814),(975,77379554463064067738771616),(988,347126234128313064970096551326890583015558),(995,130300651741276),(1000,4990042282019735149658621567631559),(1001,8523251547150365376647),(1003,7969952814321537122326),(1005,8117540287063797563573),(1006,67707963033333395198836788),(1007,76169447754543311553478708),(1009,1031442526463664276),(1018,626452672681483754541674840092),(1048,77078245471472032650027189),(1065,131956832239721),(1074,1148557009375518910),(1075,9335178535360133824573),(1076,1080990366620786742),(1077,46732935602208),(1078,9076653869361651949718),(1079,6936804533563372576901),(1080,9076874545743393079471),(1081,1071983720276877513),(1082,70124486754715918436475046),(1083,604184865318429938479321612437),(1084,68725651243059),(1085,46733271162933),(1086,9408812373322977894598),(1087,563013731605979156),(1088,65289853477490068022427795),(1089,1153061708313116883),(1090,8892362091552025682056),(1091,563000534983155732),(1093,9408924951217289207968),(1094,9445881522748330311893),(1095,9408839395470833500310),(1096,572025879938170940),(1097,9408924951217222000800),(1098,712759),(1099,7969952822025367494789),(1100,70124486732196270763475077),(1101,1035932930072174726),(1102,9408979022452780179644),(1103,9076653871010986516646),(1104,626470504595802700874704461969),(1106,8523368657784919367830),(1107,53332018438164),(1108,633901772789241148365995319316),(1109,696340),(1110,9445881522748867313852),(1111,9335043411426850447508),(1112,68725651185693),(1113,9408852905719019782279),(1114,9408979022453115945148),(1115,9334908288592877338778),(1116,1035953273654026336),(1117,69827377872958),(1118,74357239927539943622721671),(1119,8117540287063462060180),(1120,9408979023553701093565),(1121,105015239254048),(1122,117110136283270),(1123,40878710350326971185439954536978858139),(1124,5091488994475082526054840580472988),(1125,77380144799410671918325920),(1126,1139511872942481555),(1127,9002970478057333629075),(1128,968384434159108228),(1129,9076626847213796114495),(1130,8523620432),(1131,41709477842739876053441254036644208796),(1132,9408695262688423854230),(1133,609140252142291278483858571411),(1134,8892344074404938391697),(1135,9335025395928627650708),(1136,114905475432480),(1137,6913040422),(1138,954875284611965093),(1139,9445872508950931939516),(1140,9445872508949925167261),(1141,65289669037080275546341511),(1142,7969952819276588228755),(1143,8523364145387386855556),(1144,9334881264245931221140),(1145,1148524020133961863),(1146,140200551833772),(1147,9445872508950931800237),(1148,9335137996365679403184),(1149,1139534415213011092),(1150,77380587593335931865440464),(1151,950360688727212182),(1152,1139543210634780829),(1153,77380587521269540660576461),(1154,9445881518899099844731),(1155,1148557008569901247),(1156,9445872513899069612189),(1157,1144045712428294318),(1158,77380144857964063808397509),(1159,69822882502625414171771012),(1160,73752518749803148616515732),(1161,1085494519158989007),(1162,9224371956933029240979),(1163,9445818439364641202336),(1164,9408924968811891458255),(1165,7932928714643804045462),(1166,72845197092194933510815880),(1167,8449622216635707965641),(1168,454896551270359060),(1169,74357940935342691024519315),(1170,7969952819276588228756),(1171,8523368657785120546951),(1172,995399429887311988),(1173,4706086069875033720009534223843460),(1174,8560320698775009566884),(1175,74357940935341589365407891),(1176,69823350833184),(1177,69825498456112),(1178,9445881522749001547998),(1180,139100905971886),(1181,9002970490152766119957),(1182,8117540287063797440645),(1183,69826572517479),(1184,76473561146694288360972489),(1185,532369229695794860247216554038),(1186,531458844581601318),(1188,9408924972109419585729),(1189,633902378470248625024578281678),(1190,563012082606768179),(1191,74356059178275094559817878),(1192,9334881264245931221125),(1193,69827377856604),(1195,53332018634781),(1196,55530236583977),(1197,8892344059559383851165),(1198,77078097884011944035754167),(1199,9445818464106941382829),(1200,633901471333153050184327495884),(1201,140204578291884),(1202,508946893288841254),(1203,8191327264457340747784),(1204,98966516178965),(1205,633901773785923822537653264552),(1206,1067421839351775324),(1207,563003285440045109),(1208,9445602263833815408807),(1209,1076479072627450006),(1210,633901471333153050184327233708),(1211,6778593321),(1212,74357940935341591244529842),(1213,14228029532),(1214,633901773084911518939671339176),(1215,10133700628),(1216,9002857885867559002276),(1217,77380661434362020106969276),(1218,7584096329),(1219,563017030878896181),(1220,6493907013966452817953),(1221,106115557138606),(1222,103915996954781),(1223,7084401004151520624668),(1224,8523409190731657134287),(1225,9371846778641910595604),(1226,900805693085909013),(1227,1080949679992774677),(1228,9002839869819446468756),(1229,92368641007625),(1230,8302016736099256836246),(1231,4726373431238916359465472586301590),(1232,972894630655205523),(1233,572025876313808919),(1234,436900846605959197),(1235,77380661294714143680905388),(1236,9445881518350417797303),(1237,9224241334949502181530),(1238,9999482902),(1239,126457260343401),(1240,9445881522749001547966),(1241,9194176534),(1242,8560320698775009263749),(1243,8560329707622524969126),(1244,8449599696438547423365),(1245,4949452701291341560523349159223346),(1246,75566940623001156706558099),(1247,56631627259945),(1248,68723033800733),(1249,9076897086833086128283),(1250,4362240008),(1251,17047404670),(1252,68723839205405),(1253,572024230804963393),(1255,68725181423645),(1256,9445818464106941358256),(1257,468414496642506790),(1258,1040471),(1259,77378373754333815486283921),(1260,819740899793092629),(1261,954848893044170884),(1262,77380661164111953577377937),(1263,55),(1264,72846230253995843654844549),(1265,62129386889233),(1266,139650863194285),(1267,14362534021),(1268,77077544414117043620905126),(1269,348491517940618170734860895817538190180496),(1270,9298023809294114586780),(1271,40135395975204),(1272,9076811514592278274246),(1273,9408979023553500029150),(1274,972895730301067411),(1275,9408965501208202059959),(1276,9076811514592278274198),(1277,73752555643291296035217556),(1278,106115557081245),(1279,75566940623003356736667826),(1280,73752887558569537844977832),(1281,77379554359465331444269213),(1282,9076694401758298259591),(1283,1076486768202145926),(1284,42540407589477549259031706479166587036),(1286,1153060606586691772),(1287,752170964343390311),(1288,990910679572979859),(1289,77380144830940816575373488),(1290,77077913376038260135559344),(1291,77380144830927622167199917),(1292,77380144799408473029337248),(1293,77379554476576516559077533),(1294,77380144817418472820965545),(1295,995412079304810661),(1296,9408812373322977894601),(1297,508963937396793361),(1298,1135030266232430748),(1299,75566940623003906559590578),(1300,77380144655277889710121120),(1301,8523251547150365376687),(1302,131399559217255),(1303,69827377725500),(1304,68009641239055373968752773),(1305,77378373745326616365760657),(1306,69827377741886),(1307,9408708773487305965734),(1308,77077913371533560258347208),(1309,846777897163235461),(1310,4706053881015717925517961905356932),(1311,68725181227028),(1312,126457259827241),(1313,819750800968704151),(1314,105014636109975),(1316,9445872508950931792053),(1317,9076843046387410083975),(1318,572025879736934494),(1319,77380661366797577248817318),(1320,77380144857962415681773744),(1321,1067447680156934276),(1322,9408852906269715513494),(1323,1139534415615705294),(1324,139103322218702),(1325,131956697530473),(1326,8523224525002509566087),(1327,869299744128032949),(1328,77380144799411771899814089),(1329,8449437547608159715461),(1330,9076770979996407218326),(1331,77380661434328480975610037),(1332,9076626847213997645974),(1333,76473819184913246393303190),(1334,8523251547150365401238),(1335,70126220906302428157116551),(1336,9408852906269715611798),(1337,77380144830929270763659440),(1338,1080943079768596521),(1340,9408979020804653899959),(1341,77380587593332631518183569),(1342,1148524020133961878),(1343,1148550411634352305),(1344,8892344070555641061533),(1345,66498779337646440900370566),(1346,72846304040972138493051015),(1347,1148538315932745878),(1348,131956697792617),(1350,139101174472878),(1351,1135011022027219100),(1352,9445881518900173586611),(1353,98966516703367),(1354,8855301925678172479529),(1355,77380661402831873436532908),(1356,9298194926832661831741),(1357,9298059818841827450941),(1358,9408852905719624155286),(1359,131954817966121),(1360,9261364533069014925476),(1361,40546078795684046724134862921820987524),(1362,4612194980714644938793),(1363,77379554490082916723589277),(1364,68725987065885),(1366,9445746381770603176093),(1367,9445881522747256512685),(1368,5192925804921273141655915116216513),(1369,77380144799411770892746909),(1370,1139534415213011140),(1371,9408668240540568223894),(1372,69823350931488),(1373,571992890360987677),(1374,9445818460806795624557),(1375,77380661380311127124476073),(1376,633902378470275642222282490038),(1377,35738154803217),(1378,1026930678417924150),(1379,1026937276695650388),(1380,77378373754329416970010781),(1381,7932969249239809179798),(1382,4990076945549871644891738849583251),(1383,16913301621),(1384,77380144799411771899838671),(1385,999917878961578119),(1386,348491185633614272747359012979740235178194),(1387,1040455223679312073),(1388,9003096602489420095684),(1389,508963935249268753),(1390,454896551404675113),(1391,77380661434346623454322867),(1392,123709689569425),(1393,73753367367593330296398030),(1394,4362256392),(1395,123709890928846),(1396,9002857885867424759941),(1397,47833655287849),(1398,6778749013),(1399,7896107245602079424593),(1400,8523409190181297291465),(1401,98414210039863),(1402,75566055071195379098886291),(1403,348491518001465399547180975160783424356508),(1404,9408924967160811806892),(1405,69825498677280),(1406,77380144655278989489971345),(1407,3691249684),(1408,495453140528062505),(1409,99516339626118),(1410,9408965510005369061569),(1411,77380661294731738014687439),(1412,508942496047636512),(1413,63777849122845),(1414,999917878961954963),(1415,1139528917520589001),(1416,77380587593332633129058480),(1417,5192923329947888899567644306800796),(1418,72846082666534654589804701),(1420,1148557008100139191),(1421,9002880406064719110308),(1422,1080994217999442092),(1423,69827377766462),(1424,7382827111),(1425,9002857884217955745829),(1426,134702322122836),(1427,77380661434350473288736961),(1428,609121814252442988052010475540),(1429,77078356178959722744570049),(1430,9076798002144061571207),(1431,8389304349),(1432,9076667383459068944534),(1433,9408965508355497582782),(1434,7932996253789706584092),(1435,138553766846568),(1436,572024230804594735),(1437,9408979022453853921468),(1438,105011279749170),(1439,5192893616968061177324143782051902),(1440,968374535333134468),(1441,1080994217999245484),(1442,981902380739747991),(1443,1040453574143418569),(1444,17047535735),(1445,118209782145156),(1446,981902929958609095),(1447,954848888547090453),(1448,9002880406064719110292),(1449,9076798001594171465878),(1450,9408979020804720935127),(1451,563003286044188704),(1452,9408979020803647135934),(1453,77380661434357069687218333),(1454,8892375605650314944687),(1455,9445800424966601416864),(1456,623980117149088090800767025180),(1457,1139516820879220884),(1458,77380661380308928101482672),(1459,9445881522748330090677),(1460,1139516820879220900),(1461,5838733332),(1462,1035913683047981077),(1463,1157494381789184064),(1464,1148550411634647238),(1465,2072821),(1466,1031427681043259561),(1467,62126769537041),(1468,9408924972110560370878),(1469,7932969250889076744342),(1470,9408668240540165546134),(1471,53332622778385),(1472,9003002018100078477460),(1473,9408965508355497320620),(1474,103908211408928),(1475,8117535783463566090397),(1476,66498890031625530464845957),(1477,436900846606229533),(1478,108312969494662),(1479,40134926139412),(1480,68723839295520),(1481,57181114802193),(1482,14832099425),(1483,604183654732200676539210301572),(1485,6174711861),(1486,1148550411634647206),(1487,3691151377),(1488,828762947890700311),(1489,1476534280),(1490,1148557009375109293),(1491,77378373745326616365891759),(1492,515045322516465967765447049350),(1493,609136019573626447386241253544),(1494,9408947493957323702462),(1495,7969961829224622252167),(1496,65289853509026811628535944),(1497,9408979014206107541697),(1498,77078356133924276428005582),(1499,72846340893922941463986312),(1500,1148557009375387855),(1501,9408947495606255362220),(1502,959372835784401053),(1503,77380661380308376600780976),(1504,77077323003650213278130359),(1505,72846304000439192561197192),(1506,604183655912936430039030988932),(1507,752163265077182505),(1508,4888645092304779248445423617441966),(1509,9408924967162288283820),(1510,57181517307945),(1511,132504104681649),(1512,1035950524204638342),(1513,9261364504478491115668),(1514,1148557008704118973),(1515,9297978721614351212598),(1516,68726255525973),(1517,41543324325933788479261859339272626310),(1518,70125667467949770584162437),(1519,562985690770808864),(1520,8523358256),(1521,1139534415213011077),(1522,4362584112),(1523,8560262142083443769477),(1524,1040435979809628329),(1525,8523368657784918950023),(1526,12818325552),(1527,633902378359595187678180262094),(1529,65289669010057028514799751),(1530,1076425189107752998),(1531,1144052860663341242),(1532,8191327264457543311495),(1533,968375087236694163),(1534,46732801212424),(1535,1148557009375371469),(1536,76473782561672966145056988),(1537,963856087936311317),(1538,74355690162291986120744989),(1539,468414496642506788),(1540,132506789158952),(1541,9335137974922451017888),(1542,1067478469435760772),(1543,68727060889701),(1544,609136927743874817037295599753),(1545,69218862422775455957721223),(1546,8892402629996791210129),(1547,574474000815771167788012716168),(1548,69827377766429),(1549,131404995559591),(1550,117108525670534),(1551,508960090515644448),(1552,4990042280206309504225034221305990),(1553,77380661164111953577476256),(1554,69827377856572),(1555,69827377504309),(1558,9003096605238333579428),(1559,69826572197929),(1560,68010268698602296885616785),(1561,633902378211994207992644591822),(1562,9999933472),(1563,8449599695888791535749),(1564,68010268698602297355378833),(1565,609138438938087863865838977175),(1566,9002880407713986551985),(1567,1035925232349929606),(1568,569509848836932696514374058118),(1569,9445872506202488479932),(1570,77380144848956865694474416),(1571,8449437547608159789189),(1572,7969898772232432918537),(1573,77078356160951921304895701),(1574,77380144799411771564171424),(1575,87),(1576,53330676531248),(1577,4612235521360380043309),(1578,1013431426824650909),(1579,9003002018649834406021),(1580,16912228437),(1581,123709890871453),(1582,29139205857302),(1583,53329870954518),(1584,1144046262788145343),(1585,73752592536779443454517382),(1586,8523364153085176357047),(1587,9445881516150320775343),(1588,72846304040972138493558980),(1589,9335137996365948010660),(1590,9335137994716411928752),(1591,77380661420849020725223623),(1592,53332488675357),(1593,9335137999112780685444),(1594,77380144799411771899830473),(1596,106115691372716),(1597,74356059178275094828253334),(1598,8117540287063193264261),(1599,77078355872688551347273756),(1600,10469416981),(1601,9408695262138332397718),(1602,9334903781686459678748),(1603,9335079443514820132892),(1604,1157564208629153856),(1605,8389533797),(1606,77078356079876674463203382),(1607,1736757),(1608,74357830277398995616235721),(1609,9408884439714182586569),(1610,14362869824),(1611,9445881521099398504670),(1612,14832795764),(1613,1157564200911634496),(1614,1157565308946088000),(1615,8781695141208057897161),(1616,9445881516150522241214),(1617,1085491219885859020),(1618,9445881521099398504638),(1619,77077802650515278864507046),(1620,77077323008161509486805126),(1621,8449581680390569533588),(1622,598057),(1623,963856087936049173),(1624,6778429481),(1626,15301255209),(1627,9003096605238333579460),(1628,8892344059559316725920),(1629,954826899187212317),(1630,68725986992148),(1631,9445872513898264404125),(1632,132506252427473),(1633,563009332753956893),(1634,1157565304919687264),(1635,628947897750361596845895303334),(1636,1148524020670898357),(1637,9408924975409565016255),(1638,8523251547150365376681),(1639,1085493417432424617),(1640,9445881516150320717996),(1642,633902378470293668717298966711),(1643,5838708756),(1644,4612208486565724725284),(1645,77380144848953015792959657),(1646,123160269340877),(1647,1237079),(1648,1139541013222342862),(1649,9445872513898734067886),(1650,9408965510005369086174),(1651,77380144857960215047700649),(1652,83023128215684),(1653,348489191385925354324619846342153684394153),(1656,76473560930496214459596964),(1657,292763115857379348),(1659,1157557610485874752),(1660,74357756274223527499186326),(1661,1144000075715485717),(1663,1008892084881104917),(1664,68010047270111171421732997),(1665,628947897897719350262158770324),(1666,4706088545150464936051577227116678),(1667,9335178533710396661980),(1668,70126220964835477874401430),(1673,40136536670225),(1674,633902378027517761154866208951),(1675,1085493418036633764),(1676,8264843975289668870229),(1677,1112516666678870180),(1678,74356280539203979342659716),(1681,9408979022453115568285),(1682,1085491219885859022),(1686,9445881522749001294014),(1688,53329065574417),(1689,8818399452329718177942),(1690,9445818460256972906672),(1691,8560320698774204096645),(1693,77380587593330981982445756),(1694,8560262142083443753095),(1695,22541934690321),(1697,810733704968315012),(1698,1080949679992791060),(1700,77380587606848379209392302),(1701,9039904516195933970589),(1702,1008892084880941089),(1703,626473529050466816413817823404),(1707,7084410015749225414812),(1708,9408884439714383716527),(1709,69827377872990),(1711,77380587606848379209236637),(1712,9408979023553701388513),(1713,1130507972356915350),(1714,564567459035597412695129890952),(1715,954878033323925636),(1716,126459139391593),(1717,9408979020804250853557),(1718,1026906483994714140),(1719,126459139653737),(1720,77379554490089514330595529),(1721,139103053717710),(1722,1139529467276009619),(1723,9445881522746383933623),(1724,9408979022453518598337),(1726,70126147164368727669645445),(1727,131406270963909),(1729,68914527588630798256119836),(1732,59380406329385),(1733,1040457422299799716),(1734,4949452702198146668784348896051332),(1736,1026935627428962436),(1737,62128917299273),(1739,959353042293014660),(1740,76473450434700800018325649),(1741,1031444175731146949),(1742,10804707336),(1745,1139531116745236676),(1746,47832312840221),(1747,77380144655278989490167977),(1749,77380144848951916751347888),(1750,5192923329041194539364670300881056),(1751,77380661420846272550281435),(1752,114905945022472),(1754,5838708744),(1755,1376329),(1757,9408695262688422813719),(1758,117112150016204),(1760,9335137974922383892649),(1762,1026930679089012800),(1763,1080990364875956252),(1765,35738289086493),(1766,132505782591689),(1767,131949919010919),(1768,328798509677649940),(1769,40134926114836),(1770,73753182891143744342892677),(1771,12886392896),(1772,1080995317645107374),(1774,77379554490089513994657937),(1776,8449568153646822473861),(1777,563017030140862524),(1778,9076811516241478590662),(1781,609138438975003871658447847592),(1785,214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716612 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c137825107d1 0x27b415340f78152 0x129429c816701ee 0x1cac233849d000e) (w 0x102405288f50cd6 0x155c29285e30826 0x1a2c13e85450d5e 0x2842d585af0b5a)) (q (w 0xae42348061078e 0xeac2b040a5810e 0x1fe207bc68b030e 0x4dc1bb87bb195a) (w 0xa6c105853f0466 0x40c15985330982 0x2fec47a83430576 0x15842088d67081a))) (q (q (w 0x1b1c47a87050306 0x119c33582f30df2 0x1abc05280f7000e 0x16b4345827d0a8a) (w 0xf1c05085730b5e 0xae4234806107fe 0x19c1054061810e 0x34744c581830bc6)) (q (w 0xd7c63c8c3d17f6 0x184345827d05a6 0x2842b986af010e 0x19e042856080c3) (w 0x61c5318ae90032 0x15143578bfb1a3a 0x15cc2d5868b04fa 0x265459440878142)))) (q (q (q (w 0x2961ea87f90f4e 0xcf4090815d07b5 0xaec25784c113ca 0x10c43e240f785a6) (w 0x266c01e83d502ba 0x1efc58487f8820f 0x8c408383d88463 0x8c2083c121026e)) (q (w 0x23c12880ef1336 0x7ec03e80a5085e 0x334083833d03ca 0x133417d80f705a2) (w 0xa9c36084d3098e 0x104400780190cd6 0x100c2b0897908ca 0x9f42a286af030e))) (q (q (w 0x16bc2d685850d16 0xf0c1e380a10ae6 0x18404382d30572 0x8642b040a588d2) (w 0x1c1d88467118e 0x9f42a286af014a 0xf1c05085ad0d16 0x2962348061010e)) (q (w 0x20a43fc8a9b0da5 0x19ac35986731b6e 0x9f423380b501ef 0x2ec23280f6820f) (w 0xa9c08380070806 0x2942e38557010a 0x1abc030808705a6 0x16b4345827d0a8a))))) (q (q (q (q (w 0xf1c05085ab0b5e 0x18640684690786 0xb4c50280dd0599 0x1eaa043c27d0d5e) (w 0x1b1c4788c4f0232 0x9f44cc8c7911ea 0x6446440a585e6 0x1c0c380bb15d2)) (q (w 0x19ac0528097010e 0xf240668401168a 0x15142398a05059a 0x15cc2d6868b04fa) (w 0x29603086af0142 0x1ff440f8dd10f55 0x313c6018c4f0f86 0x41e01780dc81ef))) (q (q (w 0x1a2c14c833500cd 0x1f0c603881e80cf 0x1ff41228119989e 0x16b42c28c4f0f86) (w 0x19c46b41218b5e 0xec40908169054e 0x19ac0838003012e 0xf241fe8401168a)) (q (w 0x1a2c13e8545005e 0x1abc05085ab0b5a 0x203405282d300c2 0x86601e89c4820f) (w 0x1f0c3fe8231903e 0x29416980a9189e 0x16b42d78061101a 0x32b440f426f8142)))) (q (q (q (w 0x30bc422428d8f86 0x23d462787c30ffa 0x3dc13782a70662 0x1842d785ad0d16) (w 0xb4440680a505a6 0x1abc0508573020e 0x5a4090410784fa 0x203405282d3020e)) (q (w 0x2102052c0610142 0x16ac03080a5189e 0x2bac3e540618142 0x16b42d588270b5e) (w 0x297c23940a58142 0x9f41698087119e 0x21040528804810f 0x16ac2b98061010e))) (q (q (w 0x1ef2052c68b0142 0x29405085af048a 0x12640968492814b 0x337c168834306ee) (w 0x2842b9827d0d2e 0x16b414680a50d5e 0x21c3fb80a10b5e 0x18405085730d16)) (q (w 0x131c2098402810f 0x2963458c371baa 0xe9c24684fb0205 0x236c46384d3020f) (w 0x29400380d70c36 0xf0c22f88c50cd6 0x1abc0308087078e 0x186345827d0a8a)))))) (q (q (q (q (q (w 0x21e269845f020d 0x17845b184fd08b9 0x6643638103066e 0x21c20184290a3a) (w 0x27d425a84d3096e 0x16ac06b861b11b6 0x117c33580610142 0x1a2c357854504fa)) (q (w 0x1b6c2098084810f 0x30dc0c38dd5054e 0x1c0463040858d16 0x12d42c182e50852) (w 0x29635780d9035e 0x21a042c0c10109 0x29404280070172 0x1514357845f0cd6))) (q (q (w 0x2842d5868b04fa 0xccc153408580c2 0x33e2043c68b0306 0x1abc0f58199035a) (w 0x662052c06104fa 0xc644c5810790e2 0x1abc1698b511332 0x486030868b04fa)) (q (w 0x4b634581830e59 0x2c6a0ccc8f518c1 0x1a2c63c898b0306 0x2160428df284df) (w 0xb4c3e9887104dd 0x1abc0d7858304fa 0x9ba146c0610a8a 0xb4c3578a6d14d2)))) (q (q (q (w 0x262c19281068533 0x25c0038ae90632 0xb4c090828d0532 0x184345827d0d5e) (w 0x4860548218820f 0x16b441385af0f96 0x41c05085ab100a 0xa3606c8a5c8433)) (q (w 0x9f410c8a63000e 0x5045c282a68433 0x22ec43088f50306 0x160c17285ef0686) (w 0x1a2c13e85450d5e 0x2104083880500c2 0xa6605085ab189e 0x1ecc3a784df0d6d))) (q (q (w 0xa9c0b9898d0e82 0x274c0b481ef046a 0xa2c0c981ad038a 0xa620b9c03d04fa) (w 0x15240b983210576 0x19cc345827d0d5e 0x20d408388050b0a 0x16bc3e5803d010a)) (q (w 0x2842d685ab104e 0x5cc05489c482e7 0x210442f8219007a 0x1f2c0838805189e) (w 0x16ac2d688270b5e 0x37443d941738142 0x13020e2c0a9016a 0x14cc4e186c70a2e))))) (q (q (q (q (w 0x19ac25a84cd038a 0x5cc06b846713ea 0x209c4028c4f1082 0x9f42a286af0f96) (w 0x16bc2d585ad0d16 0x41c04280610142 0x134c54e86c682e7 0x14cc33584c11386)) (q (w 0x26320e2c46713ea 0xa9c2c182d1045a 0x27240b481930f56 0x714421811912ca) (w 0x914627827d0d5e 0x86601e8ae48233 0x151408c8235819a 0x16bc2d685850d16))) (q (q (w 0x5cc04280610142 0xd0c5e382e48233 0x9f415382fb06e6 0xb4214cc2450d16) (w 0x64c01985830332 0x7240e18007006a 0x1abc0b481870306 0x16ac2c2827d0a8a)) (q (w 0x292019c0610142 0x3dc0ccc31f0662 0x8d401982a70532 0x16b4345827d0232) (w 0x91405085af020e 0x66415340f782e6 0x1a2c13e80330233 0xa9c17d8b088067)))) (q (q (q (w 0x36400381870282 0x9f44e487a70066 0x16b440f82450d16 0x712019c0a1189e) (w 0x207c414803301ae 0x9f42a286af01ee 0x21403085ad0d16 0xce0508c4f02e6)) (q (w 0x9f44cc8ab706d5 0x16bc01987bc81ef 0x86440e40338142 0x16bc04287c10b5a) (w 0x4620e1c0cd0142 0x272460387a902d2 0x207441b82450386 0x1a2c13e80330f82))) (q (q (w 0x5cc04285ad0b0a 0xb42019c0a10b5e 0x2ec00381af17da 0x20a44e487a7016a) (w 0x91413e86af0242 0x46445587c08233 0x16bc0b980850b5a 0x1d5401980a90142)) (q (w 0x22a019c0330152 0x8941178067001e 0x263c02d8a310b06 0xa9c3d187ff057a) (w 0x1e2409b814314c6 0x3f407780a9015a 0x1c01e818701da 0x1abc06680d701b2))))))) (q (q (q (q (q (q (w 0x16ac345827d0a8a 0x1fe42d787bb00c2 0x1fec62787fd0b5a 0x19e08380a1010a) (w 0x60c05282df033d 0x16142b282ab02d2 0x2cbc3d141198142 0x2143fd81990243)) (q (w 0x4641534199820e 0x66401e868b04fa 0x16bc3dd85ad0ff2 0x201c0b980670142) (w 0x2a9a08cc033020e 0x100c3d187ff089e 0x1bf438381390286 0x22ec4048a870c0a))) (q (q (w 0x160c16885ef0686 0x66609b827d0d5e 0x6bc58181390f45 0x4640548b8f0332) (w 0x1842a28a230f12 0x1fe440385af0f76 0x161462787fd0b5a 0xcc03381070142)) (q (w 0xaf4678403382e6 0x22dc0f54067835a 0xaec08085610bc2 0xa9c1508b030032) (w 0x19c2c186091272 0x36400381870842 0x9f42a286af078a 0x6601980610d16)))) (q (q (q (w 0x9144f783351645 0x2b4420881f0f56 0x20b2033c0a9189e 0x19c08cc81d15d6) (w 0x5ce345827d0eaa 0x5cc0cccc4f0f85 0x16b400c8173992a 0x21405085af0b56)) (q (w 0x5ca00cc033020e 0x16ac2d6801901ae 0x41c04280a10b5e 0x19c11840198066) (w 0x325413e8119189e 0x283409640678332 0x145405284030666 0x12d426086bf0a5e))) (q (q (w 0xf1423389f50cd6 0x214083801900ce 0x16b42d585af00c2 0x9f434580330142) (w 0xb42052c6af0a8a 0x1c0d7858318c2 0x6403383c50842 0x16bc0308085020e)) (q (w 0xcc05085ad0b56 0x1abc2a2827d0d16 0x1dc2564119814a 0x6403381190a2a) (w 0x16ac04281070066 0x16bc030868b0b5a 0x29d454a412d8142 0x61c58182a682e7))))) (q (q (q (q (w 0x24e467180070a02 0x25cc2c181ad035e 0x4b439784c105ea 0x19c1e2811907fa) (w 0x18404281070032 0x2842d685ab0b5e 0x151413e868b0066 0xb4208cc0a50d5e)) (q (w 0x1c0d785830e0e 0x19c1e2851d0842 0x18404281070032 0x2842d685ab0b5e) (w 0x151413e868b0066 0x4b608c80a50d5e 0x23d421080c5010d 0x111426487171212))) (q (q (w 0x1aec09684ad0982 0x19c1e280a50232 0x21408380330032 0x16b42d585af00c2) (w 0x1abc13e868b0142 0x186420c40198a8a 0x12142748a928067 0x1ca030c4610916)) (q (w 0x2ac0a5406782c2 0x32dc50f874680e7 0x2a408d40858ba6 0x29622c8ddc8143) (w 0x289a062c15d01f1 0x1aa435040f98d12 0x1acc5168712820f 0x1a7410e86ee8233)))) (q (q (q (w 0x4b638c8d768237 0x4520ccc68d119d 0x1a0c4a0411586be 0x70e2768d70833f) (w 0x1cd20e2c4f71b31 0x1b0406441c9897a 0x86625d82a88193 0x284a10ec4651179)) (q (w 0x1474583422f8b6e 0x8d61af826e8463 0x3522137c7231a75 0x19f42a542998e46) (w 0xaa6355895c8537 0x353a159c22114e5 0x16dc30a42b98cae 0xbce3908dac85bf))) (q (q (w 0x171217ac67b19b1 0xe45d1431f8d5e 0xcd657b833a8643 0x22fa19dc7b90799) (w 0x88c03e433d816e 0x216a046c095011a 0x2152111c8290b22 0x336a1b5c85b0b12)) (q (w 0x21d21b9c4df0f8e 0x2fa41ad8c7907da 0x114c50a43c9834e 0x1f942c887ee879b) (w 0x217c2c7885a87ab 0x31e416b8ccc87b7 0x9a416b81d887d3 0x17540198d1687db)))))) (q (q (q (q (q (w 0x10461ce8ad88067 0x18dc2bd821f1bd5 0x1c6c3608dae8843 0x10d62728b148863) (w 0x2b0a234c8f5113d 0x24344b0446b8616 0x123653f8a1488f3 0x197c4b1821f0af5)) (q (w 0x33044af44938d4e 0x1c6c2c285f90862 0x226c15f870c892b 0x144c0ed81e1036a) (w 0x4201800f0d82 0x18f4221844d0762 0x97c2eb8ccf02f2 0x79424a89af1ade))) (q (q (w 0x215a15fc71b0b0a 0x125642e87cf137e 0x79c0f4860d1705 0x1406b87848933) (w 0x31e4164449d8d62 0x19ec0dd44a585a6 0x16b41d2855e8377 0x1aa428b8b2c874b)) (q (w 0x131e3908c42898b 0x108205bc0b70865 0x15e40c3817d1ace 0x32dc61685450d5a) (w 0x1fba210c68b0b56 0x313c41f44338d62 0x54e05781528997 0x6ca268c2310a81)))) (q (q (q (w 0x12a450282cd133e 0x137e3e880e889a7 0x5b2292c60712c5 0x134a297c3f1081a) (w 0x134e2588c7b03ca 0x2d322abc4f118f9 0x138448f430f861e 0x12c44c457188c2)) (q (w 0x15e60bf81e08ae7 0x9c22e2ca8f12e1 0xe4c0fd89eb0e6e 0x2d920fdc361072e) (w 0x187c5f342718e3a 0x18263278bd28727 0xfe2307c27d1235 0xcb42e146158776))) (q (q (w 0x170e0d38c16865b 0x17b230cc23d17bd 0x10aa20bc209082e 0x186e0488095003e) (w 0x2eaa312c71b14c1 0x99412c465790e2 0x996327870884b3 0x2f7226fc65309bd)) (q (w 0x34496467d8096 0x314a34ec665033a 0x1a2461646778cee 0x1ade6b187128d43) (w 0x165a362c71f0191 0x1c4a368c1eb12c6 0x1cc22bbc4b50aee 0x2ee46b946db8d76))))) (q (q (q (q (w 0x64c35b46dd9896 0x1aac2b3856d0bde 0x15e602585788d6f 0x1c7c18d825503f5) (w 0x8261048a5283f7 0x95613485b304e1 0x30e2029c053193d 0x1004619431b89e2)) (q (w 0xae213802a8df3 0x1a1c2ca8a01179d 0x25f22cac2690652 0x1c8447e46fd852e) (w 0x1c3c11086388e03 0x100c28c85ff0886 0x174c03784e309e6 0x1f5228cc6bb1a0e))) (q (q (w 0x219441f47079316 0x114c2d8848c8e5b 0x1cbe2298cea891b 0xc5a39ac3290fa9) (w 0xc5e414803d0286 0x84e2a285ab0425 0x98619282610729 0x14a26dc4db106d)) (q (w 0x14e35683bd0976 0x7aa39bc7211205 0x1a24571474185de 0x1d3663283f68e93) (w 0x1f523a7cbeb000d 0x16541cc47558ee2 0x146c37c47718652 0x1a04057887e8ef3)))) (q (q (q (w 0xe54665863c8d03 0x6d23c1c26d08ae 0x24544684785844e 0x1db23dcc6c10a36) (w 0x146c09a47bb819e 0x13b445f41358d52 0xeee1dd83f08f7f 0xefc0788c490a55)) (q (w 0xd744b182f88f8f 0x137443c42f983d6 0x214a3e5c1bb0626 0xb4c2c28a5b0792) (w 0x1f4616987d48793 0x1f4e018802307e5 0x170e16b85b50b85 0x15e433e85730bd9))) (q (q (w 0xb5c13485bd188a 0x19f622987270012 0x253a3ecc51719a1 0x1ac45bd82c70b8a) (w 0xbac5d545c598f2 0x8da175ca8f067e 0x367465c42378afa 0x16c401a823705d6)) (q (w 0x12a42018be71a02 0x1ac422985150a22 0x33463c84bb0cfa 0x24393895b0b8a) (w 0x15f620985ec867f 0x16c432b827d05d5 0x241c48c450c72 0x2f9a43ac4530e4e)))))))) (q (q (q (q (q (q (q (w 0x18ea43cc5b1077a 0x21fe22980fb0c22 0x145410c8de50a09 0x242c1fe84010433) (w 0x145421645058c22 0x26b400e442d876e 0x27c406683e307d6 0x80c216840313f2)) (q (w 0x141431c85dd082e 0xd841af807910fe 0x4dc0b0838318f2 0x1ac40008a29046e) (w 0x21e4004895b0e4e 0xf8e25d867d08a6 0xdec10385050c71 0x1c9c0048c7906be))) (q (q (w 0x17a21bdc6b108a6 0x14122f4c2570712 0x2431c887503ca 0x1c9c1cb86b108a6) (w 0x15f419f8c7490eb 0xcfe0048727040e 0x1c9c1bd85e910e9 0x195a2f4c95b0d62)) (q (w 0x145c4fb870f0cc6 0x172a32bc6b106c2 0xbac0c389e10016 0x8dc2f48207067e) (w 0x195c4ad86b10012 0x12ec33e845310f2 0x16dc1f142378e4e 0xd7c1bd8bcf10fe)))) (q (q (q (w 0x256c32b823706b6 0x12ec43c867d0e4e 0x104c31c423788a6 0x27e42a186110806) (w 0xd7c1bf83810966 0x21e435887270576 0x19aa175c4530976 0x27e427082b70d1e)) (q (w 0x1e4216840308ca 0x79c5af8bf702c2 0x4004857d0826 0x1e616984bb0d62) (w 0x340215bc3131849 0x2b2c06684a91366 0x4dc20185dd03d6 0x31d41c685430a22))) (q (q (w 0xbac393862300f2 0x19f400081b3046e 0x12ec43c85b70a8e 0x57c50c407988a6) (w 0x1e431c85050c22 0x1ac4393800910fe 0x1e622984bb10f2 0x286c50c8c550a85)) (q (w 0x259a19fc72702be 0x311400e803507d6 0x104c20a818b00aa 0x12ec117839f0386) (w 0x317417687a880ab 0x13840c5c0cd0faa 0x14b402a840313f2 0xcfc33e86b10e4e))))) (q (q (q (q (w 0x15609b84530976 0x2152176cd690639 0x1e721bdc7cd0cfe 0xbb41bfc2b71b06) (w 0x356c2b3885c85db 0x141c5a486390bde 0x21e41178d6918ea 0xc721c6c4530976)) (q (w 0x35a41c685c706fe 0x114c25d8879045e 0x1e6c01b8072863b 0x100c18e87cd0f6a) (w 0x19f402a8c750a22 0xe540b081e50faa 0x114c25d833f151e 0x1c9c169800900f2))) (q (q (w 0x86202ac23705d6 0x1e61fe8401076e 0x135c20184ed12f5 0xe2c2a085430a22) (w 0xb4c3ea867500aa 0x12ec19f8079046e 0x2439386b108a6 0x1f544b48b4e80ab)) (q (w 0x70c0c58a708433 0x31342018661026e 0x15428b80c913ee 0x8dc169833f00f2) (w 0x1c9c00484bb0d62 0x1a5441f405588a6 0x98c50b418b8d2e 0x20b44e787aa846f)))) (q (q (q (w 0x362441e42eb989e 0xc762e38c4f0f86 0xbac27a80650066 0x20641cf845305ae) (w 0xce145800900aa 0x16f402585c31a09 0x1961cf83fd0002 0x2064019895b05d5)) (q (w 0x1e42019c00900aa 0x20b43e187ab05fa 0x4dc17ec161189e 0x1f541698cb912b6) (w 0x15422980650066 0x14844a483ce8067 0x12f40e184ed1712 0x1c9c1fe83ff0066))) (q (q (w 0xce02a800108a6 0xd840648ca10805 0x6f2064c72700cb 0x121c1e7800b0b62) (w 0x114c20184e11712 0xcfe1d184bd0002 0x31021bfc3b918d1 0x48a1c1c3830716)) (q (w 0x254c422412381a2 0x3043ea81231086 0x17b4101801d0152 0x29441f585c7082e) (w 0x279c1c1863b0c72 0x1504530816109ae 0x114c3938bd1084a 0x242ab80c90002)))))) (q (q (q (q (q (w 0xe8c19f837f0cfa 0x4fc3c0401d897a 0x48e0688db501de 0xc4c3ea82d31475) (w 0xd4091433f85f6 0x211419f889086ff 0x2b3c1bf88430f56 0xfcc2db84d70012)) (q (w 0x745f38b8901ca 0x114c25e85570746 0x130c2a1401d8192 0x57c17e40e58a82) (w 0x2e6c41642fd826e 0x30545288416867f 0x12404a80930856 0x114c393816104da))) (q (q (w 0x2ff43ea40938002 0xbf43e18917006e 0xdfe09f882d0e4e 0x336c2b985790bd9) (w 0x2416b82690b7a 0xdfc3c8438d8e4e 0xe340048093189e 0x205c02a8033003a)) (q (w 0xce62787aa803b 0x8644e78cd71059 0xdcc41640558faa 0x32e417e8c4f04d2) (w 0x271c393803300aa 0x311202ac0091032 0xcac2f640938b6e 0x17bc1ca8c1514a2)))) (q (q (q (w 0x141c37986ef0686 0x9b419f84d70a7e 0x1d4229837f0f22 0x2440c89c70d6a) (w 0x57c48b87d5155a 0x194627872700aa 0x171c60a40658e4e 0x36d43db812312a6)) (q (w 0x241f980351032 0x135c54084bd08a6 0x1eba091c7271196 0xc4c2fa879d137e) (w 0x28bc08d872905c2 0x125435a8a351ab6 0x32e43ea411b8d2e 0x16f42d888190236))) (q (q (w 0x108c09183a108f2 0x150426b85070852 0x114c39380091196 0x2e5a08dca81097a) (w 0x48e169827d0d1a 0x1e0406880fd0f39 0x1f5419fc0ab0433 0x16dc5b580a90246)) (q (w 0xb1a1b9c1370b7a 0x22141bfc0230042 0x2664091800718f2 0xb4c13e868d1102) (w 0x36943ea4123897a 0x4dc10c8c350246 0x29a091ca8102c2 0x40c1c88285058a))))) (q (q (q (q (w 0x79c10380070322 0x12042f680450c82 0xe8423b847f07f2 0x10a423d842514c2) (w 0x339c66d86031a6a 0xdcc09182d704d2 0x2a0422987270012 0x46c0b08403097a)) (q (w 0x40e03284030192 0x80c30881a707d9 0x339c66d85ed03ca 0x1c9c00482690b7a) (w 0x6bc60d8a3c8237 0x1458d8d8c8247 0xfe42bf804f0ca2 0xcfc07540058d5e))) (q (q (w 0x6f424180a7019a 0x13c3ea8285137a 0xf042ba8a83000e 0x17b41018207000a) (w 0x39409b84611502 0x1abc53084cf099a 0x46c00489610246 0x138446e84010ae2)) (q (w 0x1622984bd0e4e 0x31141c489ab179d 0x12f407280c9000a 0x298426784cd08a6) (w 0x17b2002c72709c2 0x143088ab103ca 0x114c393800912c2 0xdcc2b884010192)))) (q (q (q (w 0x40c27080e511ba 0x2a0425e84530e4e 0x7440b880f00ca 0x27d44fc8b4c800b) (w 0x19635884bb01ae 0x12ec06c821d1339 0x19400340a78d62 0x1600e8005014e)) (q (w 0x306c31c85c705d9 0x134c1c1838105ca 0x1f546b489f5037a 0x1c32a804f012e) (w 0x237424387db123e 0xe6c5d781c90a2e 0x2a040e184ed0f3e 0x12ec229872708be))) (q (q (w 0x18e2053c5650d62 0x103420785430716 0xb2c0d587d30c22 0xff4229872705ca) (w 0x19a406c88b30d62 0xe1a064c4bb175e 0x31e41af8bcf0bba 0x22cc06480e586b6)) (q (w 0xff4229872701b2 0x3961fe80e48193 0x29c2b28d6906f5 0x151c2e3866b0d1e) (w 0x7a411786390d8e 0x240d98c3f1836 0x1f5417289f507fe 0x12ec53880e516f6))))))) (q (q (q (q (q (q (w 0x35c393845308ce 0x15940648007050a 0x39416582d70d62 0xa1406b846714e2) (w 0x1c9c2b280c9000e 0x29e35884bb08a6 0x2ab411b8b4b0b89 0x1c9c00482d70b7a)) (q (w 0x18e432b86108207 0x98c50b85dd0b62 0x244ad85c503ca 0x46e1fe84530e4e) (w 0x8a424b87450f2d 0xb940c981b3187e 0x119c5388c1101ca 0x1f240b58007050a))) (q (q (w 0x16dc2d888510192 0x12ec22987270b0a 0x46c16987d50d62 0x57c59a41238206) (w 0x104c4fa82b70a86 0x217455880070b8e 0x114c00480c910b6 0x1f643ea84bb07fa)) (q (w 0xb4c3938123046e 0xb92064c1030236 0x27d433480070046 0x3241de88a51786) (w 0x1c9c091823718f2 0x29c5a584bb08a6 0x29e25e87be8047 0x32617e8ab300a9)))) (q (q (q (w 0x123411b852107d2 0x25c05384cb0b62 0xffc1fe8727050a 0x103417e853e8207) (w 0x170c1fa8521097a 0x1c9c2d8848d150a 0x132c1ff83fd08a6 0x40c003802f0042)) (q (w 0x148447980dc8207 0x70c05380971a86 0xffc1fe87271502 0x48e3b487d48237) (w 0x313c3e180fd0f21 0x646136849682d7 0x6440b582d71239 0x114c01680270042))) (q (q (w 0x224c02a4027819a 0x1f5202ac727155a 0x5841a4891705d6 0x2440c872702d6) (w 0xbec61289c68323 0x31e4298839115f2 0x336c11b85c7032a 0x9a42de8a1d00aa)) (q (w 0x27c04b819105ae 0x15940138007079e 0xff422987270206 0x2408d8819019a) (w 0x8dc5be8610804f 0x16f4487811519ce 0xff439382d704d2 0x180418e863880ab))))) (q (q (q (q (w 0xbac0af839513fa 0x114c1b08a7d0faa 0x1c9c11780091032 0x1c9c29080c8813f) (w 0x1632064c3ff07fa 0x320c3e1883d0326 0x62414180d11a2e 0x9b41318bcf02d6)) (q (w 0xd84265809f0466 0x1540648a7d0faa 0x1540648949004e 0x8ac4d4409f804e) (w 0x252464181c90366 0x2a4c142846300aa 0x14841b08a7d0186 0x27c54081c3014e))) (q (q (w 0xff41ff8023004e 0x205c393801d000a 0x171c15b40059016 0x370419486fc803b) (w 0xa3a013c72305a6 0x1561888c2503ea 0x27e34589ad16a1 0x35c51a83431661)) (q (w 0x1f044378739000e 0xc9c13e82d300fe 0x3265de882d0d62 0x8d404f80cd16f5) (w 0x1434374882d0192 0x27e5de83270286 0x117c25c8baf18c5 0x1ba43d540c98d1a)))) (q (q (q (w 0x137404f87a90192 0x202c12684d709b2 0x1ea204fc8190faa 0x28fa064c4d909ba) (w 0x20ea081c7ad19fe 0x27c4084115989e 0x29fc61f409f800a 0x2d0208dc3911b4e)) (q (w 0x17b40478cdd0092 0x18ec31c85b7082e 0x8a40b5c16508ae 0xc944c583890c02) (w 0x23cc51b811b064e 0x3314445876914fa 0x9f4169884f06c2 0x1da40b58a7c8323))) (q (q (w 0xc9c169871d1116 0x6ac18c8bcf064a 0x206c4c5822b0452 0x1ac4638884482d7) (w 0x218c3db84a509ba 0xc9c192816b146e 0x5ae0c8827d05a6 0x1c74479811b146d)) (q (w 0x27c0b5881b06c2 0xb4c4058005102e 0x39204fc7d504fa 0xd842258a170b62) (w 0xfcc021800681cb 0x11f40b28d1d08ae 0x176c0728b130332 0x47c240896b031a)))))) (q (q (q (q (q (w 0x9c574826f0722 0x2da45b187710b2a 0x1c8c3438dc10652 0x1f54169827d013e) (w 0x9e4058005102e 0x18e204fc45702c9 0x24bc20140e591c2 0x47e1d584028237)) (q (w 0x1e820b5c649130d 0x113c2a141919406 0x69e0b58292832b 0x1fe20d5c15f03f5) (w 0x28aa0dec80112b2 0x2d2c3a741c386be 0x1c0d788fe83eb 0xd8419641af83ea))) (q (q (w 0x1fe03f87d483eb 0x31a0fdc6cd18ad 0x1fa10cc5fb0786 0x2c0c3d4422f92de) (w 0x9b60678320846f 0x9be27089911221 0xfdc0638d7f07f1 0xbae2cc8c0e85a7)) (q (w 0x275a176c6050935 0x27ea17ec9dd1992 0x292c537431988c2 0xf0452583f6863b) (w 0x8401682d28653 0x1ff418687aa85a7 0x6560ae8194865b 0xcfe302851d1269)))) (q (q (q (w 0x3e623086bd01f1 0x9221a4c14310d5 0x19e0b0806715c2 0x46a124c6ed0805) (w 0x31bc26f411b850e 0x2822143c64f01d2 0x2fbc38483fd083e 0x187c30a435f8df2)) (q (w 0x13d40ca43738806 0xdee27e8c7c832b 0x1be21c1c5110805 0x2f6c24443878d52) (w 0xe2635e84e70d0a 0x12121c5c3270fa9 0x145c5f7438d9b36 0xe7e329864f1442))) (q (q (w 0xee60c183250541 0x147443e84251269 0xd0c10643e38d52 0x18e4359896c841b) (w 0x12e419e43e98e12 0x10ac045433d89f6 0x12e463e8b4a8117 0x2ba43ea43eb96a6)) (q (w 0x193c330848a87db 0xe5c19382da87eb 0x16c41e64327872a 0xfe628787d4879b) (w 0x2b4c30f8d650a71 0x1f5210ec21d077e 0x113439b40bf817e 0x180421d870a87ff))))) (q (q (q (q (w 0x7b60f68a96882b 0x3ce200851b01e5 0x2a82140c2810fa9 0x1c8c19c44018c9e) (w 0x261c0f782908673 0xc0c33a81f306f2 0x76c14e81de83df 0x27404b8a7083e7)) (q (w 0xa7619887d48523 0x1f520bac1750fa9 0xa943ea42a18542 0x6060c087d4854b) (w 0x1f52181c86d0fa9 0xc943ea42a38546 0xa9e15387d4864b 0x30a14fc29f0fa9))) (q (q (w 0x2ec3ea40c38516 0x2d605a87d48177 0x1f5205cc0b90fa9 0x1a1c3ea40c18182) (w 0x10a634687d48663 0x1f52216c68b0fa9 0x5ec3ea42d985b2 0xb5616a87d482f7)) (q (w 0x1f5213ec27d0fa9 0x5f43ea427f84fe 0x60e0c187d482fb 0xb6a0c3c1870fa9) (w 0xa2c0c442db8516 0x63e145818e8313 0x1f52199c3330fa9 0x25443ea443b9302)))) (q (q (q (w 0x11de4c687d4889f 0x1f5223cca7d0fa9 0x26643ea447d9476 0x120649c87d488ff) (w 0x1f52245ca670fa9 0x298c3ea448d94d2 0x125e59287d4892b 0x1f5224dc9430fa9)) (q (w 0x2dec3ea44d39662 0x14165b187d489bf 0x1f52287cb690fa9 0x2e943ea45218eba) (w 0x14c644b87d48a5b 0x1f522a1c8c50fa9 0x222c3ea45739212 0x15e65c387d48aeb))) (q (q (w 0x1f522bfc93d0fa9 0xa2c0ce458d988e 0x165639e87d4833b 0x1f522ccc5cb0fa9) (w 0x166c3ea45bd9506 0x170e3fa87d48b37 0x1f522e2ca6b0fa9 0x2d843ea45cb98fe)) (q (w 0x17b668187d48bd3 0x25a22facadf0fa9 0x2dd43ea46038516 0x188e46687d48c2b) (w 0xcd2320cd370fa9 0x35ac3ea43358516 0xb7e16f87d48caf 0x355a15ac28b0569))))))))) (q (q (q (q (q (q (q (q (w 0x29243ea467d8516 0x1a1e1458d428cff 0x1f52345ca110fa9 0x20c43ea468d8fb6) (w 0x1a5e4d087d48d1f 0x2a8a0ccc1990fa9 0x23cc3ea46c78516 0x8d611a87d48ddf)) (q (w 0x1f5207bc0f70fa9 0xa2c0304087810e 0x1be658187d480c3 0x1f5237ec28b1525) (w 0x643ea47299bc2 0x129625287d48033 0x1f52210c4210fa9 0x18243ea460f8c1e))) (q (q (w 0x1a76145869c8c13 0x1f521e4c3c90fa9 0x8dc3ea426184c2 0x1cde5b387d4846f) (w 0x1f52145c28b1255 0xbf43ea42138426 0xee61dc87d485fb 0xe920f9c1f30fa9)) (q (w 0x4ac4d143a58a8a 0x1ce601c80728257 0x175431e84050ab9 0x1b842e3829a880b) (w 0x1c4c36d870e8e7b 0x274420146db8d4e 0x2ed415d84b28e8b 0xcd424042bb888a)))) (q (q (q (w 0xed42aa8b27115a 0x4569837307e6 0xff404c85171952 0x348c5da8425087a) (w 0x1c5c35484bb073e 0xcd6222806b045a 0xe1a1b9c8710c19 0x1504626861f15ae)) (q (w 0x1a241c643878a2e 0x15a21c6c4b708be 0x25c03843b58c8a 0x1aa422f8be30aa2) (w 0x1c625b81070a2e 0x16d40098a450e25 0x19842568c930c0a 0xef435684ab0cca))) (q (q (w 0x144c27280c48027 0x117c25c8a20818b 0x69e33d81a6887b 0x365a259c5170c49) (w 0x283c428451398fa 0xadc1a185c905a2 0x140118853146a 0x1a3409986b107a2)) (q (w 0x117c0e486550736 0x2c3428380970006 0x1ac425d875f077a 0x32c0024023814e) (w 0xf44011885510b6 0x1d7c1de8b0f0266 0x8e05386b10976 0x1f3c16b86f10599))))) (q (q (q (q (w 0x21740028313154a 0xf44011886310ae 0xe6c3468b0f0266 0x72432789f70caa) (w 0x1d7c1de809708be 0x1e9405386b10976 0x155c3d24023867a 0x12ec22f8baf000e)) (q (w 0x215c4a681ba8393 0x1654327831313ee 0xf44002800718ae 0x12ec22f8baf0266) (w 0x193c62b41bb8392 0x6ec003886313ee 0x2425d845f175e 0x2e244f8861e8377))) (q (q (w 0x32c42d45518976 0x21540028551077a 0x1ac409983d1000e 0x2425d845f175e) (w 0x172440940cb8376 0x140038595056e 0x117c5d7813307a2 0x32c0dd81c90976)) (q (w 0x32c01180648197 0xd0c37882d08047 0x215c42e813b06ea 0xcf43be87510f6e) (w 0x145c1de8b0f0fee 0x27d406b8065050a 0x4cc25d868b161a 0x2ea2032c0230d62)))) (q (q (q (w 0x58c065c1e503fa 0x145c259853b0bce 0x106409d8abb10c6 0x144c00580110f6a) (w 0x20c5d78133000e 0x2c3c22480650d62 0x12ec1cd868d014e 0x6ee01187f708be)) (q (w 0x4420c85c7034d 0x1a3418380a9000e 0x1fdc0dd845f0736 0x19422480a70046) (w 0x29e25d845f175e 0x23c31884990e55 0x14e429d83fb02c6 0x58c395853c834f))) (q (q (w 0x69c22984550932 0x4407f81e900fa 0x121c28884d50016 0xe8c5f184030c9e) (w 0x12ec5d7855718ae 0x8c22f86b10106 0x2ebc00380a700ca 0x2bc403284bb08be)) (q (w 0x117c3588083014e 0x2fcc53240238052 0x1f6433837480cb 0x100c04186b10051) (w 0x8c27684e108be 0x138c2798b4c8047 0x1c241c28712814f 0x1b0428d870881ff)))))) (q (q (q (q (q (w 0x31cc55a41a78d52 0x6ee01184c717c6 0x2ad40cb89f91b35 0x1fa0e4c45f096e) (w 0x1d2440241e98032 0xb462ce85a31002 0x7d219ec51709a1 0x16dc2ac41f58e32)) (q (w 0x15721c2c39d0baa 0xe421cec5bb02fa 0xfea12bc71d04ae 0x18d220cc5b71b9a) (w 0x14aa224c9b10442 0x4ec3d5445595de 0x5160a287908933 0x23aa259c4070a05))) (q (q (w 0x4f429544418882 0x51e0a38780898f 0x1e4a268c0730f35 0x1342039c7ad00e6) (w 0x1cc0a380350f96 0x115c21f840309ce 0xd4217840708a6 0x16dc1d083f707e2)) (q (w 0x1e0c3c0414789ae 0x1c74059813702aa 0x1e8c17d8b950f6e 0x35cc3da8629110e) (w 0x19d426b85b70742 0x5563f180a9007e 0xe845878da30805 0x53c059403f807e)))) (q (q (q (w 0x1f8c05481550167 0x55626b85b70742 0x55465780b30f55 0x135c2db83a1189e) (w 0x55627781148167 0x362c268c1691381 0x21343d68a25079e 0x5560598155028e)) (q (w 0x1c9c128c25101e1 0x1340e884250c76 0x80c05481890806 0x346c2ac8cab001a) (w 0xe8434486590cb6 0x13b42b884530b6e 0x1cba0e8c885006a 0x2c02744e18e4e))) (q (q (w 0x150434e81611956 0x16dc1d08bd109c2 0x1386393888508a6 0x1f82271c5451921) (w 0xa5407887a1029a 0x6240e981cd059a 0x53601a816903f2 0x13601a804d04a1)) (q (w 0x2262a080890c75 0x22431685370121 0x1574104804d009e 0x25c04d80a9029a) (w 0x11ec5e880070cda 0x13841d085b708a6 0x74427183cf084e 0x554442857109da))))) (q (q (q (q (w 0x1a74655404d828e 0x13e1d0804b0016 0x16dc0aa8885009a 0x213c00e8558809b) (w 0x1a245a9888f0cb2 0x76011845f0742 0x130c28184d11a2d 0x16dc0278687003a)) (q (w 0x1eb401f884d0fc6 0x226059804d0046 0x763f180970039 0x18ac0d382b7109d) (w 0x5c2ae85c70c4e 0x12cc261801d000e 0x21343d6808907f6 0x1343f18023007e))) (q (q (w 0x5e2db83a10166 0x1141c288850a05 0x32ac0b7828b0cca 0x5c00086fd00c2) (w 0x5e2db83a10d12 0x19942318d7d0185 0x1a2400b8485090e 0x100a00bc5b70742)) (q (w 0x1c1c28045176e 0x2dc3328461033a 0xe8434484851372 0x304a00ec0170b6e) (w 0x100c0ce8007087e 0xfe2db83a108c6 0x136201843f0775 0x13401f8d971955)))) (q (q (q (w 0x5c00e84fb09d2 0x106201fc3a10b6e 0x74274803f009e 0x5e2db83a1002e) (w 0x19940268641000d 0x2fc4928cab0632 0x5c34b85b70d12 0x1a5c003401d8742)) (q (w 0x13e1d08017007f 0x136026844b1a79 0x18632086650a61 0x1841d0804d009d) (w 0x1f12026c5b7002e 0x131c3d687931a7e 0x2a42b8801d085e 0x34f422b84d71956))) (q (q (w 0x1a5c2db8061000e 0x11841d080170d1a 0x18bc0f9404f809a 0x94018804f073a) (w 0x1a5c03080071a7a 0x5c02684611956 0x1e4a012c3a10b6e 0x3c4018c13f027a)) (q (w 0x115c0548571003a 0xd42308cab1a7a 0x134003802507ee 0x5c34b85b700c2) (w 0x12f440840178742 0xe14201401d802e 0xf9a012c65f0d82 0xa04335402f805e))))))) (q (q (q (q (q (q (w 0x761ab801c809b 0x5a027c6591759 0x10c220401780ee 0x1865a584de8087) (w 0x1654044c0b9000d 0x1bfc66a40978fc6 0x1c6c650409b8d76 0x2de0c182a68167)) (q (w 0x4f602d80bb0251 0x11c209fc7210a7d 0x83c1da41478162 0xc8a0a6c69b1672) (w 0x112c2ec88e9082a 0x151c4bc8a5682ab 0x17d42fc8ac10d22 0x15ac03585210662))) (q (q (w 0x239a0b7c5170d52 0xc1d7418389e6 0x6262ec84028007 0x1b8a0a5c0ad0295) (w 0xd020cec6e1163a 0x16c402941cd8016 0x74618784ac80a7 0x7e20f9c6150f79)) (q (w 0xa6a0fcc5b108ae 0x129c64142098b16 0x9465eb87e6841f 0xa2e06484db0f69) (w 0x1fa2085c3bd0215 0x272a14ac9df0012 0x1d442280810d66 0xa543fe87210a32)))) (q (q (q (w 0xade27b84988537 0x141c14a87fd0536 0xb3611989308537 0x211414a8ab90ff9) (w 0xc3e17d87210a32 0xc3c226829b027d 0xbcc12c8144827f 0x1af435f813f0806)) (q (w 0xa543fe87210102 0xc3c15b830f0ba6 0xc3a09fc2950ffa 0x2cfa09fc13f026e) (w 0x110c09d8353059a 0x13dc52c86b30f56 0x1d409f82b100de 0x1c8428c85d3108a))) (q (q (w 0x1ef2037c2950ffa 0x8d4030407583c2 0x4342098b3a8277 0xbe2086c3310e6a) (w 0x5f43de41018202 0x51635187a6827f 0x5f632786630545 0x1fac417801d1041)) (q (w 0x17c41eb401d909e 0x96656a86de83c3 0x1ef214dc5d70c71 0x106c31d41dd83ba) (w 0x2dc42fc8a3914fe 0x1d12158c5ab0e3a 0x2c1215bc9130b56 0x100c28e841d0cbe))))) (q (q (q (q (w 0x9542d98409059b 0x1c740d38a7f157e 0x290c2c142558bf2 0xd8c1b0865f096a) (w 0xf0c5bc8b051106 0x1c7435385f90a3a 0x1144136879285e7 0xd842ee87eb0c72)) (q (w 0x1a9c5bc8bbb05f3 0x100c4a4882114fe 0x1c740d3825505e6 0xc9c3d6430f8bf2) (w 0x33c07781370272 0xc663de87eb007a 0x1f441c881c30e0d 0x1ce19580728647))) (q (q (w 0x82c0c7812702c9 0x1e4c01d8073072a 0x18e4203840b08a2 0x320a01dc7bd0bba) (w 0xec36881ad1876 0x198433186c30646 0x1c2c18c864f0cbe 0x208453f82b70d4e)) (q (w 0x95417984031292 0xc3c2fc871d034e 0xec17c835c8077 0xbcc20189491042) (w 0x1c742fc8255034e 0x225441d403b94fe 0x1ce1b087eb0076 0x16ac1588c930049)))) (q (q (q (w 0x1c2c32f864f0076 0x1c742fc86a700e6 0x9c406f8402824f 0x1c2c3608a7f13a2) (w 0x1c742fc86a700e6 0x1fac2d0832281bf 0x108c527819301a6 0x198c5bc850714fe)) (q (w 0x17e435380730e16 0x16c441088470e3a 0x1ef401d883b01be 0x1b045bc851f024e) (w 0x17e435380730e16 0x37c2d9803b0e3a 0x34e203863280e7 0x37e38588c313a1))) (q (q (w 0x117c58783891699 0x1bc41e4127877e 0x63e2d1859d1082 0x1e420d6c1491a99) (w 0x80c21d4255989e 0x111447a848b115a 0x622158c3310e2e 0x14844568d2d0986)) (q (w 0x1aac47a87650e2a 0x2f8c41042b78662 0x2cb42558007024e 0x16dc38042f388be) (w 0x146c0c442f988a6 0x23d438a8b59115a 0x626198852d1772 0xf0c25a82bd0b05)))))) (q (q (q (q (q (w 0xaf635885150bf6 0x1a0c1c7210305 0x1aec4c1411b8236 0x8de2a18236861f) (w 0xb0a18cc7190e6d 0x1aa43bc42c38cba 0xc9e353833e8647 0xee2079c6a901e5)) (q (w 0x1474009432b885a 0xcfe25d83868027 0xb7a12bc36304ad 0x8c3b742df802e) (w 0x2163418084870b 0x12921c3c6bb1655 0x119c24e438984fa 0xcde19b88a0873b))) (q (q (w 0x10e21d7c71b0fb1 0x27456643b58046 0x19e04c8066813b 0xa1a1dcc6b107d5) (w 0x8540a642878c9a 0x4663228118829b 0x6ba10ac6a70aed 0x12ec10e41af9696)) (q (w 0xeee38a8448843b 0x9620b7c71702dd 0x1d040be42598d0a 0xf0e331864f08fe) (w 0x1ef212dc25b0f79 0x97c3de425d84ba 0x5de0bb87bc84bf 0x1ef20bac1750f79)))) (q (q (q (w 0x99c3de424f849e 0x9a613487bc84cf 0x1ef21e7c5b90f79 0x16ec3de43d78b5e) (w 0xfae2d987bc87cf 0x1ef2204c5b50f79 0xb643de42d785ae 0x9ae13587bc85b3)) (q (w 0x1ef2129c2530f79 0x11c3de41cf839e 0x10602087bc808f 0x1ef2022c0450f79) (w 0xb543de417b82f6 0x7560ea87bc85ab 0x1ef20d0c1a10f79 0x6a43de41a38346))) (q (q (w 0x5e60bc87bc8353 0x1ef20bfc17f0f79 0x74c3de404b8096 0x6960d287bc83a7) (w 0x1ef20ecc1d90f79 0x77c3de41d783ae 0x76e0ed87bc83bf 0x6ca0d8c1b70361)) (q (w 0x6dc0c641b3836e 0xb760db82dc831b 0xb6a205c1b70b81 0x162c39e41b7836e) (w 0x10663498b3e85b7 0x77a213c23509a5 0x17cc10b41df84d2 0x5ac14442178d26))))) (q (q (q (q (w 0x1aac54882c882d7 0xbd449d828e8513 0x135c32489ba851f 0x15842e383dd0da6) (w 0xa3e344828f02d2 0x37920d8c2270361 0x117c35485170676 0x76a113c4b70046)) (q (w 0xbd6135831507d6 0x340e98bfb000d 0x74e16b81de801b 0x12ba0efc29d054d) (w 0xe4219dc4b507c2 0x94c0f543dd85b2 0x1c545ad425384be 0xc5416b8a3687c3))) (q (q (w 0x25400f80908873 0x1c3c292870c803f 0x69406c82c6812b 0x107c18e80f4887f) (w 0x21cc2d685450c16 0x121a07ac3bd0d5a 0x117c25c8baf1b2e 0xfe2ca803e863b)) (q (w 0x133c33584830a65 0x151c1428b4d099a 0x319419d800714ca 0x1ac41d1839b1696) (w 0x31f219dc45f175e 0x13a43dc44418d9a 0x112621e84410dda 0x12b2039c0730ffd)))) (q (q (q (w 0x4d45a684030a3a 0x22741f18d7288c3 0x21343ff8685193a 0x117c17d8313060a) (w 0xc4e4908846860b 0x31e1e081a9018d 0x29920d4c26b00e9 0x5fc4da43c19842)) (q (w 0x1d320bfc3d70a8a 0x1821f1c409077a 0x12cc1f9406186c2 0x100c587839b0d1a) (w 0x118e21e845f0dda 0x7041de85471245 0x150c04b8d730502 0x118c1df85bd11a2))) (q (q (w 0x117c35484290a62 0xf941244463887a 0x211a124c43d0736 0x22c455284d70266) (w 0x1184587884d07cb 0x4e40518461860a 0xc4a051c0ab006a 0x28c09cc84b002e)) (q (w 0x2992051c0ab060a 0x28c01f83bf0042 0x4e2010c6a90492 0x28e18280ab08c2) (w 0x49c426830507c9 0x2ac09c80a30952 0x2a9442340a3860a 0x112c203884b0266)))))))) (q (q (q (q (q (q (q (w 0x100c5d88b0f109a 0x118c18280a30dda 0x863d6843d0042 0xd02051c30d04f1) (w 0x24a41514139875a 0xfa124c4290912 0x2c4310403f8676 0x2ebc04b803e8163)) (q (w 0x117c1e0403f88be 0x73600781cc84f3 0xa0c16381a103d5 0x1662182cab711ea) (w 0x93c0f5430d827e 0x9de18082768627 0x762180c6ab08d1 0x6a219dc2c90442))) (q (q (w 0xec42441a9808e 0xee425884f0ffe 0x2c0416c8af30541 0x24d43f582030bde) (w 0x1474096834306ba 0xcc439a84031a5a 0x4543548319021a 0x106c02f43198d2a)) (q (w 0x111c6d584b480bf 0xce42ed8d7300be 0xefe35488c080bf 0xc044a7802d0365) (w 0x95c1348bcf04c6 0xe22016c3610722 0xc0619287070342 0x1b7c24084070829)))) (q (q (q (w 0xcc435d85d9061e 0x2b046a586908783 0xf96354851b09d6 0x12042018601034d) (w 0x10565dc86a90782 0x139c223c1470ff5 0xc2427f87a309ae 0x1d6420a83bf1772)) (q (w 0x100c5ff844688c3 0x13fc3d184d708c2 0x10541df8bb90612 0x17bc59044618eb2) (w 0x111c1e04463834e 0x1624231840317fe 0x135c23088010d52 0x111e5dc84ff0f46))) (q (q (w 0x69c20185d901a5 0x111c40185f907d6 0xeec37240d39772 0xfac0d384030bb2) (w 0x111e5dc86a90bf2 0x2ffc1e087570ff5 0x118c20144698d52 0x111c401858908d2)) (q (w 0x11844008bb901a6 0x325c231880281a7 0x20042cf86bb0a36 0x2b74642444788c2) (w 0x1e8c47483e105f6 0x2ffc1e087fb12ae 0x200406984470806 0x34e2308bb90d52))))) (q (q (q (q (w 0xd72016c2d70059 0xb5c21f444782ea 0x17e4063443f86c2 0x277c3f940c79812) (w 0x11a60d3840288c7 0x18ea238c5f91292 0x762118c5ff0462 0x5d4150447b82ea)) (q (w 0x2f2c1438663064a 0x1aa42ff851d01fe 0xa2207fc2d90aea 0x88a144c6010342) (w 0xa7a111c36b002e 0xa8616c83dd088e 0x68e1f581a30bf9 0x35cc28d8ce11119))) (q (q (w 0x962241cbb3070e 0x7d41828d730942 0x1a1435d812d1632 0x4b616b848308be) (w 0x156463588f911c9 0x204177865f04a6 0xf3c34185d3052e 0x7d628a8ad08103)) (q (w 0x1f9212cc9df1919 0x1f9a14bc9df0012 0xbbe3fd89df0012 0x22e00080470115) (w 0x94a241c8f719a1 0x1266319863900ae 0xf3c2eb825f0c79 0x51e0a387b4893b)))) (q (q (q (w 0x12961e7813f0ab9 0x1aa428b84c50209 0x2d342ff86d8820b 0x31d427a84e50806) (w 0x9963268264894f 0x12966cd85d50949 0x2854249c95f0925 0x2c02844a98bf2)) (q (w 0xbf60b082fc80a3 0x7ac383825b0721 0x1c3438786c30c0e 0x58413044bd85b2) (w 0x6141d5840084c3 0x109408241858bc6 0x117c25b8de50e1e 0x1d5c3f343ab8a2e))) (q (q (w 0x130e3ab87a88803 0x100a263c15f1565 0x1336059870d0d82 0x10d628b8db10869) (w 0x17fc31d829b00ad 0x57c564429b8886 0x9c44e88ca2899f 0x17e421883eb04d2)) (q (w 0x11342ee863884e3 0x3640178a9c89a3 0x2f2402b8185000e 0x198433183af0bba) (w 0x145c4fb8c67073a 0x2cc201844d0d56 0x14220c2c6c506c2 0x12621cec2850186)))))) (q (q (q (q (q (w 0xf3c10382050c36 0xe5c159835b18f2 0x1e6c0b084591466 0xb5c4ad87b50e72) (w 0x175c35042b384d2 0x33ec4c9435b82f2 0xef433183728933 0x2f0416b89f70e1e)) (q (w 0xdce354851706c2 0x1f9c4ec82f70f0d 0x1c341c0847e89b7 0x131408786530cd2) (w 0x12ec3548517043a 0x5e42ad421d867e 0x10ea0bcc6830bc2 0x5ec152438182ea))) (q (q (w 0x137e469837488ff 0x13860d2804103ad 0xb540d280d90c1d 0xb54199838089c7) (w 0x33a415143338662 0x68424081a507da 0xccc18288f50592 0x323c16a827d0662)) (q (w 0xc1639880290d56 0x122c19981f30339 0x136422a8840833b 0x142c4164381989e) (w 0xe061c0881d106a 0xb5435d83310339 0x67462c880c833b 0xc3437c810288ab)))) (q (q (q (w 0x212c4268c8b108e 0xb542718455105e 0xc140148c8f033a 0x5041c0811488ab) (w 0x67422a8819192a 0xc161828029191e 0x19840878a070955 0xe06354870d0e1e)) (q (w 0x1e9a15bc48b056d 0x100a22ac7e507c2 0x2ee4079848b8782 0xada272c7150d52) (w 0xade296871505aa 0xc143ab84e5101d 0x203462c8c4f0982 0x3542e543059022))) (q (q (w 0x1c5c222819d0686 0x35607188190a46 0x15cc26b89d908e9 0x1aec19888b5033a) (w 0xa9a071c8190e2e 0x2b4643813f0bea 0x171c16082090152 0x1aec19888b50dc2)) (q (w 0x67628b85230e2e 0x35417d89df01c5 0x1d5c1828c4f101e 0x1be4271802881ab) (w 0xb541868b3681c7 0x1b2431f80e30052 0x38e59787a5102e 0xd143a586950435))))) (q (q (q (q (w 0x3543ab80e28437 0x12040ce40d59be6 0x38e222806b045a 0x138c16a86f90619) (w 0x2cbc3d18dd7033b 0x38c4038c8b1002 0x35464a88051006 0x20344058757060a)) (q (w 0x38e1a18dca81ab 0x2ee42ed8a590dc9 0xbc4247422d8e36 0x8b4300840303d6) (w 0x11140358bb90306 0x1fcc6b0816e8307 0x148440c416f8d52 0xc144ef851702de))) (q (q (w 0x86a116c75701aa 0x5041ba834303da 0x1aa428b871b03db 0x1774034820a854f) (w 0x1c340ba86c10806 0x145c38d80b3152e 0x110c03140698d52 0xf3c09f84050806)) (q (w 0xa7403440638e36 0x33454e40698686 0x2a42ff80eb0796 0x10ec14f865304ca) (w 0x145c38d82a705f6 0x5d40a082d509c6 0x1a43d8420b875e 0x1a612f8b2f06ea)))) (q (q (q (w 0xa7c0c080b5000d 0x82c03482fb1532 0xb540a083af02ea 0x354182802909c6) (w 0x1a611686c90eae 0x1a415f83af07a9 0xfa2034c0d5060a 0x277c034420b8bfe)) (q (w 0x654235825480d3 0x7b41ba877b0436 0x153c35585910e36 0x8243678aec832b) (w 0x7b617d81f3107a 0x7b459781950065 0x153c0a082b71032 0x207c25f89df189e))) (q (q (w 0x313c3ab80690996 0xa7a034c0d5060a 0x296434840d5846e 0x1fdc034880c832b) (w 0x7b612d8c2280d3 0x1d437c825b0201 0x11f40d085bf053e 0x28dc0f980d702f6)) (q (w 0x9f4180847900c2 0x40621f82d70d52 0x3cc03480290eae 0xefc01640f38982) (w 0x8b634a82ac8437 0x8b442d821b0fdd 0x86e38e86130d52 0x86c1a484e51031))))))) (q (w 0xd8424e87ec8437 0x141c217838106ba 0x50c38e8b570e22 0x130410d89df17b2) (w 0x3ce408806901e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12215050373),(2,1013416031312281672),(4,139103321989303),(6,64986515060305552884154408),(9,9408879927867479810249),(11,132506520821961),(12,127008962437172),(13,990910679572848773),(14,628946386187222653194038050888),(15,7674638256168252833927),(16,5172569111358703126988606445191209),(17,123709488275657),(18,77078282364968427681595593),(19,869295340913229876),(20,182),(21,126457260597391),(22,5192928282312693445347946916143144),(23,9076694405056833142919),(24,123155772473377),(25,14362574876),(29,67707778565886061436469312),(31,7969961830873889693748),(32,79723788034088),(33,7969925795479465107591),(34,110510113611816),(35,79723788017704),(37,110510113595432),(38,75566940623001156504936500),(39,1148548762098712766),(40,900801848755167366),(41,72846562322415717403254985),(42,572025875709927444),(43,1049465172316979241),(44,860240859504279581),(47,2854839792045893215320839959475749278281023633),(48,9408807857626910064692),(49,631422266265797937140041416744),(50,4990007617582904262690735348285575),(51,77380587521266242058461329),(52,9408875422067822428200),(53,1148557009174143191),(54,1103486374659940518),(55,9335137994716412035158),(56,1148557008301646037),(57,9408924972110693793856),(58,8560118009300698333224),(59,217),(60,633901471517561934779009015964),(61,121501739556884),(62,626473226745202411855338258464),(63,1026874047126208553),(64,5192923329040936284947638702899240),(65,9076811512392852299977),(66,76473450461726246140805320),(67,9335083923479846879284),(68,959348643239854132),(69,72239811696543703319486504),(70,62871743399174749788635270),(73,77380144848955216427032752),(74,77380661402826375878394028),(75,8449577176790337634356),(76,9445872500154771898583),(77,77078356151934826311049399),(78,609140252142318316026823090323),(79,8892339564756990173340),(80,9999458326),(81,563012080190693405),(82,77380144799411771899355281),(83,9335065932723656401095),(88,3726625144595340927005),(89,1148550411231813822),(90,86321663205428),(91,73752924452052736723288116),(92,117107988783156),(93,86321663090740),(95,117108525670452),(96,117107988668468),(97,702643465285042229),(98,9408924968811823866001),(99,9408924972109150609448),(100,954848891298914397),(101,586846450364727971847129333894),(105,633902378470253120375854211136),(106,56826302662370708131577884),(111,42540468498610616581878997418280230944),(112,116558702747783),(113,105007722962973),(114,633898146676459607517467230240),(115,954873081829687305),(116,1103503968993730758),(121,631418941535281516879517753384),(122,628946084029577262529404018834),(123,609140250887782074881311670324),(124,76473634929166983102111922),(125,8560302678328783478967),(126,2751643665),(127,348491517758036862967995545454675763822632),(128,42374010713467382311155298866097979432),(129,1008892086827352149),(130,631418941572179510276503748808),(131,1148541614467752086),(133,9408879932815282159817),(134,1148557006959288372),(135,1130525566757953671),(137,53330676531260),(138,15034138720),(139,123709890470004),(140,77078097798420454123044967),(141,609140252142259762632718336132),(143,1031444175261311109),(144,864776898751406144),(145,9408924967160811806772),(147,76472749417889753648931015),(149,69827377242135),(150,5192928284428276668642401594040360),(151,69827377872919),(152,5704491030),(153,1031445275377049801),(154,1148538315999994006),(156,73752924578173869939130501),(157,8449577165794013380660),(158,66497856775238581174181940),(159,125905154768936),(162,7379400260851189121096),(163,9297861642867379445813),(165,46731190476808),(166,572014334193311791),(168,851233660249554973),(169,382846104863416337),(170,5192928284428645743150858201800861),(172,626473226744648405331644784657),(173,62569032400989367489888392),(181,563009331411722276),(182,574473094970082798742581878982),(183,5172611204040121829464828975431732),(185,1080969473349263401),(186,95118829191208),(187,95118829854760),(188,9335097462319832473640),(189,90718635196456),(190,1130506872912248884),(191,1040457422299242536),(192,828757449729155124),(193,9408979020803848462524),(194,348491517758036865688078608058545054548009),(195,125905155432500),(196,77078356138419627234877492),(197,15436791927),(198,1026915284114505769),(199,9335065928867982786633),(200,5192853989889966067631084611747868),(202,633902378470275654319125283022),(203,9076770979996205965462),(204,959370087072161844),(205,2140065532221906550823),(206,8449577160294709755944),(207,9335097462319832735945),(208,100617059360808),(209,9076883578784056729640),(210,100616522227752),(211,1153061708313092311),(212,72846340749784110129520680),(213,631423777828900811304762531997),(214,123155771826209),(215,69823436044559764602110084),(216,860287595594170409),(217,1035923583015108649),(219,101717039816745),(220,292188910518474554870438731817),(221,9335137992516717682876),(222,8412616123094441304105),(224,5111771402567281864138860839272596),(225,8523265057949247488175),(226,9335137992517186986129),(228,76473634920157584555679894),(229,9408924972110828986569),(230,9002984003701568512133),(231,101716705206312),(232,4564091872093495685051750840246422),(233,72846340790326953545629736),(234,128105520898088),(235,6789194543930004275240),(236,8560118009300832780328),(237,8560081975006121230376),(238,8560118003803140194344),(239,73751042816595526283329588),(240,3732416491514292797456696417771607),(241,37478951172067865758367772),(244,8523219974117707382825),(246,633902376256405123707021033512),(247,562985691106353184),(249,1031427681042202664),(250,77380144799410672119767247),(252,72846562322402519974977681),(253,73752444949314405359919237),(255,77078319244940828349309135),(260,486445391383535689),(261,348491517859476147480248650932172926910556),(262,105011279749173),(263,631414407583770546413858341030),(265,1085494519158644788),(266,5172633488774476053746941877870742),(267,572024229865513007),(268,8892375605649576943782),(270,42540468444134907033371942057818513460),(272,12819341489),(273,9298244507117942702185),(275,631418941572175005576223408262),(279,68913383840948738905874473),(280,633902378027490730761478856880),(282,1031430430359216180),(284,1638441),(285,9002984002601856114836),(287,9408663734191759081622),(288,16913301617),(291,508963935249285137),(292,35893476559428740029472571504878059572),(293,10134134813),(294,8523620444),(295,106114751782952),(296,9298113876332685008950),(297,132503634845736),(299,9408924951217557668015),(300,9408979013656820613184),(301,106114751766568),(302,97318390079528),(304,77379554359468629777588276),(307,106114751537192),(308,132504104607784),(309,132503030603816),(310,4899397649),(311,4949479939599389216229334716137620),(312,77380661380308377942892584),(315,563013729055580180),(316,609136020532996767301737037958),(317,1787960941527597107),(318,12282388532),(319,12550823988),(320,12013690932),(323,633902378175055679450502586568),(324,633902378027301561982795505704),(325,1135023664799686749),(326,8523364137141049639047),(327,4645231412517037928732390739902517),(328,9408852906269715112083),(330,1139534415145738326),(331,1139534414206214216),(332,9335151512112028197038),(333,42540468476322859581028254412111716393),(334,103915459944500),(335,846777896022474804),(336,633902376256405119307027480616),(337,9002857885867223187508),(338,9002839868169239298100),(340,9408924972660920164535),(342,106110791843925),(343,9408879927867479834831),(344,77078356066362032928514100),(345,2854838430085434952450644666597271575521042472),(346,2854839792045954074922703708873042622504157237),(348,76473819441645366543835308),(349,5172640919135090053105432059650231),(350,4888632711090813229307391123071159),(353,8191322751510859112615),(355,855785096552431766),(358,631422266376505423182681440449),(359,1148540514956067020),(360,571994192466255506777087483968),(361,574474001738252496559116836999),(362,101717106917416),(363,106115288719400),(364,106115287646248),(365,5192923331761572614705250539577417),(366,105565532897321),(367,9408979020804116783156),(369,563003284097843253),(370,7932955736241568268438),(371,2324532976258006761516),(373,68727060865097),(374,9445881510652964102334),(375,1139534415010627648),(377,5132058763326553974796694338666568),(378,72846303851792363083071528),(379,22542136016913),(380,9335137999664482885833),(382,77380661308229890432180276),(383,572025876515348512),(384,9076667382909312073768),(385,9076653869361651695668),(388,1148557009375502556),(390,8449437548705657290792),(391,9445881522748867059900),(393,869296994543566888),(394,127005875298344),(395,9298059801251319046185),(396,42540468506031606876830438857754017844),(397,68010268680586249578455185),(398,544758604907589913963547304068),(399,594283158466672309414565298359),(400,4899127313),(401,9445881515601102069975),(402,106115557072948),(403,9445881522747994726607),(404,609136625549358438072846942343),(405,8449478081654073696308),(406,7896071240446439505981),(408,16980549684),(409,1139511322648936488),(410,5172640919135090053105432797978806),(411,76473450213997476484194449),(412,1139543211641413805),(413,4990047223805073543605530114949160),(414,77380661308242536896782496),(415,9445881507353758081184),(416,9002984003701568995476),(418,217707664891948),(419,571992889958408224),(422,1135032458208485417),(426,69826908004411),(427,8523620407),(429,8892371100950303449128),(430,140200686117036),(431,2854842515301932198114110859174158771685064860),(437,1135033565236396137),(438,139650796011693),(441,42540468473845467976243591052923428904),(445,9335025395928023670917),(447,855785096552194183),(448,633902377621617325143594959038),(449,1013432526134952140),(450,74357424422003927749927046),(451,9408979014206577369281),(452,9076667379610039926836),(453,106115556941876),(454,69219305198682468769243342),(455,58337681405931764137042065),(457,70125999554385140944257157),(462,534854479835168085129460482101),(463,42540468488706793999211530769804222665),(466,9003051565391755378821),(469,5192928282312287594472423474921662),(471,9408924968811555643564),(474,626470506219336878835113705648),(476,67103500524395382762299549),(477,631425893670518148126872502461),(479,9408979020803177193661),(480,77380661434359820882386996),(481,1130504673217904692),(482,76473634987712128990503090),(484,8855464082210779111476),(486,9408924972110761762992),(487,132506789388328),(491,128108608659496),(493,1135039062928752745),(494,77378373754336014173110312),(495,8560329705974398378119),(496,9408979020802506023069),(497,571993588077164205907767263272),(498,633902378470154041184052756637),(499,128108474212392),(501,132506789404712),(502,9002857885867223064628),(503,544758907139085357161963921540),(506,1130522268021588116),(508,1013428127953821748),(511,9335137992517187469517),(512,116560446799925),(516,128108608430120),(517,1080992019110461481),(520,9003096602489420095689),(522,77380661434357070358356020),(523,138554371768461),(524,633898146602546530435076145214),(526,9408884439714182652111),(528,4888650045273899197649841059971124),(531,9076829514694921470004),(532,16443416628),(533,16040190086),(534,16443547700),(536,1148550411634614491),(537,1112515566226948150),(538,42374030983497887801395278727749378056),(539,5071206587893929989214439466221718),(540,9408879915220948369448),(542,1148536116775346377),(543,9408807857626910089256),(544,7969952819826344042629),(546,1148557008301646014),(547,9408708777334387671080),(548,77077101647232625978974365),(551,9334881264244320411700),(554,631425893485888556901463408668),(558,626471413208899039531325980860),(560,77380661434357071298093120),(561,16912924796),(564,9445881514500583702732),(567,15033409621),(568,633902378027486226611491643585),(569,8523251547150365376678),(571,103915527053364),(573,70124486732196270561460264),(574,846777894210412596),(575,73751264200033611230380072),(576,139100905914420),(577,633902378470253124226024702135),(579,990910679573102740),(581,633902378470275652669387948084),(582,9076626847213594787892),(585,5192928283823850755916473766117553),(586,8449437545956878884916),(587,134698496589876),(588,76774168945789253221425184),(589,532369227666643998339620061236),(590,9445818459157528158248),(593,1148550411634647175),(594,596756317982466026143079628840),(595,633902378027459208862622097565),(596,633902378396466153429483135184),(598,999917878962077846),(601,9298167940976811319452),(606,5192928282312324474437675839291432),(609,116558701961244),(610,9408852906269715611783),(611,77380144799411770893017245),(612,1148557008704381135),(613,15436791910),(614,633902378211998708843492769982),(615,77379554359468629979152541),(616,77380144857960215316136109),(617,9076667383459068690484),(621,64079783757058886867427360),(623,609122116668419422371508092960),(624,55617340003327623834951720),(625,968374534258720808),(639,139103053660317),(642,1139516820878950452),(647,1139516820879081524),(649,66498890031621679220957318),(656,9408979020803646873652),(662,1148557009375043636),(663,574473095154568256077478568134),(666,999917878962077875),(673,117107988676660),(678,33852062992223840661471248),(679,14362787894),(681,572025878662881333),(689,1040449725718405270),(693,9408979023553701355727),(695,9445818456958974992544),(697,9445872513899069415476),(698,9408924951217289035828),(700,8117535783463565893684),(702,1135037413527888044),(703,8117540287063797047348),(704,8523849778),(707,126459138875433),(710,8449437545957482864692),(714,968391031362986036),(715,75566866777478066511241399),(717,9335137994716411568180),(723,62127306252305),(734,66498779337646440899985460),(737,626452670652278849438684184604),(738,76473819184913245789143092),(743,4132561619849797025836),(744,1139514613868953628),(756,623980116521826721501767172124),(758,628947897897719350260078379060),(762,77380661434346623454306356),(763,76473561164703735578198173),(769,85767611654165),(772,1130504672546816052),(775,7932928714642998607924),(779,53330676514864),(780,562985690569449504),(783,123709689569481),(785,1139511871331786804),(799,131956832010345),(800,8560320698774203703348),(801,9408979020801432281245),(803,74355727132368819156926515),(811,9408979020804250853428),(827,563017030409134125),(828,8389402709),(830,7084410015748688412725),(831,9445872508950931791924),(832,68725986992181),(835,702644564997996597),(838,8117540287063797563444),(839,77078245471472032650027060),(843,972894630654926900),(847,8523276341),(850,42374132388109497791028127430919815206),(859,631416522429119541330479743079),(860,69825297129531),(867,40546078795684046724134849727345754165),(869,3557007382),(870,121510330744989),(872,631423173033954123608812273836),(875,140202699579596),(877,631421964366411451708906930366),(878,77078356160951921304854741),(882,1153060608667254972),(884,794711),(887,1148524020133584948),(890,572022030170726447),(892,86321663098932),(894,85771907293237),(899,106115557081140),(903,1153061708313116862),(916,8449568153646620778548),(918,77078356138419077612617814),(921,626466576952128180762808254664),(922,139101174472756),(924,40135731421201),(925,35736074240020),(927,103912372183072),(929,3252517),(931,1139543212379906212),(936,8523358268),(937,217707194990636),(938,77078282130749906077515828),(939,696373),(940,1148557009375502524),(941,13422698593),(944,53332622876701),(945,69825498619933),(947,508963939007668265),(949,572019281996062758),(950,6509740052),(953,9408924972111030313161),(954,10804977684),(955,57181383073833),(959,125357748199465),(962,1035932929870848134),(967,1035942826683719814),(989,6510010388),(995,4381532849361407692442105257656340),(997,68725986730013),(1000,106115288719412),(1003,7969952814321537122326),(1006,67707963033333395198836788),(1007,76169447754543311553478708),(1009,1031442526463664276),(1065,131956832239721),(1074,1148557009375518910),(1076,1080990366620786742),(1083,604184865318429938479321612437),(1085,46733271162933),(1089,1153061708313116883),(1107,53332018438164),(1108,633901772789241148365995319316),(1110,9445881522748867313852),(1111,9335043411426850447508),(1116,1035953273654026336),(1117,69827377872958),(1120,9408979023553701093565),(1128,968384434159108228),(1130,8523620432),(1132,9408695262688423854230),(1135,9335025395928627650708),(1137,6913040422),(1142,7969952819276588228755),(1143,8523364145387386855556),(1146,140200551833772),(1148,9335137996365679403184),(1149,1139534415213011092),(1152,1139543210634780829),(1154,9445881518899099844731),(1155,1148557008569901247),(1164,9408924968811891458255),(1169,74357940935342691024519315),(1171,8523368657785120546951),(1177,69825498456112),(1178,9445881522749001547998),(1183,69826572517479),(1186,531458844581601318),(1189,633902378470248625024578281678),(1195,53332018634781),(1196,55530236583977),(1197,8892344059559383851165),(1199,9445818464106941382829),(1210,633901471333153050184327233708),(1211,6778593321),(1213,14228029532),(1215,10133700628),(1218,7584096329),(1220,6493907013966452817953),(1224,8523409190731657134287),(1226,900805693085909013),(1227,1080949679992774677),(1234,436900846605959197),(1235,77380661294714143680905388),(1243,8560329707622524969126),(1244,8449599696438547423365),(1251,17047404670),(1255,68725181423645),(1256,9445818464106941358256),(1258,1040471),(1260,819740899793092629),(1261,954848893044170884),(1263,55),(1264,72846230253995843654844549),(1265,62129386889233),(1266,139650863194285),(1268,77077544414117043620905126),(1273,9408979023553500029150),(1274,972895730301067411),(1275,9408965501208202059959),(1278,106115557081245),(1279,75566940623003356736667826),(1303,69827377725500),(1305,77378373745326616365760657),(1307,9408708773487305965734),(1308,77077913371533560258347208),(1312,126457259827241),(1318,572025879736934494),(1320,77380144857962415681773744),(1322,9408852906269715513494),(1324,139103322218702),(1336,9408852906269715611798),(1340,9408979020804653899959),(1341,77380587593332631518183569),(1348,131956697792617),(1350,139101174472878),(1355,77380661402831873436532908),(1359,131954817966121),(1362,4612194980714644938793),(1364,68725987065885),(1367,9445881522747256512685),(1370,1139534415213011140),(1371,9408668240540568223894),(1372,69823350931488),(1374,9445818460806795624557),(1378,1026930678417924150),(1379,1026937276695650388),(1387,1040455223679312073),(1389,508963935249268753),(1395,123709890928846),(1398,6778749013),(1402,75566055071195379098886291),(1405,69825498677280),(1406,77380144655278989489971345),(1407,3691249684),(1412,508942496047636512),(1413,63777849122845),(1414,999917878961954963),(1415,1139528917520589001),(1416,77380587593332633129058480),(1423,69827377766462),(1430,9076798002144061571207),(1431,8389304349),(1433,9408965508355497582782),(1434,7932996253789706584092),(1435,138553766846568),(1436,572024230804594735),(1438,105011279749170),(1441,1080994217999245484),(1443,1040453574143418569),(1444,17047535735),(1445,118209782145156),(1446,981902929958609095),(1449,9076798001594171465878),(1450,9408979020804720935127),(1451,563003286044188704),(1452,9408979020803647135934),(1454,8892375605650314944687),(1462,1035913683047981077),(1463,1157494381789184064),(1464,1148550411634647238),(1465,2072821),(1467,62126769537041),(1471,53332622778385),(1472,9003002018100078477460),(1473,9408965508355497320620),(1477,436900846606229533),(1478,108312969494662),(1479,40134926139412),(1480,68723839295520),(1481,57181114802193),(1482,14832099425),(1486,1148550411634647206),(1487,3691151377),(1488,828762947890700311),(1491,77378373745326616365891759),(1492,515045322516465967765447049350),(1495,7969961829224622252167),(1497,9408979014206107541697),(1498,77078356133924276428005582),(1500,1148557009375387855),(1503,77380661380308376600780976),(1504,77077323003650213278130359),(1506,604183655912936430039030988932),(1509,9408924967162288283820),(1510,57181517307945),(1514,1148557008704118973),(1520,8523358256),(1521,1139534415213011077),(1522,4362584112),(1527,633902378359595187678180262094),(1530,1076425189107752998),(1532,8191327264457543311495),(1533,968375087236694163),(1535,1148557009375371469),(1536,76473782561672966145056988),(1538,74355690162291986120744989),(1540,132506789158952),(1541,9335137974922451017888),(1542,1067478469435760772),(1543,68727060889701),(1546,8892402629996791210129),(1548,69827377766429),(1550,117108525670534),(1551,508960090515644448),(1554,69827377856572),(1555,69827377504309),(1559,69826572197929),(1560,68010268698602296885616785),(1575,87),(1576,53330676531248),(1579,9003002018649834406021),(1581,123709890871453),(1582,29139205857302),(1583,53329870954518),(1586,8523364153085176357047),(1590,9335137994716411928752),(1594,77380144799411771899830473),(1596,106115691372716),(1597,74356059178275094828253334),(1598,8117540287063193264261),(1600,10469416981),(1601,9408695262138332397718),(1604,1157564208629153856),(1605,8389533797),(1607,1736757),(1609,9408884439714182586569),(1610,14362869824),(1611,9445881521099398504670),(1612,14832795764),(1613,1157564200911634496),(1618,9445881521099398504638),(1619,77077802650515278864507046),(1620,77077323008161509486805126),(1621,8449581680390569533588),(1622,598057),(1624,6778429481),(1626,15301255209),(1627,9003096605238333579460),(1629,954826899187212317),(1630,68725986992148),(1631,9445872513898264404125),(1633,563009332753956893),(1635,628947897750361596845895303334),(1643,5838708756),(1650,9408965510005369086174),(1657,292763115857379348),(1659,1157557610485874752),(1664,68010047270111171421732997),(1668,70126220964835477874401430),(1673,40136536670225),(1674,633902378027517761154866208951),(1676,8264843975289668870229),(1677,1112516666678870180),(1682,1085491219885859022),(1688,53329065574417),(1689,8818399452329718177942),(1698,1080949679992791060),(1708,9408884439714383716527),(1709,69827377872990),(1711,77380587606848379209236637),(1712,9408979023553701388513),(1718,1026906483994714140),(1719,126459139653737),(1721,139103053717710),(1722,1139529467276009619),(1724,9408979022453518598337),(1736,1026935627428962436),(1737,62128917299273),(1745,1139531116745236676),(1757,9408695262688422813719),(1758,117112150016204),(1762,1026930679089012800),(1763,1080990364875956252),(1767,131949919010919),(1768,328798509677649940),(1769,40134926114836),(1772,1080995317645107374),(1777,563017030140862524),(1778,9076811516241478590662),(1785,214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716612 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd419882db04b1 0x1fbc35d8445120e 0x145c1b781010fe6 0xe6210dc71f0646) (w 0x1c7c0af838b03da 0x2cbc3d041ed85b2 0x4061918100845b 0x1d5c10d81ed045a)) (q (w 0x96c189421b8e3e 0x83438683950d86 0x21ec05782fb0eea 0x1b541ae8904841b) (w 0x86a11bc2fb064a 0x86e03480f313be 0x6ac41489cf0f4d 0x1f920d5c00905ae))) (q (q (w 0x6ae0d5825593be 0x26543f28b9f0f19 0xb640f6810105fa 0x1c7c354821b0356) (w 0x1fca080c0f300d2 0xefc0c141ab8566 0xd8426784c28437 0x1c7c0d589cf0802)) (q (w 0x145c5e581e504d2 0x1a407981010436 0x6ac34c820c8357 0x3cc28b871f0d52) (w 0x1440eb41ab80d2 0xe4415080e10f0a 0x7b4192817505fa 0x9a438f82d90246)))) (q (q (q (w 0x2cf4267405180d2 0x1f944e782750f4e 0x209400288290d2a 0x79410d80510356) (w 0x40430982691796 0x1a4079871f0a2e 0x100a028cdf3101a 0x1c545dc83e502aa)) (q (w 0x34a034c6a90d76 0x184c375880716de 0x146c275848281a7 0x2ee41f086430806) (w 0x2ee452c40e18e2a 0x1c6c63a881901e7 0x5c40b541018a2e 0x2e441a285cf0e86))) (q (q (w 0x185c1ba821103de 0x216a0aac30702ae 0x684240416b8cf2 0x23d45a582c907da) (w 0x9f416a8333156e 0xa40b8c3310d52 0x6ae2378819191e 0x100c28d85f50789)) (q (w 0x1c5416f83c10a8e 0x83635483311772 0x6ae62781ab101d 0x96602881710669) (w 0x190407d860d009d 0xb240d0851707ce 0x97e13e86a905aa 0x7cc12f822100e9))))) (q (q (q (q (w 0x5ec02582d507ce 0x9960ce802884bf 0x138c586825f000d 0x8b212fc4bb0a2e) (w 0x2064309825f04ca 0x96402889df166e 0x99664781ab0c26 0x9d628b871b094d)) (q (w 0x58c0ba81a9000d 0x138c1d782d5161a 0x8b40b741a98a2e 0x19cc58587b4854f) (w 0x9d40d480288567 0x30240d4c71b067e 0x14425d8265102e 0x330a132c1ab191e))) (q (q (w 0x11da15bc033065a 0x4fc0f9833b0342 0xafe16a827d07ce 0x37ca160c6bb0ae5) (w 0x163c40a426584ca 0x277c43442db84ca 0x229a0cec853033a 0x212c0ce8dc7132e)) (q (w 0x22e433c836a833b 0x1aa41068029057e 0x323c13282db033a 0x16418142bf80a2) (w 0x7cc09882fb019a 0xb54426836b0f6a 0x8cc01a807480b3 0xbec054837901e2)))) (q (q (q (w 0xb5409f81f3061a 0xb7c33c88b885bf 0x6b401480590b0a 0x67410686a9057e) (w 0x144647826505b6 0x97c01440598fee 0x161464781a910a6 0x16402884bb04ca)) (q (w 0x8840eb40599be6 0x164406419d858a 0xc8c187840280b3 0x6a638c8bb30d06) (w 0xe3a0d6c3e70ab1 0x1cd40d4420d84ce 0x1a5434c87ee8353 0x141c5fa8b3284bf))) (q (q (w 0x1ed40a18695134a 0x9960548cbd10b6 0x2ec13281031099 0x64c1e4829f0c9e) (w 0xb240f9817b07da 0x9f4180817100c2 0x1d5c16c802906c2 0x216a05dc6a900b2)) (q (w 0x1c3c2f782370ace 0xa44429817d06fa 0x104c20680db035a 0x14e4538825f09ae) (w 0x198408783730806 0xe7c03c861f0cbe 0x964191833f06be 0x1c7c0f685170976)))))) (q (q (q (q (q (w 0x19cc02886a90176 0x37cc02c875705b2 0x36ec07540bb901a 0x1eea06dc6750526) (w 0x1140da41038152 0x302412b807503b2 0x2bc06d407584d2 0xb41cb82fb026e)) (q (w 0xa4355836105ae 0x16405d871d04d2 0x111c03a402d901a 0xb6438e826907ba) (w 0x1d61e88613004e 0x25d431d8a51013d 0x1c742ba87070c02 0x1d4192838b0e6a))) (q (q (w 0xb4604826905b2 0xb602880590176 0x23d43688669041d 0x35642a2868302f2) (w 0x14618a83d7136e 0xe4c23382d3000d 0x2b5c1de810b14aa 0x21418440598976)) (q (w 0x29e41dd88ac80eb 0x27e2fc86a70e2a 0x197c254841d1a49 0x10c438d8517192e) (w 0x146c27f85008177 0x1a0c1c38d79061e 0x36e38c832717aa 0x17e438e81a70599)))) (q (q (q (w 0x10e433189f68217 0x5f6204805882e3 0x2ee438a83c108d1 0x7ac13f82a4835b) (w 0x4fc21681a310ee 0x6d61f585450426 0x83e022804b000d 0x68c649811b03d5)) (q (w 0x4fc2168411074a 0xfac35385450426 0x9f421c40c7818e 0xfac4e8810a8237) (w 0x68e134871d0bf2 0x84e28b87170329 0x1c5c19884c90329 0x20640cac5170d4e))) (q (q (w 0x8de01687570356 0x76c1b480030429 0x79c0fe86c108ca 0xec4007811f03ca) (w 0x157c20e840f0bd6 0xf5c09f842d0ab6 0x5f428b85450032 0xb43ab81ab032a)) (q (w 0x1ebc17587b2823f 0x23d40c08b2f0f4e 0x2fec2718473000e 0xa413e82d5062a) (w 0x6ac3ab811f02fa 0x47e6f98237005a 0x60638d856b0915 0x18c06381cf0369))))) (q (q (q (q (w 0x31e21886a7173a 0x37c09b8125056d 0x18cc2e38c4f192a 0xbc4174871b089a) (w 0x94c2be8ca5082e 0x27444af84a90c66 0x31c0ff8403089a 0x1c6c05d81811032)) (q (w 0x47c2fc83eb0862 0x6ac3ab802d0d4e 0x1e6c1368828818f 0x2bfc11640df8fe6) (w 0xe64054813701be 0xd7412d83250542 0x145c0be8195097a 0x1c7c0f68df305fa))) (q (q (w 0x6ac06382d90236 0x203401686a70eae 0x23d4129847a805b 0xb5418a847306ca) (w 0x2e0a063c3eb04fa 0x37e0f283671a66 0x23645998dd90585 0x5b206fc0df058e)) (q (w 0x102c1fe83b7083e 0x1aa41c3894b126a 0x198c06f411b8e32 0x320c11581b281bf) (w 0x2ed2017c02f0e26 0x67a08fc717067a 0x78a092c5450b5a 0x17bc30e81f7069e)))) (q (q (q (w 0xddc1a182e11666 0x169412281411612 0x32ec35d8757005a 0x1fa0b6c8110ce6) (w 0x149c26b845d0bbe 0xbec198836f02fb 0x1b5c0a088111612 0x12443ab816d0a0e)) (q (w 0x1fda0b6c819005a 0xb4248807f0352 0xc620c0c16d0eae 0x21243ff8c9b0646) (w 0x1d5c0b681810dd6 0x5b640c802d0b4a 0x18742e38c990dcd 0xbec1a186db0bde))) (q (q (w 0x5b43398b0906ee 0xb42d2824506de 0x50435d87570662 0x1fc06d87f68303) (w 0x12443ab802d0302 0xbec0be40db82da 0x5f619881411612 0x50c0928c1f0ff1)) (q (w 0x1b5c086817d00fe 0x1d5c01680db0a0e 0x2064408816d0922 0x47a06dc8110cf2) (w 0xa7405b411f832a 0x8e401640b7885a 0x145c09a81d0824b 0x1e2c08b8c30826b))))))) (q (q (q (q (q (q (w 0x33428b867301fa 0xb403b8125026a 0xd7404a411781b6 0x4d60568dd2812b) (w 0x1f943d089d91ba5 0x5f659787a482db 0x49425d811f1032 0x45e08b80db0eae)) (q (w 0x1ed440380ad1ba1 0x60638b82c0823f 0x29c452a8661005d 0xac2017c5170d52) (w 0x1a5432541958576 0xd3c17388150232 0x1694584830b0ce6 0x46609b83770686))) (q (q (w 0x29c411f865303bd 0x3340b486f90326 0x2b6c13e8bf9038e 0x1e243f0803701fa) (w 0x6040b988190232 0x12ec28b86a902ba 0x33401740378b4a 0x1fcc056827d0e76)) (q (w 0xddc1a184450f6a 0x6543f0402f848a 0x12ec09b802f100e 0x36c08b8125006e) (w 0xdc0be802d0eae 0x36c09281170eae 0x2d2c16e402f805a 0x2a401a82a31a02)))) (q (q (q (w 0xbec06680eb01de 0x12b429a80e90806 0xef456b80131612 0x145c3ab802f0fee) (w 0x49425d8117026e 0x4e4ef802d01b6 0xbe65485ad0439 0x28dc4d381e50365)) (q (w 0x136c331810f0fa2 0xb4354811b06be 0xde38f84bb0a2e 0x16404a8bc1005d) (w 0x12ec28b86a9077a 0x2f345b6402f8e3e 0x584017803715fe 0x4dc092801302be))) (q (q (w 0xb42d280db022e 0x313c40788170eae 0x1cb440c4013901a 0x29044328828805f) (w 0xde01685a90026 0x4c2c3886510a9 0x206202cc02d0b3e 0x62442640958eb2)) (q (w 0x25403f883b0fd6 0x313c009837905f6 0x2563ab8141005a 0x2b662780d3101d) (w 0x1643b9846110b5 0x2dbc0168593006e 0x36e00986130dd6 0x22a43d780e10fd9))))) (q (q (q (q (w 0x2064016801308c2 0x50c3b0852709ae 0x1bac5b78c4f101e 0x3a605780130c26) (w 0x2dbc03f84611031 0x313c309880f0dd6 0x62207ec02d0026 0x126c07e884d082a)) (q (w 0x1bac5b78c4f101e 0x1d5c07ec0130c26 0x1dcc4234095812a 0x1dcc3f6410f9042) (w 0x25208bc7e50fde 0x1fe204ac8110cf2 0x46615488010ee6 0x2d645dc83c1059d))) (q (q (w 0x25208dc6a90e2a 0x1dc29c409593be 0x1134339897b09ae 0x145c38686c10806) (w 0x254059871b0d52 0x5a66f983430026 0x32941e685b10925 0x5ce229871b0bf2)) (q (w 0x98c0bec3d10309 0xb43f98807000a 0x606009871b0c26 0x161c520864f0049) (w 0x1aa428b80bb0e1a 0x4c059871b005a 0x5cc40f40258b0a 0x164c2d480250996)))) (q (q (q (w 0x2a5a012c013005a 0x2ce38d86a90a2e 0x1faa0b4c16917c9 0x2d6428380fd01d2) (w 0x1ffa074c0131032 0x180c03d40d381a6 0x38406988c10dca 0x146c20185d901d2)) (q (w 0x3f440c8b591772 0x4c30986eb16de 0x5a4237807b8d52 0x3a608d881881a7) (w 0xce2069c9df01a5 0xd845e587a109fe 0x4c5dc80ad12ae 0xd8440340fd81fa))) (q (q (w 0x2b4009411b8fe6 0x24043b087a0815b 0x146c20180ad06c2 0x46c5dc80fd0a0e) (w 0x5a4056c8110026 0x6c2069c46f01a6 0x34a07ecb9d0946 0x34e627880f13be)) (q (w 0x145c354871b0999 0x1c3c2fc818082e7 0x4c38d8b590166 0x6f420a41818a2e) (w 0x3cc0c1830918ea 0x60e28b871b0436 0x4c0c1811b0301 0x5f4002411b805a)))))) (q (q (q (q (q (w 0x1fdc13184c70f42 0x46c0168613139e 0x1c3c2fc81730166 0x5f600985170e36) (w 0x136a0c0c1690fed 0xc941308395026e 0x6040918263098e 0x5cc059802d02fa)) (q (w 0x5a440785170e36 0x2ce00980d3189e 0xd8c13181b70321 0x1c6c3fb836106ba) (w 0x46c4e7802d0026 0x606656802c82e7 0x4c40782750ff2 0x5a40698183989e))) (q (q (w 0x313c407811b0242 0x100a0c2c0d302d2 0x1f9414d803d086a 0x145c38d8275098e) (w 0xd74116818984c6 0xb408d818506c2 0x313c009880f0166 0x20020c2c0d302d2)) (q (w 0x17e402987f912ee 0x25dc3f641918a2e 0x16ac0c883610fca 0x6142fc80bb00a6) (w 0x5a44078517005a 0x2cc0698c4f0026 0x1dcc02c405393be 0x20a201bc013006e)))) (q (q (q (w 0x27a02cc77300ea 0x1dfc42a81cb0ca2 0x16a42c2801300b2 0x1fa2059c02d0b3e) (w 0x34e62788190cae 0xd84013868101b5 0xec08b81191006 0x161400986130dd6)) (q (w 0xb42cf85a90b26 0x3f43f6403b9be6 0x1fe42ea810a81b7 0x1fc2fc87730842) (w 0x16a42c280130922 0x1244f0410b805a 0x2fe4586800702c6 0x9d425d833f000a))) (q (q (w 0x161c52087ef0a2e 0x16a42c986130996 0x14c009871b005a 0x187c68a4119812a) (w 0x2ec21880db103e 0x16a42c281190bf2 0x4c38d802d0b3e 0x2540298c4f004a)) (q (w 0x4dc5b68afe81b7 0x132c5208275067e 0xb4009871b0b26 0x46606d809500a6) (w 0x2ec07ec0fd1079 0x9406d82ab0232 0x16142cf8095189e 0x96009802d00a6))))) (q (q (q (q (w 0x14e009875701d1 0x1fcc3ac81510b85 0x2562a486130dd6 0x25447a852d1031) (w 0x4c40880530686 0x1ea029c46f0eae 0x14c33c807b815a 0x1a43f240539022)) (q (w 0x1fb43f987a112b2 0x215407087ae80d3 0x2543bb802c812b 0xdbc009895700d2) (w 0xb4408807f005a 0x8ba056c053189e 0xb40568811189e 0x11bc03d405380a6))) (q (q (w 0x141c290405380a6 0x2b600989571716 0x14e6278053101d 0x115c0b587151621) (w 0xec42482430f2e 0x16142c985871482 0x8cc009802d00a6 0x6201dc9df004a)) (q (w 0x1dcc03a87f30eae 0x27a029c03b0026 0x153c40c80758d06 0xec00985ab00a6) (w 0x11444ac879480a7 0x17645df863908aa 0x1c545dc81a70806 0x17e40128233005a)))) (q (q (q (w 0x1ddc42a40db8026 0xec121895701b6 0x1fc012802d00a6 0x36e0298c4f005a) (w 0x256419b81f9103d 0x20f447a80ad0066 0xbc40c80d30f22 0x90c02980db0a9e)) (q (w 0x15940128233005a 0x313c009803b0bf2 0x313c03d880e8067 0x14c019881080a7) (w 0xdc4072403393be 0x141c20181b90bb2 0x6b45aa81a70686 0x8cc38a8bb910ca))) (q (q (w 0xca029c5f90d4e 0x45a019c8110cf2 0x16a42b280130166 0x20f203dc02d0b3e) (w 0x1ec3f4881900ea 0xb42cf85850026 0x164029885480eb 0x159407e802e80a7)) (q (w 0xd0c4a2810a805f 0x1a64017803700a6 0x4c62780750556 0x167c2d4803b0ce6) (w 0xb40128033037e 0x43c08a402f8cf2 0xcc2d4859f005e 0xbe009802d0076)))))))) (q (q (q (q (q (q (q (w 0xce3f98d610fd9 0x51a01bc3091031 0xdc26b80f318b6 0xb438d82330536) (w 0xbc00983af004a 0xde01780130202 0x215404a80e30889 0xbc3548033006e)) (q (w 0x2a405b40378026 0x16dc414811f171e 0x1e6c2eb84590c7a 0x14840a0827d10aa) (w 0x4c017871b0466 0x94016824306de 0x1aa401983af006e 0xce01785170026))) (q (q (w 0x2ec03585ab10a9 0xbc00980330bf2 0x20f403788188067 0xbc62780130066) (w 0x5bc05880688067 0x2af201bc54906de 0x15241e8820900ae 0x31d426b82b28077)) (q (w 0x116401d882904ea 0x1ddc290885b0f36 0x4c38d8233006e 0xcc012802d0486) (w 0x182201bc02f0a2e 0x2e3c10182bd0152 0x13440a086390806 0x1e6c47a895908b2)))) (q (q (q (w 0x220c414865f0fe6 0xf3464b806b0e1e 0x145c01b85f90862 0x4c017871b0466) (w 0xcc012802d0486 0x203a019cc4f101e 0xde0178c4f0236 0x132c42880f30611)) (q (w 0x164c2cf807510b6 0x4c01680370066 0xce4ef802f189e 0x1e9c01bcc5b0149) (w 0x8cc016878d0536 0x145c009871b004a 0x175c049403b805e 0x135c105840280a7))) (q (q (w 0xa9c05280c509ea 0x1c6c339878708b2 0x1e0202cc5170d52 0x24c11c4069965e) (w 0x1d5c02c83af0bae 0x1c6c019836f0486 0xbc00980250466 0x2cbc01d406b805a)) (q (w 0x9401682430066 0x1ae03588128077 0x1c02e80491751 0x2fe403c8069161a) (w 0xec13a84530976 0x1641d781e50302 0x4c38d82330eee 0x90c1b780330d92))))) (q (q (q (q (w 0x145c3548025005a 0x49201dc06b005e 0xbc0128233079a 0xee01d80498026) (w 0x20944288053075d 0x16a42cf80bb0fde 0xb401d85850b26 0xbc38d80250466)) (q (w 0xee6f989df0026 0x1e8202cc17302f9 0x1f840a58bcb0312 0x313c407802d0a2e) (w 0x1a6009802f0076 0x48c0a581830f45 0x16401e851700d2 0xec627880f005a))) (q (q (w 0x1e1a034c013005e 0x5b2035c7890246 0xf443f08bcb0312 0x313c4078517005a) (w 0x1be009803b005e 0x48c14d80370241 0x1a4035806f075e 0x1c6c012823307a2)) (q (w 0xb402c85170066 0xbc01d8c4f101e 0x58426d40338026 0x1f9413a833f026e) (w 0x203c016871b0fc2 0xbc62780130076 0xdc00287f6806f 0x4c309803b0066)))) (q (q (q (w 0x2f2a019c9df005e 0x161c520880300a6 0x145c02480330b26 0x313c38d803b101e) (w 0xb40128233005e 0x1a009c80d0026 0x12aa012c041008e 0x1aa458786d7024e)) (q (w 0xfca016c4b908be 0x12cc4688007008a 0x165434686970d9a 0x100c1cd84b908be) (w 0x20443ad8816805f 0x23401880ea8067 0x4405481670966 0xfd42208c57039a))) (q (q (w 0x2fbc0668b4b0c9e 0x12e45d786a916a6 0xc8c201839b08be 0x4c21e802d0e62) (w 0x135c63e831c806f 0x1063e587a48077 0x135c24385131032 0x117c25c8baf0a4e)) (q (w 0x1b346e340458736 0xf6c42987cb0266 0x1160a080448093 0x1f2c293803b0f45) (w 0x12e402288070286 0x100c1cd80370a0e 0x10f43988323005e 0x4c0148033005a)))))) (q (q (q (q (q (w 0x1aa436e40339022 0x9f416a847e806f 0xfb4030403b9696 0x1e52022c27d0602) (w 0x13c418d89b9181e 0x50462e87a480a7 0x1e2202ccd1300a6 0x1b2c19087a30636)) (q (w 0x33425b881900b2 0x2ddc02987a680b3 0x1fe441483070d96 0x14e06684b700b2) (w 0x1b2c3cc831b0f65 0x14c40288271a26 0x33431f80291696 0x10944f9841b020e))) (q (q (w 0x12dc22f81051bca 0x14e35480330026 0x150c214803b0051 0x41c25b84c500a6) (w 0x14e009845f0066 0x1aa41e580770955 0xa421f801308be 0x16c0ad405980a6)) (q (w 0xb2a030c267004a 0x1e4a034c6a901be 0x1b2c19087ad00c2 0x2d2c0668059130a) (w 0xd8416b806901ae 0x202c40b802900a6 0x10fc03480d7044e 0x4c014836105ae)))) (q (q (q (w 0x1aa4022405980a6 0x10a4014804585b2 0x4c029805900c3 0x16662f87b480a7) (w 0x2a46558c8b0f5d 0xb402c87cb0eda 0x205c408845f019a 0xa45a584410046)) (q (w 0x12e421e86a916a6 0x132034c01300a6 0x25c46886c10a8e 0x1a42148595005e) (w 0x10f40168b2d0956 0x1aa402980230972 0x84a017c01308be 0x320a026c6a90d0a))) (q (q (w 0x1aa45a584b511de 0x2bd42014053862a 0x117460685e51702 0xf1c089800705f6) (w 0x14c25a834311ea 0x2d1c22f86a91696 0xbc02886850d76 0x2ea2034c0131ae6)) (q (w 0x11745a181e504ba 0x26143c6808d0222 0x3c201845b09aa 0x2f45c083a9002a) (w 0x5640178051168e 0xa403480010d76 0x4c6b9845f0d0a 0x1ac4c287a680d7))))) (q (q (q (q (w 0x19d45a386a9180a 0x4c0178029062a 0x20a2035c8110fee 0x2d1c035884d130a) (w 0x2d0a035c013005e 0x234088845d0196 0x100c22d879909aa 0xea400a800f1726)) (q (w 0x1ecc00080bd1702 0x1aec34280511ae6 0x209c42f8c0500d2 0x1aa4035884b100a) (w 0xc5433a8b4708be 0x1a60098029005e 0xd0c029817f166d 0x4c017845f05c6))) (q (q (w 0x205c3fb80290d92 0x1dc157406b9022 0xbc22f806b00d2 0xc407740698026) (w 0x2c0078b810d9a 0x5dc0eb8035004a 0x181c06686d104b6 0xb1c03686670c0a)) (q (w 0x10e40298bfb194e 0x117c034836105ae 0x4c014802f062a 0x4c0268818801f) (w 0x8cc0458712804b 0x193c02d815d0686 0x7ec3cc837506f2 0x209c3d98d130282)))) (q (q (q (w 0x30140128307166e 0x33418a8675168e 0x5c43fb804d02fe 0x12dc4c881071696) (w 0x117c0178029001e 0x10da007c6a90026 0x15ec0038703050a 0x15145a5805307be)) (q (w 0x1614544817f0d12 0x1aa40148315001e 0x4c0178b4708be 0x1c060803a801f) (w 0xb542718bfb0c1e 0xa4012c429062a 0x3e009802f001e 0x112446888ed1699))) (q (q (w 0xbe21e84b90882 0x206201dc9230381 0x4c007804d806e 0x16e2a4815480a7) (w 0x204c4718b910335 0x8440f7805b102a 0x504183837906ea 0x14c155800f0c26)) (q (w 0xd841c040538052 0x14c3fb80770e3a 0x14e4088029001e 0x213202dc6950d6d) (w 0x1f5c295405980b2 0xc4408842f0026 0xe8c02583fb08ae 0x2c340668007005e))))))) (q (q (q (q (q (q (w 0x12e45a98b2d0956 0x117c35480531812 0x14e0148013001e 0x206440882e30fed) (w 0xc542bd804f0686 0x14c2fc83eb0346 0x4c00780370d52 0x5ec5a540378052)) (q (w 0x10a42a180f7054a 0x14e27182d504fa 0x4c01480370246 0x1b1a01bc00f0d52) (w 0x94c11883cf0006 0x246438484f10d86 0x117c08282870bfe 0x1aa425b81070046))) (q (q (w 0xfac05d40038e36 0x174023808e80d3 0x94c24e81630d8e 0xc1b288f506c2) (w 0xeac143856f020e 0x13143c7802b0e36 0x246427886a91bca 0x8c22f8069020a)) (q (w 0x540474003896e 0x18c11881d50766 0x94c3aa834102c6 0xc07f86c30a86) (w 0x17fc48c870909e2 0xa1c015878f07fa 0x15bc0348105070a 0x8c25b84c51bca)))) (q (q (q (w 0x1aa400780370e36 0x4e2001c01308be 0x8e4001400f8d12 0x3340178058802b) (w 0x12e40168b530956 0x54009845f0d52 0x12ac01780408057 0x117c35480150972)) (q (w 0xa015c02b0026 0xac410802d995a 0x8436683b8806f 0xac01b84b9087a) (w 0x8600180130052 0xae3e58cb10f5d 0x33404388f500b5 0x5045c780ef0152))) (q (q (w 0x1d9c42f880510b2 0x124403f803d03d2 0x13400185a904fa 0x84014880b0026) (w 0x1fc1c38316806f 0x8401b80030922 0x9f43948b4a808f 0x11c3f987df0fa2)) (q (w 0x124401b807f070e 0x8400180130dd6 0x2cb404b807e806f 0x1aa424880370972) (w 0x84001801308be 0xa042a3803a806f 0x25c01785430b7a 0x165459684ab11a2))))) (q (q (q (q (w 0x117c35484b9168e 0xdc36480150852 0x5640880210026 0x952010c4b9007d) (w 0x4c00a8023005a 0x2a946728826806f 0x315c32786891046 0x12dc22f899115ce)) (q (w 0xee01180711052 0xd0c1d6804f051d 0x109465883751046 0xc1c0a0803b020a) (w 0x1c3548de50006 0x117c262810701ae 0x20a43378037096e 0x540118071005a))) (q (q (w 0x2b9c62b403b8026 0xd8411382ed0c9e 0x35c003871f13ee 0x12dc22f84c5020e) (w 0x7fc0518826807f 0x3c573826f00ae 0xfe42a1857f0f4e 0xfc3fc803b0852)) (q (w 0x35c003802d1052 0x12dc2628071006e 0xc00a8023020e 0x1fc2001c01308be) (w 0x2ffc0a4800f983e 0x4c3f587f30fc2 0x146c20185170a0e 0x3a00ac0030a3a)))) (q (q (q (w 0x1c64096400f8286 0x27a437d8aae805b 0xb943338283063e 0x26c5ff849f0942) (w 0x147428d840309f2 0xe7417240378d0a 0x315c4938c1d1696 0xc5402880370912)) (q (w 0x13e4016809b0066 0x4c22f868517fe 0x147428d84030a2e 0xa440c83d10006) (w 0x2e04207807c805b 0x33c1a580eb0152 0x146c20184f90d76 0x50400980030a3a))) (q (q (w 0x1f746c98804806f 0x43427c8015006e 0x145c28386eb17fe 0xc28e851b0806) (w 0xb423180130852 0x540228052802b 0x1aa4009802d0852 0x141c00787ea802b)) (q (w 0x2042007c0030a2e 0x205a016c0030a2e 0xc2838143183e 0xde00185171022) (w 0xee0f7834f0a99 0xc1c08983791722 0x184c0a18b7f0fee 0xdc00a80030a0e)))))) (q (q (q (q (q (w 0xfe00185171022 0xb414489fd0081 0xd84134871d0722 0xa401b803f05ae) (w 0x277c0074015802a 0x5428b8033004a 0x1a007c0130006 0xa2406b83c30182)) (q (w 0x1a3c38286f70606 0xb5427180c70a8e 0x1aa400784a50052 0x147428d840308be) (w 0x4c00a84290006 0x4c00a8060801f 0x2ffc40c400f801e 0xc28e851b0806))) (q (q (w 0x32b400740158026 0x20a42388222804b 0x94001851d0026 0x94405402d8e3a) (w 0xfec6048032806f 0x3c406680350ac6 0x10bc24380a901d6 0x141c293852909ae)) (q (w 0x100c1cd84b90a2e 0x4c001851d0a36 0xfbc28986868067 0xfc4169804b080e) (w 0x117c1de856307ee 0xda01fc39b0972 0xac40c40338066 0x3ac06684b1005e)))) (q (q (q (w 0x135c09984870152 0x141c22f86a90a4e 0xdc1cd8b0f0972 0x147428d84030066) (w 0x205a015c0130006 0xd41fd8c09166e 0x4cc24380a901e2 0x149c29484d7085e)) (q (w 0xe6c58784b90a0e 0x147428d8403006e 0x2cd2019c0130006 0x1f2c1f8802f1ada) (w 0x124016844b002e 0xe6c0198585007e 0x4c01b84b9161e 0xc28e851b0806))) (q (q (w 0x52012c02b004a 0xfec017840b0082 0x33401a85630962 0x121c05480eb01e2) (w 0x14a426b842f0266 0x141c22f86a90a4e 0xdc1cd84b9004a 0xc28e851b0806)) (q (w 0x19400340158026 0x1a5c05f84b311a2 0x2c3c1cd823b0d1a 0x10a401b84b90b2a) (w 0x117c3548143002a 0x146c20185170026 0x145c40880030a3a 0x5640d80038006))))) (q (q (q (q (w 0x96391832f15f9 0x17da015c1a11519 0xfac2e9854502f2 0x100c2a3809c805b) (w 0x9e40cb8b0f0266 0x117c34386fd0186 0x1c8408e856e805f 0x19f2019c8fb0376)) (q (w 0x7d4201403793ca 0xfe39083ff0132 0x201a020cd09198d 0x1163fd87ff09b2) (w 0x121462b8c65005d 0x1a1422f84b9115e 0xb5c5d3402f8d62 0x14541c64047849e))) (q (q (w 0xb5c4ad40498a22 0xb1c01583908097 0x10ac60a402b85ae 0x814103801f0122) (w 0x584519839718f2 0xfa00fc72708b2 0x13625b84ef0092 0x26447c8b4d0769)) (q (w 0x14ba027c4bb0e42 0xf5c2bd4051814e 0x357a029c545062a 0x15e19784fd008e) (w 0x10e6d180430805 0x166415801710ad 0x205a02dc50d0c8d 0x37ca02ec811130a)))) (q (q (q (w 0x1ab421940618006 0x24033878680c7 0x1964f184b70e4a 0x30144938c1d0f49) (w 0x203447d80650fee 0x206415586b1062a 0xa440a80770eae 0x203c2d1805d0cea)) (q (w 0x19614a87fc80bb 0x10202eccad00b9 0x15141eb82731696 0x1ac418a858102fe) (w 0xa440a881b166e 0x323c40786c90b46 0x1061e8823900ba 0x210a02ec2ef106d))) (q (q (w 0x168c6e7406580ca 0x203a020c81b0082 0x10662780410006 0x19e3d887390f2d) (w 0x1a6078812b01d9 0x722020c041102d 0x1ae3588be31696 0x1b642e800f107d)) (q (w 0x341ef86670519 0x9a416b81d303b2 0x1a006c31507d6 0x35cc00d806f9aea) (w 0x30143c582f50f4a 0x1fdc5c98927006a 0x19d403b83d91022 0xc5410c82ab00c6))))))))) (q (q (q (q (q (q (q (w 0x206440a800d07d6 0x203c64780290082 0x1b1c01b82b48037 0x6ec2778be30d0a) (w 0xf44390806b0066 0xd622f84b70082 0x18c18a86eb1032 0x10440a800d0556)) (q (w 0x203c014801b191e 0x2114342809e8037 0x323c1f580151086 0xc41f403780da) (w 0x6c01b406390ba 0x32da00dc0410052 0x1d1c14283df171a 0x371407c85450ba6))) (q (q (w 0x1ab42c283d105a2 0xf4c46a40378d0a 0xb2035c15701e2 0x211c3d6854516ba) (w 0x2a403b8488805b 0x30146b9802d00d6 0x206410c8685006e 0x117c0148315001a)) (q (w 0x19d42ce85850d5a 0xb6020801b102a 0x17ec0f58dbd0b2d 0x1abc0298b5d0572) (w 0x32dc1d3869f0fd2 0x1a142a285d306b6 0x16140168843107a 0x10400d88150b3a)))) (q (q (q (w 0x1afc129402d991e 0x30346c88c010c7a 0x2ad42778be3009a 0xf440c786850e42) (w 0x20201bc8190b0a 0xe0a029c721010a 0x1e5413581c514f6 0x371460281530f5e)) (q (w 0x2b1418a800d0432 0x1ab40298ac70d3e 0x16141e8818f0e42 0xdc40c86750b3a) (w 0x6c0208815005a 0x28e42118b70805b 0x1aec38a883d192e 0x210a01bc81b0006))) (q (q (w 0xf4401b8863001e 0xc421400f8b3a 0x3c031403790c6 0x3e020801b005a) (w 0x1ed400f87390f35 0x6e134804b05ae 0x3e6568c4f001d 0xb618885cd1849)) (q (w 0x203c00685530fed 0x1040148811102a 0x14e1e88239001e 0xb5c006801f00cd) (w 0x203c3fb82690096 0x309c01480530082 0x27541e88239001e 0x202400187fc801b))))) (q (q (q (q (w 0x19e00a880e80a7 0x1cc40a406b801a 0x205413887f680db 0x206c374806d0e36) (w 0x36035800d0082 0x2e441ba803b06f1 0xc1c06881411a26 0x3c0208613001a)) (q (w 0xaa006ccad00d6 0x334014800f98f2 0x9a4640814301d6 0x93426b83390e46) (w 0xd0c012402b8082 0x11c35987870de6 0xa64015832f197e 0x2dfc34f86950d0a))) (q (q (w 0x3412684d70a1a 0x323c40c80410e46 0x17c00740258fee 0x4243658165019a) (w 0xb5c60586b104d2 0x15c3d6400f88be 0x1fac6478685001e 0x213441d8c890ffe)) (q (w 0x3e020869f004a 0x1fca012c0090051 0x10434f80250036 0x13bc01f400f801e) (w 0x3c3fb401b896e 0x85c0cd400f80ce 0x19d413b80550ada 0x1a7c35a86950b22)))) (q (q (q (w 0xb5c0c9805a804b 0x203c2c0856d0d62 0x3c34a85910052 0xd6445d402b801a) (w 0xac408403b8be6 0x1f9c02587a88057 0x15bc0af87a4807f 0x9405780ab007e)) (q (w 0xac40787270d3e 0x1fdc007800d0082 0xd44628400f80ce 0x141c35c4025829a) (w 0x15b422f84af0336 0x1d5c407880d0d62 0x334012802900ee 0x16440ab80eb19e6))) (q (q (w 0xd2012c69f0d2a 0x20342b686b10326 0x20443ab880f1032 0x1a542c880250052) (w 0x1bac007836f001a 0x1e9422f88de801b 0x323c03b880f1032 0x309c00680ab0152)) (q (w 0x32b46278067001e 0x35c1428c7a801b 0x2442a400f8d62 0x1744174025908e) (w 0x132c01188328057 0xc4304035904a 0xf8c406403f9082 0xef44fa8757041e)))))) (q (q (q (q (q (w 0x205403b880b101e 0x27d407a40418052 0x23e41358162808f 0x1ccc39080330ade) (w 0xce22f85851512 0xba020c00d0081 0x24fa025c7a1172a 0x65c6b940558b1e)) (q (w 0x42462f802f019a 0xbe35884b908be 0x1ba02bc593127d 0xbc5d7804b06f6) (w 0x117c01480771016 0x19c647800d13be 0x271a017cdf30922 0xa5c410404b8026))) (q (q (w 0x134019405b8ff2 0x2032019c4b70046 0x204402fc80f0046 0x1ae627880b0eae) (w 0x20ac42780231071 0xbc035406d8006 0x102017c819001a 0xc415406b8dd2)) (q (w 0xc3d5406f903e 0x4c41c40718f6e 0x204c0cd88e280e7 0x171c134863680eb) (w 0xc440168c251002 0x17bc604801700ea 0x29346ad842f102e 0xec28688d506aa)))) (q (q (q (w 0x1ac405869513be 0x19c647800d005e 0xb42a98066805b 0x1f92016c6e9005e) (w 0x1f9a01dc7f9000a 0xea035c7e90046 0x8c3fd40758d3e 0x1603580050ffa)) (q (w 0x204403a869f0eae 0xb4006804100aa 0xba016cc4f00ce 0x202a016c02d184e) (w 0xb4033404180be 0x11b4020402d989e 0x11e1de80468083 0x17e40b80171969))) (q (q (w 0x1dc40780470699 0x184c02a88150052 0x1bac364867500be 0x202c017802d191e) (w 0x313c03389d5001a 0x3ec1128610801b 0xc343948088805b 0x3413e82d509c6)) (q (w 0xcea023c029005f 0x4fc1d083e71a36 0x340f982d504fa 0xdd45d080ea80ab) (w 0x120405481410342 0x7cc1868c9505f6 0x277c2a7850f05aa 0x3440c813f008e))))) (q (q (q (q (w 0x1641ab801c808f 0xc2368549009a 0x151419440038556 0xe8404b84b90d5a) (w 0x16942c98a9f10b2 0x1f8a00ec00d0b0a 0xd5c037404d8206 0xbda026cc4f009a)) (q (w 0x2fc02187930062 0xe8404b84b90152 0x3401187e3161e 0xd435682f28063) (w 0x12dc49f80b90092 0x209c41088fb09de 0x74026806d0062 0x11c40c846d0006))) (q (q (w 0x34c43c34003801a 0x2a45d780430062 0x2c3c1d080970972 0x202c006845f0fc6) (w 0x32b440c80470006 0xe627880f008e 0x3428781870275 0xc660c8002803b)) (q (w 0x3414080b90549 0x2a426b87c6806b 0x1f8c09980970972 0x341d0846d00da) (w 0x207c66b87a68087 0x774110837e808f 0x340d282d503b2 0x136017880e8093)))) (q (q (q (w 0x1aac27082210591 0x7844f187b70f02 0x69416a827d0f62 0x1346a28cd7001a) (w 0xc3405f80a9008e 0xbc0c581a500aa 0x1241e780030032 0x1ca42168035000e)) (q (w 0x4fc0f9827d05aa 0x1c0248585001a 0xb540f980350e52 0x3413e842d027e) (w 0xd600b880a805f 0x3405f87e3101d 0xa40178cad1016 0x205c05187a4808f))) (q (q (w 0x165409d40498006 0x343d587a70f46 0x66417d86a4809b 0x1bbc51b80dd0326) (w 0xcac4228ab70d56 0x14c02182350fa2 0x9f400c803100c6 0x2aa4283814f09ba)) (q (w 0x1ba018c00d0006 0xc26e8031028a 0xd40178049009a 0x8600680208007) (w 0x8601080411075 0xc01080411041 0xa40178047195a 0x5c42c4003989e))))))) (q (q (q (q (q (q (w 0xc2d285931482 0x340148019005e 0x13741c580d48007 0xa9200bc00d0192) (w 0x343e84021801a 0xc60068324805f 0x2e201ac00d053d 0x340604041801a)) (q (w 0x11e00684288087 0x9f2024c00d0859 0x3439a404d801a 0x166006844e80ab) (w 0x11f202fc00d0e0d 0x342404063801a 0x1b6006848c80d7 0x9ea037c00d0929))) (q (q (w 0x3424b4075801a 0x1ee00684d280f3 0x78a03ec00d0a09 0x3403f4081801a) (w 0x21600683ec80ff 0x150a043c00d0af1 0x342c64089801a 0x236006859a8117)) (q (w 0x1742047c00d0b89 0x342f44091801a 0x25600685ec8127 0x19fa04bc00d0c45) (w 0x340cc4099801a 0x27600682348137 0x6204fc00d01ed 0x341c44019801a)))) (q (q (q (w 0x296006860e8147 0x2d2013c00d004d 0x3419540a7801a 0x2b6006838a8157) (w 0x4f2057c00d0df1 0x3409f40b1801a 0x2d600682d88167 0x5ea05bc00d084d)) (q (w 0x3416a40b9801a 0x2f600681748177 0xc3205fc00d03e5 0x3409d40c1801a) (w 0x31600683dc8187 0x922063c00d0665 0x3427140c9801a 0x3600683008197))) (q (q (w 0x211202dc05b1051 0x33426f40cf8026 0x2fc17d804d01d6 0x50405d80c10152) (w 0x34601486b10052 0x1ad45178de31a31 0x356001880c81a7 0x13404580a7000d)) (q (w 0x29e01480bb0182 0x12a06dc00b0339 0x2fc17d80030ea2 0x2d2a068c0d10052) (w 0x68403682c901b6 0x36e35880bb009a 0x36c0358b2f100d 0x3405387fb0f46))))) (q (q (q (q (w 0x2cc00186b10196 0xa405f80bb0182 0x202053cdf301a2 0x20628683551716) (w 0x2ae45f0823d1022 0x1bac00c8b49068e 0x29c014814101aa 0xb2059c49100ce)) (q (w 0x6417c8c6d0b6e 0x1acc20c402d8052 0x1bac0168238817f 0x2cc40b8819014e) (w 0x23401684988183 0xc009803f006e 0x2cc06a84910282 0x29a009c0c1014e))) (q (q (w 0x4e00a8013185e 0x563a980750b01 0x50417f8619068e 0x19c01482ab014e) (w 0x203a009c0130922 0xc025801313aa 0x2843d440138026 0x364003808b00de)) (q (w 0x3c358807b019a 0x20b404e802f0156 0xa402680030ff6 0x4c3fb402d8026) (w 0x1c054806e806f 0xf406680d901da 0x2ac0078027016e 0x29c014804d005e)))) (q (q (q (w 0xbec06940278fee 0x30c04580851032 0x203c01b802f003a 0xb4014804d0092) (w 0x1ac40098026803b 0x4c43da40278052 0x2dc06180cd0116 0x13401b802f0012)) (q (w 0x1e0201fc0290d62 0x8a459780eb1312 0x6cc0548247043e 0x1bc008800b0326) (w 0xb2406680d90116 0x27401780b70186 0x9c2d2803f006e 0x64026880f0d62))) (q (q (w 0xb400e80a70052 0x4c4038400b989e 0x33406c80070116 0xbc055800f016e) (w 0x13406780530d62 0x2c03980130052 0x1f9a001cc4f0006 0x214003400b86ae)) (q (w 0x1222008c0470136 0x2bec06584d70112 0x11c22f807700fe 0x4e40680030282) (w 0x11c02180b90041 0x203c00980288033 0x10406b809e8027 0x2ec0658019000e)))))) (q (q (q (q (q (w 0x763588047009a 0x72009c0131021 0x1fec3ff87fd00fe 0x4e00180290026) (w 0x1d4437a81f10101 0x5043498b571266 0x1a010c0130a1a 0x2042013c09700b2)) (q (w 0x11412640218042 0x2ec3ff846d004e 0x1d8c3d1402d8196 0x843ff807f005a) (w 0x203c00180290026 0x96c05e81d68027 0x340084021816a 0x2d402686b10196))) (q (q (w 0xde0098029005b 0x21463d802713b5 0x1ac4065807d018e 0xfe02a80b5009a) (w 0x1e401b88370016 0x2e54043400b8026 0x8345bf8786806f 0xdc3f28b1f0686)) (q (w 0xd5c3d0850d015a 0xde60c802d016a 0x2f405c800f000d 0x932007c0cb016a) (w 0x1f9c065800f002e 0x2c01b80b506ae 0xc03f88110026 0x944126400b9022)))) (q (q (q (w 0xde145824c802f 0x32c00780af0069 0xdc05a80ad002e 0xfc014401788da) (w 0xd5c236801716e6 0x2e40880130016 0x2c408800300fd 0x902005c9d5101e)) (q (w 0x5e00180138d92 0x31d201bc0031025 0x12ec2298c0900a2 0x6e001801b0e42) (w 0x94c28a8a590131 0x1b8200dc04f0036 0x2c3908b73017e 0xc41b680c4807f))) (q (q (w 0x152c2e3803e8063 0x1d4411982fb1032 0x114c338835317c2 0xc544ff403f8016) (w 0x119c06b8bfb011e 0x32c0638085000e 0x2dcc02686b10176 0x206401480078006)) (q (w 0x8e2020c75105f6 0xfe0208037007e 0x25fa00dc7210035 0xc5401380a5132a) (w 0x2b1c0a080bb0196 0x6c0198ac51ade 0x16142ce859f1032 0xdbc01b800b007e))))) (q (q (q (q (w 0x5200dc00313be 0x5045f08b911672 0xdc35a86930cee 0xaa00ac01b13be) (w 0x6e291805b0046 0x6ea00ec01d0fc1 0x7401687f300aa 0xbc35880948047)) (q (w 0x33447d88070fe6 0xf45c780ef0152 0x6c2b781370046 0x1bac67b802b00f2) (w 0x1200dc00b0a46 0x743fd400587a2 0x432e8278803b 0x25d45e280c907d6))) (q (q (w 0x4bc03485ef0152 0x1e1c1908039019a 0x15bc01681610062 0x1bac023845f096e) (w 0x2c39386b50d92 0x60018269016a 0x39c01a80a900d1 0x1ac4007801f001a)) (q (w 0x2d413480010fce 0x32b400d800b003a 0x5400580050076 0x601b867113be) (w 0x1ac048824b00d9 0x1f8435880bb000e 0xab43fb4005900e 0x203c0008693002a)))) (q (q (q (w 0x50439f80068003 0x27540008816800f 0x3e100818c8003 0x461780071031) (w 0x4c00040078052 0x1e40780070006 0x200401289df0fd9 0x82009c0030a46)) (q (w 0x1400680a300c6 0x2945a5801900ba 0x1ac402682ab0016 0x1dac00040058176) (w 0x1fdc004885a801b 0x140c98315001a 0x2c03280130052 0x402b8005800e))) (q (q (w 0x34040418402801b 0x6bc04280630ca6 0x12ec56b83bd13ea 0x56358804d0016) (w 0x2c4049800f0251 0x4d400187b5015e 0x2bb43cd84d702c2 0x17400a805b0b4e)) (q (w 0x70c146805f0022 0x1fdc004802f10b6 0x40028523001a 0xa402682ab0026) (w 0x5c003800b00ca 0x18440d8c4f0002 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h60 h64 h76 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716612 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z2841⟩,⟨Z359,(R u121 Z1271 121),Z2161,(R u57 Z2956 57)⟩,⟨(R (R Z666 u69 69) u79 79),Z1507,Z2377,Z3251⟩,⟨Z926,Z1638,Z2645,Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4105,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z447 65),Z1336,Z2203,(R u57 Z3013 57)⟩,⟨Z719,Z1533,(R Z2434 u79 79),Z3304⟩,⟨Z967,Z1752,Z2663,Z3945⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,Z1196,Z2044,(R u57 Z2915 57)⟩,⟨Z505,Z1379,(R (R Z2275 u76 76) u124 124),(R u121 Z3143 121)⟩,⟨(R u15 (R u12 Z783 12) 15),Z1552,Z2486,Z3488⟩,⟨Z1001,Z1801,(R Z2695 u124 124),Z4023⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,Z1222,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨(R (R Z563 u76 76) u79 79),(R u21 Z1449 21),Z2356,Z3206⟩,⟨Z823,Z1586,Z2592,Z3557⟩,⟨Z1041,Z1846,Z2797,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2851⟩,⟨Z396,(R Z1282 u81 81),Z2166,(R u121 Z2980 121)⟩,⟨Z671,Z1514,Z2388,Z3258⟩,⟨(R Z930 u81 81),Z1646,(R u60 Z2649 60),Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z2897⟩,⟨Z459,Z1340,Z2214,(R u121 Z3037 121)⟩,⟨Z723,Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3311 u124 124)⟩,⟨Z972,Z1756,(R u60 Z2667 60),Z3950⟩⟩,⟨⟨⟨Z180,Z4134,Z180,Z180⟩,Z1202,Z2048,(R u57 Z2925 57)⟩,⟨(R Z509 u76 76),Z1389,(R u101 Z2311 101),Z3158⟩,⟨(R u15 Z787 15),Z1558,Z2541,Z3500⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1813 u97 97),Z2764,Z4027⟩⟩,⟨⟨Z293,Z1226,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u85 Z1475 85),Z2362,Z3210⟩,⟨Z883,(R Z1600 u79 79),(R (R Z2616 u49 49) u179 179),Z3690⟩,⟨(R u85 Z1066 85),Z1851,(R Z2802 u117 117),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u33 Z4085 33),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R Z2858 u117 117)⟩,⟨Z403,(R (R Z1310 u28 28) u154 154),Z2170,Z2999⟩,⟨Z700,Z1518,Z2409,Z3262⟩,⟨(R Z934 u81 81),Z1654,(R u60 Z2655 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2028,Z2903⟩,⟨Z478,(R (R Z1364 u28 28) u155 155),Z2220,(R u121 Z3041 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1543,Z2468,(R Z3316 u124 124)⟩,⟨(R Z983 u81 81),(R Z1760 u97 97),Z2679,Z3954⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4141,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1214,Z2053,(R u121 Z2932 121)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1393,(R u101 Z2320 101),(R (R Z3179 u64 64) u190 190)⟩,⟨Z793,Z1562,(R (R (R Z2566 u34 34) u49 49) u178 178),Z3519⟩,⟨Z1027,Z1818,(R (R Z2777 u38 38) u53 53),Z4034⟩⟩,⟨⟨Z300,Z1231,(R (R (R Z2140 u41 41) u44 44) u170 170),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2368,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z906 u2 2) u17 17),Z1620,Z2626,Z3811⟩,⟨(R u21 Z1078 21),Z1865,Z2811,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u33 Z4099 33),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z1957,Z2872⟩,⟨(R u65 Z437 65),Z1325,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z705,Z1527,Z2416,Z3294⟩,⟨Z954,Z1658,Z2659,Z3914⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4123,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1190,(R (R Z2034 u38 38) u39 39),Z2909⟩,⟨Z495,Z1372,Z2251,(R u57 Z3118 57)⟩,⟨(R u15 (R u12 Z778 12) 15),Z1547,Z2482,Z3380⟩,⟨Z990,Z1797,Z2686,Z4017⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z4150,(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,Z1218,Z2057,(R u121 Z2936 121)⟩,⟨Z558,Z1431,Z2341,(R (R Z3184 u64 64) u190 190)⟩,⟨Z797,(R u15 Z1573 15),Z2588,Z3525⟩,⟨Z1037,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z2793,Z4039⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u57 Z1248 57),Z2152,(R u57 Z2952 57)⟩,⟨Z651,Z1496,Z2372,Z3241⟩,⟨Z922,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2641,Z3825⟩,⟨(R u85 Z1103 85),Z1869,Z2837,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842⟩,⟨Z360,(R u121 Z1274 121),Z2163,(R u121 Z2977 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1511,Z2379,Z3252⟩,⟨Z927,Z1640,Z2646,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u101 Z1995 101),Z2886⟩,⟨(R u65 Z449 65),Z1337,Z2205,(R u57 Z3014 57)⟩,⟨Z720,Z1536,Z2435,Z3305⟩,⟨Z969,Z1753,(R u60 Z2664 60),Z3946⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,Z1199,Z2045,(R u57 Z2918 57)⟩,⟨(R Z506 u76 76),Z1381,(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨(R u15 (R u12 Z784 12) 15),Z1553,Z2487,Z3491⟩,⟨(R (R Z1011 u28 28) u148 148),Z1808,(R Z2697 u124 124),Z4024⟩⟩,⟨⟨⟨Z290,Z4167,Z290,Z290⟩,Z1223,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R u12 Z567 12),(R u21 Z1452 21),Z2358,Z3207⟩,⟨(R (R Z824 u76 76) u79 79),Z1588,Z2593,Z3601⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1847,Z2798,(R u33 Z4051 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u33 Z4079 33),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u101 Z1935 101),(R Z2853 u117 117)⟩,⟨Z400,Z1288,Z2167,(R u121 Z2981 121)⟩,⟨(R Z692 u142 142),Z1515,(R u15 Z2389 15),Z3259⟩,⟨(R Z931 u81 81),Z1649,Z2650,(R u33 Z3904 33)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2899⟩,⟨(R u12 Z471 12),Z1341,Z2217,(R u121 Z3038 121)⟩,⟨(R u15 Z730 15),Z1540,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3312 u124 124)⟩,⟨Z979,Z1757,Z2674,Z3951⟩⟩,⟨⟨⟨Z183,Z4137,Z183,Z183⟩,Z1205,Z2049,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u185 185)⟩,⟨(R Z511 u76 76),Z1390,(R u101 Z2313 101),Z3166⟩,⟨(R u12 Z788 12),(R u15 Z1559 15),(R (R (R Z2562 u34 34) u49 49) u178 178),Z3501⟩,⟨Z1017,(R Z1814 u97 97),Z2766,Z4030⟩⟩,⟨⟨(R Z296 u69 69),Z1227,(R Z2112 u97 97),(R u121 Z2945 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2365,Z3211⟩,⟨Z898,(R Z1603 u79 79),(R (R (R Z2617 u35 35) u49 49) u179 179),Z3694⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1854,(R Z2803 u117 117),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u33 Z4087 33),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1132 21),(R u101 Z1939 101),Z2859⟩,⟨Z404,(R (R Z1311 u28 28) u154 154),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z702,Z1519,Z2411,Z3263⟩,⟨Z936,Z1655,(R u60 Z2656 60),Z3909⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,Z1182,Z2029,Z2906⟩,⟨(R (R Z484 u2 2) u9 9),(R (R Z1365 u28 28) u155 155),Z2221,Z3105⟩,⟨(R (R u15 Z746 15) u143 143),Z1544,Z2471,Z3328⟩,⟨(R Z985 u81 81),(R Z1761 u97 97),Z2680,Z3957⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4144,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1215,Z2054,(R u121 Z2933 121)⟩,⟨(R u12 Z522 12),Z1421,(R u101 Z2322 101),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u12 Z794 12),(R u15 Z1563 15),Z2573,Z3521⟩,⟨Z1029,Z1837,Z2790,Z4035⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),Z1235,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u170 170),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z618,(R u85 Z1488 85),Z2369,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z908 u2 2) u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2630,Z3817⟩,⟨(R u21 Z1080 21),Z1866,Z2824,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u33 Z4101 33),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2875⟩,⟨(R u65 Z440 65),Z1326,(R (R (R Z2196 u35 35) u41 41) u171 171),(R u57 Z3010 57)⟩,⟨Z706,Z1529,Z2420,Z3298⟩,⟨(R (R Z957 u3 3) u17 17),Z1749,Z2660,Z3916⟩⟩,⟨⟨⟨Z160,Z4124,Z160,Z160⟩,Z1191,(R (R Z2035 u38 38) u39 39),Z2910⟩,⟨Z502,Z1373,Z2254,(R u121 Z3132 121)⟩,⟨(R u15 Z780 15),Z1549,Z2483,Z3384⟩,⟨Z992,Z1798,Z2689,Z4019⟩⟩,⟨⟨⟨Z284,Z4152,Z284,Z284⟩,Z1219,Z2058,(R u121 Z2937 121)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1444 u76 76) u124 124),Z2342,Z3192⟩,⟨Z817,Z1580,Z2589,Z3545⟩,⟨Z1038,(R (R (R Z1843 u35 35) u44 44) u164 164),Z2794,Z4040⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z1256 u9 9) u17 17),Z2154,(R u57 Z2953 57)⟩,⟨Z654,Z1500,Z2373,Z3245⟩,⟨Z923,Z1634,Z2642,Z3854⟩,⟨(R u85 Z1104 85),Z1870,Z2838,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z2849⟩,⟨Z366,(R u121 Z1277 121),Z2164,(R u121 Z2978 121)⟩,⟨(R Z669 u69 69),Z1512,Z2380,Z3253⟩,⟨Z928,Z1642,Z2647,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2887⟩,⟨(R u65 Z450 65),Z1338,Z2207,(R u57 Z3015 57)⟩,⟨Z721,Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3306⟩,⟨Z970,Z1754,(R u60 Z2665 60),(R u33 Z3947 33)⟩⟩,⟨⟨⟨Z177,Z4132,Z177,Z177⟩,Z1200,Z2046,(R u57 Z2919 57)⟩,⟨(R Z507 u76 76),Z1384,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨(R u15 Z785 15),(R u15 Z1556 15),(R u121 Z2516 121),Z3495⟩,⟨(R (R Z1013 u28 28) u148 148),Z1810,(R Z2699 u124 124),Z4025⟩⟩,⟨⟨Z291,Z1224,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R u12 Z576 12),(R u21 Z1456 21),Z2359,Z3208⟩,⟨(R (R Z825 u76 76) u79 79),Z1592,Z2594,Z3602⟩,⟨(R u85 Z1060 85),Z1848,Z2799,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u33 Z4081 33),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u101 Z1936 101),(R Z2855 u117 117)⟩,⟨Z401,Z1305,Z2168,(R u121 Z2982 121)⟩,⟨(R Z693 u142 142),Z1516,(R u15 Z2392 15),Z3260⟩,⟨(R Z932 u81 81),Z1651,Z2651,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2009,Z2900⟩,⟨(R u12 Z472 12),(R (R Z1362 u28 28) u155 155),Z2218,(R u121 Z3039 121)⟩,⟨(R u15 Z731 15),Z1541,Z2465,(R Z3313 u124 124)⟩,⟨Z980,Z1758,Z2676,Z3952⟩⟩,⟨⟨⟨Z186,Z4139,Z186,Z186⟩,Z1206,Z2051,(R u121 Z2930 121)⟩,⟨Z512,Z1391,(R u101 Z2316 101),Z3168⟩,⟨(R u12 Z789 12),Z1560,(R (R Z2563 u49 49) u178 178),Z3506⟩,⟨Z1018,(R Z1815 u97 97),Z2771,Z4032⟩⟩,⟨⟨(R Z297 u69 69),Z1228,Z2117,Z2946⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2366,Z3227⟩,⟨Z901,(R Z1605 u79 79),(R (R (R Z2618 u35 35) u49 49) u179 179),Z3696⟩,⟨Z1076,Z1855,(R Z2804 u117 117),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u33 Z4089 33),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u101 Z1940 101),Z2862⟩,⟨Z405,(R (R Z1312 u28 28) u154 154),(R (R (R (R Z2192 u35 35) u41 41) u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z703,Z1521,Z2413,Z3292⟩,⟨Z943,Z1656,Z2657,Z3910⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1187,Z2030,Z2907⟩,⟨Z491,(R (R Z1366 u28 28) u155 155),Z2222,(R u57 Z3106 57)⟩,⟨(R (R u15 Z747 15) u143 143),Z1545,Z2474,Z3357⟩,⟨(R Z988 u81 81),(R Z1763 u97 97),Z2683,Z3959⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4146,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1216,Z2055,(R u121 Z2934 121)⟩,⟨(R u15 Z531 15),Z1422,Z2325,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u12 Z795 12),(R u15 Z1569 15),Z2579,Z3522⟩,⟨Z1035,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z2791,(R u33 Z4036 33)⟩⟩,⟨⟨Z332,(R u57 Z1239 57),(R (R (R Z2143 u34 34) u44 44) u170 170),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R u85 Z1490 85),Z2370,(R (R Z3236 u64 64) u191 191)⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2632,Z3820⟩,⟨(R u21 Z1083 21),Z1867,(R (R Z2829 u39 39) u53 53),Z4064⟩⟩⟩,⟨⟨⟨⟨Z87,Z4103,Z87,Z87⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u65 Z441 65),Z1328,Z2198,(R u57 Z3011 57)⟩,⟨Z709,Z1530,Z2425,Z3299⟩,⟨(R (R Z959 u3 3) u17 17),Z1750,(R u60 Z2661 60),Z3943⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4125,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1193,Z2042,Z2911⟩,⟨Z503,Z1375,Z2260,(R u121 Z3137 121)⟩,⟨(R u15 Z781 15),Z1550,Z2484,Z3415⟩,⟨Z995,Z1799,Z2692,(R u33 Z4020 33)⟩⟩,⟨⟨⟨Z285,Z4153,Z285,Z285⟩,Z1220,Z2060,(R u121 Z2938 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),Z2345,Z3193⟩,⟨Z818,Z1583,Z2590,Z3550⟩,⟨Z1039,(R (R (R Z1844 u34 34) u44 44) u164 164),Z2795,Z4041⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u121 Z1265 121),Z2156,(R u57 Z2954 57)⟩,⟨Z663,Z1501,Z2374,Z3246⟩,⟨Z924,Z1635,Z2643,Z3866⟩,⟨(R u85 Z1106 85),(R u101 Z1889 101),Z2839,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2850⟩,⟨Z384,(R u121 Z1280 121),Z2165,(R u121 Z2979 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1513,Z2382,Z3257⟩,⟨Z929,Z1644,Z2648,Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2888⟩,⟨Z455,Z1339,Z2211,(R u121 Z3036 121)⟩,⟨Z722,Z1538,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3310⟩,⟨Z971,Z1755,Z2666,Z3949⟩⟩,⟨⟨⟨Z179,Z4133,Z179,Z179⟩,Z1201,Z2047,(R u57 Z2922 57)⟩,⟨(R Z508 u76 76),Z1388,(R u101 Z2310 101),(R Z3155 u117 117)⟩,⟨(R u15 Z786 15),Z1557,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3496⟩,⟨(R (R Z1014 u28 28) u148 148),Z1811,Z2753,Z4026⟩⟩,⟨⟨Z292,Z1225,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u21 Z1458 21),Z2361,Z3209⟩,⟨(R (R Z826 u76 76) u79 79),Z1597,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3613⟩,⟨(R u85 Z1062 85),Z1850,(R Z2801 u117 117),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u33 Z4083 33),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R Z2856 u117 117)⟩,⟨Z402,(R (R Z1309 u28 28) u154 154),Z2169,(R Z2998 u124 124)⟩,⟨Z698,Z1517,(R u15 Z2401 15),Z3261⟩,⟨(R Z933 u81 81),Z1653,(R u60 Z2652 60),Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2011,Z2901⟩,⟨(R u12 Z475 12),(R (R Z1363 u28 28) u155 155),Z2219,(R u121 Z3040 121)⟩,⟨(R u15 Z743 15),Z1542,Z2467,(R Z3315 u124 124)⟩,⟨Z982,(R Z1759 u97 97),Z2677,Z3953⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4140,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1213,Z2052,(R u121 Z2931 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1392,(R u101 Z2317 101),Z3178⟩,⟨(R u12 Z790 12),(R u15 Z1561 15),(R (R (R Z2565 u34 34) u49 49) u178 178),Z3517⟩,⟨Z1020,(R Z1817 u97 97),(R (R Z2776 u38 38) u53 53),Z4033⟩⟩,⟨⟨(R Z298 u69 69),Z1230,(R (R (R (R Z2138 u34 34) u41 41) u44 44) u170 170),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2367,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z904 u2 2) u17 17),Z1606,(R (R Z2619 u35 35) u179 179),Z3756⟩,⟨(R u21 Z1077 21),Z1857,Z2806,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u33 Z4095 33),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2869⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u154 154),(R (R (R Z2193 u41 41) u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z704,Z1525,Z2414,Z3293⟩,⟨Z945,Z1657,(R u60 Z2658 60),Z3911⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4122,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1189,Z2031,Z2908⟩,⟨Z492,Z1370,Z2250,(R u57 Z3112 57)⟩,⟨Z777,Z1546,Z2477,Z3375⟩,⟨Z989,Z1796,Z2685,Z3960⟩⟩,⟨⟨⟨Z247,Z4147,Z247,Z247⟩,Z1217,Z2056,(R u121 Z2935 121)⟩,⟨Z554,Z1425,Z2329,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z796 12),(R u15 Z1572 15),Z2580,Z3524⟩,⟨Z1036,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z2792,Z4038⟩⟩,⟨⟨Z333,(R u57 Z1242 57),Z2148,(R u57 Z2951 57)⟩,⟨Z650,(R u85 Z1493 85),Z2371,Z3240⟩,⟨Z921,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3823⟩,⟨(R u21 Z1085 21),Z1868,(R (R Z2830 u39 39) u53 53),(R u33 Z4065 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z443 65),Z1335,Z2201,(R u57 Z3012 57)⟩,⟨Z710,Z1532,(R Z2430 u79 79),Z3300⟩,⟨(R (R Z962 u3 3) u17 17),Z1751,(R u60 Z2662 60),Z3944⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4126,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1195,Z2043,(R u57 Z2914 57)⟩,⟨Z504,Z1376,(R (R Z2273 u76 76) u124 124),(R u121 Z3138 121)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1551,Z2485,Z3447⟩,⟨Z996,Z1800,(R Z2694 u124 124),Z4022⟩⟩,⟨⟨⟨Z287,Z4163,Z287,Z287⟩,Z1221,(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨(R (R Z561 u76 76) u79 79),Z1447,Z2348,Z3205⟩,⟨Z819,Z1584,Z2591,Z3551⟩,⟨Z1040,Z1845,Z2796,Z4048⟩⟩,⟨⟨Z353,(R u121 Z1268 121),Z2160,(R u57 Z2955 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1504,Z2375,Z3247⟩,⟨Z925,Z1637,Z2644,Z3868⟩,⟨(R u85 Z1107 85),(R u101 Z1891 101),Z2840,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
