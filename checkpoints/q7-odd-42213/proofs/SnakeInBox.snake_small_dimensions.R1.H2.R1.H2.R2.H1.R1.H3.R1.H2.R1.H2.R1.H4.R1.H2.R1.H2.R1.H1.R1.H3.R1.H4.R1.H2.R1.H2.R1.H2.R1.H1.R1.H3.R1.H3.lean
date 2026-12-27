import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11806208975238779502624) (lf 2072805) (lf 123158187999296)) (node (lf 117108257235091) (lf 15906611405) (lf 3359031) (lf 138553766936676)) (node (lf 811043) (lf 68725987057749) (lf 131951059927056) (lf 811043)) (node (lf 3959857203) (lf 62129454243881) (lf 14227767331) (lf 3959857203))) (node (node (lf 9463472261) (lf 117111747322053) (lf 14020088513050138345532) (lf 15301640259)) (node (lf 118207768879239) (lf 123709085556937) (lf 3244363) (lf 118207768879239)) (node (lf 56628540137479) (lf 9298154428528259072156) (lf 123155503644696) (lf 56628540137479)) (node (lf 12953510069) (lf 132506789388489) (lf 16912449571) (lf 12953510069))) (node (node (lf 22541666230281) (lf 118211393151111) (lf 8121098337) (lf 126457259802696)) (node (lf 32437673631771) (lf 1761367) (lf 3539301) (lf 32437673631771)) (node (lf 1053944579064430754) (lf 123709958095056) (lf 116558702215196) (lf 1053944579064430754)) (node (lf 864791196094234776) (lf 132507057823917) (lf 138549740404776) (lf 864791196094234776))) (node (node (lf 113810124955783) (lf 1695949) (lf 3178789) (lf 126458199326806)) (node (lf 999903581552427150) (lf 8120885273) (lf 3187075) (lf 999903581552427150)) (node (lf 16040583343) (lf 13208364209916567371846) (lf 131951999451166) (lf 16040583343)) (node (lf 139101174472877) (lf 132507192107217) (lf 12214362166) (lf 139101174472877)))) (node (node (node (lf 1597573) (lf 1597507) (lf 1876149) (lf 15772155968)) (node (lf 1237015) (lf 14966989007) (lf 3522871) (lf 138553901154406)) (node (lf 55528357437477) (lf 139103322218715) (lf 86871619387416) (lf 55528357437477)) (node (lf 1387141674136125476) (lf 66527500738601) (lf 15033172003) (lf 1387141674136125476))) (node (node (lf 4764803079) (lf 117111478853765) (lf 1024121) (lf 1925187)) (node (lf 118208171532423) (lf 123709085556881) (lf 3539285) (lf 118208171532423)) (node (lf 10920940892388331929636) (lf 123710025195735) (lf 15771828248) (lf 10920940892388331929636)) (node (lf 16711606441) (lf 132506789159081) (lf 105564391079976) (lf 16711606441))) (node (node (lf 110511187370119) (lf 8486466157489704943750) (lf 3227907) (lf 138551887888456)) (node (lf 981871590655615122) (lf 14899929286) (lf 3539303) (lf 981871590655615122)) (node (lf 7315234829) (lf 15101296848) (lf 138548935098396) (lf 7315234829)) (node (lf 12819325083) (lf 8855504637150434525356) (lf 13087703092) (lf 12819325083))) (node (node (lf 10403094675) (lf 1794255) (lf 3522857) (lf 136353804124246)) (node (lf 18144022437905) (lf 8120868937) (lf 3359103) (lf 18144022437905)) (node (lf 35737416572945) (lf 13208364209366475784230) (lf 11275624488) (lf 35737416572945)) (node (lf 4362592311) (lf 1085498367919390896) (lf 117659958689846) (lf 4362592311)))) (node (node (node (lf 1335443) (lf 811075) (lf 991337) (lf 13422362691)) (node (lf 30238247673863) (lf 13893165199) (lf 3178821) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 123709890928845) (lf 98966247473176) (lf 88255274378863047984037892)) (node (lf 1387141674136010772) (lf 132506789404901) (lf 15435874339) (lf 1387141674136010772))) (node (node (lf 13355786375) (lf 1630279) (lf 991345) (lf 16643981379)) (node (lf 7896026205551422750854) (lf 5839167571) (lf 3539287) (lf 7896026205551422750854)) (node (lf 11879653543) (lf 123710025097375) (lf 10940022812) (lf 11879653543)) (node (lf 16711688373) (lf 1941739) (lf 116559507521576) (lf 16711688373))) (node (node (lf 110512261243017) (lf 128106595147973) (lf 3547567) (lf 126458065109076)) (node (lf 85837127663781805736280084) (lf 6510272597) (lf 3359091) (lf 85837127663781805736280084)) (node (lf 15906218125) (lf 59930162520133) (lf 100066161770526) (lf 15906218125)) (node (lf 35738221977645) (lf 7449927759) (lf 123157382692916) (lf 35738221977645))) (node (node (lf 29139004497941) (lf 1053962173398220994) (lf 3309867) (lf 15772418144)) (node (lf 53330676293663) (lf 6510157849) (lf 83572547584016) (lf 53330676293663)) (node (lf 132503030849705) (lf 1071984270166769830) (lf 12215148598) (lf 132503030849705)) (node (lf 4228309023) (lf 811091) (lf 131953610063926) (lf 4228309023)))) (node (node (node (lf 4630585349) (lf 55531042054213) (lf 8389615675) (lf 14362001475)) (node (lf 47832446984199) (lf 123709085573321) (lf 3408201) (lf 138554572243056)) (node (lf 56628003282983) (lf 123709890863261) (lf 13087473688) (lf 56628003282983)) (node (lf 1396146124410372118) (lf 132506789404873) (lf 16107044899) (lf 1396146124410372118))) (node (node (lf 1122313) (lf 127008023060679) (lf 925761) (lf 116561655005256)) (node (lf 10268893321) (lf 1744981) (lf 3391845) (lf 10268893321)) (node (lf 1433773) (lf 1004422578034032798) (lf 105563585773596) (lf 1433773)) (node (lf 12953395353) (lf 68726792429645) (lf 126455112319016) (lf 12953395353))) (node (node (lf 918828892453707908) (lf 1044945627757707400) (lf 3440925) (lf 136353669906516)) (node (lf 990895282651824268) (lf 8120967255) (lf 3506547) (lf 990895282651824268)) (node (lf 7449600047) (lf 13134568226422339960868) (lf 109961766567966) (lf 7449600047)) (node (lf 68723570810909) (lf 1080995317913600174) (lf 131953475846196) (lf 68723570810909))) (node (node (lf 29139004465157) (lf 14832771277) (lf 3424565) (lf 126459138850916)) (node (lf 1335331) (lf 14832853147) (lf 109960827043856) (lf 1335331)) (node (lf 132504104607913) (lf 62129454243941) (lf 1335363) (lf 132504104607913)) (node (lf 106115691307167) (lf 2072825) (lf 13087801408) (lf 106115691307167))))) (node (node (node (node (lf 1106053) (lf 12953575601) (lf 2072789) (lf 125357211287616)) (node (lf 86321931657349) (lf 15906480269) (lf 3408183) (lf 15772467302)) (node (lf 1351843) (lf 53332555767837) (lf 136349106503696) (lf 1351843)) (node (lf 3557187603) (lf 66527500754985) (lf 14228414548) (lf 3557187603))) (node (node (lf 10000343173) (lf 125907840344261) (lf 139104060407996) (lf 15302418532)) (node (lf 118209782161559) (lf 132505178579145) (lf 3293515) (lf 118209782161559)) (node (lf 6715398561535624495238) (lf 1826911) (lf 125354526933016) (lf 6715398561535624495238)) (node (lf 12953510057) (lf 136904835899593) (lf 16912769148) (lf 12953510057))) (node (node (lf 40134926016521) (lf 127008023044231) (lf 8121098305) (lf 15772221512)) (node (lf 50029859676187) (lf 6376054807) (lf 3359079) (lf 50029859676187)) (node (lf 4094042157) (lf 15101313244) (lf 117658213859356) (lf 4094042157)) (node (lf 4228358203) (lf 139104396091597) (lf 100067638165556) (lf 4228358203))) (node (node (lf 936845489248256140) (lf 1679555) (lf 3375401) (lf 14362173526)) (node (lf 18144022470681) (lf 6510256201) (lf 3416479) (lf 18144022470681)) (node (lf 1450033) (lf 13208364209916567371814) (lf 136350046027806) (lf 1450033)) (node (lf 139101174472861) (lf 1085498367919587536) (lf 13087719478) (lf 139101174472861)))) (node (node (node (lf 1204359) (lf 565315) (lf 1745077) (lf 131954281152576)) (node (lf 30238247673875) (lf 16040730831) (lf 3277117) (lf 16107044971)) (node (lf 29139809902597) (lf 123709890977949) (lf 10200834072) (lf 29139809902597)) (node (lf 1387141674136125460) (lf 57731139051561) (lf 15033720928) (lf 1387141674136125460))) (node (node (lf 2617434119) (lf 125907571875973) (lf 1024113) (lf 1925315)) (node (lf 118209782210711) (lf 132506252353737) (lf 3408215) (lf 118209782210711)) (node (lf 10920940888539839889416) (lf 123710025195679) (lf 131951596797976) (lf 10920940888539839889416)) (node (lf 16711606425) (lf 1925227) (lf 11274838056) (lf 16711606425))) (node (node (lf 110510650499205) (lf 1646665) (lf 3252619) (lf 117661971955796)) (node (lf 981886983818403986) (lf 122060220711062) (lf 3178861) (lf 981886983818403986)) (node (lf 11879686309) (lf 6913040483) (lf 10940039198) (lf 11879686309)) (node (lf 104466222637210) (lf 9298226494919463764140) (lf 109963242962996) (lf 104466222637210))) (node (node (lf 10403111059) (lf 1925327) (lf 3162411) (lf 138552827412566)) (node (lf 35736342749209) (lf 5704851481) (lf 3383707) (lf 35736342749209)) (node (lf 62126769446953) (lf 131407143297191) (lf 12080021539) (lf 62126769446953)) (node (lf 4362592287) (lf 1085498367650955440) (lf 123157516910646) (lf 4362592287)))) (node (node (node (lf 1597587) (lf 1614019) (lf 2040041) (lf 13423370312)) (node (lf 47832447000599) (lf 16040845519) (lf 3227973) (lf 16912449643)) (node (lf 6641602578041397330052) (lf 139103322218709) (lf 100065759117336) (lf 6641602578041397330052)) (node (lf 1499191) (lf 136904835916005) (lf 15436374118) (lf 1499191))) (node (node (lf 11208417415) (lf 56630687899719) (lf 991329) (lf 16644595832)) (node (lf 1253401) (lf 6107603027) (lf 3318163) (lf 1253401)) (node (lf 128104984289447) (lf 122610245099679) (lf 92369446043676) (lf 128104984289447)) (node (lf 12148088985) (lf 1958123) (lf 117659019165736) (lf 12148088985))) (node (node (lf 24740957921293) (lf 114912455598217) (lf 3383707) (lf 14227955796)) (node (lf 85837127663781805736230924) (lf 5839167561) (lf 3391859) (lf 85837127663781805736230924)) (node (lf 3288719399) (lf 13134568226422340206660) (lf 105563719991326) (lf 3288719399)) (node (lf 35738221977629) (lf 7449927727) (lf 125356405981236) (lf 35738221977629))) (node (node (lf 46731190542357) (lf 1679437) (lf 3178801) (lf 131956428636256)) (node (lf 18143888220177) (lf 8120967193) (lf 100065222246416) (lf 18143888220177)) (node (lf 132504104607919) (lf 127558852591782) (lf 12885426211) (lf 132504104607919)) (node (lf 106115691405495) (lf 811059) (lf 136351656640566) (lf 106115691405495)))) (node (node (node (lf 4630618117) (lf 55531042086981) (lf 8255135803) (lf 14362894422)) (node (lf 118207768879251) (lf 132505178595529) (lf 3490121) (lf 138555109113976)) (node (lf 30239321546759) (lf 139103322218653) (lf 109961363914776) (lf 30239321546759)) (node (lf 1396149973036613654) (lf 136904835915977) (lf 16107462768) (lf 1396149973036613654))) (node (node (lf 40134925950983) (lf 118210990497927) (lf 794689) (lf 117661166649416)) (node (lf 84122707067016) (lf 5704818709) (lf 3424613) (lf 84122707067016)) (node (lf 1925293) (lf 1843297) (lf 10469531676) (lf 1925293)) (node (lf 16711688361) (lf 68726792429613) (lf 15771959336) (lf 16711688361))) (node (node (lf 17043571204103) (lf 1044949476249747592) (lf 3490077) (lf 138552693194836)) (node (lf 1302559) (lf 6510272537) (lf 3539315) (lf 1302559)) (node (lf 11879702695) (lf 1062977070777794724) (lf 116558836432926) (lf 11879702695)) (node (lf 68723570745373) (lf 1076488969238724782) (lf 136351522422836) (lf 68723570745373))) (node (node (lf 46732801187861) (lf 15906513101) (lf 3473717) (lf 15772450916)) (node (lf 303139) (lf 14967070875) (lf 116557896908816) (lf 303139)) (node (lf 132504104607889) (lf 66527500755045) (lf 1597603) (lf 132504104607889)) (node (lf 864796144299327646) (lf 2040037) (lf 109964048269376) (lf 864796144299327646))))) (node (node (node (node (lf 1204357) (lf 12953559217) (lf 2072757) (lf 126456722931776)) (node (lf 117108525703317) (lf 7449731143) (lf 3473719) (lf 131956831289446)) (node (lf 1368227) (lf 68725718556701) (lf 138548129792016) (lf 1368227)) (node (lf 3691405331) (lf 57731273269289) (lf 14362001443) (lf 3691405331))) (node (node (lf 13221568645) (lf 112713432342661) (lf 909375) (lf 15435874371)) (node (lf 100615985488019) (lf 114912724066449) (lf 3473749) (lf 100615985488019)) (node (lf 8486285992611741450374) (lf 6510338079) (lf 126454038577176) (lf 8486285992611741450374)) (node (lf 12953510041) (lf 136905372803273) (lf 98967321215016) (lf 12953510041))) (node (node (lf 40134926082057) (lf 7896134315035445444742) (lf 3162371) (lf 131954818023496)) (node (lf 102815008792731) (lf 12617996332616565440534) (lf 3408231) (lf 102815008792731)) (node (lf 7315267629) (lf 123709958095056) (lf 131951865233436) (lf 7315267629)) (node (lf 4094124083) (lf 139104396091565) (lf 105565196386356) (lf 4094124083))) (node (node (lf 936845489248256136) (lf 1925325) (lf 3408169) (lf 15772336214)) (node (lf 18144022470673) (lf 8120967253) (lf 3441021) (lf 18144022470673)) (node (lf 62125695688745) (lf 13208337187768711561254) (lf 138549069316126) (lf 62125695688745)) (node (lf 1564735) (lf 1085498367919587504) (lf 109963377180726) (lf 1564735)))) (node (node (node (lf 1335431) (lf 581699) (lf 1135043460841767092) (lf 136352327729216)) (node (lf 30238650343447) (lf 14966972615) (lf 3408193) (lf 16108052592)) (node (lf 55528894308389) (lf 139103053766869) (lf 10939990040) (lf 55528894308389)) (node (lf 1387137825643986964) (lf 66528037642281) (lf 15301640227) (lf 1387137825643986964))) (node (node (lf 4764917767) (lf 8412634141899923931268) (lf 1024097) (lf 16107044931)) (node (lf 118209782145159) (lf 123709085524113) (lf 3473751) (lf 118209782145159)) (node (lf 10920940892388331929608) (lf 123710025162959) (lf 136349643374616) (lf 10920940892388331929608)) (node (lf 12953493673) (lf 893035) (lf 13087604776) (lf 12953493673))) (node (node (lf 110511187370117) (lf 40136939708425) (lf 3293443) (lf 123159530176596)) (node (lf 981886983952621714) (lf 14899929238) (lf 3285391) (lf 981886983952621714)) (node (lf 15906250925) (lf 1876069) (lf 92369580261406) (lf 15906250925)) (node (lf 1548349) (lf 1957999) (lf 116560312827956) (lf 1548349))) (node (node (lf 1220629) (lf 1794243) (lf 3244331) (lf 125359358771296)) (node (lf 35736342749201) (lf 8120868889) (lf 3441023) (lf 35736342749201)) (node (lf 62125695639569) (lf 130857454854342) (lf 12080930868) (lf 62125695639569)) (node (lf 4228341815) (lf 1085497268139327664) (lf 125356540198966) (lf 4228341815)))) (node (node (node (lf 873787397950718084) (lf 1630403) (lf 1024123) (lf 14227767363)) (node (lf 47832446984211) (lf 14966972559) (lf 3293509) (lf 16913358972)) (node (lf 1368103) (lf 123709890928797) (lf 105563317338136) (lf 1368103)) (node (lf 1396149973036711974) (lf 128108608659657) (lf 1925155) (lf 1396149973036711974))) (node (node (lf 13355901063) (lf 118211393167559) (lf 991297) (lf 16912449603)) (node (lf 1677910025) (lf 5704933395) (lf 3514795) (lf 1677910025)) (node (lf 11342766217) (lf 122609976598687) (lf 98966515908636) (lf 11342766217)) (node (lf 16711590057) (lf 1941613) (lf 123156577386536) (lf 16711590057))) (node (node (lf 86321394720901) (lf 1044949476249747652) (lf 3424537) (lf 15772319828)) (node (lf 990878240020267148) (lf 8120885333) (lf 3424627) (lf 990878240020267148)) (node (lf 4228259887) (lf 13134568226422340206628) (lf 10603749406) (lf 4228259887)) (node (lf 68723839311925) (lf 132507192058063) (lf 126455917625396) (lf 68723839311925))) (node (node (lf 29138736029701) (lf 7315497029) (lf 3375413) (lf 136354475212896)) (node (lf 35736342732825) (lf 8120770585) (lf 105562780467216) (lf 35736342732825)) (node (lf 132503030833321) (lf 130857387475110) (lf 12886237248) (lf 132503030833321)) (node (lf 106115691405471) (lf 679987) (lf 138550679928886) (lf 106115691405471)))) (node (node (node (lf 2483200005) (lf 55531042021381) (lf 2072701) (lf 15033172035)) (node (lf 87421443301511) (lf 132506252353743) (lf 3539273) (lf 87421443301511)) (node (lf 56628540153895) (lf 139103053717709) (lf 116558433779736) (lf 56628540153895)) (node (lf 12282290327) (lf 128108608430249) (lf 16643981347) (lf 12282290327))) (node (node (lf 22541129293829) (lf 127007083520135) (lf 8389599345) (lf 123158724870216)) (node (lf 1269787) (lf 12544200348022960848916) (lf 3457381) (lf 1269787)) (node (lf 1532079) (lf 123710025212113) (lf 13087506460) (lf 1532079)) (node (lf 16711688345) (lf 110016824881924623630434348) (lf 131952670539816) (lf 16711688345))) (node (node (lf 25840603766799) (lf 1044949476249731208) (lf 3440927) (lf 123159664394326)) (node (lf 86441664369572614550798358) (lf 8120885321) (lf 3252619) (lf 86441664369572614550798358)) (node (lf 16040468655) (lf 1892455) (lf 117658348077086) (lf 16040468655)) (node (lf 95509714830349899919622172) (lf 1974385) (lf 138550545711156) (lf 95509714830349899919622172))) (node (node (lf 46732801122309) (lf 14832738501) (lf 3506485) (lf 131956697071716)) (node (lf 319523) (lf 122060556427418) (lf 117657408552976) (lf 319523)) (node (lf 8855234388183685070992) (lf 57731273498665) (lf 13422362659) (lf 8855234388183685070992)) (node (lf 864796144030826654) (lf 2040021) (lf 116561118134336) (lf 864796144030826654))))) (node (node (node (node (lf 1335429) (lf 106115624304816) (lf 1876181) (lf 12885778496)) (node (lf 117108257235077) (lf 14027448519) (lf 3506487) (lf 136354877866086)) (node (lf 29140078370853) (lf 123709890978005) (lf 85772107743256) (lf 29140078370853)) (node (lf 1482805) (lf 62129454227497) (lf 14362632278) (lf 1482805))) (node (node (lf 13221666949) (lf 125908377215173) (lf 1720442135247568958) (lf 15436636262)) (node (lf 118209782145171) (lf 132506252353741) (lf 3490133) (lf 118209782145171)) (node (lf 1384489) (lf 6376054815) (lf 10201423896) (lf 1384489)) (node (lf 16711688375) (lf 136905372803241) (lf 100066832859176) (lf 16711688375))) (node (node (lf 110510650499207) (lf 8486430125394151096454) (lf 3187075) (lf 136352864600136)) (node (lf 120407194837147) (lf 122609976533143) (lf 3457383) (lf 120407194837147)) (node (lf 7315365933) (lf 15101313232) (lf 136349911810076) (lf 7315365933)) (node (lf 12685107355) (lf 132507057627309) (lf 12080144436) (lf 12685107355))) (node (node (lf 1543675923) (lf 1695939) (lf 3457321) (lf 131955757547606)) (node (lf 35736342749213) (lf 6510256153) (lf 3539325) (lf 35736342749213)) (node (lf 62125695672361) (lf 13208364209916567142438) (lf 11274616867) (lf 62125695672361)) (node (lf 35738356211743) (lf 8892402629997261095088) (lf 116560447045686) (lf 35738356211743)))) (node (node (node (lf 1597575) (lf 680003) (lf 2039929) (lf 138551351017536)) (node (lf 47830836387863) (lf 16040714439) (lf 3440961) (lf 16643981419)) (node (lf 55528088969221) (lf 139103053766813) (lf 92369177608216) (lf 55528088969221)) (node (lf 11363464594523139899412) (lf 62129453998121) (lf 15302156388) (lf 11363464594523139899412))) (node (node (lf 11208302727) (lf 8412670172895966150788) (lf 1024065) (lf 16107724912)) (node (lf 6715326495144419672198) (lf 132506252353681) (lf 3490135) (lf 6715326495144419672198)) (node (lf 10920940892388331913224) (lf 123710025162911) (lf 138548666662936) (lf 10920940892388331913224)) (node (lf 12953493657) (lf 909419) (lf 109962437656616) (lf 12953493657))) (node (node (lf 110511187435657) (lf 99135754491495030974873608) (lf 3514795) (lf 125358553464916)) (node (lf 1286173) (lf 14430027926) (lf 3482023) (lf 1286173)) (node (lf 15906218149) (lf 59930430972003) (lf 98966650126366) (lf 15906218149)) (node (lf 68723570860085) (lf 7584211047) (lf 117659824472116) (lf 68723570860085))) (node (node (lf 46732801122323) (lf 1925339) (lf 3260715) (lf 126458870415456)) (node (lf 53328528793617) (lf 8120967241) (lf 3539327) (lf 53328528793617)) (node (lf 91882494649641645491191824) (lf 130857454854310) (lf 12214255651) (lf 91882494649641645491191824)) (node (lf 4228309039) (lf 1007715) (lf 15772074038) (lf 4228309039)))) (node (node (node (lf 1409359877) (lf 1613893) (lf 8389615707) (lf 14228676692)) (node (lf 47832447049751) (lf 1712209) (lf 3375433) (lf 136355548954736)) (node (lf 30239724216359) (lf 139103322218701) (lf 10201096216) (lf 30239724216359)) (node (lf 1396149973036711958) (lf 136905372803303) (lf 1925283) (lf 1396149973036711958))) (node (node (lf 13356032135) (lf 127007486189767) (lf 925793) (lf 16913031292)) (node (lf 10330320810210796666888) (lf 6107586579) (lf 3375461) (lf 10330320810210796666888)) (node (lf 10994736881380318609442) (lf 1008928926708908190) (lf 100066027552796) (lf 10994736881380318609442)) (node (lf 16711590041) (lf 68727060930661) (lf 125355600674856) (lf 16711590041))) (node (node (lf 112710479093893) (lf 936859236700815496) (lf 3490073) (lf 131955623329876)) (node (lf 990895282651873428) (lf 5839167513) (lf 3473779) (lf 990895282651873428)) (node (lf 7449485359) (lf 13134550210374361710628) (lf 13087522846) (lf 7449485359)) (node (lf 68723570810925) (lf 132507192058031) (lf 15772057652) (lf 68723570810925))) (node (node (lf 46732801155093) (lf 14027432133) (lf 3391797) (lf 138553498501216)) (node (lf 35736342732817) (lf 14967087323) (lf 9664225296) (lf 35736342732817)) (node (lf 132504104607917) (lf 1908841) (lf 1597475) (lf 132504104607917)) (node (lf 106115691372719) (lf 1666398938913718322) (lf 12885450816) (lf 106115691372719)))) (node (node (node (lf 4630683653) (lf 97926090784102505085681668) (lf 8389615677) (lf 15033983072)) (node (lf 118208171548823) (lf 123709085573265) (lf 3162443) (lf 118208171548823)) (node (lf 56627600613383) (lf 139103053652125) (lf 117657945423896) (lf 56627600613383)) (node (lf 104465886920854) (lf 136905372803301) (lf 16644333688) (lf 104465886920854))) (node (node (lf 22541666164741) (lf 127008023109831) (lf 8389402689) (lf 125357748158536)) (node (lf 17044376608787) (lf 120960574849172) (lf 3506533) (lf 17044376608787)) (node (lf 1925295) (lf 123709958095056) (lf 109961632350236) (lf 1925295)) (node (lf 16711491737) (lf 132507057823949) (lf 136350717116456) (lf 16711491737))) (node (node (lf 43432789811215) (lf 12175328519692063703106) (lf 3490079) (lf 125358687682646)) (node (lf 86441664369572614550765582) (lf 5839069209) (lf 3449251) (lf 86441664369572614550765582)) (node (lf 16040452263) (lf 61029808365639) (lf 123155906297886) (lf 16040452263)) (node (lf 139101174472891) (lf 62129856946225) (lf 105565330604086) (lf 139101174472891))) (node (node (lf 86321931657363) (lf 15906480325) (lf 3522869) (lf 136354743648356)) (node (lf 417827) (lf 1810525) (lf 15771762704) (lf 417827)) (node (lf 3691421747) (lf 62129454243913) (lf 13423108168) (lf 3691421747)) (node (lf 1581121) (lf 2039989) (lf 117660629778496) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7632582d90c99 0x1a7417282d50cb9 0x12e627184b88d3b 0x1a7e0bf80770315) (w 0x652350c4eb0901 0x44409b81ef022e 0x111c225846108da 0x44600084450892)) (q (w 0x35406c81c70199 0x11860bf819681ab 0x13ac27446a3812e 0xcb411a82ca89d3) (w 0x3d403980b68d4b 0x1aa6038818a8d4f 0x1aae30681bf0b51 0x1ab61ff84050d35))) (q (q (w 0x7d60fa81f90281 0x16fa0fcc1bd0d55 0x1aae35581f90372 0x134622984d107ed) (w 0x1abe0d981b70b7d 0x11d223cc4df08f1 0x1ace0ca86b18d42 0x14b235ac239059d)) (q (w 0x1aac28785150376 0x1ae619782cc8d6f 0x1abc2d281bf0bb5 0x1aee1bd866c8d5f) (w 0x80424784790321 0x1af62408194891f 0x63235fc2ab0691 0xfe42ee46c182fe)))) (q (q (q (w 0x113c22d46c387fe 0xfe42018658889f 0x101420185cc88b7 0x11c425984a28d8b) (w 0x176a251c13704be 0x1a6a363c40507f2 0x1acc36046c9885a 0xfcc1ab46b382fe)) (q (w 0x96413b825a8d97 0x1b3e27184768d9b 0x18ce2cf86330029 0xc7e18f83c30845) (w 0xf0e25384b508f9 0x63e0c783f50579 0x108a1fac4b5094d 0xcbc16544a7876a))) (q (q (w 0x1b4e27584c28da3 0x182a36ac4310ce5 0x10e434b46d78862 0x11c623881368db3) (w 0xf6a36dc2f90685 0x9f4138428f851e 0xd1c1a4828d05ee 0x152c2ab80148dbb)) (q (w 0x155e0f4819a8a97 0x139223cc47909c9 0xff431c44e589be 0x8e41fe864a8dbf) (w 0x1b8617882e70dbe 0x19ac0de843f0bfd 0x1b8411c851f07f2 0x1924171865a8dc7))))) (q (q (q (q (w 0x146c171851c8dcb 0x1ba621f85fc8dcf 0x1ba4171843f0bf5 0xff437286e7037a) (w 0x1b8637086e307f2 0x6f41fc86e90cb5 0x138c23246e38a3a 0xb44371447788ee)) (q (w 0x12c2370c6e105b6 0x1b8e24482c508a2 0x13c2370c3fd0dc1 0x137422444f18086) (w 0x1b9e000846d0dcb 0x97c00086e50941 0x1ba60bf81888dcb 0xd5a375c17f0329))) (q (q (w 0x12d425746ed821a 0x1bbe0868128895f 0x14ba378c1e90dd5 0xd5a379c3f9085a) (w 0xf8a37ac10d0716 0xf8c1e583eb029a 0x56c0988122829b 0x126e25a849a8263)) (q (w 0x237bc0730a69 0x1af2224c44b0892 0x9ec1e5444b88a6 0x191235ec3e507d6) (w 0x179237cc63f076e 0x11a237dc5ed0432 0x1144244446988a2 0x1bf603b86c08913)))) (q (q (q (w 0x4da228c45108fd 0x11b409b447f8dce 0x1b9e1c5867c88db 0x1192250c4a104bd) (w 0x1dc0c646ff8972 0x1bde03b86f68e03 0x66a02ac05501b1 0x11140004703811a)) (q (w 0x69c3074445888e 0x1c160f88702888f 0xfec361810d0d01 0x119e26784668e0f) (w 0x1c0607d80ff0e01 0x4c222ac4df08a9 0x69c2f44131820a 0x23c2a847098bfe))) (q (q (w 0x1c3621b860a8e17 0x4aa387c42d0b81 0x662388c10d0716 0x1c42229c4530902) (w 0x13ac2314481808a 0x1c4e0ec853889d7 0x14442e682d70b9d 0x1ac6358818a8e2b)) (q (w 0xfce0c683f306a9 0x1c5e1f5827b07c9 0x128a38cc42b0be9 0x1a6a38dc0c10186) (w 0xe4c1b9471d8856 0x12ee27284ba8727 0xb3a272c3290591 0x10427c471f814e)))))) (q (q (q (q (q (w 0xf4c2514721808a 0xf3c1b043d187a2 0x764182818e86c3 0x10ac295418f80f6) (w 0x1c8e150834887a7 0x12ec1aa4725862e 0x4261dd81090842 0x12ee32183a50d19)) (q (w 0x131a393c0c301a1 0xcbc1a344c7899e 0x4260ed81088e53 0xa74395c32d068d) (w 0x1cbe18c83488e5b 0x1cc6194830b0685 0x11fa261c4eb0985 0x30405f805b00ba))) (q (q (w 0x16e07280dd01be 0x1592275c42b0cad 0x1a32399c66b064e 0x11ec0c747358856) (w 0xf0c15e418f894a 0x129626784bc8787 0x72a25ec4290a5d 0x10a433540c5818a)) (q (w 0x1cde214865a899f 0x1a2239cc4290c91 0x10a42fa473b8852 0x1cfe01883728e7b) (w 0x1c6a13dc27b0691 0x39406880d300a6 0x17c02e871b03b6 0x116422e80df01ba)))) (q (q (q (w 0x10a434a405381ca 0x17e217860c80bb 0xd8a06fc4290c1d 0xc05840e58696) (w 0x5a42804005800a 0xd2c1b240b182d6 0x13ec0b6865682d7 0xaac1cc825a83b7)) (q (w 0x117616f864688b3 0x14aa280c42f0a5d 0x10a42d1471b8872 0x1d0e21885d88e83) (w 0x77e0f081df0281 0x1b0a3a2c4010cfd 0x5b43054747885e 0x17323a5c4f50e93))) (q (q (w 0xff42f3474d87fa 0x116611e84588e9f 0x1d462b280970be9 0x9221edc3b307b5) (w 0x8541234249842a 0x91610a8244848f 0x8b2117c213045d 0x414091422d8426)) (q (w 0x41608281248247 0xf22092c3b307b1 0xec41e543c98762 0x40e08181128797) (w 0x1c1a089c3b3051d 0xeb41de428f87f2 0x87e105821e877b 0x1b720fcc40f03f1))))) (q (q (q (q (w 0xebc1e843d98426 0x44607d811087a3 0x4da000c44d0001 0x11bc09b444d88d6) (w 0x97e24f825e826f 0xfda235c4d307ed 0x136c1fb446f89aa 0x134e26c83f6893f)) (q (w 0x11aa1fbc4d707ed 0x137c237446b89c6 0x115e25a845688df 0x113222fc4b508bd) (w 0x138412f444d89c2 0x124e26e849284bf 0x125209bc4cd026d 0x12cc00044958966))) (q (q (w 0x12ce31580148003 0x52133c2670029 0x15dc00a42138426 0x8261048014896b) (w 0x5210ac2150029 0x9b400a426384c6 0x13362d6801484db 0x5226ac6230029)) (q (w 0x185c00a44d78c26 0x136e2fc801489b3 0x5226ec6370029 0x186c00a44df8c5e) (w 0x138e2f1801489c3 0x522bbc6270029 0x187c00a45198a32 0x17262e480148b5b)))) (q (q (q (w 0x9c200ac53d0029 0x15ec13840138026 0x2600482708a7b 0x14f2007c00f04e1) (w 0x165c25942718b2e 0x3e607c84b48967 0x1332104c5790411 0x163c26a44b58ad2)) (q (w 0x13562bf84d6899b 0x136a26bc58309b1 0x168c26e44d98aea 0x13762cd84de89b7) (w 0x138a26fc58709c1 0x164c2bb44e18ae2 0x1466286851889c7 0x172229ec58b0b59))) (q (q (w 0x14c400a45698ada 0xfce08683f2802b 0x14c608686cb0311 0x1522024c04908b1) (w 0x14c222cc1d303aa 0x18ca298c6cf0972 0x1a44004800f0026 0xaac115825c8adb)) (q (w 0xea412d45778742 0xb7431c45798556 0x9d4251457b85aa 0xd541ab83ad028a) (w 0x163e14e833e8947 0x164e0bf86b10d45 0x87a2cbc2e70cb1 0xacc37244918922))))))) (q (q (q (q (q (q (w 0x47c23f459b856a 0x22c22441198232 0x16b608e80e4823f 0xe361c683870cfd) (w 0x13622e4c11d06c9 0x178e004800f0026 0xd822fcc11b0331 0x24408f43618696)) (q (w 0x184e0468196823f 0x188431a83b706a5 0xb2a30bc20b0422 0x132c1de4335866a) (w 0x11ca12fc3ad04be 0xb220b7c16f089a 0x5141de44738472 0xb60168364877b))) (q (q (w 0x54e0ab815301c9 0x4aa015c02b0059 0x8e41b6402d808a 0x7600e812a82af) (w 0x24009800f0999 0x178e30485e2899b 0x13ce2f8817b09e5 0x137a30dc0130429)) (q (w 0x19940098009001e 0x8ec05682ce8c3f 0x10cc21d860c8c47 0xd541f784208c4f) (w 0xd5c37f812a87df 0x4aa315c34b023a 0xa141b2462f823a 0x4741a5837d0b5a)))) (q (q (q (w 0x18de11c825a850b 0x1b2e14d82a30ad9 0x118a264c4890991 0x115c05b444b8896) (w 0x1b9a372c4870dbb 0x10ec38646e7871e 0x5dc0b981408dff 0x1c3621686988e0f)) (q (w 0x8ec30d4753886e 0x3c26e461b846a 0x9723aac68d0026 0x962152c2a5044a) (w 0x48a366c6cd045e 0x1d5e1b9836d02be 0x952152c04b0549 0x183a3acc25b004a))) (q (q (w 0x8bc12a475b885a 0x1d260b487488ebb 0x96a3afc22f04ad 0x4840cc47618462) (w 0x11c42368001023e 0x48613b856c823f 0xd414682c70489 0x19401080588ec7)) (q (w 0xa641a3402180c6 0x1702031c33100b3 0x1d962de83f90856 0x4f60fd813d03f9) (w 0x16f20fdc28d0491 0x10bc2d441fd8862 0x1da621785c08ecf 0x1ae23b5c3f50579))))) (q (q (q (q (w 0xbc39f476d813e 0x1cfe1df83ec805f 0x4123b7c4330b7d 0xdae01b815f06d6) (w 0xb3a387c3f90e1d 0x1c3c2da47718146 0x1c3e387876e8ee7 0x3423b7c3fd0b61)) (q (w 0x56c0824775817a 0x1dde1898422820b 0xcfa3bcc2ab07d9 0x1df6196877b8532) (w 0x3723bfc2ab068d 0x65c243845f064a 0x178404480f103ce 0x79e0bf818a81e3))) (q (q (w 0x1a843c0c1e9032d 0x74c03881e708ea 0x31c04f853b0a2e 0x22405e80f10aaa) (w 0x17840bf82fb059a 0x3c61fe8614818f 0x31c0f3c3430c39 0x1872063c2f905f6)) (q (w 0x145c078834305ce 0xbec06385f7037a 0xffc2e340c785f2 0x1882063c0c701e3) (w 0xbec1a1478387f6 0x10b430e478585f2 0x1e261fc86348f0f 0x1852034c0690411)))) (q (q (q (w 0x18643c5c3fd05a2 0x1872063c0c70f1b 0x1a2063c0c70f0a 0x10cc0f34069810e) (w 0xbec17c80c70c62 0x79e0d785c6818f 0xcfa3c2c4290c69 0x10cc30e478f8556)) (q (w 0x1e4e21a85f68f23 0xd5a3cac2ab0c21 0x15c06a47978712 0x18a410480c90012) (w 0xd04150800880af 0x35604f832f0d4a 0x354064808300ad 0x15e3be86290412))) (q (q (w 0x35600980090411 0xf0c0c54341853a 0x43420086208787 0x76431a81b90b56) (w 0x12a422886c10316 0x83c0bf807b057a 0x14ec0f382ff0416 0x16619680588d83)) (q (w 0xb5417486190c22 0x1e6e20a84d08f33 0x1b0418c87990011 0x1842360c6290412) (w 0xb5417486190d4a 0x185431480130f33 0x1ec0c5479d80d6 0x18d429d81d90f3f)))))) (q (q (q (q (q (w 0x11443ce83170632 0x12a60bf86150952 0x1ec00983190a75 0x18a425482bd0f32) (w 0x185417f820b041e 0x185436081e700d6 0x4343cb406b8f22 0x1e120f3c2110416)) (q (w 0x101c03544a98626 0x18d418987908d83 0x11442688189083e 0x4340f384c1096e) (w 0x84410786c10c42 0x1ac20585c702fe 0x6e42d585e1018e 0x78c211406b8f26))) (q (q (w 0x107e0f8855483cf 0x1b06108820d0b91 0x15c3be87230025 0xb94174861d0c22) (w 0x15e03580c70c52 0x18523c9c4030f09 0x4a02bc79300ae 0x8a41a482090532)) (q (w 0x187403482bf0442 0xb7416c86150c22 0xd02034c62905aa 0x1a430c4209854e) (w 0x15e03580c700ae 0x1d72034c40b0c29 0xbb430a406b8eb2 0x15e02b85170f26)))) (q (q (q (w 0x11d2110c4310c59 0x10ec30e43418f36 0x84410586ec8ebb 0x1e6614f83468f2f) (w 0x6343cdc4510981 0x15c1fc86308f3b 0xb3414682ce8f43 0x134423a818a8f47)) (q (w 0x184e0bf86128f4b 0x82c107807b0785 0x1e843c386348787 0x1e9e1c286c08f0f) (w 0x18d2104c6290411 0x18b23d4c7a1085e 0x6f42fb47ab8856 0x1ea602b86310f52))) (q (q (w 0x16aa3d6c17f08d5 0x17dc25b81bb0f2e 0x18840bf842f09a2 0x83c1ff83fb0b8e) (w 0x18d4268c4150422 0x178402b86310f42 0x1ec604982c48f5f 0x1ec23d9c42b0c69)) (q (w 0x184a3d8c20f041a 0xcbc2aa861383e2 0x12bc24487b10c32 0x83c0bf84d3093e) (w 0x134e19184150422 0x8241a347b581e2 0x18b41c387828f6f 0x17dc0dd87b70b56))))) (q (q (q (q (w 0x17843d787b5085e 0x18d402b8631018e 0x1ea428b87870f42 0x1e5c086879c80af) (w 0xb2401a82cc818f 0x18d41bb84d08f07 0xb2a268c3f90bc2 0x32400780a90482)) (q (w 0x2a6005831b062e 0x121a120c2eb0a2d 0xdf4063478788be 0xfec30a862100ee) (w 0x171c0bf80c787fa 0x145c0dd81b10b56 0x1e2421785f7037a 0xcc16747978bc2))) (q (q (w 0x90c3cec3730486 0x15c26887970c4a 0x1e5e1fc87b289a3 0xff41fd802f0d99) (w 0xbe001839b047a 0x18441fe82d30c29 0x134430c8057005e 0xa24153800e847b)) (q (w 0x1e861a1834905f6 0x145a04ec09d01c1 0x1840e4809d05be 0x3c06480cb0662) (w 0xb4c30a8311062a 0x1874005862905f2 0x18a43d087aa80c3 0x18741fc863500c2)))) (q (q (q (w 0x134c28b40618c32 0x27615581bd068e 0xda408e81bb0b55 0x131c04e862d079e) (w 0x83c106817f07ee 0x171a04ec4150422 0x10bc2fb809d0362 0x187403086110f12)) (q (w 0x15c268823d0c4a 0x13443c640618bc2 0x10cc318406180c2 0xb5430a409d80c2) (w 0x32e03086310806 0x32617d832f0191 0x37606e8787032d 0x71c0e4c27b0845))) (q (q (w 0x324066800f0636 0x18a417d832f065a 0x2a41a1400b8016 0x186400586db0c52) (w 0x27430e80570196 0x2e03086310f0a 0x1a202bc00f0411 0x1afc308406185d2)) (q (w 0x3c06a406180c2 0xa74314805680d3 0xb1204ec27900af 0xcc430c8555012e) (w 0xc8c107820d0e5a 0x1a631480688153 0x27403480a9068d 0xd1c17487948153)))))))) (q (q (q (q (q (q (q (w 0x32618382f70c2a 0x1894308839907c5 0xd4c36082dd076a 0xa4c25c84c70c32) (w 0x1a425584ad0e5a 0xe24108820b0152 0x2a6064809d068e 0x18405483170f09)) (q (w 0x2a631085ab0bc2 0x185417681b30a2d 0x18603080a90952 0x182054c04d0aed) (w 0x10f431a40618812 0x18603082208193 0x32e194832d00d1 0xf0a064c3130191))) (q (q (w 0x35629d80cd83b2 0xbfc18b83190c6a 0xc2439580688367 0xb5430c81b30f0a) (w 0x6ce0bf84a90c2a 0x1a417482990c21 0x9e418983090c2a 0xa641858068838f)) (q (w 0xba406686110a76 0x71c31a827905fe 0x274064862c838f 0x6cc0e38615060e) (w 0x2c17e409d82fe 0x178403085c7013a 0x3243bd80688193 0x178403085c7013a)))) (q (q (q (w 0x1e4c30a82e90c22 0x185416a86190196 0x2741a440c98f26 0xa842f080610b8e) (w 0x185417486110192 0x5fc06640618f26 0x185429d80f10c6a 0xbfc18883170632)) (q (w 0x17dc2178788813b 0x18c404e83488193 0xd8204ec5e100c2 0xc2c06a40cd86f2) (w 0x1e5c31840d585fe 0x107c21341b380c2 0x35419f83230656 0x1a420a846f09da))) (q (q (w 0x5340bf83cd07aa 0xfec2e386150c6a 0xe5c1ff83fd07f2 0x71e108820f0c52) (w 0x7c404b86e30d45 0x83419582098aaa 0x822108c323041e 0x83410880690662)) (q (w 0x32c30c8323041e 0x12c424485568413 0x17dc08e80930f62 0x6dc0d885ab0a2e) (w 0x186410485c7036a 0x18941a383230196 0x2740d9862d038e 0x2762f080610c62))))) (q (q (q (q (w 0x45431283930c2d 0x12e4369812d0f4e 0x127424c849708d2 0xe3c0b68043049e) (w 0xa1c316861109ee 0x1a402b8299053e 0x107414b820b041a 0x3560bf80d480af)) (q (w 0xff417e85c70c2a 0x2c2f0805707fe 0x1e2404e80610c62 0x3c202bc0610c62) (w 0xa2430c80690422 0x18c42f080570196 0x171a02bc09d00c2 0x32c30c81b50422))) (q (q (w 0x185406a86348197 0xff41fc85c705fa 0x18c400585e107fe 0x18431880cb00c2) (w 0x2e02b85ab0bc2 0xff40df82410c29 0x2c03482990c22 0x16ac04e80610c62)) (q (w 0x6ec064400b80ae 0x185a02bc0610c62 0x126425c83fb07f2 0x16ac1c78043049e) (w 0x18c4105820d00ae 0xa84308829700c2 0xaa427b82a70c5a 0x1d5a005c09d0016)))) (q (q (q (w 0x15e1cd82390f3a 0x18d4005843f0c39 0x31c312406187f2 0x6ec28b85ab00ae) (w 0x5fc03085f7037a 0x1862f083ff0b8e 0x1872034c00b0eb9 0x18430c800b0f16)) (q (w 0x6f403485f680c3 0x1a4178851680d3 0x2c30e80610c22 0x18c4005879080c3) (w 0x89c12a400b80c2 0x1a60f2819e80c3 0xcda04ec2ab04b9 0x12c12b40c785ee))) (q (q (w 0x19ac169865a8097 0x9fc11740c98c92 0x135a065c2550eb2 0x195400780090026) (w 0x3c009851881ab 0x3a078c5290012 0x1d520d9c2990542 0x15ca0dac68d0012)) (q (w 0x10bc2d041c78de2 0x82e214859c8413 0x8641ab420d87fe 0x1672107c10101f6) (w 0x10142d042118866 0x4c07c420d841a 0x160207cc009001e 0xac4235422187fa)))))) (q (q (q (q (q (w 0x89e20a810101fe 0x82a117c42b0b31 0xb211ec58107fa 0x118a016c0fb01fa) (w 0x6f40e3424188a6 0x82c106856b01fa 0x71c1138482838f 0x6ac2b741c7847a)) (q (w 0x71e214859d038e 0x40407f83410e01 0x142c158820d0ad6 0x129a07fc23d038e) (w 0x5441e441c7839a 0xb542ce41518506 0x89e07f85a107f2 0x168411384030b01))) (q (q (w 0xa241a440ff81fe 0xe2c10742278686 0x8261fc8208841f 0x8f610481bb0ae5) (w 0x85c01c823104b1 0xdf41ab812b06ca 0x83c2be80570b22 0x119c25283fb0b1a)) (q (w 0x1bf423a847b0da6 0x69c0de856f0a16 0x161408080fb01fa 0x159c104857301fe) (w 0x3ee106856b047a 0x15cc0de802d0a15 0x130423483770412 0x159c1d2857d041e)))) (q (q (q (w 0x3ec1cf858d047a 0xfe42d0822f0442 0x3e62ca80f8805b 0x167207dc02d0421) (w 0x1ad207ec02d0862 0x3f42cc41018136 0x82607d858881fb 0xd1a0e4c3170391)) (q (w 0xc2407c420d855e 0x3f41a1872d062e 0x82607f85850412 0xd22107c1e3063d) (w 0x88618b8211854e 0x1624196832901f2 0x168407e820901f6 0x82a07cc0ff0b0a))) (q (q (w 0x5aa016c0f9005a 0xdf431540f986f6 0x3f61be85ac81f7 0x3fe1c183890cf1) (w 0x146a0b5c34b0dd9 0x362104c72109e2 0x11fa06cc42302a2 0x5540e180670056)) (q (w 0x664094818d0312 0x122423484510dd6 0x546016811d02fe 0x54409481430311) (w 0x4740bf846908a2 0x564225812882a3 0x3f408e837d02a6 0xac033800082a7))))) (q (q (q (q (w 0x6341ab8199003e 0x118c36784b90d42 0x64c005817f08ca 0x4741be810d0696) (w 0x5c0c6401f805a 0x2c0bf845102a2 0xad424f402b8326 0xef4000821f082e)) (q (w 0x64126827507be 0x13041ab83550946 0x4ac09480290056 0x113424a84cb003e) (w 0xa140c9800b08e2 0xd2c08e837d06ca 0xebc086817f02a6 0x127a033c02d01fa))) (q (q (w 0x127a0a8c41b056e 0x124c20c821f0b36 0xb413a84a104be 0x1114159849082b3) (w 0x56420d8151093e 0x9d41ef814500ce 0x13041ab8355049a 0xa140c9800b0056)) (q (w 0xa409480fd075e 0x4741be83650256 0xd22014c02d0696 0x1e6c1ab402b855a) (w 0x7140ca4151831a 0x10a434c41598386 0x19ec26641c38862 0xaac18a8348838b)))) (q (q (q (w 0x2540c281988417 0x6162148676812b 0x87e15383190689 0x1392117c4b907e5) (w 0x25c0cd423d8472 0x8a4025419b83e2 0xc023875e8097 0xaa414f8008808f)) (q (w 0x16e016805a849b 0xf42029c02d00a5 0xb408c425f805a 0x9d601684488233) (w 0x11c2000c02d0001 0xb4236427b805a 0x4de01681368507 0x47a0b7c02d02dd))) (q (q (w 0x2ac35c402d805a 0x1fc0418632823f 0xa161ca815680ff 0x16ca000c00104f5) (w 0xf9a144c65f021a 0x19ca0a5c14f0296 0x14f20a7c4390876 0x19c40098009001e)) (q (w 0xad6086818c8567 0xade2d882eb0b5d 0xbe617a82eb0cb1 0x192a17ec1d30f3d) (w 0xc7e2bd863b05d2 0x95a19bc2e90c85 0xcfe11482bf0046 0x65a1a0c42b0d29))))))) (q (q (q (q (q (q (w 0x19521a2c17f0126 0xa1430f435387fa 0xecc17482d50c86 0xa16137826b04ca) (w 0xd860bc84310d19 0xecc1b7803706d9 0x1a44201805c86d3 0xe261fc869486f3)) (q (w 0x1baa1c9c40100b9 0x10cc1594395823a 0xebe08e87028567 0x1a421a0c3f90681) (w 0xe4e33d83fb0726 0x19521dec11d0259 0x1741d8877705da 0x9ac13782b3040a))) (q (q (w 0x109407e42b384ca 0x118c35086d3072a 0x47408681290787 0x6bc2f785d70793) (w 0x58c1598529034a 0xace2dd839306fa 0x54c0a381cf04f5 0x1b4c0c48355003e)) (q (w 0x119423186cf0972 0x5fc34a810d0252 0x17bc1fc85d7023a 0xeac0b181a70362) (w 0x16ec1c9837d0696 0x1a5200fc2b30d22 0xd8400f4147885a 0x54c1fc869082a7)))) (q (q (q (w 0x5e4346842b0d2a 0x12c259401f803e 0x5f409182ad014e 0xdd41ce83990066) (w 0x195435a823902ae 0xbb4321861f0ce2 0x4ec17a82e105e6 0x9ac132813f0766)) (q (w 0x69c098404b84de 0xbc1cd836f02a7 0x9ee00f86830766 0x9ec32182eb06a5) (w 0x7c341804b0d22 0x9ee1a0868c8097 0xace00f8683072e 0x6221a0c3970e69))) (q (q (w 0x4340bf812f08ee 0xdbc1b4815286a7 0x7c34183b30566 0xe741cc817c82a7) (w 0xace219869082fb 0x9ac137804b01e1 0x6f4348404b84ca 0x8143bb805c84d7)) (q (w 0x12c0de86910762 0xb641fe869084df 0x9be332826f0ce2 0x9bc32a82d504d5) (w 0xd0a137c6650096 0x6f41bc42d98642 0xba413543618096 0x8e432183610caa))))) (q (q (q (q (w 0x7c341804b04de 0x11c0d2812284d7 0x190c338817d055a 0x1a4417482e5050a) (w 0xdd41b6813302a6 0x1a0c13583610caa 0xecc09d801f0096 0x182200fc265027e)) (q (w 0xe22023c01f086a 0x18240238691085e 0xdf41e4401f803e 0x12e10c816a808f) (w 0x4ce37784c301c9 0xecc00f83e504f5 0xfe40a3413b8762 0x1a541a0813a827f))) (q (q (w 0x1dc4332414787f2 0x8c411985ef0a52 0x126c12780fb05d6 0x43427f84bf0086) (w 0x16ec14b82af02d6 0x12ec1d383e90432 0x7c1d883b30d1a 0x1a0c215813b06ee)) (q (w 0x19541ff85d7028e 0x1a5409f867107fa 0xe7c13d40fb87f2 0x3ee09d80fb0cf6) (w 0x62209dc09f0599 0x3ec159413f821a 0x54e0c08188828f 0xd5a0bec11906c9)))) (q (q (q (w 0x9d2087c10f043a 0xafa119c2830236 0xaac19b4025804a 0xecc218868d07d2) (w 0x3ec348801f0762 0x19c402e84030caa 0xfa200fc0fb0d22 0x51c00f405d855e)) (q (w 0x3ee03e8274803f 0x51e18583190bc5 0x17c2127c041025d 0x4dc24542658862) (w 0xaac12a413783ba 0xa840da41dd8732 0x7600b801c84d7 0x95206fc43501bd))) (q (q (w 0x442137c2ab0742 0x446086817f020e 0x9ee0b381650505 0x1afa0a9c1cf02a5) (w 0x100433641cf8636 0xa5e08c8362850b 0x502159c11d06cd 0x7c1ec4141803e)) (q (w 0x7d600f81f485cb 0x53219bc01f0d79 0x7c0ef414d803e 0x2600f800883bf) (w 0x4a007c01f001d 0x7c3834013803e 0xd5e00f861a8683 0x9320d9c01f0365)))))) (q (q (q (q (q (w 0x242b4401f803e 0x2400984e0849b 0xd8e00984da86c3 0xa8414c81b30012) (w 0x4c00784e28367 0xea404e43678012 0x3c126436980a2 0x12d21bac013049b)) (q (w 0xd521bcc0090026 0x3c1b143898696 0x1442bc43638012 0x141c03d851080a3) (w 0xedc1ac43938dee 0x5c40ba8140873b 0x4c007801482eb 0x3c1bc40158012))) (q (q (w 0xd86007836086f3 0x5060fb81f30281 0x6037807d0001 0x1ce2a380730a59) (w 0x95a1cfc42f0d35 0x15b21d3c2a1044a 0xaa42b643ab8616 0xabc1a443b1853e)) (q (w 0xf26198856c8767 0xf4618583190025 0xf6634b84390c19 0xda402882ab05c9) (w 0x5d60ba877880a3 0xd6a1d5c3190755 0x19ca1adc3bf0446 0x9321dfc6770856)))) (q (q (q (w 0xdd2126c30b07a2 0x15b21efc309062e 0x7a41a243e58542 0xfce15183ec87cf) (w 0x17ea1fbc42f0a29 0xc640784417885e 0x106e36782fc8833 0x107e217842b0c15)) (q (w 0x1a6221ec2a10bc5 0x10b4300443f8872 0x6fc2974445885e 0x106e20d84828893) (w 0x112e18483170ad9 0xd0c03183090ad9 0x1e02226c6470e4a 0x1c94323445382fe))) (q (q (w 0xcac2b6446b8cea 0x10dc34b446d80c6 0x1136226867488df 0x191c226846b08d9) (w 0x1b4c014444d8cea 0x54423a821d08db 0x4341a583c3031a 0x42c088421d82fe)) (q (w 0x12dc234846c8217 0xd2c08683550982 0x69c2e1411182fe 0xf541b843558362) (w 0x11b61ea83ea86e3 0x7d410380c50681 0xce0198372818b 0x119c263810f0051))))) (q (q (q (q (w 0xd2c24184850972 0x19fa0fac17f021a 0x1352103c401021a 0x11c60098009001e) (w 0x178a1b8c23706e1 0x11b223bc309062e 0xe64323446d8536 0x7d41ca447f872e)) (q (w 0xe261be83888917 0x5f60c1818102f9 0xaa0c0c37d0439 0x3b42a385030636) (w 0xae33a864701ce 0x152076c1070311 0xe841ad40558106 0x41e1cc83708107))) (q (q (w 0xef20b5c37d02d5 0xe2c02541838706 0x4ce1be81328097 0xa2088c37d0221) (w 0xdf40fa4029821a 0xe3c1c286848313 0x1b4c233802883eb 0xd6e19583c8843b)) (q (w 0x1d821b8c43b0ce9 0xa6400443bd8072 0xa542b643c98542 0xecc032846b05ee) (w 0x5a4281804f041a 0x19fc086848f02c6 0x74c073840103d6 0x73c22685470ac6)))) (q (q (q (w 0x16fc323852d0556 0xb5c36c85db0cea 0x10141fc82d305a2 0x11b40ad8122841b) (w 0x11ae0248399020e 0x834248c1a50c19 0x8361fc82d70a5a 0x120c36782070319)) (q (w 0x17cc0bf81f10d46 0x11342b185bf041a 0x1b1c1fc82d305a2 0x1a5c21c86b6831b) (w 0x634093867500a2 0xb5c168852d0c8e 0x19d20c6c3f905a6 0x802103c3f905a2))) (q (q (w 0x1834246802b03d6 0x7340f187490a62 0x1a5c06c8503071a 0x113415582ad0ac6) (w 0x191c18d867f0692 0x151c16982bb0676 0x63403685db00f6 0x10141fc85bf040e)) (q (w 0x73c36c402b8802 0x1abc355807b0a8e 0xb4433a8127031a 0xb5c29682d30c8e) (w 0x16e2015c02b07f2 0x36607f85b706f6 0xd0a07fc2d50055 0x19ba0c6c3090656))))))))) (q (q (q (q (q (q (q (q (w 0xff426b42078d76 0x8be367822e841b 0xab6184831701a9 0xaee186831d0ad9) (w 0xc36189831b0a81 0x18fa18ec2e108b9 0x11363738645070e 0x1baa22ec0930e15)) (q (w 0x14f20f7c1ef022e 0x4b2249c081010e 0x17e2096c16d0086 0x5fc09f40998132) (w 0x19e3698066892b 0x125e0de81b70b89 0xa2237c43308dd 0x119c26382b500f2))) (q (q (w 0x5fc24184850d9e 0x114400e82b48933 0x4441c484c108d2 0x4740bf837d021a) (w 0x5bc01e82748223 0x7bc0a281ed0506 0x1bac09580950132 0x11c1be84990222)) (q (w 0x2c0bf811d0786 0x64201ec10d0326 0xb7428d40958f36 0x1b5433a409985c2) (w 0xa0e21a86d684eb 0x18021a2c6b10689 0xf6c1f4414f829e 0x19141c086408937)))) (q (q (q (w 0xdfc2dc41f583ea 0x7d60fa85bd0b5e 0x116a1bfc71b0a29 0x100c07f864d0866) (w 0xa741988346893b 0x128621a85fc893f 0x100c160831f0cb1 0x1942251c3f901fe)) (q (w 0x1afc01e82ad08d6 0xb8428e81cf0a82 0x7fc24e84a30ca6 0x16c4327819307ba) (w 0x3fc362840301fe 0x147201ec0ff08b6 0x19640d2846b85c2 0x3fc01e85e707f2))) (q (q (w 0x196201ec4010806 0x3fc01e86570862 0x100c25083f90806 0xf607f845b01fe) (w 0x10c432b805108d5 0x127425180ff0806 0xf607f845b007a 0x3c2235c39908d9)) (q (w 0xa8c004446d854e 0x5b4127449d8536 0x128605186b4849f 0xdb2251c3d506d9) (w 0x10b432644a78736 0xf6c0a544a98cb6 0x52e09c82610546 0x48a08bc1170465))))) (q (q (q (q (w 0x8ce1b7836d006e 0xc140c584790841 0xd620c5c1d900f6 0x10c43334359870e) (w 0x11e621a85fe870f 0x12ae17682e90a35 0x17cc0bf841b08a5 0x12c601e85fe895b)) (q (w 0x192a259c3090685 0x78421144b58806 0xca425941e1878a 0x19a4015845a878b) (w 0x12ce176851e8057 0x6940d384b50cd2 0x12ca25ac03d078a 0x12ce1fc802b01fe))) (q (q (w 0x160a25dc2350591 0x1c9406a44bf8806 0x130e17a86390efa 0x18e2265c32d0b1d) (w 0xab419682f50976 0x192c28e86590986 0x12d401e81a70806 0x130e17c86468977)) (q (w 0x12ea266c2b905da 0x16422544b38966 0x12ec25983f9099a 0x1df4392856c89a3) (w 0x12ec26684b509a2 0xd22268c4b307f2 0xe2c34b86470d96 0x16fc200867f071a)))) (q (q (q (w 0xfe4268852c871b 0x134425584ba89a3 0x1386218864489a7 0x12ee26882ed0975) (w 0xd9c109835703b9 0x3c0098009036a 0x134639284d286cf 0x12ec268805901e1)) (q (w 0x69425a84b309a6 0x12d617484e08967 0x12ee143800f048d 0x134622582e908e1) (w 0x140a269c309062e 0x7d425a8697025a 0x4b425a8646825b 0x4740cc848508ce))) (q (q (w 0x12d4343412d82fe 0x7f4355412d825a 0x9942f9412d825a 0x12d42ed412d825a) (w 0x7fc269872d025a 0xb2c04481bd0966 0xc5c18483470976 0x76c1208182825b)) (q (w 0x1cb4021811d02fe 0x13ec2e686510bce 0x196415686390b62 0x12ec1658089025a) (w 0xc2418b84b3068e 0x134c156412d837a 0x6f4096832d0307 0x60e0de8182825b)))))) (q (q (q (q (q (w 0x7d6196823f0591 0x193a096c12d0306 0x76c1c783530802 0xa9c02181cd0cae) (w 0x13ec2e685e70392 0x12cc31c80d50b62 0xd0c19482270692 0x10c415386448307)) (q (w 0x76e11382e908e2 0xd0c19481bd0719 0x5b41a9874483fb 0xa9c02181cd0d2e) (w 0x15b428186470392 0xfe40ed81fd0b7e 0xd0c19482270692 0xa9c13240438306))) (q (q (w 0x12cc02183610be6 0xca41a4822707f2 0xa9c3a140438686 0xca402185db06ea) (w 0x4b41a48343044e 0xdd4154812d87f2 0xd0c19482270692 0xaa421881b482db)) (q (w 0x5b402183b30762 0xd241a182270652 0xb22021c2b907f2 0x3c0098271042a) (w 0xc5c14f833d003e 0xcb4268401f8612 0xc2418b83f9068e 0xae400f812c82db)))) (q (q (q (w 0x7e021816d0086 0xab419687990259 0x352021c01f0626 0x60a096c2a90806) (w 0x89c194812d0806 0x7c02183490686 0x10e1968798803f 0x7e0dc8405003d)) (q (w 0xf1439284310ad9 0x6d41fc801f00b2 0x7c02c83c50e4a 0x12640f886ea825b) (w 0x71408e854b06ea 0x541bc832f080a 0x1443bf826f06ce 0x84c09683dd039e))) (q (q (w 0x4c007836106ae 0x1c9402c82710012 0x5625983c5003e 0xb24167832f015d) (w 0xf141ab80150966 0x7c02c800e803f 0x164138401f878a 0x7e39283c5003e)) (q (w 0x1641e280130012 0x184c03886e4815f 0x17342f3855b061a 0xf4364412d8626) (w 0x60e179859682db 0x1362076c1d701d9 0x10d426c41c5885e 0x75e21785fc8393))))) (q (q (q (q (w 0x173a0edc17f0689 0x7c2d141fd807a 0x10d4214858b0aea 0x7e00380110866) (w 0x3400380110389 0x84c1fc85a28427 0x1c0e442138b3e 0x84e1098011001a)) (q (w 0x38207dc06f01f5 0x6f410940e18522 0x7c2bf42418a1a 0x9960f88394803f) (w 0x542c582ef003d 0x1c008803d09be 0x1d04109850d001a 0x9be1888722803f))) (q (q (w 0x7e00f82410b3d 0x5fc23a821d08f5 0x90618a82be843b 0xd0a148c2790685) (w 0xab6194829f860e 0xbbe188830704e1 0x136a186c09f0da1 0x10c431943458852)) (q (w 0xdb40af8124871b 0x10ac26d412586e6 0x1d5a1c6c38d07f2 0xca43c1438f8736) (w 0x196407f839e8763 0x134601e869a896b 0x134e1cd823700d5 0xb3211fc23f0945)))) (q (q (q (w 0x11431744a38666 0xce019875689c3 0x642271c3110421 0xb32276c07103b2) (w 0x8e40ee44f18652 0x906042824089ef 0xb3a27fc3c707e5 0xe8c030450b8136)) (q (w 0xd5c11a800880c3 0x98414584d286af 0x1712092c4a7024a 0x1d1c24b428b885e) (w 0x129e21586c28747 0xca4269c21106e9 0xf7c269450d865a 0xdd21efc3c50e5a))) (q (q (w 0x9341a143758632 0xd0a10fc72d043e 0xbac3a6424d8a1a 0xdd2269c3a30a22) (w 0x1cb410f824d0652 0xd941de80b6843f 0x121424384c708ae 0x153c0718705011a)) (q (w 0xe4c2e582ab0e52 0x176410f84d30a6a 0x1694253811d06fa 0x173420981bb06aa) (w 0xfec2e9834b07fa 0x87e1d185110baa 0xe8c126c3fd0e29 0x5cc1ed421f843e))))))) (q (q (q (q (q (q (w 0x10b4361417387c6 0x5ce0b983ec86ab 0x176a159c2310565 0xdc098435586aa) (w 0x93201bc36d06de 0x4c62ed83a30582 0x69c02b84d30b95 0xd542e8821f0376)) (q (w 0x4c42e7421f8bb6 0xa8c39f4131843e 0x93625d82ca843f 0x94c116c4070459) (w 0xa2a129c2bf04ee 0x110c2ed41318262 0x11042e842778d86 0x9de20e82768517))) (q (q (w 0x144420182ed0b99 0x1b0c2ed81fd002a 0xa2c13b85c5083a 0x9de20e86c30bb6) (w 0x107436184330bb5 0x9dc1ef85d88517 0x7f614581fd0ba2 0xb3a11fc391047d)) (q (w 0x5ec02e42438486 0x1774214813080bb 0x21c012413183fa 0x7f604280ba804b) (w 0x147213bc4490b81 0x1c42a1428b85f2 0x1372165c5cf0a3e 0x70c34b4355871a)))) (q (q (q (w 0x26417a863a86cb 0x147a04cc31d0cd2 0x1d2a1bac51d01fe 0x3fc33440b18162) (w 0xa8c12e43a38cb2 0xef619483468547 0xf7e18383110ad9 0x4ea209c3f90055)) (q (w 0x2cc04c413b8666 0x87e1d0821e8133 0xd9a014c17f0051 0xe14270433384e2) (w 0x14bc03b85dc86cf 0x110e0d780de8883 0x129e3bf82f70d7d 0xcca1aac00906a9))) (q (q (w 0x13dc11f823d0446 0x1aa211fc3dd06ba 0x28429e433383b2 0x5c0a844bb8136) (w 0x1ba4095821d0032 0xd2c0bf811d0786 0xa443944017821a 0xbf43074151865e)) (q (w 0xcac14f4291837a 0xd8c153843e853f 0x19ac197856489a7 0x196a1f3c3e70c26) (w 0x138616b84dd87fa 0x27413f81cb02e9 0x10e434c83a50382 0x2dc17580390c92))))) (q (q (q (q (w 0x196c34f8077039a 0x1b3c22b80bd07fa 0x121c075808d01ba 0x159409e83630906) (w 0xcbc194832d07ce 0x64c0ff85a30646 0x5fc0c380b303d2 0x3343bf8698827b)) (q (w 0x1a0411882390d12 0x121426383fb0592 0x4f4166808908a6 0x4f636e847c819b) (w 0x5d61a18279068d 0x6fc13fc2eb0a5d 0xf9e1fe865b0c92 0x9dc0d480cd0be9))) (q (q (w 0x1b0c2e081bb0c1e 0x1124270866a819b 0x3362e083e7019a 0x192213bc2d70cd5) (w 0xff406443e785d6 0x112616984dc8193 0x14140b480f7091d 0xe6c147825d009e)) (q (w 0x11d435083950d12 0x152422c807b0522 0xd8c1a4831904fa 0x17740bf80cd0366) (w 0x6ac2fa81e9036e 0x10fa027c1bd0c1e 0x183c027832b0efe 0xd22027c063037a)))) (q (q (q (w 0xa7c0d983630622 0x13e031804f0cb6 0x544394828706c5 0x13c064830d0276) (w 0x3261f8876a809f 0x624344802f071d 0x17d409383fb0d02 0x1ccc15882c50462)) (q (w 0x12bc22486490ea2 0x177433586a3090e 0x15940f880cd036e 0x13740d585f5009e) (w 0x58c1cb83ec81ef 0x12341ca82010d12 0x11d436786990d42 0x116417e80e70872))) (q (q (w 0xd8c18c82810a92 0x3341a383bd065a 0x15940f881bd0c1e 0x6ac2fa817f009e) (w 0x17741fe865b01ee 0x134a073c349036e 0x183c11383430652 0x4ee07380f7037a)) (q (w 0x2242a4841b032d 0x8060bf82cd0e62 0x8041b1829d087d 0x39c09d833d04f2) (w 0x7c407b83fd0cb6 0x6dc2fa860f0bba 0x13c2b281ab037a 0x95413e806a809f)))))) (q (q (q (q (q (w 0x1ca40a8824c81cf 0x2342788565065e 0xa3c1b340f78112 0x3dc0cc848508ce) (w 0x19ac1ff85dd02fe 0x13c297824b05be 0x3de066811d06ba 0xfc09dc4c70051)) (q (w 0xf0c0cc812b090a 0x1a040bf837d021a 0x14bc1ff83fb0bba 0x6de066811d009e) (w 0x1b3c15a80750051 0x121426384670906 0x13c40d9872880eb 0x24c046866b0aca))) (q (q (w 0x3dc32481b70112 0x9da07bc04f0a5e 0x49c1fe865b00ae 0x64c027852f019a) (w 0x137207bc0f70d12 0x14bc07b864905d6 0xf9c29740f7809e 0x9da0d9c4dd009e)) (q (w 0x196c027852f0156 0x2ae07b85f507fa 0x9da0dbc2e50139 0x13c29780ab0d72) (w 0x1a2055c3fd0cb6 0x136c335848f014e 0xc416b836b02c6 0x27422c83e30ef2)))) (q (q (q (w 0xb9418c8281054a 0xbdc073828d06c6 0xaac09383b30efe 0xffc22085dd07f6) (w 0x33414783fd0cb6 0x183c055856501d6 0xe9407b85f5034e 0x13c29781b30d32)) (q (w 0xad4087817c80d3 0x118c36784b90da6 0xd2c1be812f08ca 0x1a4c11882390d12) (w 0x1d6426d417d8c6a 0x123c0e8817d0e3e 0x1774155862303d6 0xff432d83ff0882))) (q (q (w 0x3ac14783fb0d02 0x14bc02080ab0aca 0x1a42828169009e 0x17d40d3860f019a) (w 0x6cc34c83a501ee 0x14bc1fe865b04ee 0x17d42238439009e 0x474099404f81ee)) (q (w 0x13c21b867680d3 0x13c16a869a8157 0x3341688676819b 0x3ae1228756819b) (w 0x92207bc1bd0c1d 0xffc34d41338732 0xda408141698886 0x20c11180a90296))))) (q (q (q (q (w 0x27c05d40a98742 0x27c07084768177 0x9c41ab40e1802a 0x1c940c6861e82fb) (w 0x133a0c6c063099e 0x100c33541b38626 0x7ae18f81d18852 0x1ac24583990cc1)) (q (w 0x4c40f884010cbe 0x19ac25984050bd2 0xce42148261051a 0x14425382ab0b66) (w 0x157432584110efe 0x7ac0e8869d031a 0x1afa028c479070e 0x197420780990366))) (q (q (w 0x147c176864b05e6 0x4c2028c38700a2 0xbac325418d880a 0x74605082428367) (w 0x196a0f5c3ff0261 0x10b4100c66b019a 0x93616b86568487 0x17c212ac52b07fa)) (q (w 0x6f412a425d834e 0x9de18581b484ab 0xc1c32b818104b9 0xfec33e81bb0b7a) (w 0x97c08c80e484bb 0x34406080bf0186 0x1b4c252844f021e 0x42423a847b08fa)))) (q (q (q (w 0x10540ec84ed01c6 0xc4434c85610cae 0x6d4139872502a2 0x1a2c1a5837d04ba) (w 0x19f408680590c5a 0x1c40dd85bd07f6 0x69c3ab40e585fe 0x6ec1cd802f0472)) (q (w 0xd24194826a8213 0x9da087c0590686 0x43c07285450632 0x199c02c81090d0a) (w 0x14ac32281eb04aa 0xfe438640e5837a 0x466020816e821f 0x394087c10f0ce5))) (q (q (w 0x7bc0ac811881cb 0x5c09583ad028a 0x44402383c300ea 0x4740bf810d06fa) (w 0x5fc03a83948233 0x194402b864a80eb 0x7fc08c414587fa 0xb6c3b781a7028a)) (q (w 0xfec327414585ce 0x5143a7415987fa 0x1b7c0dd81a702b2 0x148a0a2c1eb05ce) (w 0xff428e415987f6 0x6f40a286f282df 0x1e941a78352828b 0xfb40ec818b02c6)))))))) (q (q (q (q (q (q (q (w 0xa0401c85070726 0xb94078809d0632 0x61c1a680e7051a 0x5fc155834905ee) (w 0x13c20a81590a3a 0xe9428e83750562 0x56628f877f0a1e 0x3c412ac28102e5)) (q (w 0x144c0ac80590212 0xd2417b83a5034e 0x6ec1fe877f0556 0x272078c5210a36) (w 0xaac17281fb0062 0x42412a83608063 0xbdc15583a500b2 0xb5c2f341598efe))) (q (q (w 0x53212ac3490622 0xb5c2f3812d00c2 0x96c279803901d2 0xa342a8845d07d6) (w 0x9541b080630526 0xd2417b81590e12 0x7fc2f582ab0efe 0x3c40d383a5030e)) (q (w 0x7ac0728145037a 0xa4c1fd814c80c3 0xbdc1d282d701aa 0x104c3bf82ab0692) (w 0xcca096c40f07fa 0x150403880f3027a 0xe40bd82d709f6 0xa04027809d07da)))) (q (q (q (w 0x1c94188831904fa 0x5fc1d28093025a 0x72a049c2ab0692 0x13f422780f30eea) (w 0x5ec102834108fa 0xfb40ec83330406 0xa0402785430596 0xe940c387250632)) (q (w 0x161c155834905fe 0x3a607480b6825b 0xe424384fd08ae 0x1dc046861302f6) (w 0x192c2ae83eb04b6 0xff40318293051a 0xe94049812d0c3e 0xaac1a482f702fe))) (q (q (w 0xa040be40938efe 0x4241fe80e702e6 0xbdc049805907f6 0xe94155877f0692) (w 0x46402b866e8127 0x16d40ff83fb0cda 0x4f616b864c825b 0x24c096865d07fa)) (q (w 0x3c40dd81a700c2 0x6f40f580e5028a 0x18416b86de80c3 0x3940de814501e2) (w 0x3cc29f409383d6 0x13e41048731016e 0x1ae415784710112 0x184c2ac872902a2))))) (q (q (q (q (w 0x11d423e86a108ae 0xfec396863f056a 0x24c36f863b00ee 0x3c40bf81bb0b5e) (w 0x18f40de81eb01ca 0x1792049c14500c2 0x1860308093034e 0x1972049c1f103b5)) (q (w 0x1640da40e5885a 0xf433383c50e4a 0x1a5c0e184330ce6 0x4c2078c0610c8a) (w 0x8e43ac412d8342 0xbb432d41458732 0x3e20acc4290a5e 0x3e6340822f098a))) (q (q (w 0xca4004831102b1 0x1640d283470692 0x13fa0acc4b30556 0x10a4100417782ee) (w 0x6d6259815902fb 0x13404e8133074d 0x4ce11282610006 0x1afa0e5c4b302f9)) (q (w 0x6d60da81db8622 0x92401183990139 0x24183833f057e 0x8e11480030556) (w 0xd1a04ec23703b9 0x27400182ab03f6 0x12f2011c2290046 0x134259805105c2)))) (q (q (q (w 0xaac114802304ae 0xd1c17b83488047 0x6d401181ca813b 0xd8a011c0f102b2) (w 0x69429741598852 0x14417084b30852 0x160c1768518836b 0x776008800d034a)) (q (w 0x29c38f84f106ad 0xec4352800e83f7 0x7ec1a24203815a 0x1e3a0fdc2030966) (w 0x9c417782038652 0x6d40fd81dd00b2 0x1d020dac02301e2 0xf1c24d41dd8966))) (q (q (w 0x7cc0a081f70682 0x3e42e0414184c2 0x1b4214835d01b2 0xed4140840d057e) (w 0x87c38b83e904a2 0x8c4259810506d6 0x4c40cf81150e3e 0x29c15581410342)) (q (w 0x7741ae862304c6 0x12cc39d40d98346 0x29c13140f98d6a 0x77406c80f9015a) (w 0x1960bd8064815b 0x6d405681db0395 0x8e07880610046 0x8e01184b30e71)))))) (q (q (q (q (q (w 0x14ba056c40b0401 0x10cc0c240d982d2 0x41601e805081f3 0x177a0a0c03d0cb9) (w 0x6741674169885e 0x6860278676830b 0xd220dac42f0c01 0xc6c21141cb8552)) (q (w 0x7761fc85f483b7 0x7ce2f883f90e31 0x7de0d581a70a29 0x10ac0fdc3f9009d) (w 0x17f417585fa840b 0xbac0d5852a8413 0xb5c295421f8c8a 0x492112c6570356))) (q (q (w 0xe6c11286670472 0x8141fe8657043e 0x43c092c1f307f6 0x19da10fc437021f) (w 0xff4326422587f2 0x69c21c8600846f 0x7cc092810f043e 0x49621781a0821f)) (q (w 0x10bc11241f3807a 0x87e2f581a70c02 0x1452124c3f90249 0xff4128c42f0412) (w 0xc64185800884ab 0x96e16b870884af 0x5140eb842f03ee 0x6ac0d382550556)))) (q (q (q (w 0x1bd20ebc10f07fa 0x644252847d0192 0x4340ec807b031e 0xbac03040c9860a) (w 0xf7428981c1031f 0x6da12ec12704ab 0xa7412b41b78556 0x3241a383430a6e)) (q (w 0x6dc2f286fb0ec6 0x4c43ab825d0172 0x75c2f685e707fe 0x43c1cb83fd07f6) (w 0x75e0fd81270006 0x13c0d381a90ecd 0x5a20d4c1d707f2 0x13c0d485a70376))) (q (q (w 0x9520d4c1d707f2 0x13a0ebc1bb0362 0xfe40eb816982d2 0x87c08783fd0bce) (w 0x1d8c14e834683f7 0x8540db809b01d6 0x6fc05c8033006a 0x43c1cb857103f6)) (q (w 0x912019c21f0352 0x146205cc0350efe 0x3ae26f84d705ae 0x3ac052809d0671) (w 0x6ac12282ab0172 0xbac26a40a5806a 0x29c11c84d70a32 0xdbc01a83d5014a))))) (q (q (q (q (w 0xe5c0d483fd06e6 0xcc0ce81ab021e 0x10bc0274033843e 0x10bc12d85fc806b) (w 0x87c1fc804f07fa 0x1ad412840a5834e 0x6ac05283f9009e 0x69c10f83fd0066)) (q (w 0xd61fc80348067 0x10641a440a583ee 0xcc05240a7813a 0x1840b44033843e) (w 0xcc1ee824b07f2 0x1792052c21f021e 0x2941fe85e705d6 0xfe40b440a58066))) (q (q (w 0xcc0528513037a 0x2962168033843e 0x29410040b983ba 0x612075c3f907fa) (w 0xdcc05c80330dc2 0x3ac08783970472 0xbac0d5852e8067 0x29432d80330c92)) (q (w 0xce05c83fd07f2 0x43415a879b0739 0xedc0ec83ee814b 0x3ae0de85fc8173) (w 0x147a087c3f90485 0xfe40d04169837a 0x6fc1fc8500830b 0x6740dd8514833b)))) (q (q (q (w 0x676093819d03f2 0x1bbc01d80fb04f5 0x3b40a981170e22 0x1f4260846908a2) (w 0xedc052835900de 0x8640bf81930016 0x29a01dc38b021a 0xec295872d08da)) (q (w 0x86406485070e62 0xfec098851b0a46 0x143c29083ff0212 0x67401981bd0a4e) (w 0x6f4169851e8077 0xee01d842b00c2 0x61401d81bd02dd 0x1be29783f70077))) (q (q (w 0xcc0c983ff0381 0x1be1fc806e814b 0xc3419780e10685 0x17ea053c6010962) (w 0xd443b540e185a6 0x62c09f87a508fa 0x51c29c81d900f6 0xcac21e40fb85fe)) (q (w 0x5fc07d83430692 0xac40708063092e 0xfec30184150066 0x3ee1fe85fc81c3) (w 0x1db42ff85a901c2 0x18042a980a70342 0x79401981e903e2 0x1be037803b033a))))))) (q (q (q (q (q (q (w 0x2053c03b0369 0x29c0c240018236 0x8cc09c8336814f 0x54c0004037806e) (w 0x7bc37582b501da 0x64c005848908a2 0xd0a000c10d02fe 0x17fa070c539028e)) (q (w 0x65c04482cd0586 0x76409f84750d42 0x13bc213832301c2 0xdc1e683d50002) (w 0x182c1cb83fd0bfa 0x1bc0c9834d0856 0xcc0bf841d0c0e 0x29c0ce82490b52))) (q (q (w 0xfec30140018076 0xec1248001006f 0x183a000c1eb082a 0x924000806f87f2) (w 0x102c09840018076 0x29e1fc875a8077 0x27c19a40e18002 0x1bcc0de80e08213)) (q (w 0x64c02b40e18002 0x10ec07041178066 0xf243ac40018002 0x18040f9865c81c3) (w 0x51e00783548237 0x19cc0b7c42b0341 0xf441858146830b 0x4c0a3419d8632)))) (q (q (q (w 0x72c3988043028f 0xb9c17886388353 0x6ec0178756836b 0xbe1cd80330326) (w 0x197209ac13506e5 0x411c810f027a 0x183c21d81a0821f 0x45c100413d87f2)) (q (w 0x4f40dd83fd07f2 0x43c0174117888a 0x17fa017c11707fa 0x401a85fd05ae) (w 0x15a01ac3fd005e 0x3841fe86cd026a 0xd411c83fb047a 0xbc1cd80330326))) (q (q (w 0x15e1508146806b 0xd4125820500c1 0x40da802f805e 0x6ec22985fc806b) (w 0x7ac31c8045056e 0x405a802f0066 0x6ec22985fa808b 0xccc23a86a1005e)) (q (w 0x401981eb02fe 0x2cc0ff80a4821f 0x43405c40a58002 0xfec1ee863f089a) (w 0x2942fd811780c2 0xc14175810f0b5e 0x1a8401780b5008a 0x139c23d84a508ea))))) (q (q (q (q (w 0xd40d0833308a2 0xcc0f5817f07f2 0x45c2d740458002 0xbc353810f0bf6) (w 0x11f422b847b094a 0x5fc199845109ce 0xc14000803303d6 0x23435c8558814b)) (q (w 0x18ec31e80a50112 0xd40d0802f05d6 0x114000803307f2 0x23435c855a814b) (w 0x2d601980010112 0x43432b82ff0171 0xabc1a1864f0dce 0x1ca419783fb0b62))) (q (q (w 0x17f42ad84fb0376 0x2dc07a80e301e6 0x19343258639016a 0x115c2738045014a) (w 0x11ec23e8451094a 0x5fc01a81a10666 0x1c401783f90066 0xce1fe81eb0002)) (q (w 0xfe432d802f07cd 0x10b401ac3fd0002 0x10c0ce81a8808b 0x8bc232824f09f2) (w 0x113437c863f021a 0x6ec1ee83fb0b5e 0x7ac31e853f00c2 0xfe40d0802f0002)))) (q (q (q (w 0x10c17580008087 0x10e0f5800100ee 0xa9c27540a5846e 0x7d406a83190692) (w 0x150205ac73107fa 0x10c05280b507fa 0x17f2021c3f90342 0x10bc10440a585d6)) (q (w 0xfe40d0802f0002 0xcc02283fd0086 0x41fe81b28067 0xce01780330c76) (w 0x2aa021c22f08c9 0xca022c3f90856 0x105a000c00105be 0x114017800100c2))) (q (q (w 0xf341b64001806a 0xf2c3bc402f884e 0x534089815d0272 0x1912019c2ab00d6) (w 0xc640e54035840a 0x2d60d881308157 0x1841258403056d 0x7fc20786b707ba)) (q (w 0x1adc1ee818e8173 0xde206ac1ff081e 0x153414f84e3093e 0x1cb4271837881e7) (w 0xb7c29985b30e62 0x184c24186cf0666 0x170406a85b101e6 0x169c098817f0172)))))) (q (q (q (q (w 0x7fc0d386b70362 0x1dcc1ee8061081e 0x8d408440b98eca 0x1cb4110837881ab) (w 0x16a41fc876881e7 0xf1407940b98172 0x10a421885c10b7a 0xf42d980b90b7e)) (q (w 0x2e42df84290b82 0x2e438785b48173 0x3ce0d781308173 0x4c207ac4090261) (w 0x61c0e04109835a 0x40e0c38102821f 0x2a2089c6ad0261 0x36409840a9830e))) (q (q (w 0x2b6056813081b3 0x104a08bc17f0f3d 0x7b40854131881e 0xfc0f6802c8217) (w 0x4a4095816702ca 0x198c1b380610702 0x1bac23d84670c32 0x11d435081990116)) (q (w 0x16cc08e80b502fe 0x1c2400086610376 0x22c048810b03fe 0x11d435086eb0332) (w 0x2d40bf86190cc6 0x16cc0ff8709023a 0xb600086610376 0x12040a9806708c5)))) (q (q (q (w 0x3b408e865f0512 0xb41fd85b302fe 0x7fc38481310cd6 0x18405a80010cc2) (w 0x10ac335402d8376 0x15a016c02d0262 0xf941a4403f8532 0x15e02c83ab0e62)) (q (w 0x100c1b281c30e39 0x182a033c6bf07fa 0x5641ef408b81e2 0xc1c18883fd00b2) (w 0x1ca2033c0670626 0xa1433b40918556 0x33607f80cc816b 0x17ca078c1a50a41))) (q (w 0xc8411340ff834a 0xd22085c26104d2 0x5a2094c72d0896 0x322016c5ff005a) (w 0xc98432 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(2,963870386419851397),(4,119860593524869),(5,1491011),(7,119860593524871),(9,119860593524883),(10,1139534415212847257),(11,31435871794156094114668585),(14,10920940888539839766533),(15,1335320),(16,62871669684270893469147278),(17,8301904128510815764552),(18,990909026278645893),(20,886454532439467932373360123908),(21,139104865665144),(22,136903559659584),(23,115460976102887661178175550),(24,596757225119606647425972379847),(25,5111763977345340566994031556001993),(26,1121528263711719496),(27,136902083379264),(29,1744948),(30,2072663),(31,1080987620258488521),(33,89766727071536027625922580),(34,2039921),(35,3800484172986658979881),(36,8892371098750474723463),(37,107598198429891477224464425),(39,138555177050236),(40,14362288214),(41,38365811920806453636391324482660539411576364630033),(42,8117414155484079988869),(43,9150598488687086116984),(44,123709488226505),(45,389300641935207681905832873525591345864708),(46,8892402629996791210129),(47,136352327770232),(48,136902150586440),(49,123708951306399),(50,8892267498363100971144),(51,123709488275657),(52,33249260523575288963399721),(53,70126110207823587592184006),(55,136902083575872),(57,9150287705672744869909),(58,31133566376633007601950745),(63,9150292209824074612856),(65,1085493418036633764),(69,131948912115776),(72,1085491219684466847),(73,26296350433634148340146196),(74,1607818055877165076),(76,136353804779545),(78,15101288656),(82,954868679018283033),(83,136902083354688),(84,596756620619803342067488464949),(85,123708816728209),(86,138552827412532),(87,9335065929424383320257),(88,1080969473349263401),(90,123153624629344),(92,1376296),(93,968361341327933576),(98,72844901921765158481551517),(99,1008928926910234782),(100,37782658488106155097006109),(101,71637415128354257066598598),(102,8322211925),(106,968387732828315801),(108,138546787024920),(110,232751467765222564116929134614),(111,16913006713),(112,8560302679977648242821),(114,123159664631894),(115,70126110248358183530209478),(116,84625951183758698876117000),(117,1121512865716142144),(118,11363757328498919055401),(120,1008912431684780056),(121,12953264180),(122,1876020),(123,1135044005563695168),(124,16913268857),(125,136902083248192),(126,13208364209366676987945),(127,1116998820728602678),(128,1040449724912705683),(129,774711505958502453),(130,16980295801),(131,1085494517682479270),(132,12953395252),(133,1135030815384264860),(135,864791195288797237),(136,3984960646211910934569),(137,8322482228),(139,11363577188362450542621),(140,277329702366310821784260517913),(141,1121519466880434272),(143,123709488029855),(144,9150566960191495512184),(145,819750800968704134),(146,138555175993409),(148,76473708761177074922291320),(150,12953509940),(153,72846082630497610763542661),(155,307041168638452088749129302044),(157,1052338497703708889209842769924),(159,11363649245956354228265),(160,139103255052384),(162,8892371093253386739845),(165,72846340956972236735357093),(166,76171219038349435975893196),(167,131956429291616),(168,123709488210079),(171,1071984270166909129),(180,1121513967912140824),(181,13134545706772720951337),(182,136347495702615),(183,138555176132704),(185,72846488539945770031890625),(186,15101313229),(187,8892375591354986143917),(190,138552828133497),(192,31133566480215799031472148),(193,136353669718041),(194,1135044011402985568),(196,93997782959226897801060393),(197,37783433354946639397535773),(198,2072628),(199,1121502417604223001),(205,1396163716931960863),(208,138555176222816),(212,8855450586257451884689),(225,16913399929),(226,864771401797632125),(227,139102985756733),(228,864771401797632121),(231,1139543211977023645),(232,127008022667399),(235,75264524470948987971215414),(237,1139540463197847709),(239,1139516821281816738),(240,1139543211641413805),(243,1139540462862344349),(245,2039860),(251,136901479104536),(254,959353042561581192),(257,8892344074405139898569),(258,16711950449),(259,8486529217774857560160),(261,1085491219550249117),(262,1121476580557750356),(263,1139543210634780829),(264,132506252443853),(265,1573027),(270,93393320049403090404974596),(274,136904231059552),(275,15101296847),(278,959378884239335556),(286,1040455223679312073),(287,8892371100951109099721),(288,1013427027301343385),(291,1035941177416278150),(292,16710893633),(294,1080980466318368793),(297,8117526774061730963588),(303,33551491928950896100589612),(305,923326993851793540),(306,11437445226701668032543),(307,932334193106534532),(310,986377388634980484),(311,123709353992393),(314,136355549806688),(319,1134990677303271497),(321,16107700345),(324,8412679160296561352741),(325,1117009266021662793),(331,3991983132392807325053001755931206494487461892),(335,123709756711071),(337,8892375591354986168456),(342,123709756727509),(345,108206203155103788065808425),(346,11363649242107862130708),(349,9335169515514951745656),(364,76170628670473785577144476),(380,136353669521433),(390,1013428126947205273),(398,136352864329753),(429,9150598493085333971064),(440,136354475212865),(447,131954281480216),(452,13134568225872583925796),(454,80273342496881),(458,11437445230550093045801),(462,107599010140684363212816420),(463,138555109081153),(465,1139547059529613432),(469,9150598491985956544632),(471,93695551328666361425813529),(472,123709756727431),(473,132506252443793),(479,138554573062240),(481,10957829906074121445417),(482,139103322202327),(489,131951596904472),(492,136355549544568),(493,131407076245678),(495,9150598491986426708088),(505,8892393620597171101872),(506,3514709),(521,16980295800),(527,16107700349),(546,15033958525),(549,9335169517714511872120),(551,3514653),(552,3547445),(554,3449113),(555,3514649),(557,16979525716),(559,3514655),(560,1396149973036736534),(563,3481897),(565,1085494517682479280),(567,16644964449),(569,127008492937417),(575,1085495618804056136),(580,3547447),(581,257522661737839316826474324009),(584,1116993323170463808),(585,8265100695865148883040),(586,11363649245956488470569),(588,93997782959210404992327709),(590,1085487370991116421),(592,1040449724912951449),(593,120410952949910),(594,3481957),(595,132506252435657),(596,138553499222100),(597,109961364316245),(598,614073270037942501373718536214),(599,3514711),(602,1117009263874203713),(605,8265109703064537825376),(606,138548666638360),(607,16979877972),(609,1117009269243183129),(611,3481959),(612,2941239),(613,1085491220020125903),(614,136352864313369),(616,136347764326487),(620,864771401797632064),(621,1134987379439861884),(625,132506252386509),(626,123709756727494),(628,3383679),(629,131955623436372),(630,11363757328497979400217),(632,123709756727446),(635,8892371098751414640836),(640,138548666179608),(645,118210788794515),(652,684627416702812184),(670,1008886589873487968),(694,1117012568181407864),(713,26296424243129542303277076),(740,108202698242201285109932073),(753,981897982156210240),(787,16644571233),(793,1116972980930379896),(795,8560329699926614810760),(848,3383607),(849,11437373172956055117855),(850,1013428127551529110),(853,84120693112872),(857,2287643992259098345492),(858,127008023060630),(859,65974992961560),(863,132506252443849),(868,138555109081185),(869,9150670547930928717944),(871,3416373),(873,3383655),(874,131956428709984),(876,136355548954689),(895,16107700321),(905,7084252354570109820981),(907,1085498367650930864),(910,138555109081201),(914,139103322087625),(915,703177750965524787600768081940),(918,132506252402895),(919,123709018448029),(920,123709756727453),(923,138552693170260),(924,138551887863880),(926,138550679904310),(930,139104864895076),(937,16913399905),(940,1044949476249747589),(950,123709487833241),(956,8892393620598513279152),(959,132506252460233),(967,1085491220154384585),(977,14430101654),(978,36875853429412795251048468),(982,15385134050509878386741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7542a181db0cd5 0x5aa098c1cd03a6 0x119c252812b0032 0x4c424a847b043a) (w 0xdf408e8111076a 0x640d585e88033 0x433085b30512 0x7ac33481bf0cbe)) (q (w 0x5a42ff40198cd2 0xfec33480b30032 0x104c33580e50cd2 0x3961fc866a8033) (w 0x19d2098c03d0031 0x1b2433a413588de 0x19a209ec0f90273 0x50407c414782da))) (q (q (w 0x13941d882468283 0x56621780cc82a7 0x54e000826902a5 0x2ba0b2c3f90a59) (w 0x59e08280af8e4a 0x2bc0b383f90745 0xba428e40af8806 0x59e20180af0a36)) (q (w 0x4120b4c1b90171 0x594082c167002a 0x59400a813082cb 0x2bc2614105820a) (w 0x4c61fc81050806 0x59609882f50209 0x59431c82ed0261 0x2be0828403015e)))) (q (q (q (w 0x41620782e90515 0x41608284ab0c71 0x4c625584cd0a59 0x55a0b2c1df0845) (w 0x13242e441678732 0x26c050863282db 0x1f436980288137 0x12c0c083c3096e)) (q (w 0x12e18c82108053 0xb3a03ec3c107d1 0x12fc26d40a18112 0x7e059801e830f) (w 0x1464219818f0b3d 0x14f41c68187003e 0x7e26d8213015e 0x2e20c3c0af0391))) (q (q (w 0x61c29e418f8752 0x15b20c3c4db0866 0x136c136818707f2 0x7e00f826704c6) (w 0x19201fc2ab007d 0x69c0eb4065855e 0x5e1be8016830f 0x2e20ccc429003d)) (q (w 0x5e405c419d837e 0x6b60dd80b882f3 0x2e20d1c1a30171 0x5c405c41098212) (w 0x48e09381228173 0x43a081c1270205 0x664319410f824e 0x5c60f88460824f))))) (q (q (q (q (w 0x6f426c842f003d 0x7120d7c1990c66 0x66431982eb00c2 0x6bc28c801f071a) (w 0x18da00fc127041a 0x1cc39341278556 0x18430341998a8e 0x18403741af8d1e)) (q (w 0x14940de860480df 0x7fc31341b18002 0x28c0b885ea8367 0x8e401741718112) (w 0xf840b2402f8732 0x10d4300816707ae 0xbc20a86770b16 0xc8c06381f109de))) (q (q (w 0x5c416485eb0912 0x51414d82cf0146 0xbe36a823901b6 0xbe01784bb0d69) (w 0x3e2063c4bb059d 0x10a405a40db8802 0x193420180f8816b 0x4640f4807481f3)) (q (w 0xf741fc83be80eb 0x19d430082eb00c2 0x56c091411985da 0x56e20186768247) (w 0xf7403086750852 0x46432686010496 0x1934215815a82cb 0x56e0b286730232)))) (q (q (q (w 0x18f417a83fd0ce9 0x46608c864d02b6 0x46429081bd04e9 0x464078415b8c02) (w 0xba407c40f18c02 0x46429081bd0cea 0x31a07cc63d0c02 0x148407c823b0006)) (q (w 0x36c33a40038232 0x4642908601037a 0x27c251849c818f 0xe642af801f0eb2) (w 0x3cc01781010472 0x46429081bd0cea 0xc07c815b0c02 0x2ee05d855e805f))) (q (q (w 0x2ec0f8848b02d1 0x9c326866d040e 0x13412c82290456 0x14840de867501e6) (w 0x3c42f586010232 0x9e017866f01f2 0x1484013850b0a79 0x1932013c0030232)) (q (w 0x1b603684930302 0x1acc242801d0275 0x1b405d81f1072a 0x4341e1812b0072) (w 0x63c1d0811d0cda 0x3c42f5815b06ee 0x180408c852101e6 0xbc337800301f2)))))) (q (q (q (q (q (w 0x5a40b68394803b 0x2d4079837b0696 0x6f433a80f10bd6 0x19bc30081190a42) (w 0x740138231005e 0x9e0a58102803b 0x1b409580390175 0x31c336810d0786)) (q (w 0x7c40b48383023a 0xc017866f003a 0x19d407980f10bd6 0x180408c8521037a) (w 0x14840de86750282 0xa8a001c6010232 0xa00ec2230742 0x89433a402f886a))) (q (q (w 0xc0ff8445005e 0xb040de811a8007 0x19d41608140805f 0x63c1f9402f805e) (w 0xe219800280db 0x240078013003d 0x3e18b83090013 0x1b41f180b907b5)) (q (w 0x2bc1414013831e 0xa9c2f1406d8006 0x1b41e2872d0692 0x10d401e8051002a) (w 0x1b205ac1050006 0xf4028800f0e5a 0x1afc05ac0b50006 0x3a036c06d0006)))) (q (q (q (w 0xc05a806d00b2 0x3e201803d00a2 0x9fc32d406d81be 0x2e600781c2816b) (w 0x44003800d003d 0x36007817c800f 0x1ce2008c00f0e6d 0x9942b240bb801e)) (q (w 0x45a063c6890bea 0xba400840db83b2 0x3c25e40df8176 0x3e6271800881e3) (w 0x22082c32d0652 0x138c1a1829d060e 0x3c39e4119868e 0x2e408c80028237))) (q (q (w 0xb7405d412b81be 0x2ec08280508177 0x4ac06f80b90006 0x1cb415680f880a3) (w 0xa7c19880088173 0x1cc402580088177 0xc1c01f404b8e5a 0x2201fc3470686)) (q (w 0x16404e83490502 0x274149800881bf 0x37c006826f007e 0x63c0bc83eb0ef2) (w 0x3c0e182ab00da 0x1a0207cc0510006 0x10a406386890312 0x9f427b81730742))))) (q (q (q (q (w 0x37c04e83490012 0x34008809100b2 0x8c08d81c30556 0x92c001800f0862) (w 0x3607c806d00a2 0x31c34484990d01 0x5341cc84290a92 0x27405d80090526)) (q (w 0x9bc01f820b080e 0x8c08d80f9001a 0xc0e184310556 0x144125806d001e) (w 0x3c41768010801b 0x46036800d01e6 0x4403384290159 0xc0078051001a))) (q (q (w 0x1484017865c8007 0x3e1538008801b 0x1c4a008c17f01d9 0x74400f402383aa) (w 0x2540b5401f8102 0x101c33f402f821a 0x3c101815280a3 0x922007c4cb0692)) (q (w 0xa9c094406d8876 0x2061e284cb0ada 0x19d417f80958db2 0x1b41cf806d0876) (w 0x2ee040839e815b 0x12b204ac095073d 0x1492051c0890146 0x417581870052)))) (q (q (q (w 0xfe41fe84a8818f 0x1804180860e81db 0xc04175852081e3 0xae40788061016a) (w 0xf7405683f901da 0x3b607885fc816b 0x3c608881c7002d 0x61405a83f90ea5)) (q (w 0x17ca05ac0b507f2 0x78c06240f98346 0x14b2003c00703c2 0x31633a84030306) (w 0x2d433a86c9016a 0x416057871c816b 0x2d4056811b8c1a 0x2e417c41298d2e))) (q (q (w 0x4a405a852d0257 0x50617f86be8277 0x4a40a0813b0c8d 0xbac0454129816a) (w 0xff427583d30856 0x4a405683f9009e 0x10c097413b816a 0x1c5c1f18163076a)) (q (w 0xb1c0654043821a 0x5840ae819f0ef2 0x10e02183db02be 0x2d4094800f0275) (w 0xbec2b640b585fe 0x140a065c7a3059a 0x26c06e805501de 0x35c05e80cb0112))))))) (q (q (q (q (q (q (w 0x44434381d100fe 0x17cc0f8832502fe 0x1c0d283b50ac6 0x151c0f1820f03ce) (w 0x100433f845b0606 0xbfc34d813502d2 0x19d4056860d016a 0x2d2003c675085a)) (q (w 0x14202ac0ad0d56 0x1a1c0d285f3002e 0x76402a8087003e 0x5434d83050cb2) (w 0x1c056860d016a 0xe7405c8696803f 0xe2c086847b094a 0x85c0bf867f027e))) (q (q (w 0x69415f85f3080e 0x19640338647003e 0x1a6c17f830503b2 0x2b430680b5002a) (w 0x1c7200fc00700aa 0x15634b8051802a 0x7c2a3807f8096 0x2d4056860d000e)) (q (w 0x7e0de86fe800f 0x6f41fe83f901d9 0x21e05680b5000e 0xde1e78069006d) (w 0xfe4027830501f5 0xda027c1bd0a72 0x177c30581a90162 0x674027800f0356)))) (q (q (q (w 0x1c0de81b1010e 0xbfc05680b50166 0x3e0628138800f 0x3a201bc6970236) (w 0x4ac323404f8082 0x1a6296800f006e 0x5e40c780df0ef1 0x183401b80690556)) (q (w 0x37c0b94087801e 0x183411f80590556 0x1a401b83a1001e 0x97c00d82968137) (w 0x6e0b5837d0696 0x8e423f80e70691 0xeec1dc801b0d0e 0x1a3c00384150842))) (q (q (w 0xaac033824b0c62 0x2bc34d854703b2 0x66406080bf0cfe 0x113c27380d101a6) (w 0x11f422886d3094a 0x434276847508f6 0x764071809b0cfe 0x2bc34d80070a8e)) (q (w 0x18340488563010e 0x19c32c8077006e 0x15c296800f00d2 0x10bc01bc00f00d2) (w 0x4c422d80698d36 0x1642258094810f 0x1a401b800f010e 0xde0bf82b4801f))))) (q (q (q (q (w 0x1563068055001d 0x152034c2b30619 0x183202ac1350db2 0x1aac007405180a2) (w 0x191c171845a810f 0x158a04ac6750d92 0xe540f8842500d2 0x45c23a86a10da6)) (q (w 0x191c2f986ab070a 0x2e432c854703b2 0x5434d868700aa 0x1a6306800f012a) (w 0x26e007819301fd 0x27c0a884a305b1 0x5d2056c015065e 0xf3400484270646))) (q (q (w 0x454044836f09e2 0x158c0f88195032e 0x13a41c88415015a 0x32423a867f0d42) (w 0x1a40bf86ab022e 0x76432c809b0be6 0x5434d872d0172 0x151c007860d012a)) (q (w 0x10ec00ac64700aa 0x204396844a80d3 0x19d400a839f00aa 0x112c040401580d2) (w 0x7c406a856280d3 0x126407883950576 0x151c00784070cfe 0x1d12040c5f3002a)))) (q (q (q (w 0x20432c807b0302 0x21c2f986870a8e 0x6a040c6750d92 0x52406180c1017e) (w 0x113c1c480d101a6 0x11f410d86d3094a 0x644017847508f6 0x20200dc10d00f6)) (q (w 0xbe007860d034a 0x74041804d004d 0x6cc017401d8742 0x27c35a40278cea) (w 0x1a840508196805f 0x1ec33f803708ea 0x1a6c20186590802 0x17cc0bf81f1085a))) (q (q (w 0x8e401785630a8e 0x5401386ab0cea 0x19d4250843b001e 0x9e0078015004e) (w 0x2a433f818101fd 0x129c396856d02d2 0x196403d800f00aa 0x151c00a802700ce)) (q (w 0x1a402a402f8d0e 0x151c00780a30d4a 0x5401380670cb2 0xbe017860d073e) (w 0x40402481450c65 0x5401382ab005e 0x4da00ac00f00aa 0x5c0aa814303da)))))) (q (q (q (q (q (w 0x19fc023837d0916 0x1a6c20186590802 0x6942f980cf0d1e 0x21c00780150c1a) (w 0xdc43438675085a 0x3c00a807f002f 0xeaa017c3d9004f 0x183401780bb0e5a)) (q (w 0x5e00a8017004e 0x1a5c00780510129 0x5404a804b0db2 0x79c1f08156804f) (w 0x100403586cb061e 0xe6411c8403041e 0x54216869b0c4e 0x19d4013801700aa))) (q (q (w 0x1240708632802b 0x1541cc8015047a 0x5c01381010472 0x561fc800f801e) (w 0xff400740178ea6 0x10ac1758656804f 0x3c00b80150342 0x2bc0b74015804e)) (q (w 0x541bf852b0a42 0x18f200ac00f002e 0x3c00b8015006a 0x53c007801f002b) (w 0x7e0078015037a 0xcec0d081bd083d 0x54007801f07f2 0x22c022800e802b)))) (q (q (q (w 0x3c12480150496 0xff40524015802e 0x6b400bc5fb0a2a 0xbac328401f801e) (w 0x179a013c0010362 0x193a017c2eb034e 0x184013807505d6 0x1841fd802f07ba)) (q (w 0x148a013c3fd07ba 0x9c28e83fb018e 0xf74007806107fa 0x3c00b801f002a) (w 0x5c036800e802f 0xf74216806e802f 0x92c0078015003f 0x37c0094027802e))) (q (q (w 0xfec1fc80330556 0x1640338001074a 0x8c071801a8027 0x10a00dc5f70a72) (w 0xc6427a878f0082 0x47c2a9801b0156 0x164009810f06fa 0x17f4301803300ee)) (q (w 0x180403382ab07f6 0x6bc0378605004e 0xe941fc8001000e 0xf7400b824b00c2) (w 0x3c036800f002a 0x1c2808514800f 0x5c125806107f2 0x1e007801507ba))))) (q (q (q (q (w 0x4e21d81bd014d 0x180c01481ab0bbd 0x17ec30285fd07f6 0xff412481bd0002) (w 0x7a009c19d0026 0x5e21d80130496 0x177c2a981f10915 0x180c0d5876d06fa)) (q (w 0x19c1fd819d0bfa 0x6f400086050c02 0x1c00980170492 0x51c003c00f002a) (w 0x3c0828674801f 0x19a2009c60d0d2e 0x4a00ac00709a2 0xaa009c6970872))) (q (q (w 0x1c04c4017800e 0xb5c32c401b8a5a 0x1afc03183de803f 0x1c16b86688047) (w 0x19d401186590a5a 0x6e009801b001e 0x6c2b1809301f1 0x82c2a381d900e2)) (q (w 0xc7400982d70cb2 0x1a6c29680070cd2 0x18340078675015e 0x9e14a83de8047) (w 0x140c03283b3007e 0x115c05b804f0072 0x8c08684ed08fa 0x19fc2a3807101c6)))) (q (q (q (w 0xc7432c84070416 0x19d4057869b05ae 0x6c2b1808f001e 0x14b400386690c1a) (w 0x10bc00a401b8026 0xd2200dc01b002b 0x1aac00d402384a6 0xd2411381208053)) (q (w 0x54014402f853e 0xa6201839e802b 0xecc03e80270041 0x140c1e6817b055e) (w 0x4402d84270cfe 0x1b3c22f84ef092a 0x120c243848900f2 0x25c0f886a30b26))) (q (q (w 0x764191835b0ac6 0x138c34d8119082a 0x19a43478631015e 0x3c33a8015000e) (w 0xa430640118a8e 0x9e2f980218022 0xc5404280250045 0x3c33a802703fa)) (q (w 0x1411640238036 0x90418a84e3005e 0x17cc00380230042 0x6c00786750026) (w 0x19641698646800b 0x160038669000a 0x1242010c0ff00bd 0x19a401e869b085e)))))))) (q (q (q (q (q (w 0x16002801b000e 0xe8404181770205 0xfd415e83510cfe 0x36c0c587a508fa) (w 0x4cc17f82b100f6 0x441ad86bf0cb2 0x5fc217860d0efe 0x7643348005002a)) (q (w 0xac34d84150a8e 0x6c00786750026 0xac34d8021000e 0x17ca010c01b000e) (w 0xce408581a50022 0x1a6c217860d094e 0x14010877f002e 0x1c00786750036))) (q (q (w 0x1dfc33a40118026 0xd6a00bc005001e 0x4415580170e5e 0x4c002800f0cea) (w 0x41c091846a802f 0x109c1af86870092 0x1eb425784ef058a 0xac424184870912)) (q (w 0x196404b81f10d46 0x69410583390be6 0x1dfc217860d094e 0x105400b8563064e) (w 0x4c00881cf0d36 0x3c33a80150036 0x160038669000a 0x1d4c1df400f87f2)))) (q (q (q (w 0x3dc2974011801e 0x56075851c8027 0x147a00bc2050009 0x5c00840198032) (w 0x182c0de852a8023 0x146c0de85fa802f 0x154c0de85088037 0x8e1fe80048043)) (q (w 0x440038667049a 0x940ac8016804b 0x1c33380230cae 0xb2008c0050022) (w 0x3942178005000e 0x49200bc005000e 0x1b4002400f801e 0x3e0078004804b))) (q (q (w 0xb7c16b80610bf9 0x5c00883dd000a 0x4a00bc0250046 0x5c002842d07f2) (w 0x1ada011c43b0027 0xff400a4025802e 0x145403082d3002b 0x1c00c801107ba)) (q (w 0x12013c017000a 0x39a00ac017002a 0x2740188009003a 0x1c031877f0d7e) (w 0xaac00283a50002 0xd7c21340018022 0x1eb425784ef058a 0x66c24184870912))))) (q (q (q (q (w 0x84193809703e2 0x7dc2ef811d0002 0xac416984150036 0x3400a82b9019a) (w 0x640d880250026 0x9c0de8007002e 0xc011800f000a 0x632002c1eb0003)) (q (w 0x407a40078002 0x36000812c8013 0x44a007c0010075 0x406c40118002) (w 0x5600080f28027 0x14b2000c0010211 0x143434017800a 0x14003813c8033))) (q (q (w 0x4e2178012800f 0x2400180050cfd 0xc21780108037 0x54002860c803b) (w 0x5e00e8003002e 0x172008c0030021 0x13c1e6850301be 0x121c263845701fa)) (q (w 0x1cc15583af090a 0x2cc033865900ae 0x760488563011a 0xc8c281845500a5) (w 0x11cc13983b3016e 0x49c03580e70072 0x7400c847f0472 0x38c04681f10002)))) (q (q (q (w 0x151c0398563060a 0x10bc30680570122 0x92c03382ab0cb2 0x64c00580b3000e) (w 0xbe2000c0090d1e 0x440008647001e 0x14001801b002e 0x10bc006860c8003)) (q (w 0x400880030be6 0x143344001800a 0x1a5a000c0010006 0x60018001000a) (w 0x5430684030025 0x5430684b50a5a 0x1e00080030a5a 0x1c000800f003d))) (w 0x42000c0050006 0x10856 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h59 h63 h64 h80 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1627 u28 28),(R u122 (R u121 Z2977 121) 122),Z4070⟩,⟨Z489,(R u101 Z1939 101),Z3572,Z4146⟩,⟨(R u21 (R u1 Z849 1) 21),Z2341,Z3914,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1242 57),Z2654,Z3995,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z62 65),Z1749,(R Z3183 u58 58),Z4087⟩,⟨Z547,Z2048,Z3665,Z547⟩,⟨Z956,Z2380,Z3931,Z956⟩,⟨(R u92 Z1421 92),Z2685,Z4013,(R u92 Z1421 92)⟩⟩,⟨⟨Z158,Z1809,(R u64 Z3281 64),Z4107⟩,⟨Z621,Z2170,Z3783,Z621⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2483 u80 80) u108 108),Z3950,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1441 92),Z2792,Z4032,(R u92 Z1441 92)⟩⟩,⟨⟨Z344,(R u101 Z1889 101),Z3488,Z4126⟩,⟨(R Z775 u80 80),(R u44 Z2233 44),Z3866,(R Z775 u80 80)⟩,⟨(R u85 Z1170 85),(R Z2615 u59 59),Z3977,(R u85 Z1170 85)⟩,⟨Z1541,Z2888,Z4051,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1659,(R u122 (R u121 Z2981 121) 122),Z4074⟩,⟨Z512,(R u101 Z1986 101),Z3579,Z4152⟩,⟨Z896,Z2358,Z3919,Z896⟩,⟨(R (R Z1310 u28 28) u58 58),Z2662,Z3999,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z92 1),Z1753,(R u64 (R u63 Z3265 63) 64),Z4092⟩,⟨Z556,Z2052,Z3715,Z556⟩,⟨(R Z1011 u28 28),Z2409,Z3935,(R Z1011 u28 28)⟩,⟨(R u92 Z1429 92),Z2692,Z4019,(R u92 Z1429 92)⟩⟩,⟨⟨Z176,Z1817,Z3321,Z4112⟩,⟨(R Z666 u69 69),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3792,(R Z666 u69 69)⟩,⟨(R u21 Z1086 21),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3959,(R u21 Z1086 21)⟩,⟨(R u85 Z1487 85),Z2802,Z4037,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1895 101),Z3515,Z4130⟩,⟨Z782,(R u44 Z2237 44),Z3880,Z782⟩,⟨Z1199,(R Z2620 u59 59),Z3982,Z1199⟩,⟨(R u63 Z1560 63),(R Z2909 u128 128),Z4055,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1678 1) 37),(R u64 (R u44 Z3069 44) 64),Z4079⟩,⟨Z520,(R u101 Z1997 101),Z3632,Z4157⟩,⟨Z906,Z2366,Z3923,Z906⟩,⟨(R (R Z1314 u28 28) u58 58),Z2674,Z4003,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),Z1765,(R u64 (R u63 Z3269 63) 64),Z4097⟩,⟨Z564,(R u57 Z2067 57),Z3724,Z564⟩,⟨(R u92 Z1020 92),Z2417,Z3942,(R u92 Z1020 92)⟩,⟨(R u92 Z1433 92),(R u101 (R u85 Z2736 85) 101),Z4023,(R u92 Z1433 92)⟩⟩,⟨⟨Z187,Z1847,Z3339,Z4117⟩,⟨Z694,(R u44 Z2224 44),Z3833,Z694⟩,⟨(R u85 Z1112 85),Z2547,Z3965,(R u85 Z1112 85)⟩,⟨Z1511,(R u63 Z2823 63),Z4041,Z1511⟩⟩,⟨⟨Z471,(R u101 (R Z1904 u69 69) 101),Z3524,Z4136⟩,⟨Z787,(R u44 Z2241 44),Z3895,Z787⟩,⟨Z1215,(R Z2643 u113 113),Z3986,Z1215⟩,⟨(R u63 Z1572 63),(R u57 Z2926 57),Z4061,(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1726,(R u57 Z3112 57),Z4083⟩,⟨Z532,Z2042,Z3653,Z4163⟩,⟨Z943,Z2370,Z3927,Z943⟩,⟨(R (R Z1365 u28 28) u59 59),Z2679,Z4009,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z141,Z1799,(R u64 (R u63 Z3273 63) 64),Z4103⟩,⟨(R u92 Z599 92),Z2117,Z3776,(R u92 Z599 92)⟩,⟨(R u85 Z1060 85),(R Z2434 u127 127),Z3946,(R u85 Z1060 85)⟩,⟨(R u92 Z1437 92),Z2770,Z4027,(R u92 Z1437 92)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1868 u108 108),Z3454,Z4121⟩,⟨(R Z723 u80 80),(R u44 Z2229 44),Z3840,(R Z723 u80 80)⟩,⟨(R u21 Z1144 21),(R Z2567 u58 58),Z3969,(R u21 Z1144 21)⟩,⟨Z1519,(R Z2856 u127 127),Z4046,Z1519⟩⟩,⟨⟨Z476,(R u101 Z1933 101),Z3566,Z4141⟩,⟨Z830,(R u101 Z2311 101),Z3906,Z830⟩,⟨Z1226,Z2648,Z3991,Z1226⟩,⟨Z1587,(R u122 (R u121 Z2973 121) 122),Z4066,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1637 92),(R u122 (R u121 Z2978 121) 122),Z4071⟩,⟨Z496,(R u101 Z1941 101),Z3574,Z4149⟩,⟨(R u85 (R u65 Z862 65) 85),Z2342,Z3915,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u57 Z1245 57),Z2656,Z3996,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z63 65),Z1750,(R (R Z3208 u125 125) u128 128),Z4088⟩,⟨Z548,Z2049,Z3668,Z548⟩,⟨Z983,Z2382,Z3932,Z983⟩,⟨(R u92 Z1425 92),Z2687,Z4014,(R u92 Z1425 92)⟩⟩,⟨⟨Z160,Z1811,(R u64 Z3282 64),Z4109⟩,⟨Z622,(R u44 Z2177 44),Z3784,Z622⟩,⟨(R u21 Z1078 21),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3951,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),Z2793,Z4034,(R u21 Z1449 21)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1890 101),Z3508,Z4127⟩,⟨Z778,(R u44 Z2234 44),Z3875,Z778⟩,⟨Z1182,(R Z2616 u59 59),Z3978,Z1182⟩,⟨Z1542,(R Z2906 u128 128),Z4052,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2982 121) 122),Z4075⟩,⟨Z515,(R u101 Z1987 101),Z3602,Z4154⟩,⟨Z897,Z2359,Z3920,Z897⟩,⟨(R (R Z1311 u28 28) u58 58),Z2663,Z4000,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),Z1754,(R u64 (R u63 Z3266 63) 64),Z4094⟩,⟨Z557,Z2054,Z3718,Z557⟩,⟨(R Z1013 u28 28),Z2412,Z3936,(R Z1013 u28 28)⟩,⟨(R u92 Z1430 92),Z2700,Z4020,(R u92 Z1430 92)⟩⟩,⟨⟨Z180,Z1818,Z3322,Z4114⟩,⟨(R Z669 u69 69),(R (R Z2218 u105 105) u108 108),Z3810,(R Z669 u69 69)⟩,⟨(R u85 Z1103 85),(R u57 Z2490 57),Z3962,(R u85 Z1103 85)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2804,Z4038,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1896 101),Z3517,Z4131⟩,⟨Z783,(R u44 Z2238 44),Z3881,Z783⟩,⟨Z1200,Z2639,Z3983,Z1200⟩,⟨(R u63 Z1563 63),(R Z2910 u128 128),Z4056,(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1692 65) 101),(R u122 (R u92 Z3093 92) 122),Z4080⟩,⟨Z522,(R u101 Z1998 101),Z3635,Z4158⟩,⟨Z930,Z2367,Z3924,Z930⟩,⟨Z1341,Z2675,Z4004,Z1341⟩⟩,⟨⟨(R u65 Z128 65),Z1773,(R u64 (R u63 Z3270 63) 64),Z4098⟩,⟨Z565,(R u57 Z2070 57),Z3756,Z565⟩,⟨Z1022,Z2421,Z3943,Z1022⟩,⟨(R u92 Z1434 92),(R u101 (R u85 Z2742 85) 101),Z4024,(R u92 Z1434 92)⟩⟩,⟨⟨Z261,Z1857,Z3341,Z4118⟩,⟨Z697,(R u44 Z2225 44),Z3835,Z697⟩,⟨(R u21 Z1130 21),(R Z2562 u58 58),Z3966,(R u21 Z1130 21)⟩,⟨Z1512,(R u63 Z2824 63),Z4042,Z1512⟩⟩,⟨⟨Z472,Z1905,Z3545,Z4137⟩,⟨Z788,(R u44 Z2242 44),Z3902,Z788⟩,⟨Z1217,(R (R Z2644 u113 113) u123 123),Z3987,Z1217⟩,⟨Z1580,(R u57 Z2927 57),Z4062,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1729,(R u57 Z3124 57),Z4084⟩,⟨Z542,Z2043,Z3658,Z4165⟩,⟨Z944,Z2371,Z3928,Z944⟩,⟨(R (R Z1366 u28 28) u59 59),Z2681,Z4010,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z151,Z1800,(R u64 (R u63 Z3274 63) 64),Z4104⟩,⟨(R (R Z613 u80 80) u108 108),(R u44 Z2132 44),Z3778,(R (R Z613 u80 80) u108 108)⟩,⟨(R u85 Z1064 85),Z2435,Z3947,(R u85 Z1064 85)⟩,⟨(R u92 Z1438 92),Z2771,Z4029,(R u92 Z1438 92)⟩⟩,⟨⟨Z305,(R Z1869 u108 108),Z3456,Z4122⟩,⟨Z724,(R u44 Z2230 44),Z3841,Z724⟩,⟨(R u85 Z1156 85),(R Z2590 u113 113),Z3970,(R u85 Z1156 85)⟩,⟨Z1520,(R Z2858 u127 127),Z4047,Z1520⟩⟩,⟨⟨Z478,(R u101 Z1934 101),Z3568,Z4143⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2317 101),Z3907,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1228,Z2649,Z3992,Z1228⟩,⟨(R Z1602 u127 127),(R u122 (R u121 Z2974 121) 122),Z4067,(R Z1602 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1643 92),(R u122 (R u121 Z2979 121) 122),Z4072⟩,⟨Z498,(R u37 Z1970 37),Z3577,Z4150⟩,⟨(R u85 (R u65 Z868 65) 85),Z2348,Z3916,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z1251 57),Z2657,Z3997,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z65 65),Z1751,(R u64 (R u63 Z3220 63) 64),Z4089⟩,⟨Z550,Z2050,Z3712,Z550⟩,⟨Z985,(R u63 Z2392 63),Z3933,Z985⟩,⟨(R u92 Z1426 92),Z2690,Z4017,(R u92 Z1426 92)⟩⟩,⟨⟨Z161,Z1813,Z3317,Z4110⟩,⟨Z647,(R Z2196 u59 59),Z3786,Z647⟩,⟨(R u21 Z1080 21),(R (R Z2485 u80 80) u128 128),Z3957,(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),Z2794,Z4035,(R u21 Z1452 21)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1892 101),Z3509,Z4128⟩,⟨Z779,(R u44 Z2235 44),Z3876,Z779⟩,⟨Z1189,(R Z2618 u59 59),Z3979,Z1189⟩,⟨Z1553,(R Z2907 u128 128),Z4053,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1672 1) 37),(R u122 Z2998 122),Z4076⟩,⟨Z518,(R u101 Z1995 101),Z3615,Z4155⟩,⟨Z898,Z2361,Z3921,Z898⟩,⟨(R (R Z1312 u28 28) u58 58),Z2665,Z4001,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),Z1761,(R u64 (R u63 Z3267 63) 64),Z4095⟩,⟨Z558,Z2055,Z3721,Z558⟩,⟨(R Z1014 u28 28),Z2413,Z3937,(R Z1014 u28 28)⟩,⟨(R u92 Z1431 92),(R u37 (R u21 Z2710 21) 37),Z4021,(R u92 Z1431 92)⟩⟩,⟨⟨Z182,Z1822,Z3325,Z4115⟩,⟨(R Z670 u69 69),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3823,(R Z670 u69 69)⟩,⟨(R u85 Z1106 85),Z2541,Z3963,(R u85 Z1106 85)⟩,⟨Z1500,Z2806,Z4039,Z1500⟩⟩,⟨⟨Z459,(R u101 Z1898 101),Z3521,Z4133⟩,⟨Z785,(R u44 Z2239 44),Z3883,Z785⟩,⟨Z1201,(R (R Z2641 u113 113) u123 123),Z3984,Z1201⟩,⟨(R u63 Z1566 63),(R Z2911 u128 128),Z4057,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1698 65) 101),(R u63 (R u57 Z3106 57) 63),Z4081⟩,⟨Z528,(R u101 Z1999 101),Z3639,Z4159⟩,⟨Z936,Z2368,Z3925,Z936⟩,⟨(R (R Z1363 u28 28) u59 59),Z2676,Z4006,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),Z1796,(R u64 (R u63 Z3271 63) 64),Z4099⟩,⟨(R u44 Z574 44),(R u57 Z2074 57),Z3763,(R u44 Z574 44)⟩,⟨(R u92 Z1023 92),Z2426,Z3944,(R u92 Z1023 92)⟩,⟨(R u92 Z1435 92),Z2753,Z4025,(R u92 Z1435 92)⟩⟩,⟨⟨Z284,(R Z1865 u108 108),Z3434,Z4119⟩,⟨(R Z719 u80 80),(R u44 Z2226 44),Z3837,(R Z719 u80 80)⟩,⟨(R u21 Z1131 21),(R Z2563 u58 58),Z3967,(R u21 Z1131 21)⟩,⟨Z1513,Z2838,Z4043,Z1513⟩⟩,⟨⟨Z473,(R u37 Z1911 37),Z3563,Z4138⟩,⟨Z789,(R u44 Z2243 44),Z3903,Z789⟩,⟨Z1221,(R (R Z2646 u113 113) u123 123),Z3988,Z1221⟩,⟨Z1582,(R u57 Z2928 57),Z4063,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1732,Z3158,Z4085⟩,⟨Z543,Z2045,Z3660,Z543⟩,⟨Z945,Z2372,Z3929,Z945⟩,⟨(R u92 Z1375 92),Z2683,Z4011,(R u92 Z1375 92)⟩⟩,⟨⟨Z153,Z1801,(R u64 Z3275 64),Z4105⟩,⟨Z618,(R Z2142 u58 58),Z3780,Z618⟩,⟨(R u85 Z1066 85),Z2463,Z3948,(R u85 Z1066 85)⟩,⟨(R u92 Z1439 92),Z2777,Z4030,(R u92 Z1439 92)⟩⟩,⟨⟨Z308,(R Z1870 u108 108),Z3463,Z4124⟩,⟨Z747,(R u44 Z2231 44),Z3854,Z747⟩,⟨(R u85 Z1159 85),Z2594,Z3971,(R u85 Z1159 85)⟩,⟨Z1524,Z2859,Z4048,Z1524⟩⟩,⟨⟨Z479,(R u101 Z1936 101),Z3569,Z4144⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2325 u105 105) u125 125),Z3908,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1231,Z2651,Z3993,Z1231⟩,⟨(R Z1604 u127 127),(R u122 (R u121 Z2975 121) 122),Z4068,(R Z1604 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1656 u80 80) u128 128),(R u122 (R u121 Z2980 121) 122),Z4073⟩,⟨Z500,(R u101 Z1985 101),Z3578,Z4151⟩,⟨Z894,Z2356,Z3918,Z894⟩,⟨Z1288,Z2660,Z3998,Z1288⟩⟩,⟨⟨(R u65 Z70 65),Z1752,(R u63 (R Z3237 u59 59) 63),Z4090⟩,⟨Z554,Z2051,Z3713,Z554⟩,⟨Z989,(R u63 Z2401 63),Z3934,Z989⟩,⟨(R u92 Z1427 92),Z2691,Z4018,(R u92 Z1427 92)⟩⟩,⟨⟨Z174,Z1814,Z3318,Z4111⟩,⟨Z648,Z2214,Z3789,Z648⟩,⟨(R u21 Z1085 21),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3958,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),Z2795,Z4036,(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1894 101),Z3512,Z4129⟩,⟨Z780,(R u44 Z2236 44),Z3879,Z780⟩,⟨Z1195,(R Z2619 u59 59),Z3981,Z1195⟩,⟨Z1559,Z2908,Z4054,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1677 1) 37),Z3052,Z4077⟩,⟨Z519,(R u101 Z1996 101),Z3616,Z4156⟩,⟨Z899,Z2365,Z3922,Z899⟩,⟨(R Z1313 u58 58),Z2666,Z4002,(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z117 65),Z1763,(R u64 (R u63 Z3268 63) 64),Z4096⟩,⟨Z559,Z2057,Z3722,Z559⟩,⟨(R Z1015 u28 28),Z2415,Z3938,(R Z1015 u28 28)⟩,⟨(R u92 Z1432 92),(R u37 (R u21 Z2716 21) 37),Z4022,(R u92 Z1432 92)⟩⟩,⟨⟨Z185,Z1841,Z3337,Z4116⟩,⟨Z671,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3830,Z671⟩,⟨(R u85 Z1109 85),Z2542,Z3964,(R u85 Z1109 85)⟩,⟨Z1507,(R u63 Z2811 63),Z4040,Z1507⟩⟩,⟨⟨Z469,(R u101 Z1901 101),Z3522,Z4134⟩,⟨Z786,(R u44 Z2240 44),Z3886,Z786⟩,⟨Z1206,(R (R Z2642 u113 113) u123 123),Z3985,Z1206⟩,⟨(R u63 Z1571 63),(R u57 Z2923 57),Z4060,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1712,(R u57 Z3111 57),Z4082⟩,⟨Z531,Z2011,Z3652,Z4162⟩,⟨Z941,Z2369,Z3926,Z941⟩,⟨(R (R Z1364 u28 28) u59 59),Z2678,Z4008,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),Z1797,(R u64 (R u63 Z3272 63) 64),Z4100⟩,⟨(R Z586 u28 28),(R u57 Z2083 57),Z3775,(R Z586 u28 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2432 u127 127),Z3945,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1436 92),Z2764,Z4026,(R u92 Z1436 92)⟩⟩,⟨⟨Z291,(R Z1866 u108 108),Z3437,Z4120⟩,⟨(R Z720 u80 80),(R u44 Z2227 44),Z3839,(R Z720 u80 80)⟩,⟨(R u21 Z1133 21),(R Z2565 u58 58),Z3968,(R u21 Z1133 21)⟩,⟨Z1518,Z2839,Z4045,Z1518⟩⟩,⟨⟨Z475,(R u101 Z1932 101),Z3564,Z4139⟩,⟨Z791,(R u101 Z2304 101),Z3904,Z791⟩,⟨Z1223,Z2647,Z3990,Z1223⟩,⟨Z1584,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4065,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1734,(R u64 Z3162 64),Z4086⟩,⟨Z545,Z2046,Z3661,Z545⟩,⟨Z946,Z2375,Z3930,Z946⟩,⟨(R (R Z1393 u89 89) u123 123),Z2684,Z4012,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z155,Z1808,(R u64 Z3280 64),Z4106⟩,⟨Z619,(R (R Z2165 u105 105) u108 108),Z3782,Z619⟩,⟨(R u85 Z1068 85),(R (R Z2482 u108 108) u128 128),Z3949,(R u85 Z1068 85)⟩,⟨(R u92 Z1440 92),Z2791,Z4031,(R u92 Z1440 92)⟩⟩,⟨⟨Z309,(R u37 (R Z1888 u5 5) 37),Z3465,Z4125⟩,⟨Z749,(R u44 Z2232 44),Z3861,Z749⟩,⟨(R u85 Z1168 85),Z2606,Z3972,(R u85 Z1168 85)⟩,⟨Z1530,Z2863,Z4050,Z1530⟩⟩,⟨⟨Z486,(R u101 Z1937 101),Z3570,Z4145⟩,⟨(R u21 (R u1 Z847 1) 21),Z2329,Z3913,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1239 57),Z2653,Z3994,(R u57 Z1239 57)⟩,⟨Z1606,(R u122 (R u121 Z2976 121) 122),Z4069,Z1606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
