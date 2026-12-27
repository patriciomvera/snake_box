import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2613037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 3288703013) (lf 16913358972) (lf 3288703013) (lf 3288703013)) (lf 15503777927) (lf 16712081641)) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320592) (lf 53331750412305) (lf 132507191877809)) (node (node (lf 17044376608787) (lf 1597475) (lf 17044376608787) (lf 17044376608787)) (lf 16711622825) (lf 68725718605909) (lf 17114783959)) (node (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 6510223393) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 745549) (lf 13429734148749316948012)) (node (node (lf 936828446616682632) (lf 15771762704) (lf 936828446616682632) (lf 936828446616682632)) (lf 11363464594523139899412) (lf 16175079633) (lf 1007667)) (node (node (lf 51129237069845) (lf 16643981347) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 139103053652125) (lf 8389615675)) (node (node (lf 30239321546759) (lf 15033172035) (lf 30239321546759) (lf 30239321546759)) (lf 140200551833775) (lf 1062977070576468132) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 5167947789) (lf 69826572574799)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 6241820693) (lf 1859795)) (node (node (lf 1302559) (lf 15771959336) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 69825364451359) (lf 14020088509751603462204)) (node (node (lf 1384489) (lf 15435874388) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 131407277777095) (lf 3211569))) (node (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (lf 106114751783057) (lf 7449747535) (lf 9372026984762366017742)) (node (node (lf 1761427) (lf 117658348077086) (lf 1761427) (lf 1761427)) (lf 136901614297269) (lf 6376104027) (lf 2023543)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 140202699612375) (lf 1148555360443678910)) (node (node (lf 8560118005452542083208) (lf 15033262176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1859779) (lf 16175145191) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (lf 14027382981) (lf 1925227)) (node (node (lf 918828891648401540) (lf 86871082516496) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 15101206735) (lf 8892402629997261095088)) (node (node (lf 10404369013426501156891) (lf 1335380) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341787) (lf 53332555767837) (lf 16577650871)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 69823216607263) (lf 15101313244) (lf 3358995))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1679555) (lf 16175177901)) (node (node (lf 1812111379) (lf 139647641436176) (lf 1812111379) (lf 1812111379)) (lf 93091568025196665124454420) (lf 5839167571) (lf 2023669)) (node (node (lf 51131384602653) (lf 17046683683) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 1135028616763637916) (lf 16980599003)) (node (node (lf 56628540137479) (lf 1925187) (lf 56628540137479) (lf 56628540137479)) (lf 9371810785588751483038) (lf 1892455) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 15906513101) (lf 69826438094895)) (node (node (lf 10182981046450943836164) (lf 136349911810076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396180759832092722) (lf 12618104422856248672326) (lf 8389599349)) (node (node (lf 10551960982613844549658) (lf 139649252048936) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 139100906021045) (lf 69825364353055) (lf 1139548161054572732)) (node (node (lf 57727649128487) (lf 16643981396) (lf 57727649128487) (lf 57727649128487)) (lf 106115624304824) (lf 9076870068535266394278) (lf 3473717))) (node (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 7449731087) (lf 1974385)) (node (node (lf 1499271) (lf 131951999451166) (lf 1499271) (lf 1499271)) (lf 12416639145) (lf 14967087323) (lf 8121147447)) (node (node (lf 53330676293649) (lf 12214362166) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 122609976598687) (lf 9408965512754617893054)) (node (node (lf 10994736881380318609442) (lf 138553498501216) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1613957) (lf 136905372803303) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 15637995657) (lf 1007723)) (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (lf 12550840499) (lf 123709085573265) (lf 974965)) (node (node (lf 102814874558611) (lf 15033720928) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 68725718556701) (lf 1121531563521933496)) (node (node (lf 11342749829) (lf 131954281152576) (lf 11342749829) (lf 11342749829)) (lf 106115691372719) (lf 1859683) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 1794255) (lf 16980484301)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 5839151123) (lf 2007219)) (node (node (lf 103914386186381) (lf 105564391079976) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 53332690034719) (lf 16846119099)) (node (node (lf 127005338443943) (lf 16643981379) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 61029808365639) (lf 3457321))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 13758931085) (lf 132507192058063)) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (lf 12416639155) (lf 16577650887) (lf 8389566517)) (node (node (lf 14966579355) (lf 13087703092) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 140202833862875) (lf 2089087)) (node (node (lf 10920940892388331929608) (lf 126458199326806) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1597507) (lf 9076870067985174806694) (lf 3408183))) (node (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 132503030833297) (lf 14966972615) (lf 62129722499121)) (node (node (lf 14429905055) (lf 11274616867) (lf 14429905055) (lf 14429905055)) (lf 12953526453) (lf 16846151899) (lf 7986798679)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (lf 35738356211759) (lf 9371950412022486253726) (lf 3252619)) (node (node (lf 1925293) (lf 136354877866086) (lf 1925293) (lf 1925293)) (lf 56630687883271) (lf 136904835915945) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 127556637982856) (lf 2056427)) (node (node (lf 96217938927759) (lf 9664364560) (lf 96217938927759) (lf 96217938927759)) (lf 6863008549520194945170) (lf 14027432081) (lf 974931)) (node (node (lf 981886983818403986) (lf 1335403) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 139103053766813) (lf 136905574121656)) (node (node (lf 6641602578041397330052) (lf 688195) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 15906709669) (lf 3490077))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 981902380672499858) (lf 2023603)) (node (node (lf 990878240020267148) (lf 117659019165736) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570810925) (lf 53332689936415) (lf 14020088513050675347548)) (node (node (lf 127005875298439) (lf 17046683715) (lf 127005875298439) (lf 127005875298439)) (lf 11806208975238779502624) (lf 108203214782563847118798886) (lf 3244331))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (lf 91882494582086001678942224) (lf 8707854109071898083468) (lf 132507191861423)) (node (node (lf 99516339626117) (lf 105563719991326) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925158) (lf 8120967255) (lf 16712114357)) (node (node (lf 35736342749213) (lf 126455917625396) (lf 35736342749213) (lf 35736342749213)) (lf 103915996946589) (lf 123710025162911) (lf 14093884496544365527102)) (node (node (lf 128104984289417) (lf 136353804124246) (lf 128104984289417) (lf 128104984289417)) (lf 811075) (lf 66527500754985) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 14966972559) (lf 13577312605488510795824)) (node (node (lf 1515669) (lf 12214255651) (lf 1515669) (lf 1515669)) (lf 16711622837) (lf 9224371956933029675162) (lf 16712130791)) (node (node (lf 1368227) (lf 131953610063926) (lf 1368227) (lf 1368227)) (lf 69823350956079) (lf 53332690051105) (lf 3416479)) (node (node (lf 1532067) (lf 16108052592) (lf 1532067) (lf 1532067)) (lf 15503843527) (lf 16175145129) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 4094042157) (lf 17046683755) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 136905372803241)) (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 68725718605853) (lf 17114783927)) (node (node (lf 29139809902597) (lf 13087801408) (lf 29139809902597) (lf 29139809902597)) (lf 34638307647519) (lf 12986944728738600452128) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 745551) (lf 13429788191944845393964)) (node (node (lf 936845489248256140) (lf 131951059927056) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363716799950764785700) (lf 15101206673) (lf 811059)) (node (node (lf 51131384569883) (lf 16644333688) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311931) (lf 1135030266232520908) (lf 8523833435)) (node (node (lf 56628540153895) (lf 15033983072) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 1099005867595432100) (lf 3178785))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 7315628109) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 126454307012636) (lf 29139004465157) (lf 29139004465157)) (lf 34638307680295) (lf 102762974726246480931749908) (lf 1859763)) (node (node (lf 52229017165851) (lf 131952670539816) (lf 52229017165851) (lf 52229017165851)) (lf 106115557187741) (lf 69825364418639) (lf 139104127525053)) (node (node (lf 26940786663461) (lf 876628) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171377) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 1302663) (lf 123155906297886) (lf 1302663) (lf 1302663)) (lf 106115288719529) (lf 8255168603) (lf 8523817079)) (node (node (lf 35736342732817) (lf 138550545711156) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401697964) (lf 122610245099679) (lf 1148555360443547838)) (node (node (lf 8560118009301034123400) (lf 15772418144) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 16712016103) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 139654083887216) (lf 7315234853) (lf 7315234853)) (lf 13356277897) (lf 893035)) (node (node (lf 918828892453732493) (lf 10939924496) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959873587) (lf 16174948559) (lf 1085498367919390896)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 2039929)) (node (node (lf 11611218085) (lf 126456722931776) (lf 11611218085) (lf 11611218085)) (lf 106115691405495) (lf 123709958095056) (lf 3490067))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (lf 7449468943) (lf 1794253) (lf 139104396091597)) (node (node (lf 5570256915) (lf 86871887822876) (lf 5570256915) (lf 5570256915)) (lf 11363716799950764670996) (lf 6107603027) (lf 2056437)) (node (node (lf 85837127663781805736280084) (lf 17046986878) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 1135030266232406172) (lf 16980598971)) (node (node (lf 88858040197222780681601030) (lf 1925315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 61029942616163) (lf 3227943))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (lf 35737416605737) (lf 14027432077) (lf 110620845065368920025317422)) (node (node (lf 10182981059645553156100) (lf 138548935098396) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1396180759362289702) (lf 14967038163) (lf 8121131093)) (node (node (lf 10551960982613844549646) (lf 100067638165556) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 1139548160517701820)) (node (node (lf 57727649128485) (lf 16912449620) (lf 57727649128485) (lf 57727649128485)) (lf 106115624304816) (lf 8781695141208057757862) (lf 3506485))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 132503030833321) (lf 14027448519) (lf 62129856946257)) (node (node (lf 1761415) (lf 136350046027806) (lf 1761415) (lf 1761415)) (lf 136901614297257) (lf 16846135515) (lf 8523800679)) (node (node (lf 10625756950164884652048) (lf 13087719478) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738356244535) (lf 140202699579551) (lf 3162371)) (node (node (lf 1433773) (lf 139653010145376) (lf 1433773) (lf 1433773)) (lf 13758931077) (lf 16175145191) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 15638077637) (lf 1941739)) (node (node (lf 43432789811215) (lf 105562780467216) (lf 43432789811215) (lf 43432789811215)) (lf 12148170899) (lf 132505178595473) (lf 1007733)) (node (node (lf 120407060603027) (lf 15435874339) (lf 120407060603027) (lf 120407060603027)) (lf 16845873339) (lf 105180088500219139439820828) (lf 136905708437688)) (node (node (lf 12148121765) (lf 136352327729216) (lf 12148121765) (lf 12148121765)) (lf 106115691372703) (lf 13060772241828601151522) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1925327) (lf 16980484269)) (node (node (lf 1269907) (lf 98966515908636) (lf 1269907) (lf 1269907)) (lf 134702859460773) (lf 14698602707) (lf 2056439)) (node (node (lf 121508719730843) (lf 11274838056) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311917) (lf 69825498701911) (lf 9372081034554964132026)) (node (node (lf 127005875314855) (lf 16644595832) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 56631493189671) (lf 3522857))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 62125695639569) (lf 15906611405) (lf 132507192058031)) (node (node (lf 10537312389) (lf 92369580261406) (lf 10537312389) (lf 10537312389)) (lf 12416639143) (lf 1108007568553951430) (lf 7852433461)) (node (node (lf 14966579343) (lf 12080283700) (lf 14966579343) (lf 14966579343)) (lf 106115557073053) (lf 123710025195679) (lf 14093884496544902529118)) (node (node (lf 10920940892388331913224) (lf 14362173526) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 565315) (lf 1908841) (lf 3424567))) (node (node (node (lf 11342585993) (lf 3441021) (lf 11342585993) (lf 11342585993)) (lf 106114751733905) (lf 16040714439) (lf 13577312605488510992464)) (node (node (lf 14429905031) (lf 11275624488) (lf 14429905031) (lf 14429905031)) (lf 136902151184565) (lf 14967070875) (lf 7986798647)) (node (node (lf 417827) (lf 126456051843126) (lf 417827) (lf 417827)) (lf 35738356211743) (lf 1843297) (lf 3293443)) (node (node (lf 1433763) (lf 138553901154406) (lf 1433763) (lf 1433763)) (lf 12027664488512300269574) (lf 15638257833) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 127557309087880) (lf 1941613)) (node (node (lf 113810124972175) (lf 117657408552976) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 132506252353741) (lf 974899)) (node (node (lf 981886983952621714) (lf 1925283) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 139103322218701) (lf 2056315)) (node (node (lf 1368103) (lf 1597524) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 15906414757) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 1679437) (lf 69826572574823)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 9002839869819446395028) (lf 6241820755) (lf 2056419)) (node (node (lf 990895282651873428) (lf 123156577386536) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570810909) (lf 69825498701855) (lf 14020088513050675347516)) (node (node (lf 6715398561535624495238) (lf 17047249022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441187619047604256) (lf 108203214755541699262988326) (lf 3260715))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106114751783081) (lf 1695823) (lf 140203773452495)) (node (node (lf 810733704834072708) (lf 10603749406) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115288719541) (lf 8120967253) (lf 2072821)) (node (node (lf 53328528793629) (lf 12080472116) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 140202833862863) (lf 14093884494345342271550)) (node (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1614019) (lf 66528037642281) (lf 3522875))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 16040714383) (lf 13577312605488242360368)) (node (node (lf 1515657) (lf 12215148598) (lf 1515657) (lf 1515657)) (lf 12953526441) (lf 1810525) (lf 16712130775)) (node (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (lf 69823350956063) (lf 6510338081) (lf 3449251)) (node (node (lf 1925307) (lf 16643981419) (lf 1925307) (lf 1925307)) (lf 13893165191) (lf 2040041) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288702989) (lf 17047576702) (lf 3288702989) (lf 3288702989)) (lf 127008023044231) (lf 16175145129)) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 53331750395921) (lf 1085498367919587536)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 53332555767885) (lf 16577781975)) (node (node (lf 10773096719422698307588) (lf 12885590080) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216672815) (lf 123709958095056) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 12175328519692063703106) (lf 16980517101)) (node (node (lf 936845489248256136) (lf 136349106503696) (lf 936845489248256136) (lf 936845489248256136)) (lf 11363716799950764785684) (lf 16174948497) (lf 679987)) (node (node (lf 33537319477269) (lf 16912449571) (lf 33537319477269) (lf 33537319477269)) (lf 33539064504349) (lf 1008927827197264028) (lf 8523833403)) (node (node (lf 56627600613383) (lf 15435874371) (lf 56627600613383) (lf 56627600613383)) (lf 140200551768223) (lf 1099008066618687652) (lf 3178789))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (lf 62125695688745) (lf 14027432133) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 15771861020) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036711974) (lf 1761367) (lf 1728691)) (node (node (lf 52231030448159) (lf 136350717116456) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472891) (lf 52232641437727) (lf 1139548161054703836)) (node (node (lf 22542605918217) (lf 1925204) (lf 22542605918217) (lf 22542605918217)) (lf 869299194305118384) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 7449731143) (lf 9372026984762365821102)) (node (node (lf 1499295) (lf 126454441230366) (lf 1499295) (lf 1499295)) (lf 12953526455) (lf 6376087579) (lf 8121147495)) (node (node (lf 53328528777233) (lf 139650057355316) (lf 53328528777233) (lf 53328528777233)) (lf 9298023808194401632412) (lf 140202699612319) (lf 1148555359906676926)) (node (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1679557) (lf 1908967) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 138555109113976) (lf 7315365933) (lf 7315365933)) (lf 15638077639) (lf 909419)) (node (node (lf 918828892453707908) (lf 92368640737296) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 14027448465) (lf 1085498367650955440)) (node (node (lf 102815008792731) (lf 14362632278) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 68725987057693) (lf 1693419988264583272)) (node (node (lf 99517145063557) (lf 12885778496) (lf 99517145063557) (lf 99517145063557)) (lf 106115691405471) (lf 15101313232) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 1925325) (lf 139104396091565)) (node (node (lf 10109185075051814354963) (lf 10469269532) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 101716973740197) (lf 5704933395) (lf 2007267)) (node (node (lf 85837127663781805736230924) (lf 98967321215016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 1826911) (lf 17114816731)) (node (node (lf 88859811120685952352403462) (lf 16107044931) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 57731273482279) (lf 3375401))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 1396180759832092710) (lf 14967038151) (lf 8121131061)) (node (node (lf 10671579279) (lf 105565196386356) (lf 10671579279) (lf 10671579279)) (lf 106115557138605) (lf 105785658228184424664121374) (lf 9335178535360133824700)) (node (node (lf 10920688686960707141640) (lf 17046683732) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115624272048) (lf 9076843046387410583718) (lf 3522869))) (node (node (node (lf 11342520453) (lf 3375485) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1761463) (lf 138549069316126) (lf 1761463) (lf 1761463)) (lf 16711622839) (lf 14832853147) (lf 8523800663)) (node (node (lf 1335331) (lf 12214501430) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 140202699514015) (lf 3187075)) (node (node (lf 1417379) (lf 15772467302) (lf 1417379) (lf 1417379)) (lf 1630279) (lf 132506789404841) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 127557309087940) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 9664225296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550856883) (lf 15101206733) (lf 958515)) (node (node (lf 120409073885339) (lf 15436374118) (lf 120409073885339) (lf 120409073885339)) (lf 12819325083) (lf 139103322218715) (lf 1121531563521933496)) (node (node (lf 11611185285) (lf 138551351017536) (lf 11611185285) (lf 11611185285)) (lf 140200686117047) (lf 1892579) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 1794243) (lf 139104127393965)) (node (node (lf 1466515) (lf 100066027552796) (lf 1466515) (lf 1466515)) (lf 6936804533563976614036) (lf 14430134419) (lf 2023651)) (node (node (lf 121506572181645) (lf 13087604776) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 53332690001951) (lf 2072701)) (node (node (lf 127004935774343) (lf 16912449603) (lf 127004935774343) (lf 127004935774343)) (lf 1441187619047702576) (lf 61029808136231) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 14832738445) (lf 140203907735759)) (node (node (lf 12147990677) (lf 98966650126366) (lf 12147990677) (lf 12147990677)) (lf 12282388647) (lf 6510272597) (lf 16980582645)) (node (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (lf 139101174472877) (lf 123710025162959) (lf 14093884496544902529086)) (node (node (lf 101716705222823) (lf 15772336214) (lf 101716705222823) (lf 101716705222823)) (lf 581699) (lf 66528037642343) (lf 3473719))) (node (node (node (lf 1384585) (lf 3473789) (lf 1384585) (lf 1384585)) (lf 132504104607913) (lf 13893165199) (lf 13577312605488510992432)) (node (node (lf 963870386419810438) (lf 12080021539) (lf 963870386419810438) (lf 963870386419810438)) (lf 12416622761) (lf 14698569883) (lf 7986667575)) (node (node (lf 811043) (lf 12214689846) (lf 811043) (lf 811043)) (lf 69823350956087) (lf 6510338141) (lf 3326211)) (node (node (lf 1532079) (lf 139653412798566) (lf 1532079) (lf 1532079)) (lf 12027736546106338197510) (lf 16712081641) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 127557309071496) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 123154966773776) (lf 927837191354310790) (lf 927837191354310790)) (lf 29140480991253) (lf 123709085556881) (lf 1007715)) (node (node (lf 1286173) (lf 16107044899) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 123709890863261) (lf 8523849851)) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 1099008067021586628) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (lf 16040583343) (lf 6241787981) (lf 62129856897103)) (node (node (lf 1220629) (lf 10469670940) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 5704933397) (lf 2056403)) (node (node (lf 990895282651873420) (lf 126455112319016) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570745373) (lf 69825364451415) (lf 14020088513050675216444)) (node (node (lf 8486285992611741450374) (lf 14362001492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441187618913386528) (lf 108203214782563847118569510) (lf 3309867))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (lf 97318524493969) (lf 5436465223) (lf 140203773452463)) (node (node (lf 1302675) (lf 13087522846) (lf 1302675) (lf 1302675)) (lf 101717107974313) (lf 189124053745748) (lf 16980549813)) (node (node (lf 35736342749201) (lf 15772057652) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971869) (lf 123710025097375) (lf 115457101795695841518534718)) (node (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630403) (lf 13282196226605860044840) (lf 3277117))) (node (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320616) (lf 1712209) (lf 13577312604388730732592)) (node (node (lf 12349243528) (lf 12885426211) (lf 12349243528) (lf 12349243528)) (lf 136902151184553) (lf 53332555817045) (lf 16712130743)) (node (node (lf 1859747) (lf 138550679928886) (lf 1859747) (lf 1859747)) (lf 34638576148511) (lf 6510321745) (lf 3514795)) (node (node (lf 1053944579064430754) (lf 16644923512) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 15503909063) (lf 16712016041) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 136355548954736) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 16712016041)) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 62128917192721) (lf 1085498367919587504)) (node (node (lf 10404224882845128286226) (lf 688163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124083) (lf 68725987057749) (lf 16577781943)) (node (node (lf 10773132750418740527108) (lf 117660629778496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69823216672799) (lf 123709958095056) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 1695949) (lf 16175177933)) (node (node (lf 936845489248239752) (lf 138548129792016) (lf 936845489248239752) (lf 936845489248239752)) (lf 11363716796102272647188) (lf 132506252353681) (lf 111830139851395718072385586)) (node (node (lf 51129505521685) (lf 16912769148) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860085) (lf 1135030266232520860) (lf 17114833147)) (node (node (lf 56628540203047) (lf 15436636262) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 1099008067021340836) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 14832771277) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503578662) (lf 6376054855) (lf 9224480056518695862450)) (node (node (lf 10551816850933027127310) (lf 138549740404776) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 103916399665309) (lf 69825364418591) (lf 1139548161054703804)) (node (node (lf 57727112241189) (lf 16107044948) (lf 57727112241189) (lf 57727112241189)) (lf 869299194305118384) (lf 9076870068535266394310) (lf 3424565))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (lf 106114751766697) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 1761439) (lf 15771877406) (lf 1761439) (lf 1761439)) (lf 136902151184567) (lf 104576584825608357357961242) (lf 8121147479)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 140202699579599) (lf 1148553160883421374)) (node (node (lf 385069) (lf 136354475212896) (lf 385069) (lf 385069)) (lf 13758931077) (lf 15638257833) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 14027382921) (lf 876643)) (node (node (lf 17043571204103) (lf 98965710602256) (lf 17043571204103) (lf 17043571204103)) (lf 12282405043) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 120407194837147) (lf 15033172003) (lf 120407194837147) (lf 120407194837147)) (lf 12685107379) (lf 68725718556749) (lf 136905708437736)) (node (node (lf 12148088997) (lf 15772155968) (lf 12148088997) (lf 12148088997)) (lf 140200686117051) (lf 15101296848) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 1695939) (lf 132507057627309)) (node (node (lf 1220755) (lf 10940022812) (lf 1220755) (lf 1220755)) (lf 103916265447589) (lf 6107619411) (lf 2007251)) (node (node (lf 121506572230805) (lf 100066832859176) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 69825498701915) (lf 17114816699)) (node (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (lf 35738356260897) (lf 61029942616103) (lf 3408169))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 15906480325) (lf 140203907735783)) (node (node (lf 12147925139) (lf 10603487262) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578662) (lf 16577716439) (lf 8389566549)) (node (node (lf 12819095707) (lf 12080144436) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 123710025195735) (lf 1139544861982818492)) (node (node (lf 10920940892388331929636) (lf 123159664394326) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115490054320) (lf 9076870068535266164902) (lf 3359031))) (node (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (lf 132504104607917) (lf 16040730831) (lf 62129856913457)) (node (node (lf 14429905043) (lf 139648580960286) (lf 14429905043) (lf 14429905043)) (lf 106115288703145) (lf 14967070931) (lf 8523800631)) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3227907)) (node (node (lf 1532077) (lf 131956831289446) (lf 1532077) (lf 1532077)) (lf 56630687948871) (lf 16712016103) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3293535) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 114362498449544) (lf 1925347)) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 16174948557) (lf 1007735)) (node (node (lf 981871590655615122) (lf 1925155) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824091) (lf 123709890977949) (lf 136905708339384)) (node (node (lf 12148056197) (lf 139650862661696) (lf 12148056197) (lf 12148056197)) (lf 106115691307167) (lf 15906709701) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 1728659) (lf 105563585773596) (lf 1728659) (lf 1728659)) (lf 9002857885867424759972) (lf 14698569875) (lf 2023635)) (node (node (lf 846763051944411276) (lf 11274977320) (lf 846763051944411276) (lf 846763051944411276)) (lf 33538661785629) (lf 69825498701903) (lf 68726792364093)) (node (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (lf 1441187619047702560) (lf 108203214782563847118798918) (lf 3195179))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 15906480269) (lf 140203907735727)) (node (node (lf 12147925125) (lf 100066161770526) (lf 12147925125) (lf 12147925125)) (lf 16577454263) (lf 8120885333) (lf 2040053)) (node (node (lf 18144022470673) (lf 123157382692916) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472861) (lf 140202833862871) (lf 14093884496544902398014)) (node (node (lf 101716705222821) (lf 131955757547606) (lf 101716705222821) (lf 101716705222821)) (lf 680003) (lf 62129454243881) (lf 3506487))) (node (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (lf 132503030800529) (lf 16040845519) (lf 111225344864161882050265136)) (node (node (lf 1220745) (lf 12080930868) (lf 1220745) (lf 1220745)) (lf 136901614280873) (lf 16846119067) (lf 17114800375)) (node (node (lf 1351843) (lf 15772074038) (lf 1351843) (lf 1351843)) (lf 35738356146207) (lf 53332690051153) (lf 3350935)) (node (node (lf 1925295) (lf 16107044971) (lf 1925295) (lf 1925295)) (lf 14430101703) (lf 1974505) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 647245) (lf 68727060930605)) (node (node (lf 792713258540826760) (lf 126453501706256) (lf 792713258540826760) (lf 792713258540826760)) (lf 33538661720085) (lf 132505178579089) (lf 1007699)) (node (node (lf 33537051025429) (lf 16107462768) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 139103322218653) (lf 8389615707)) (node (node (lf 56628003282983) (lf 14362894422) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 1099008067021586596) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (lf 16040452239) (lf 7315529805) (lf 62129856897071)) (node (node (lf 29139004465171) (lf 117658213859356) (lf 29139004465171) (lf 29139004465171)) (lf 9002857885867424645268) (lf 51132995624981) (lf 2056371)) (node (node (lf 990895282651824268) (lf 11275165736) (lf 990895282651824268) (lf 990895282651824268)) (lf 95509714816837451367415836) (lf 52232909938719) (lf 14020088513050138345532)) (node (node (lf 8486322024707295297670) (lf 15033172052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421873) (lf 108203214782563297027211302) (lf 3326251))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 6376005711) (lf 140203773255855)) (node (node (lf 1499283) (lf 10603888670) (lf 1499283) (lf 1499283)) (lf 12416639157) (lf 1794139) (lf 2007221)) (node (node (lf 53328528793617) (lf 131953475846196) (lf 53328528793617) (lf 53328528793617)) (lf 139100905906333) (lf 140202833862815) (lf 1148555360443678942)) (node (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1728707) (lf 1621361844068098088) (lf 3375425))) (node (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 8855234388183685070992) (lf 62128917192783) (lf 132507192107217)) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 68725987057755) (lf 17114783975)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 6510321697) (lf 3547567)) (node (node (lf 1417261) (lf 16912449643) (lf 1417261) (lf 1417261)) (lf 14430036103) (lf 1908905) (lf 3391829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x284e0ac8373076d 0x28564b985d512f1 0x26f450bc4d9137d 0x136c26b89ce9433) (w 0xafa50cca191437 0x1d5a15ac2b50d62 0x1bbc1c38a1d8e3a 0xe3c1cc81fc943f)) (q (w 0x1a6434f87569443 0x22622880888d33 0x1d2e3a786ab0e95 0x1d3e380856709a5) (w 0xb2a402c87d1009 0x1f3a511c5bb0d46 0x14ec50f4a2590fa 0x28a6438886e944f))) (q (q (w 0x1ab42d34a2b903a 0x67416345a18b42 0x1ee40c281e9070a 0x1dbc3b687710f4a) (w 0x169e37780050ed6 0x28b635c86c30b91 0x1d7a517c63b0ea9 0x46a518c6b70d7a)) (q (w 0x28ce09c813f0622 0x1d5c51ac6a10591 0x1df444087d7146f 0x1dee403880b0ef6) (w 0x28e62ae85530871 0x1d1251dc2850591 0x21f443d4a3d8e4e 0x1d5c520c86d147f)))) (q (q (q (w 0x1bb42a38a438e7a 0x38c00c4a458e3a 0x28a44224a4781ba 0x24c2422c6730e72) (w 0x28f2524c9930602 0x18944b14a4b8daa 0x18944e54a4d92be 0xbe438c4a4f938e)) (q (w 0x294e359874494a3 0x29561c6839703f9 0x295e43d887d10b5 0x1c6252cc7270e91) (w 0x258c18086070daa 0x1e5a52dc961125a 0x1f8252ec7c710c2 0xbfc5244a5f90e2))) (q (q (w 0x1c64354871694c3 0x1c5a38cca610e2f 0x21ac3fa4a6385fa 0x298417d894494cb) (w 0x213c3534a499492 0x1b54387484f8f02 0x299e303871694c3 0x29a617a82f91289)) (q (w 0x1f1a535c3a503f9 0x175433d47c790c2 0x29be51287c294db 0x21c43ff4a71858e) (w 0x29d6312859c94e7 0x29760968a5d0551 0x207a53bc3fd0b99 0x297c3e2481f9042))))) (q (q (q (q (w 0x221440f858294f3 0x29f636a871294f7 0x2582400c8611001 0x29a6534892d0602) (w 0x1d5a53fc7270e8d 0xbdc5334a8186ea 0x2a0e43e87de85ef 0x1f7a542c4a10835)) (q (w 0x180438b4a87944a 0x2a2e13381fc9513 0x24244e28a211399 0x2a3e13a83ce951b) (w 0x163a548c7cf058d 0xa141534a938942 0xaac34a82a0952b 0x1bdc37d89dc8543))) (q (q (w 0x2a5e43e88428557 0x18943a54a999052 0x1df63be87989537 0x1fe23ccc6d51391) (w 0x7a421287bd1032 0x2a7e37d8712953b 0x2a8636e86d512c1 0xae2551c6fd0e25)) (q (w 0x181c38a4aa58526 0x2aa61ff8018954f 0x2aae36e83510e91 0x1efa556c39b0799) (w 0x2a523dfc1e90eee 0x21c442e4a7194e2 0x1ba45384aaf8f8a 0x1540f04a71850a)))) (q (q (q (w 0xd7436e87489563 0x2ad63768a0e9567 0x254a55bc72b03f9 0x106a55cc8bd01aa) (w 0x7f255dc419088a 0x21c43e24abd841e 0x248c4d98018957f 0xba4180897a9367)) (q (w 0x1484315874a9583 0x200c41087ca9587 0x2b1e1ae82b8958b 0x21ea1cec39d03f9) (w 0x2b261dd8a839506 0x2aa2401c8211005 0x5e40f04aa987ba 0x218442f4acb82ee))) (q (q (w 0x1c34567c7e3159b 0x7f2569c3bb15a3 0xe361cb838d042a 0x252256ac87d1051) (w 0x1c8c3ab4ad78602 0x2b6e312868495b3 0x7a256ec72909f1 0x1bdc38947bd8f7a)) (q (w 0x2b862af858c95bf 0x2aca43dca9710f5 0x113421c4a978a3e 0x16342c7847109d2) (w 0x2b8e35887449567 0x2b9625b811309f1 0x1f42573c6ab0ec5 0xa143e282c90ef2)))))) (q (q (q (q (q (w 0x2ba637486cd152a 0x62575c0d501f9 0x38446ec8d111ba 0x2382576c0e701d6) (w 0x2bb4486899f148e 0x242452388de95df 0x1b745634a479336 0x37c00c4ac7851e)) (q (w 0x9d40f14af181d2 0x2bc44bf4af38c0a 0xd5c1e74af19376 0x6ec0fa829895eb) (w 0x2bde0bc82fd05e6 0x21ca57cca87076d 0x21844394afb8f8e 0x2bfe57d873c95fb))) (q (q (w 0x2bba580c50d0e79 0x1be43874b0382c2 0x160a2e1c5c3160b 0x1b5c2e1416582ca) (w 0x1bbc5208a808b87 0x28944364a418e3a 0xedc2bf873c960f 0x1f3c43e87df10da)) (q (w 0x1c741ba86ef058e 0x1cf458382c69613 0x2c1e38e83750dde 0x1114585c4490b39) (w 0x2c3e17c8952961b 0x2c4617682f91295 0x1c52589c375058d 0x2be41634b158dae)))) (q (q (q (w 0x21ba58bc6ef06ea 0x2c6e1db8b1994be 0xb2a58ec0d301f9 0x203258fc7810f9e) (w 0x2c863ec84c90efe 0x2c2619786d11611 0xa8a591c7310d8d 0x1a941524b2595fe)) (q (w 0x1094532883c964f 0x201a595c64b1653 0x1c9c3af480790c2 0x220443087d2965b) (w 0x2cbe3ab82c70fa7 0x143dc88590edd 0x168c10c86369663 0x8640f24b338b3a))) (q (q (w 0x7f259ac637042a 0x1cf259bc34906b6 0xa8a59cc77910de 0x21bc39d4b3b850a) (w 0x1e063c08a90967b 0x2a46087851909f1 0x167259fc6ef1625 0x1cac3634b418c62)) (q (w 0xa141634b43852e 0x2d1e0c982b6968b 0x7f25a4c6ef1689 0x167a5a5c34b06be) (w 0x1ddc3ba4b4d831e 0x1dde39686c68eeb 0x2a92405c8211015 0x1c7439c40d181a2))))) (q (q (q (q (w 0x2d261ba8b48954b 0x2cba5a7c17f0b45 0x1ca43634b5186ea 0x2d5638e873c96a7) (w 0x1bbc29d8387165d 0xe2c1e44b578e3a 0x2d6e436873c96b3 0x1cf25aec6d70e1d)) (q (w 0x29e41db4b5f9636 0x1a125b1c2a516c3 0x28ea5b2c68d042a 0x7540dd4b678dea) (w 0x1cbc0fe4b69845a 0x2db658c873a96d7 0x2cf25b7c61f0e75 0x19b439d4b3d8ef2))) (q (q (w 0xf341a98a5496e3 0x1dbc0024b73879e 0x1b5c2ce476f8ee2 0x2dd60bf85a08ee3) (w 0x8b41e34b778c36 0x12cc5914b79846a 0x1db441b862096f7 0xada5bec4250fe6)) (q (w 0x1dfc3d94b7f851e 0x2e063bf87d88f67 0x1d525c1c1b103f9 0x1f325c2c3c506d2) (w 0x2cc40f4477f8efe 0x1ee63dc81e88f9b 0x1092598c6a3058d 0xd040fe47f78fee)))) (q (q (q (w 0xd641a381fc970f 0x2e2e58c87409713 0x7f2424c84b1091 0x12d45a1426984d2) (w 0x1b1c1738af6971b 0x2e3e10b82b895ef 0x2c4e3778a6f1625 0x167a05cc0b90531)) (q (w 0x1a843ab42998c66 0x1db43b580049723 0x1db642587b08ed7 0xb323d8c61916d5) (w 0x1d825b5c6f506e6 0x5e45b44b938e4e 0x1ffe52f87fe96d3 0xb16166869b0589))) (q (q (w 0xb2a166c5091169 0xe1c4744a5f850a 0x2e5e1c38a44972b 0x2c5c1ba869516bd) (w 0x21bc39c4b178e3a 0x2be45a24b998ef2 0x2e76350873c9737 0x1f144378b9f854a)) (q (w 0x21a43c847798ef2 0x1f161cf87688f23 0x2e7a437c6a10549 0x21de36888770f96) (w 0x2d425d0c0650141 0x21f43d64b518dde 0x43c09d47cf8f9e 0x2e961b98b449747))))))) (q (q (q (q (q (q (w 0x1cea5b0cb610545 0x20525d3c61f0672 0x2e82532c42514ca 0xc441b14ba980fe) (w 0x1f1639787c486c7 0xc045d5c07501f9 0x2ebe12783bc975b 0x2ec617c86d90e29)) (q (w 0xaea5c3c34d170d 0x29bc1524bb3832e 0xeec54382c4976b 0x2ee637c8b5c976f) (w 0x2eee36c82e10e21 0x2c525dec5590b0d 0xdec3ab4bbf85da 0x11243434bc18a8e))) (q (q (w 0x8dc04e4bc38d1a 0x2f162fd8716846f 0x2e1a5e3c5fb0e29 0x2f261e683c904c2) (w 0x1ae43a38599056d 0x1b6438b87130d66 0xf3c1368a209797 0x83c15b4bcd8792)) (q (w 0x2f3e10a87470d7e 0x2a725e8c63b0ea5 0x19ea082c103020a 0x21844404bd390f6) (w 0x178c2ca85cc97ab 0x19740fe4bd78df2 0x8cc108827e97b3 0x2a7a5edc3cd0792)))) (q (q (q (w 0x153c2694bdd8db2 0x83c15a4bdf8966 0x155c3b14be1879e 0x2e1a5f1c709072a) (w 0x7f25f2c3511402 0x1d8a1a1c34306a6 0x11cc3324be78abe 0x19143238a9c97d3)) (q (w 0x19d454c85b697d7 0x2fbe36b871297db 0x1c525f8c5950b91 0x14f454e4bf38bde) (w 0x10fc30f837f070a 0x19d43aa875308be 0x218442188810cf6 0x16f4414882d10fa))) (q (q (w 0x18ec375871d0346 0x2fd606b8bb29053 0x13225fbc547143d 0x20241678bf98d4a) (w 0x1a8416748098faa 0x212c44087d50eba 0x2fee416882f10c2 0xf325fec6fd1629)) (q (w 0xe441a14bff84c6 0x2d62600c3cd079e 0x9bc13181fd0686 0x1a742db4b599802) (w 0x300e288873c9803 0x20261c385471011 0x1fac35187d9059d 0x1f665fd88870b72))))) (q (q (q (q (w 0x2fee1c3854717ee 0x301628d84950b1d 0x20b2603c3511795 0x14b42c64bd597aa) (w 0x257451c88d49813 0x9bc52a4a3992a2 0x20ba605c3c9079e 0x15642c6482f9096)) (q (w 0x30362aa858c9097 0x14742c74c0f891e 0x304e28b85889823 0x18044e34c158a9e) (w 0x30660358b1c982f 0x1f3260dc0910209 0x40c080808f0122 0x2460ab81490296))) (q (q (w 0x276c508854711d9 0x2b1656284c2983b 0x307e37c85e31629 0xf32610c5e90e2d) (w 0x9bc0fe4c23845a 0xf241e7838b0722 0x309e0db82d8984b 0x1cf442fcafd10bd)) (q (w 0x30a61c581fc95fb 0x105a086c10d0635 0xe5416c431b87c6 0x1b2c4e54c2b8e06) (w 0x18943a34c2d8d92 0x271c31d89c0985f 0x2af61178abc9863 0x2af2619c0490b99)))) (q (q (q (w 0xf3c15c82bf0522 0x1ab436182b6857f 0x30de37f85cc986b 0x1ab635686c30575) (w 0xf3261cc7050ba1 0x8cc3b04c3b8466 0x1261eca21079a 0x1e408247758eea)) (q (w 0x4160ab812b025a 0x98c1e6823d0d15 0x178438285cc987f 0xda41e44c418b2a) (w 0x98c5c34c43863a 0xe4461182d8988b 0x312626b89d4988f 0xe445c34c4b81da))) (q (q (w 0x22a2626c3cf079a 0x2eca627ca0b04a6 0x18ec5fd4bb38dbe 0x31460cb82b497f7) (w 0x1a3a629c6ed1781 0xdec5224c558bee 0xe761d0839c948b 0xb6262bc1f506c9)) (q (w 0xe843b08c598472 0x1d6a1d0c7030e4e 0x316e31d83b91506 0x106a613c707184d) (w 0x2e3c15d4c5d8802 0x2400380f4971f 0x221440584c898bf 0x318631d8674910b)))))) (q (q (q (q (q (w 0x318e1b486390ed1 0x3196128824f1145 0xcd428886cf1489 0x1fa63f587e898cf) (w 0xee2634c8870772 0xe8459b4c6b86f6 0x1ec43b04c6d851e 0x2a8e36c8aa298df)) (q (w 0x31c645382531411 0x31ce4f78253113d 0x31d644c8253138d 0x31de25085eb0835) (w 0x2fea63cca550799 0x17d43884bfb8dea 0x20b6430882c98f7 0x218631383e50b39))) (q (q (w 0x162263ec2330f61 0xd140fe4c7f8a5a 0x1b6c3a34c8186aa 0x7ac0fa83669907) (w 0x32041198b92990b 0x32262ca85c6990f 0x1e82645c2531321 0x13ec63f47a18fd6)) (q (w 0x323e38e8754991b 0x2ad2648c6d7153d 0x100463b4ab58dce 0x2f0638e8bc09927) (w 0x32564be83351169 0x1d9c3b186570f61 0x27cc19a88c2992f 0x2f041bd8ac89933)))) (q (q (q (w 0x1f145358c969593 0x30923e2c6ff0c9e 0xf3a535cc4d188a 0x1692622c34d04de) (w 0xe7c3b14c4d8d76 0x1d1a64dc7b103fa 0xae415f86bf0c26 0x1d9a15fc3510792)) (q (w 0x28723b2c7650d66 0xe643b147678a8e 0x22264ec6ab0d52 0x13411b4089805e) (w 0x8de30c8732809b 0x1982333c6150ccd 0xf7420346618c2a 0x198e30a8662880f))) (q (q (w 0x6ea25cc3df0971 0x5e40df41bb82f2 0x6f60bc81bc837f 0x18da332c6150cc9) (w 0x5dc0cc46378c26 0x2e618b80b88333 0x2af2399c6fd1775 0x18545f44abd82ee)) (q (w 0x188e30586229777 0x6aa310c60b0c41 0x5c40d641ab82e2 0xfce1ea83f2835b) (w 0x19321fac3d507e9 0x1834325464d8c1a 0x164e30785928c97 0x61a0c2c16f0309))))) (q (q (q (q (w 0x1b3454a418782de 0x2bae1788aea952b 0xa62578c92b15e1 0xbcc55142998db6) (w 0x2fce37c8bf297d3 0x1c6264fc6eb145d 0x1b8c3ab47198e16 0x2a063778a809943)) (q (w 0x2f02538c6cd14e1 0xd6c5e74bc18dda 0x20263778808979f 0x1dea3b3c6ed0ecd) (w 0x1b64528477b8dde 0x2ace1ed8ab294a3 0x2cba59ac6131669 0x1bac62d4b2f8dde))) (q (q (w 0x2b263768ac898b7 0x20a25f5c60d17d5 0x5bc2d348298bae 0x163b980048b4f) (w 0x2b23b9c7890159 0x1ed40f440ad8f16 0x1e2e3db81e88f13 0xc2a0f4c7bb03d1)) (q (w 0x1fcc212430b8fb6 0x1ede3fa84248f6b 0x10923ddc7f90849 0x204427344258ff6) (w 0x1f6e412859289cf 0x1a9a2c9c8270b25 0x215c35347f390a2 0x1fe642a86a68feb)))) (q (q (q (w 0x1e72353c8530d4d 0x21f43b9479d90fa 0x139e43884e68ee7 0x1e7a3f9c8710fe5) (w 0x2084056479f9042 0x1e6e3f5879a815b 0x1e22185c7eb0615 0x21a43da478990d2)) (q (w 0x1e2e435878a8f6b 0x1e3a3dbc86b0f6d 0x21643d3478f90b2 0x1eae42c87aa8f4f) (w 0x7a23edc8590fb5 0x20643c241e9907e 0x1e5640c87948f0b 0x205a3f5c8190fdd))) (q (q (w 0x206400247ef9032 0x1eee40c87ba800b 0x623fdc9ab0031 0xf7c00c442f885e) (w 0xf6e1ed801887bf 0x62408c9010031 0xf7400c43d187a2 0xf861f0801887bb)) (q (w 0x62214c4290031 0x24d400c4435886a 0x20664cd8018902f 0x62410c9830031) (w 0x26ec00c4825936e 0x20fe4d78018904f 0x62428c99f0031 0x269c00c485392d6)))))))) (q (q (q (q (q (q (q (w 0x215e4d1801890ab 0x6242cc9510031 0x22ec00c4869912e 0x5e00b84388033) (w 0x10e2435c9050871 0x4c21c400d801a 0x10e648d886a8027 0x2e23fdc91b0ff5)) (q (w 0x5b440840b982f6 0xf4648183d09023 0x164a1f0c17d07c1 0x5d43ed459382ea) (w 0x205e47988168fb7 0x208240cc9091031 0x249c412482191fe 0x209e4958826904b))) (q (q (w 0x214241fc91f107d 0x23ec4294851921a 0x215648a885490a7 0x216242bc91110ad) (w 0x222c434485991ee 0x66457801890d3 0x321a435c6dd179d 0x2b441de4871877e)) (q (w 0x222e54383b290fb 0x2b4a44bc37316ce 0x18c64948bb86f6 0xcb419788ca91f7) (w 0xa2414387cc9203 0x241615082a50306 0x3400980171365 0xfa420e493593fa)))) (q (q (q (w 0xf6a4a8c5f70942 0x1f824b5c0e901be 0xcb428883bd0ef2 0x26ca4c1c0c50da6) (w 0xb224cdc0e901be 0x1c1c2e6499f86e6 0x269e5c082c89347 0xe1c5fb89ab910e)) (q (w 0x26de37389af850a 0x26ee313849b0d09 0x2f3e2a8855b0025 0xa92643c38716cd) (w 0x2abe142870d155e 0x21f2649cacf076d 0x324c3864ca3865a 0x106a652c37b1927))) (q (q (w 0x1a1a653c4a10c0a 0xe9a654c5ed0c9e 0x1c9c5968763047a 0x151429f87ba9957) (w 0x257c31d89588a7f 0xdec1b9897e995b 0x2b4e12a8ad2995f 0xaea568cad11425)) (q (w 0xcd4459418d831a 0x123c2c24cb1865e 0xa2408087729967 0x52460d814a8ee7) (w 0x225a049c14b0126 0x2ed45b34897865a 0x306e1b98bb5850a 0x32d607480df10b1))))) (q (q (q (q (w 0x172431481b10f61 0x1bfc3278ca90ec2 0x31f265bc5f90b2a 0xf3263ec7650422) (w 0x32044388cb98732 0x9841368c2890e3 0xf32136c3cf0792 0x32041308c298722)) (q (w 0x21c41e4426184da 0x8bc11d809e90e3 0x32ee01882b68477 0x1d2c3a48215156d) (w 0x67c0d287cc956f 0x32f639387628f9b 0x43256cc52f15b1 0x9441de410d8522))) (q (q (w 0x5c40b781ce997f 0x158c2598a909983 0x126449a45638e52 0x1eec41c86229523) (w 0x330e14682c89073 0x24d2662c7011979 0x18e433d4cc78ac2 0xcfc0f487dc9993)) (q (w 0x16ee0d185ba867f 0x1f761c3853b0eb5 0x1d3a665c4530e91 0x5c4104ccd87ee) (w 0xb2a667c00d0026 0x4c4134cd18342 0x29a669ca05001a 0x16da66ac07f00ce)))) (q (q (q (w 0x12340534cd78c76 0x1fc033800d19b3 0x33761c0875699b7 0x206c5c08a3f146d) (w 0x1cec4ff4cdf9046 0x1cf2670c60b0c22 0xca61948ce38e42 0x1d52672c7010ed1)) (q (w 0x32f2673c225044e 0x1c9c3b443a38746 0x89611282c699d3 0xb1a675c32319c5) (w 0x193c3464ced86d2 0x1b741a88b7e99df 0x193c3b24cf185b6 0x33d61fe85c699e7))) (q (q (w 0x1cea67bc64f0bd6 0xd41ed4cf98406 0x33f636e89ca99f7 0x2f961a8892717c9) (w 0x333a67dc17719f5 0xddc1dd4ccf931e 0x3406392875499ff 0x218a681c6551659)) (q (w 0x5c1ee4d05905e 0x325c13783ca9a0f 0x21043254d098736 0x3400988509a17) (w 0x1da2686c9d5002e 0x12944524d0f8d76 0x344e3f483b69a23 0x1d6268ac7e3076d)))))) (q (q (q (q (q (w 0x2a0c3acc75b0d2e 0x146449a475b8776 0x1cac3a64d178a42 0xb243508a809a33) (w 0x325a68dca25147e 0x28846374d1d9442 0x1d5a637c26f04c6 0x1ca449a4d1f947e)) (q (w 0x17ac3278bc29a43 0x24d2691c64f18de 0x2d52692c48b092e 0x349e1ba8b1b9636) (w 0x33ea694c72b0e8d 0xcd45af4d2b8026 0x2db41db4b5f8a1a 0x14dc29787ba96db))) (q (q (w 0x281400b8cd28a5f 0x34b6377875499a7 0x34be4e6856b11bd 0x7f2698c8870eb1) (w 0xada699c26f04c6 0xaea69ac17b02ee 0x141c4be4d378d7e 0xfdc1ff8d069a73)) (q (w 0x34ee37985ba9a0f 0x27e400b8013107d 0x1f7c51282c89a7b 0x350635086971a7f) (w 0x337a68dc6ef1a35 0xf9c20e4cdf8dde 0x2e2c1de4d438932 0x134a5c5c3330c3e)))) (q (q (q (w 0x106a2b4c3f70ad2 0xdd468d405f80be 0x171c11c81ba9a37 0x19c6a14d458b9a) (w 0x106c014841480cf 0x322e1278c8a8053 0xae26a1c1a3176d 0x8f43314cbb9976)) (q (w 0x332e6658a7e9a8f 0x8da6a4c373176d 0x1c743a94d4b89d6 0x99404c80a29a9b) (w 0x14ec1bd875a9a9f 0x354e37b870e9aa3 0x33fa6aac46f0cc9 0x1041f94cff848e))) (q (q (w 0xdc40d382c687e7 0x6a41654d578de6 0x118422e85b69ab3 0x356e2b084d288c3) (w 0x172267bc70119ed 0x1cea2e1c5c70b86 0x2cc08d4d5d865e 0x14ac21585269abf)) (q (w 0x14ae244858c8a4f 0x1c744224d618aba 0x1fcc43f48458c76 0x1bdc33187609ac7) (w 0x359e03880fc9acb 0x35a623c804b0139 0xac22a81350119 0x84e05080a50426))))) (q (q (q (q (w 0x36a6b5c471080d 0x35c07e4d6d98be 0x2f826b8c06b1adf 0xafa5f0ca21069a) (w 0x1c0c5c942bf8dba 0x37407188169ae7 0x29f26bac92d1ae2 0x1c0c4384d778dfa)) (q (w 0x34cc6144871872a 0x309661283451902 0x31be37f864f18dd 0x1682619c0471865) (w 0x189c3474d798c4e 0x35f636b8ade9af7 0x21fa515ca2b0b05 0x35fe38e8b399672))) (q (q (w 0x3606286833b143a 0x34c6c1c06501f9 0xf241c687469b0b 0x198a1c6cb7306ae) (w 0x32743af84730b82 0x170635786ab09a6 0xd0a64ec4870cf9 0xf7a61ec353187a)) (q (w 0x18ec3ac4d8780c6 0x362e2fd8bb09b13 0x36366228a210791 0x168a6c7c04501f9) (w 0x1d5a6c8c6a90d6a 0x64c2cf4d938e4a 0x16542cf4d958c52 0x36663768a1c9b2f)))) (q (q (q (w 0x2f5a62cc23d18b1 0x1440de4d9b8372 0x178c2ca85c2837b 0x1bac5e84d9d8df2) (w 0x18945298c7a97a3 0x21ec3394a538dae 0x31ee37b8cbc90f7 0x1a3a5a3c34d168d)) (q (w 0x48c0a44d9f8942 0x144419d8a428247 0x1632521c6d30e3a 0x5cc1634da18942) (w 0xbbc5474da382e2 0x369636f82bc951f 0x1b1a6d3ca2510b5 0x26e26d4c6d70b2a))) (q (q (w 0x16fc29d86390ebe 0x20bc3cf81a30292 0xc043ea87d71266 0xf540b083730592) (w 0x36ae4b486f307b2 0x3fc6d580e711b5 0x134c1fe89a509ee 0xa1427984f50df6)) (q (w 0x16244d044f792d2 0x13b427984f71b57 0x36b617f898089ef 0xbe44a744f789ee) (w 0x162227bc4f71b5f 0x284a6d8c4ed09e6 0x22e419a8b5f1a82 0x29f44da86cf1832))))))) (q (q (q (q (q (q (w 0x350637d837302c2 0x221c3d083870291 0x17026d9ca270a76 0x1bec56f87170c02) (w 0x194575894e8b83 0x1fcc44a88b9050a 0x36cc43f815f02b6 0x26e43778a270e3a)) (q (w 0x29f44da86cf0b82 0x36c44d08d411302 0xf444cc80e711b6 0x25a41ec83d70166) (w 0x13dc37d84f301fe 0x17060348b1c89ef 0x1c3a575c77b0991 0x36d636a8d418bf6))) (q (q (w 0x26746dbc4d51331 0x13cc6d584f71b73 0x2dc43aa44f789da 0x1f8443f886d076a) (w 0xa1419787f3109e 0xdd438e83d907ae 0x2f042a3888496e3 0x221637a83d707aa)) (q (w 0x26626ddc6570ec9 0x65c1e84dbd89b6 0x36fe15c82b50526 0x36aa6e0c0d707a1) (w 0x26c427684f31b7a 0x12842c244f789ee 0x370e29d81489b57 0x371603f80d3027d)))) (q (q (q (w 0x26626e3c4a30b0d 0x372e4ce8dc989ae 0xaf26decdbd1341 0xfe42e34dcd832e) (w 0x374637f865b1b9f 0x374e17a818f0569 0x375637f864f0ebd 0x29c04d849f0019)) (q (w 0x2254032807f013e 0x26a4128824f135a 0x213c5ad4dd78482 0xf641eb8285065e) (w 0x37660438a3296b7 0x26a41e88117001a 0x377624485869bb7 0x34c6ed4ddf8aaa))) (q (q (w 0x377c1e880e7022e 0x37863828cf49bb7 0x1d126edc0b31bb5 0x1c9c6f1c6250db6) (w 0x13dc6ed8dca9bcb 0x156c3b24ddb9b7a 0x16326f4c6551bcf 0x341e84deb8aae)) (q (w 0x37be2478ded802e 0x105a6f8c9a9088e 0x12241fb8df387d2 0x39c08b851d001a) (w 0x26a426b899d00d6 0x376c4cc80b307a2 0x26726edc4f71b7a 0x3141524df589ae))))) (q (q (q (q (w 0xff42ca8d449bef 0xd5c3a54df98e0a 0xf641ea85ba9bf7 0x37be24d8dee8b77) (w 0x35126e0c0b11b81 0x157c3b24dfd8bca 0x38061fe84189bff 0x1b6c39383550e8d)) (q (w 0x1e9c0c24e038c66 0x332c2b6800c9c0b 0x7bc0fa83111936 0x26a44818119022e) (w 0x326e39386f70daa 0x1bbc1eb83d515d5 0x130c3ff83b695d7 0xf5c062832d0da6))) (q (q (w 0xbe465d47ff87a6 0xdd43ffc7ff129e 0x14240b383111372 0x1b5445c81191936) (w 0x3646e64e079302 0x2a9a6e6c6d506ba 0x370c46d4e098602 0x1e7c3ef83bb1bae)) (q (w 0x1bbc16487d7144a 0x1bec704893306ea 0x1b5407f84d5133a 0x14cc5754dc3850a) (w 0x58446d80e7133a 0xdd46e6894f1b86 0x36d2575ce071302 0x2bac4dc8dc38dee)))) (q (q (q (w 0x37361fe85ce95d7 0xf426ebc5f51359 0x376c4d8899915d6 0x32575c96909ee) (w 0x381e2c7855d0892 0x46428f81510b11 0x1622704c3110236 0x1d24395811b1c0e)) (q (w 0x1b544d4851f0e96 0x58c3ff4e079c12 0xdd42c68491112a 0x146c00684fb0aba) (w 0x326c18c89b90e92 0x381c45c8119022e 0x266457589a11c12 0x1b5427b89691352))) (q (q (w 0x26041e88ddb1362 0x2bae17c8dbe8fff 0x46406c835d0daa 0x13dc3ff80b9062e) (w 0x1ffe1e88ddb1362 0x46c1c686b314f9 0x26a448183c9062a 0x13dc17f83570daa)) (q (w 0xe366ed89b10ffe 0x9fc64dc4910b19 0xf241e582fd0c4a 0x3422985250aba) (w 0xc543a4874708a6 0x7bc0fa83110632 0x1ffc1c68119022e 0x1b5427b89a907a2)))))) (q (q (q (q (q (w 0x268208ccddb1362 0xbe415c438d9b6e 0x36de3008d528fff 0x36fe42787c30549) (w 0x381e28d86310e95 0x2a7a704c2f30571 0x383636a8e0b85fe 0x24ca707cb8116cd)) (q (w 0x17bc5824e118bfa 0x384e27d84c2960b 0x1b4c0628ac50549 0x4621e9c3d307ae) (w 0x16ec49941198166 0x3856201874e958b 0x36cc5d4815f1129 0x45c4dc847908da))) (q (q (w 0x15a466684d311b6 0x13dc07f896907ee 0x26c437d8119136a 0x268405983d11bb6) (w 0x1fcc142894e8ad3 0x34c188887f15d6 0x236c08b811b144e 0x1b3c1ec83d701ce)) (q (w 0x240c25a83df0d5e 0xa2575c71d0dde 0x34fc1db4e178ba6 0x386e18a87629c33) (w 0x2bac4dc80e70236 0x26d427b89690996 0x1bec4cc89a10232 0x12d435e8ddb1362)))) (q (q (q (w 0x2b12265c99d0ad2 0x382a2b4c5d30c06 0x39c4ce4ac58dae 0x387612783ba95d7) (w 0x387e1fe85ef1575 0x198c6d987691371 0x225424b84cd02be 0xf9c033841d1576)) (q (w 0x225636c87fe80cf 0x1ac70f85fb00cd 0x7d418c8315001a 0x26a40598d5f07a2) (w 0x19e46d86fb01fe 0xdcc1978af91749 0x132c575806695f3 0x26c427b8969133a))) (q (q (w 0x4644da89a11bb6 0x19e4d0899909aa 0x386a265c9a91bdd 0x1c745404aeb8632) (w 0x13ec26585869abf 0x1b445b88b5b135a 0x1bbc17c894f0997 0x1bbc2654db38e3a)) (q (w 0xbfc38b44cb8e3a 0x2d9c37a8b209bdf 0x155c46d899d06e6 0x14b41eb83d50abe) (w 0x1c746b18d5e9c37 0x14b470d89b90dde 0x1b4414283d907ae 0x386e36b8d409ac7))))) (q (q (q (q (w 0x36cc4dc8e1f8dee 0x36ce17c894f1ac6 0x46403389b51afa 0x25a427b8ddb1362) (w 0xd9409985889c43 0x1ae43ff8b8f0622 0x16da099c6d90e26 0x18ec64f87ff97aa)) (q (w 0x26925c7c3d907aa 0x4ca711cb8f183e 0x26e4265894f1b82 0x19c6d983ad1c42) (w 0x376c4d88119136a 0x388a099c96909ee 0x3d2265c9b50e3a 0x2eb437d80b102a2))) (q (q (w 0x175c49986d7178e 0x36cc2658c1f134a 0x13dc6ed89b100ce 0x26d409983750dde) (w 0x2692058c9690232 0x26b461087170ad2 0x2a04440882d0162 0x19c6d986ef0e3a)) (q (w 0x376c4d88119136a 0x4cc296896909ee 0x1b646b1894e8163 0x4cc05889b915be) (w 0x26d427b89691b66 0x376c4d880670232 0x4ce17f8d7c8163 0x1d5412083690799)))) (q (q (q (w 0x20bc42188830cf6 0x269431d85b715aa 0x26b436b87130df2 0x16242c6847d1be2) (w 0x174c17f83d907aa 0x26d438e86ef1bde 0x18ec3ff8bd08997 0x375c38e83d907aa)) (q (w 0xbfc38986f9134a 0x14b436b8def0ba6 0x4cc4dc86ef0996 0x13dc4b480b11302) (w 0x4644da8ddb1362 0x17a45ae406780ce 0x2c144d240b18df2 0x1b443f9882b0b76))) (q (q (w 0xbcc499894f050a 0x1b5c1ec83d705fa 0x46637789b50e3a 0x161a17ec5e30e1d) (w 0x13de23e84cb89f6 0x1fe22b4c2f30e2d 0xf641eb82850da2 0x26923fcc71d0dde)) (q (w 0x14c2694bc78bc6 0xdcc0b083ba9843 0x1bec18087149b67 0x2e3e2eb8b8e9b83) (w 0x1c3a6ebc0eb00cd 0x18942cf4ddb8df6 0x388602885cc9be3 0xbf637c86d705f9))))))))) (q (q (q (q (q (q (q (q (w 0x2dc225cc4f50971 0xabc2cf44f58da2 0x2dc62968584855f 0x4a711c71b0fe5) (w 0x163c279846d0936 0xc546b24e258b12 0x46c2b881f50632 0x163c71284f308da)) (q (w 0x1d8a18ac00f0b12 0x1bdc18cc75f1a8e 0x26844d483149acb 0x253c36c8e08862b) (w 0x202c44287f91302 0x14b45e784c91372 0x26d400984890b1a 0xc4428f812f0a3a))) (q (q (w 0x13b408d8117062e 0xf5c4d483d5062a 0x236c4d086f5001e 0xbe45444117933a) (w 0xbdc4998b8f135a 0x4be1ba871d0dea 0x2d6c4d684fb1b55 0x253c3688d6309ea)) (q (w 0x4be38e86f5025e 0x24ca17bc6011bdd 0x16dc0d185d314c6 0xbdc4d6863b0b7e) (w 0xa1436886a7105e 0x1c741ec83d707aa 0x253c1798bc4862b 0x1bd40978981062a)))) (q (q (q (w 0x20c45c08b3e825f 0x2e3c2df86a1062b 0x68c1ec83d50c76 0x36c4009431786ea) (w 0x4bc4da8d61180a 0x26944d081171352 0x19c6eb899d05fa 0x12846b2412f92d2)) (q (w 0x1c3c3558d610b1a 0x26e437b855f0bf6 0x19c4d08117025e 0x45e17e89691bae) (w 0x36e2097c1a3165d 0xa9208bc1171bae 0xa9227ac2850da2 0xcec15245bf865a))) (q (q (w 0x1fe60418a328d4f 0x26c2442c4010831 0x45e08b8a339b92 0x10042ca81b5186d) (w 0x327c349870c94c7 0x26725adc6e906ea 0x19e033811701d6 0x372a08bc2850fe5)) (q (w 0xa141524b8f81d6 0x30de24a8586979f 0xf4403183ff0835 0x36e60098dec9ac7) (w 0x36e2694c6251a51 0x216c3864db99352 0x375e117868a9b93 0x358c6f6c06b12a1))))) (q (q (q (q (w 0x266426b899d01c2 0x18da6b1c4a10bee 0x34143864e09843e 0x17fc4d289330b76) (w 0x1684682c5d30bca 0x37d2712c6e91c12 0x389e244841707ee 0x266436586e91a09)) (q (w 0x145427c4e2992d2 0x168c71286bb1c57 0xf4406b8197006e 0x19c07084b30a9e) (w 0x389c6dc86cb0dbe 0x25a46b18b8f1332 0x358e4cc8df51c52 0x358c24a8d050839))) (q (q (w 0x25a44cc86cb0dd2 0xf440708df49a0b 0x2e3c4cc8d0507d2 0xf440708dca9a0b) (w 0x2e3e5c78d0500d6 0x161a682c5950b45 0x153c56e4d638aba 0x389617882be9beb)) (q (w 0x36e2617c6db185d 0xed2713c54f0aaa 0x1cb427c4e2986ea 0x11bc3b24e2d8aa2) (w 0x154c6dc4e2f88da 0xcec1e94e318aba 0x26d4719c8b907a7 0x38d627d851b0a3a)))) (q (q (q (w 0xf4471bc06b1be5 0x36e41fb80eb01c2 0x26d41e988b90a2e 0x38d427d84d7133a) (w 0x36e271cc2851332 0x38d471c8515181a 0xa144cc84d7133a 0x38e62448db8981b)) (q (w 0x38f62238e3b8a2a 0x22e424485171b71 0x26d422384fb07a6 0xa1460689991c7a) (w 0x22e65908c8687a7 0x1f44590c3870591 0x1c6c07387f311b6 0x12cc71684f91372))) (q (q (w 0x1ba403383d907ae 0x253c1e986cd050a 0x135c4ce8969171e 0x377c6dc4c0d9332) (w 0x2e3c4a783d3181a 0x266426b899d12d2 0x266426b899d1c4e 0x38f60358416981b)) (q (w 0x38426683d107ce 0x1c146e643d181d6 0x135c1e8899c9b9b 0x161c4cc8c0d092a) (w 0x253c1e98c0d092a 0x101a1e8c969171e 0x105437d83d380c6 0x2fcc2fd8bb1083a)))))) (q (q (q (q (q (w 0x38d25c7c6d905f2 0x26645c7894f050a 0x2e3e2c78427089a 0x25a25b7c33316dd) (w 0x2e3e1e889b1171e 0xb225f9c6f30b75 0x38ca606c28506ea 0x26c2719c4fb0a2e)) (q (w 0x36b25dcc3d11772 0xc046d6c933062e 0x26c44b486f30e2e 0x2ee65dc89a507a2) (w 0x1c3c5dc86f71371 0x2ee61e889b10dae 0x26045d28ae111b5 0x2e0417f894f12d2))) (q (q (w 0x1bcc0d185bb1062 0x174c36b8adf05f2 0x25a41e889b11772 0x26c45dc89b91c22) (w 0x17f44d845bb87a2 0x26c46d68bb907a2 0x25a437985bb07a2 0x236c718858c9b5b)) (q (w 0x20261ea81a31012 0x26744048a671265 0x16dc4178dad153e 0x1bcc36b85bb0c76) (w 0x26c44b483d907aa 0x2ee42e98b8f07a2 0xf444d88bb9178e 0x26e445c88da8b77)))) (q (q (q (w 0xf542a885531013 0x202245cc52d07ae 0x22e46dc855d0ab6 0x267429683d707aa) (w 0x16343798daf1c4e 0x16ec4d680b1134a 0x25a41e889b1171e 0x26c42dd89ad1512)) (q (w 0x87431b40b187a2 0xf446a089b08b77 0xc5c08c89809013 0x17ec4d687170bae) (w 0x1be44dc89a50942 0x26c44b486e10dee 0x46639a80b107a2 0x253c4cc82851c65))) (q (q (w 0x1aac35786d909f2 0x25a471c81191012 0x2c41e889b100ce 0x4646da89b48233) (w 0x38e218bc3d11362 0x1adc71d806709f2 0x4644da83170d66 0x1be46d440678162)) (q (w 0xb240d18283134a 0x13244068b81058a 0x154c4dc88db070e 0x1bd4277855109e2) (w 0x389c236899d1b72 0xf5c1ea80670a5a 0x2c41e889b112d2 0x4662fe8b5c80cf))))) (q (q (q (q (w 0x24cc18bc30114cd 0x12541e889b100ce 0x83c14c40678162 0xf46128867a8163) (w 0x19e21c6c0670719 0xcbc15144ef9092 0x2f5c0288d449013 0x22e65c08d30901b)) (q (w 0x17bc1fe86fb1019 0xb2a406c5950bdf 0x175c5f988311702 0x20344d286f30346) (w 0xe344ce83011266 0x17ec58a8969050a 0x236e1c6899d0df6 0x1bec46d8d8b129d))) (q (q (w 0x2d7246dc38d133a 0x26b44b4c6010df6 0xe344ce48db91b6 0x20c053438d91b6) (w 0xd7454d449f893e 0x1c9c1ae8c2e91b7 0x2696245868c9303 0x1a1a4dcc5950b39)) (q (w 0xfe420d4b8f8cb2 0x2f1e0b383b69773 0xe344d880671b79 0x28ca1c6c0ed00cf) (w 0xe344ce806705da 0x2fce250841c9467 0x372a698c1b303c1 0x2ff44d8438d871a)))) (q (q (q (w 0x17ec0338a33071a 0x28cc1c689b09467 0x14b423e858a871b 0x25ae1f4896a9467) (w 0x2ff637e85fb177d 0xaea6a0c6fd177d 0xaea6c5c28f0dbe 0x36a636f818f019e)) (q (w 0x340a6d6c5570ebd 0xf5466b4d038ab6 0x63c6c54cd787b2 0x165467b4daf85ba) (w 0x3400b88189b6b 0x4326dcc9c50026 0x35c40c410d873e 0x34c40c4dbd819e))) (q (q (w 0x17d45df4dcb819a 0x8cc3324bbf8e12 0x63c14882b69c23 0x2a2e12d8a8a9c4f) (w 0xf4a718c70705b1 0xf4e20a841d08e6 0x1092719c6ff0b8d 0x173a71ac44309c2)) (q (w 0x2a7271cc64f0dfe 0x66271dc37f070a 0x1dc410b8e3f806a 0x1d1435d8e418b3e) (w 0x2222721c6251536 0xb22444c16902c2 0x3462722c6950d22 0x1dd268cc1fd1696))))))) (q (q (q (q (q (q (w 0x37d2723c0c1018e 0x4a6fac5150966 0x35ca724c489092a 0xc340fe4d73873a) (w 0x392e3a48745043a 0x34f64fc800d1a79 0x356e38084b31ab5 0x2c0638e833b1601)) (q (w 0x612726c3390e79 0x1ee400287a719a2 0x11ec3314e4f8f7a 0x1afc6234e51847e) (w 0xe541e48343187a 0xfd261ec70305ca 0x5cc404445d88ba 0x1354483480982de))) (q (q (w 0x39563ef83b49ca7 0x1b444044e57944a 0x396641e864a9013 0x2472551c2e11545) (w 0x136c4834e5b8bea 0x397e26b89069cbb 0x24840768e619216 0x18ec2dc4e6397fa)) (q (w 0xcd40ac8c929ccb 0x39a636589069ccf 0x39ae3b688630e19 0x39b606780d71021) (w 0x1a22737c159076d 0x6dc5f84e718942 0x39ce25380a497e3 0x39d648384db121d)))) (q (q (q (w 0xbc415f80eb1cd9 0x2a7c4904e7782da 0x1634237800c9cf3 0x146c28a80e11022) (w 0x2cb465e823d1c96 0x5b438085570e4e 0x37e4489416d922e 0x1c342e98df98bb2)) (q (w 0x2cfc512885b1cd2 0x23c4374816d1252 0x5c417c82f51242 0x1b7473188f902e6) (w 0x5b60758e7711fa 0x37e62e98df911e1 0x37e473dce6d1755 0x37e6731816d01d6))) (q (q (w 0x39f638085571979 0x2cfc6d1892906d2 0x39fe374817302e2 0x39fc740ca251b91) (w 0x23f43748e691bf2 0x39e473188f91cee 0x396a0b6c6dd02da 0x5d40b885b90c76)) (q (w 0x2cfc47e4df98ba6 0x20c45c08bcb06a2 0x1be449489131bf2 0x5c453e8adf0e2e) (w 0x2f2e37a86dd02e6 0x398c47c816d1216 0x24840b68e609bf3 0x369c1654df99bf2))))) (q (q (q (q (w 0x4c00b88109b4f 0x397c4904e5b801a 0x242c6fc82f91cd3 0x64c14c416d82da) (w 0x39de1a883ce9bf3 0xbe47318bcb11f1 0x242c36e8a9e9797 0x39d25e5c2f91796)) (q (w 0x5b65e5892102da 0x33d25e5c0e11021 0x39744904cf58b2a 0x1b6417c8a9e9cbb) (w 0x5cc0b88b1e953f 0x39e63e98754963f 0x1c42553c6d9154d 0x12a43f947118dee))) (q (q (w 0x39fe0ba81730d9e 0x3992741c2f91789 0x39a2732c17502e2 0x135c4904e699d06) (w 0x24a438e8b509d0b 0x5cc0b8852d0aae 0x398c47c816d124a 0x216a5a8ce691216)) (q (w 0x1b24374870d163e 0x3a0c490816d124a 0x39ea58fce6311f2 0xbd4734890b01d6) (w 0x248458f85d911e2 0x248258fc9131d06 0x242a73dce831cea 0x632743ce6901ce)))) (q (q (q (w 0x39b46a2881105ea 0x38435786c50d82 0x2c7c38284d301d6 0x39ec5a88e691216) (w 0x289442d870d0ba6 0x3a1c46783731b46 0x5b449286c90dd2 0x398c47c8e831242)) (q (w 0x39a44858b1f07fa 0x1b7c1a08e2682db 0x35c45e5418d85de 0x3a0c4908e6101d6) (w 0x5b60b688fd05e2 0x31145c38a2117fd 0x19544d24b1f9b1a 0x2d460c881e4934b))) (q (q (w 0x244a5e5c5db0e19 0x1bdc37c89291cca 0x36365a488fc97ff 0x157c37b8ae71aa5) (w 0x2d14467892906d2 0x37bc47e8ba51692 0x23d40b88e53121e 0x241c74285fb02da)) (q (w 0x202409988fc95cf 0x1f4455f816d11ea 0x135c490871d1252 0x241c57387d11cfe) (w 0x397c5fe89208267 0xf1a099c13311f2 0xa8c1b48241063a 0x1ecc3bf8da31982)))))) (q (q (q (q (q (w 0x23d40b781731702 0x1f445a44ae782da 0x1c6c39387f31252 0x23d40ba817302e2) (w 0xbb46bb4da382da 0x2e045738d8c9ca7 0x24a44788bff1062 0x2b7c53385d3123a)) (q (w 0x5c438987171512 0x1d22573c16d11ea 0xc744568bff8a3e 0x5cc15382a3018a) (w 0x5b447a86d302de 0x233c37b8be69b1b 0x2d145d2892906d2 0x36343e18a251692))) (q (q (w 0x2b9c17f88fd1b46 0x13544878e5311f2 0x23d436984a902e2 0x249474286d502da) (w 0xf22099c9070266 0x195c64048cf85f6 0x368e236858e95cf 0x2fc272fc37b076d)) (q (w 0x1b5c4904bf18e0e 0x2482730c1330dce 0x1bc448986e70bc6 0x1b8473087150266) (w 0xbb409986e71242 0x1b9c49086f511f2 0x17d438741338266 0x4cc48586fb1cc3)))) (q (q (q (w 0x21e439e4e638dae 0xfa44084e658e3a 0x20346cd80ef0832 0x175c02b891307fa) (w 0x94466081cd0ba6 0x242c0b781710382 0x1db4731891d0266 0x37044854cc18f92)) (q (w 0x330447886d70266 0x23c666088f10bfa 0x23f40998e0b1215 0x2492478c6d711e2) (w 0x2b1448548099012 0x1b544044cc18266 0x17ec66088fd0e1e 0x5b447a86fb11e2))) (q (q (w 0x1622404c1331216 0x1a407e48f18aae 0x245e48b8e5a91fb 0x33061f4806b0831) (w 0x330407080eb1021 0x2046099890b07fa 0x3b447c86e90595 0x4cc485817302e2)) (q (w 0x199a0b8c8091242 0x366e343868f08de 0x2a4a6e0c8091cb9 0x388c6c64e0b8a3e) (w 0xa9c0ba8907097a 0x2484366816f157e 0x5cc0b688f51012 0x1ba440489211cea))))) (q (q (q (q (w 0x3b40b888f90fa2 0x2484099890b0db6 0x18b43a541759012 0x241e253858c897b) (w 0x36820bac1751249 0x2496099890b0aae 0x163c2a7849b122d 0x4cc4858c0f0b12)) (q (w 0x22b419d8b249b1b 0x36842a789170a3a 0x24a438e8d8d09f6 0x5bc0b98925181e) (w 0x248436681331216 0x5d40b688f51012 0x1c320b7cdc1121e 0x204448941738baa))) (q (q (w 0x1ba438685d30baa 0x3b451288f910b6 0x1b34099890b02e2 0x5bc48e816d11ea) (w 0x1f6a099c8091242 0xf642c9416d87b2 0x54e0a98d6882df 0x29f20b8c4571c11)) (q (w 0x1be42e141758dee 0x164e36d8d2888af 0x38d22e1c6eb19ad 0x1b7c71347db8c16) (w 0x204617a8da89013 0x1f723b9c0bf0ee5 0x1bd44cf47dd8dde 0x225e0ac8896915b)))) (q (q (q (w 0x33fa47ac7271995 0x1b4458048f982ba 0x243e16d8a6a9217 0x20e2489c6e9155d) (w 0x59c5af48398c16 0x247637f8d22922f 0x2d6a490c1611aa1 0x1b5c72149258baa)) (q (w 0x29ae3668ca29253 0x2b42557c6e31949 0x1b8c45d4ad18dd2 0x2c061268b8a9177) (w 0x173a5adc6ff0ec5 0x20422e5c5cb0d6a 0x1b3448945cf8526 0x244e216891c9023))) (q (q (w 0x360248ec5f51251 0x1cc45249298da2 0x14142124b5f928a 0x147c46d4b8b89fa) (w 0x328e00b8d2a91b7 0x163a652c44f0e95 0x1c0c1d14ccb8946 0x79411682688747)) (q (w 0x9a60c7880903c2 0x3552598cb310b71 0x3844134cd78466 0x1c06d4cff81d6) (w 0xa34165400f801e 0x34a606b8d829a47 0x14d629d853513b9 0x14d4470853311dd)))))))) (q (q (q (q (q (q (q (w 0x1b8c374897e8a6b 0x1b9c374896e9a57 0x25ec37a89d89aa3 0x18545ec4d559aa2) (w 0x2c261428b0897b3 0x4c006801710d1 0x368c2c448a19142 0x360628f874c9ad3)) (q (w 0x360e24d851d0b15 0x363611182290cf5 0x368e244855b0b15 0x1cf26d4c39b17cd) (w 0x34fc1da4dc18666 0xdd437782851c13 0x295e52b870c9c47 0x1d62713c6e3143e))) (q (q (w 0xff45ef4bd397a6 0xe1c1624bdf8e0a 0x1c8c29e87529c6b 0x14f42a18a9c9c87) (w 0x1fa41da4e5b8266 0x39765b7824d10f2 0x242731c6fb14c1 0x4cc08240918266)) (q (w 0x20a60998828820b 0x24125f5c13317d5 0x4cc3e649058266 0x1dae099876a8f9b) (w 0x1dba3bac1330ee9 0x4cc002476f8266 0x1ef609987bc800b 0x1efa049c1330125)))) (q (q (q (w 0x4cc3dc47bf8266 0x1e2609987888f73 0x7a23c5c1330f15 0x4cc54e41e98266) (w 0xcfe099833e953b 0x391a71dc1331c75 0x4cc7274e478266 0x2e4634d8b908267)) (q (w 0x393e62d85e713e1 0x393e72785f9140d 0x39a606680d31365 0x2722736c0ed13b1) (w 0x5845b14e7589aa 0x14ec3ab86931722 0x39d47364e7b86f6 0x76c1208e4e9cdb))) (q (q (w 0x25ec5a4819b03c2 0x28940bf853b1cda 0x5841bd83b70fbe 0x393c68d8ac09c9f) (w 0xedc3ef853b00ea 0x346a727c16106f6 0x3b450c4e6d8a76 0x136c2b9896d1cff)) (q (w 0xedc3ef8e4f1cda 0xa8a727c16106f6 0x1d5c3498e4f0f8e 0x34541bd853b1722) (w 0x24da3e3c37b02c2 0x393e4a28d1589b6 0x270450c870719e9 0x2d144b684db0ae6))))) (q (q (q (q (w 0x136c2e985d9038e 0x179467a41c78e1a 0x3b468d897a99eb 0x393c0e38e7513b2) (w 0x1d5c34987590c72 0x1f7c512837b0a76 0x2afc15187e3159a 0x5843e383b70fc2)) (q (w 0x14ec3ab86931722 0x143de41c786f6 0x2ff4736897c8f8f 0x3a162fd8e629cdb) (w 0x522743c3171272 0x1e443c640a98152 0x3a1a3c8c0c90216 0x1dac0c0803f0992))) (q (q (w 0x1c9430686990f12 0x8ac05480230eae 0xdec3ac81610296 0x1c2c26e4e898a76) (w 0x1fdc242809489bb 0x132401f876f0f0e 0x160c744880f09ba 0x8ac23487910242)) (q (w 0x183434c81490296 0x58405488050046 0x1d6456c879d1cda 0x14ec50e87570e4a) (w 0x604743403f86f6 0x7a4115814a812b 0x18340a4810b0f26 0x1354062853b012a)))) (q (q (q (w 0x1d5c3928e6d007e 0x2a43ac8a1d15b2 0xdec29d81610f3a 0x1f7c3f3881f071a) (w 0x39ec1bd8161076e 0x2e440b08b61038e 0xdec29d87570d26 0x6cc2f385c8807f)) (q (w 0x33d44f840958b2a 0x2ff44b9410b93b2 0x1b8c377810b1b3a 0xfc37086ed0dd6) (w 0x14ec1bd87590c72 0x42e6898886807f 0xfe0b0837b007e 0x48610c820f0d11))) (q (q (w 0x71e0c280050f51 0x6ae3dc87ab0355 0x5c006801310ad 0x125c34241e993c6) (w 0x1dd421244dd8c56 0xb2c35185b88d33 0x1e465c08ad50f0f 0x191c1c28e791689)) (q (w 0x11346524793834e 0x1f9e5738b928f53 0x27d2407c6bf15c5 0x4fa571c6e30dca) (w 0x2e0a10fc21f043a 0x2d862e58ae782f2 0x1ed63da88130a25 0xa8c1528023038d)))))) (q (q (q (q (q (w 0x6560ca85a0838f 0x19ca5c1c2f11ae1 0x28fc320875308be 0x3296431884910b6) (w 0x344e0f581f506c1 0x1c140da84050b99 0x39b6113864a9b3b 0x2afc28880c5173d)) (q (w 0xb7c5d94b9f9452 0x2a1c5094e7b81ae 0x37da743c3730592 0x307a744c6d3065a) (w 0x9d44a04e8b8782 0x17946f04e8d93f2 0x10b430a84d71a1a 0x3a3e30b84370866))) (q (q (w 0x184c30a84a10d09 0x184c30c8c829d23 0x3a3e74789fc9907 0x1c1c04a4e8b9d16) (w 0x3a2e74589c4812b 0x171a749c5e10b91 0x185c30a85c900aa 0x3a5e0b687f69d2b)) (q (w 0x1d1a628c0d718a1 0x3a6630986190dba 0x1fea74dc4d71389 0x3a766c782b9016a) (w 0x33c1d580e30ff5 0x2b7c3898e9d0dfa 0x31440fd81f70db2 0x1fea74ec3c1077e)))) (q (q (q (w 0x3a6c68680e101d6 0x10b46288e9d13fa 0xefc1e084370866 0x3a7674d89d498a3) (w 0x3a041644e9f81d6 0x219a751c2851d43 0x1b947514ea5934e 0x3a9e4f685d50d9a)) (q (w 0x27e475380df12ed 0x2574745836904ea 0x3a9e74f87fb18a2 0x15c754c0af01f9) (w 0x2d143ea876d03a2 0x176406f89770346 0x3a7c3fd8ea71282 0xf041b482410dca))) (q (q (w 0x31444ae8e8b13da 0x2d143e781d09d3f 0x7644a087cf8346 0x1bcc2e9824100ae) (w 0x1f3e37987ce83b3 0x1fec0718d7d0755 0x7dc16081d91d52 0x3a2c4f6836903f6)) (q (w 0x27f438b8c5112ba 0x1fea0fdc3c11d3e 0x7ec4bb80df01d2 0xeae74d89fc83f7) (w 0x3b416b89d517de 0x3a844fe42d78782 0x27142e986d30bfa 0x1a407e803103c2))))) (q (q (q (q (w 0x7dc0df83c106d2 0x257414281fb000e 0xb5c4bb86f318a2 0x280274dce8b13da) (w 0x271464186d30d4e 0x3f405e80d3118a 0xb243e88abf03b2 0x16820ecc6f3050a)) (q (w 0x15c0bf80fd0066 0x27f42ec87cf039e 0x1f543b681d90e2e 0x3a6c4a081a30592) (w 0xb5c4bb82850de6 0xda4309824103f6 0x3a2c4f683bf0782 0x2d120eccc5112ba))) (q (q (w 0x176474641fb8346 0x1c7451742d78baa 0x1a9e566870c8783 0x1dc42cf85691c7d) (w 0x184c0f886d70bea 0x136c0f445698c2e 0x28be26d89c48f9f 0x2bf638e8afd0e19)) (q (w 0x1f3a628ce6b03a5 0x10cc21685f71d22 0xb644bb4e6b886e 0x2712745c19b0346) (w 0x15a62b489fd1cd6 0x3122735ca2f13f9 0x18545c98c498e02 0x1a8c74585b89d1b)))) (q (q (q (w 0x2b5438482a50506 0x216c68689770efe 0x1c3426b881110ce 0x3147468a050c76) (w 0xd5c1a888c512ba 0x175c21b8433085a 0x3a2e18e86cb0dca 0x2814624cc490ec1)) (q (w 0x186427d873d0e3a 0xc744e286cb0c2a 0x3122746ca010792 0x1d4a624c6150c32) (w 0x18ec38e867b1466 0x21247468c49140a 0x216c4318a29147e 0x3a2c5008bcb10ba))) (q (q (w 0x175c73589e30792 0x27f44e286cb0dca 0x1d4c23e8c089467 0x281431d871d0cf6) (w 0x216c51f85d71892 0x1b945e588631092 0x2714365894113f2 0x320c50087cf13fa)) (q (w 0x9044e28a330786 0x76421b8433085a 0x27f44a0856913f2 0x15a623e858c8787) (w 0x2f12519c61f1539 0xf0e1e18c0985fe 0x38d2624c6f70ec1 0x3b447389770346))))))) (q (q (q (q (q (q (w 0x68c0e84c8381ce 0x6f60de82d89cd7 0x3a72745c2fb0785 0x31244fe87610e02) (w 0x7660ec86190c2a 0x2f44088c4b12ed 0x2f944ae8bab138a 0x186436d8747063a)) (q (w 0x2804745861303ee 0x27f2624c3c305ae 0xf0c7458c4914ce 0x121c2c689e29893) (w 0x2f44536852d08fa 0x216c4318a3f1092 0x1bac386871d0c76 0x299c4fe86c905ae))) (q (q (w 0x27e474581d9140a 0x10cc13988a104ea 0x9041e1842d086e 0x1a9c42341d99892) (w 0x1c5c1738b6885af 0x7642f189ec8787 0x172474a83c2885b 0x1be430b8615085a)) (q (w 0x1d821e1c1d913da 0x17ac13f442d8dfe 0x2f9474c44338be6 0x167221bca0103ee) (w 0x7c4423c59f1c7e 0x1fca5b4c6170c26 0x1bfc5c94be58962 0x33c06b87fa9893)))) (q (q (q (w 0x27141e18e8e9897 0x9f20ecc1d913da 0x27546f085eb0be6 0x7dc30a81f109ae) (w 0x22ea1e1c1d90c2e 0xf0c4e24e3f82b2 0x75460f43c393fa 0x185c30a85f10b92)) (q (w 0x115a0eac3c30df2 0xf0c0ea827d0bd2 0x185c0fb861503e2 0x184c5a641d583b2) (w 0x2e4416343c38c2e 0x219c42d8b81147e 0x28142b5876888af 0xf0e36f83c28bd3))) (q (q (w 0xdcc1ba85e911cd 0x17a630a861906d2 0x17a471487011409 0x17a60ec898f0482) (w 0xed42f480ed12ed 0x17a60ec898f0482 0x231450086db1b01 0x186418e832d065e)) (q (w 0x17c60ec898f0c26 0x25441ff80e107b9 0x1c342ea89f9194e 0x17c42f487e3159a) (w 0x271426d89e300ea 0xf0c4ae86cd1d3a 0x7544f686e51236 0x18643808dac83ab))))) (q (q (q (q (w 0x1bdc53043c38c2a 0xc7c19587be8bd3 0x4f4015813a8be3 0x29e653c83b49237) (w 0x6a43228e470fb5 0x2a04152873b16aa 0x2afc5148b450eaa 0x1f7c3f08a25147e)) (q (w 0x1bac1ba8285076a 0x1916197871d0da6 0xadc15d80d506c9 0x1ac635882d88fb7) (w 0x1b5c2cf81d70e2d 0x185c30981d513fa 0x75e038841a83ab 0x2e040d183750589))) (q (q (w 0x1b245a6c70d10ce 0x75a6d6c6eb0bb2 0x12943424e8b87da 0x75413d827d1d1b) (w 0x184c0fb861503e2 0x17dc13e41d583b2 0x7640fb81f10382 0x17fc4a041d983aa)) (q (w 0x1ee20eac1d503b2 0x1ae415b41d98f4e 0x1a4c59741f18d52 0x7de22b870d0d2a) (w 0xb1215bc7cd039d 0x115e1ba88671702 0x2a723d3c7bf1081 0x94472a47cd8c7e)))) (q (q (q (w 0xbe45b44e8f944a 0x1c7439d4b698602 0x1c5c36b8b689d23 0x3a565c08a3a96d3) (w 0xdd41e08e9b910e 0x2da62fd8b689d3b 0xed274ec6eb1d39 0x3a7e37583c11506)) (q (w 0x20da753c31d0549 0xdbc68048378f12 0x1b741ae8d809d57 0x1dba30cc6130c32) (w 0x33d2756c7b90342 0x9441da4cf58e0a 0x1c7c27087389d5f 0x3ace0d182c49d63))) (q (q (w 0x3ad639083270e75 0x2f42101c2031539 0x295c50e4eb78e3a 0xed275cc6c90dc6) (w 0x3af61998ebb849a 0x187439c843d0ce5 0x218c424885d1452 0xde41b787bc9d7f)) (q (w 0x30066008c9e9d83 0x27521d5cb690755 0x3a62761c3ab01da 0x39c4738a13063a) (w 0x1b2c38688670fd2 0x25dc1d589d5138a 0x2da44fe86e31d86 0x263c5008619118a)))))) (q (q (q (q (q (w 0xccc72e4437886e 0x1dbc42087b90c96 0x182464181a10eea 0xa2c38e86c91352) (w 0x27f437182c9051a 0xdd4162822916d2 0x3ac07087fb0036 0x250417a88fc8453)) (q (w 0x38462587fb0452 0x119c4338b8101d6 0x25dc1ba87551abe 0x28fc38e898f1d86) (w 0x10dc364870d10b6 0x27545b489fd0dc6 0x2e0c3fd42298756 0xeac4ea80e101d6))) (q (q (w 0x147c6fd42298452 0xb241c388e6886f 0x2da44fe86e301ce 0x104420585a08c13) (w 0xeac30489d48817 0x2e047618977050a 0x2574366870d10ce 0x27f437189e30452)) (q (w 0x129c345422996d2 0x182607383a68823 0x28141d583c313a9 0x27e2114c9e30452) (w 0x184c30a85d51ce2 0x278c5b489fd03aa 0x27520eac2290ba6 0x185c30a83ab1bc2)))) (q (q (q (w 0x8a42e981d513da 0x8a61278a6a83ab 0x2f441d5c69d0b71 0x13fc54e43c38c76) (w 0x184e70287b889ff 0x2da44fe8a2f03a9 0x2d140e182a283ab 0x1fa45c0877f076a)) (q (w 0x23e42408a9c8387 0x18560b48e1c8903 0x74230bc0c70edd 0x18661fa803b0082) (w 0x1fee233845f0cf5 0xed21d1c55f0745 0x14746674125824a 0xd4c64b48418a2e))) (q (q (w 0x128420a48c59a12 0x189462a48e78bd6 0x35416f8ac691fb 0x25762f28e389283) (w 0x74a0dcc1b90b99 0x213a00ec01d0046 0x39da307c6110c1e 0xcac150497785e2)) (q (w 0x1c9466e498f8302 0x12842fb84148e4b 0x27161bf8d929353 0x169e14281810b4d) (w 0x178432785951c65 0x278e0ae83b293ab 0x27b645a835712cd 0x27e631285f70b41))))) (q (q (q (q (w 0xade195831f056d 0x27f64b8851f1169 0x28061b683770f71 0x1692502c55319a5) (w 0xeca517c6db0e86 0x1a8439c411f823e 0x2da617882b4958f 0xb62625c32b0769)) (q (w 0xa8262ac17b02f2 0x213a641c181066e 0x8541e24cdd850e 0x364e327842c9a13) (w 0x1bfc2ca864f1d25 0x1c0c1ca87629bc3 0x38160d185bc9bf7 0x167271cc2e51855))) (q (q (w 0x17842ce4e5d8d76 0xbc45f083c89ce3 0x18cc0cc4be183aa 0x3a66128867c9d27) (w 0x2882738c5951ce1 0x7540fe4a2183aa 0x2ace0ea8ab283fb 0x2dca52ac1d514a9)) (q (w 0x7545a54b7383aa 0x2e260ea8b889697 0x2e1a599c1d51665 0x7541a14b8783aa) (w 0x302e0ea8c0a8687 0x243a3e2c1d50f89 0x75455e490f83aa 0xe760ea839c957b)))) (q (q (q (w 0x320263cc1d518f1 0x75459b4c8183aa 0x31b60ea8c6c966f 0x325e4c1d51791) (w 0x754136400d83aa 0x2f360ea8bcc84db 0x4a55bc1d5156d 0x75400b401383aa)) (q (w 0x336e0ea8cda802f 0x34ca68ec1d51a39 0x75458f4d3383aa 0x31be0ea8c6e963f) (w 0x21c2612c1d51849 0x7545ac487183aa 0x341e0ea8d0696b3 0x30f2130c1d504c1))) (q (q (w 0x7547254c3d83aa 0x35ce0ea8d729c97 0x3922545c1d51515 0x75468c4e4983aa) (w 0x9a60ea82689a33 0x2d82651c1d51945 0x7545734b6183aa 0x7560ea87e695cf)) (q (w 0x2e1a3f3c20b030d 0xbc45f083cd0466 0xe5462381bc97c3 0x2162761c28f0e06) (w 0xdc43de4ec5801a 0x3b2671c88529d8f 0x3b2e006801710a5 0x5c4124ecd9c92)))))))))) (q (q (q (q (q (q (w 0x1224724800d1d9f 0x4c42a4ed1892a 0x105a769c00d002e 0xd34510407380e6) (w 0x3b5e1e683cf1dab 0x99c5c38a210791 0x2fca76bced704b6 0x3b1276cc0750c0a)) (q (w 0x3b22762c0170026 0x5ec005801102f2 0x5c40b4ec9802a 0x6345454edb801a) (w 0xe2c5454edd9cee 0x30a276fc3cf0792 0x3b7c1a28c811516 0x36ee1d28dba9853))) (q (q (w 0xda76fc3a503f9 0xcbc3a04ee180fe 0x3b9635082a29dc7 0x3b3a682c5e71a09) (w 0xed2767c00d0026 0x3b9e15181c70402 0x3ba618f832b0f79 0x1cf2775c3351161)) (q (w 0x1d46534ee59dca 0x5ec0bb82ba994f 0x3bbe059813a9ddb 0x5345a5825d013d) (w 0x27e03f8139027e 0x53606680d310ad 0x97612f826b03f9 0x612438cec910e1)))) (q (q (q (w 0x17fc20c41858f4a 0x1a3c1198b369d93 0x18ac24b84dd0e8e 0x4c00c44dd8dba) (w 0x139a778c00d002e 0x1d476444e78e3e 0x3b6e0098eda9d93 0x4c7654ef3980a)) (q (w 0x3bd61c581fc9d97 0x19ea77bc5091199 0x33c44934ef98c7e 0x2a2c0f24efb82ee) (w 0x3bf60c7818d0bfe 0x233c1e7826714a9 0xd145458c78919f 0x3bd2467c8cf06aa))) (q (q (w 0x34d476e4ef58722 0x190c3aa4eff8dba 0x154c2ae8ec49e03 0x1d5473683b49e07) (w 0x3c1667383b49cdb 0x1d62783c6430ce9 0x3545d54f0997d6 0x3c365dd85c89e17)) (q (w 0x1c422e0c5c11969 0xda65ac6d70bfa 0x105a787c5a102e2 0x266a788c49507ce) (w 0x39440aa4f1381ae 0x3c5e04281369e2b 0x3c4e26b8f131b5d 0x2a9e78986fd154d))))) (q (q (q (q (w 0x253463385c11165 0x32d446a8def12ca 0x258452d80e50c0e 0x17060e084d7154e) (w 0x2582553c18b0531 0x135c2e082eb05ba 0x37407189b285bb 0x170632985c885d7)) (q (w 0x432789c5171269 0x24d2086c1fd0f62 0x3c662ad85510a3a 0x163a78dcd7105d5) (w 0x15746594f1d894e 0x196632c868a9e3f 0x7f2790c63303f9 0x18145584f238532))) (q (q (w 0xb3a558c075194e 0x1f845128a29173a 0xdcc0ac83b90fbe 0x264c0cd8241066a) (w 0x17fc77e81e103ca 0x35544918511031e 0x3c2c4648075098a 0xee64bd8f1b11d6)) (q (w 0x30d413482990501 0x8b44d98b371562 0x2eac0f081e501ae 0x3b740c785cf0bfe) (w 0x279c03a83b9141a 0x135c49182dd09aa 0x202461a8f2284d3 0x7840f2822d166e)))) (q (q (q (w 0x63c03a85ff0533 0x9a43678a0d0773 0x214a134c4d71246 0x180c38b480981ba) (w 0x167c22786369563 0x2e2415a4edd8b46 0x1fa44264f1b81aa 0x1d5431c85c89e47)) (q (w 0x63c56582989e4b 0x9a653382688533 0xad4148818903f9 0x396a793cb890572) (w 0xf942dd4f298a1e 0x18745194f2b8b3e 0x145c28e80169467 0x306475488589e5b))) (q (q (w 0x151c23e8bd29e5f 0x78c46a841b0482 0x3cbc02880e300a6 0x32c46014f2f80ea) (w 0x21fc5148f2f1166 0x307c4ac8cad0782 0x25944a6871d06ea 0x32d4367895f1bde)) (q (w 0x1bd452d8ab10c0e 0x135c13489611296 0xda134c2dd0382 0x197c3b442dd810a) (w 0x2f9e3938be68cbf 0x9a265ac51f0b11 0x9a60e084d714d2 0x3cbe32d86ff1659)))))) (w 0x1682789c51d1e25 0x24d2798c62707ca 0x799c5510ab6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(7,98966516703367),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940892388331790341),(20,127557309087877),(31,4685909879624235917343),(38,113260906135695),(47,1044949476047986823),(51,1491011),(57,936857587298934929),(68,108313439240333),(72,47522051017481406482645614444041871364),(73,389300641935232441916208542080817074249745),(74,130857387352233),(79,42041297915283468489000854028855345285),(84,86441664369572614550757395),(86,15827675737901775355923),(88,1139538264241610925),(92,100067639189659),(104,9002857885867424587923),(130,3166850113202627131669033295454382120826470417),(133,1724914395572043808),(134,631406246227570903356657623197),(139,1032478869355459468289500438581),(140,16712122537),(143,792301272474824569175759085589),(144,8892402627796626940069),(145,708130115659372115452030607389),(146,96716463925149483609071637),(151,314473646016437487651898409001),(153,3456776136663042996694436503304038080326025220),(166,1008892638194090080),(169,14966702223),(178,106389051217826614903808017),(182,26643054691),(183,27381252195),(184,138554573168781),(185,13872496543863466238055),(186,140204713124024),(194,1747420847360221188),(195,1315079681447600132),(198,106115422920873),(202,1062977068563013765),(204,810742502202318980),(213,262460819745340580137078677510),(214,10847144912193109417990),(220,74357498236005667501957255),(221,819750800968704134),(222,609136019573626447386241253544),(223,1035927981531652230),(225,71946858883413538964472055771764768809),(227,51177630760659505729110241412768743430),(234,631425893670518123384773517474),(235,127557309087889),(236,1319612968828518444),(244,1008926177124515936),(248,1112492474403037348),(251,314473344338429959794820833318),(253,93696104915640006664953897),(254,102266259734690),(257,2150158270771006118243477641109550),(265,8154397711225463095432),(271,1067474069576982676),(274,93696104699460627078701094),(276,2454463747325593096465756769722385),(283,1144052860663316666),(285,860283745827127432),(302,1085469776657326242),(304,9334921797192467628177),(308,761165517469425716),(310,7121289990349184581777),(332,9335097437577800917128),(336,1387141674136010772),(341,136905774579798),(343,73753182904654541614424245),(346,846777897163456660),(347,27038962371691805898150786875138827040799370395652),(351,9334921797192333410452),(354,170428463505446),(358,6715317457704702353462),(363,1661894790872989800),(366,59243748473242993550229637),(373,136350113235064),(379,16712081601),(382,2040039),(389,130870721258093759498174490),(394,13245334237813953413158),(395,2039977),(396,77078245480486929828659406),(397,114362497957957),(404,14020088509750529450013),(415,307041168527758110209454997532),(417,869298643609600157),(433,9298023808193998979227),(454,67),(462,1148522920622260386),(464,9408978989464948195503),(465,1148557008301383839),(469,108203399286036679835312166),(476,1139511872942579874),(480,115457101809206640602046526),(481,7748766872050815147554488925798438),(488,111225344864159681416273961),(489,8818588628804915822788),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(505,1468220762757849127),(506,1468229558850871302),(515,1035945575865442438),(517,129755728085129),(520,8892402629996791070865),(530,15053020595190753755202),(532,923326993851793540),(534,1148555359906750654),(535,932334193106534532),(537,8597223167181031047312),(538,986377388634980484),(539,1139540463197888669),(540,119860593524899),(555,1697926882869567526),(558,1468229559052197894),(560,108203214755541699263078479),(576,3568263527607189246879915393821370851401130001),(591,8892253978219175354504),(604,117661905412242),(606,1139543211641372845),(613,123709957996637),(622,76473782548157217379885218),(627,126035128804232467466305562),(631,15680241429891399680048),(634,11363757332347545362452),(635,123709957054545),(639,20771337609745775615891122542405337132),(659,138553499295900),(661,15101313231),(663,122408425186410819356295234),(666,1144031963700273247),(671,122407650373614628820762655),(689,1139531116677685405),(692,15101313105),(713,139104395690171),(720,129757942939812),(723,3456788386828252150479121295447848218536230916),(733,1135039063399170237),(735,93091568047714663261249556),(736,74357830281905344559308966),(737,13208440776058102145091),(741,1071984270166769830),(743,12148088979),(756,140204713124072),(759,9187519004480523124904),(760,15089914069593136472110),(772,7932964747839406522542),(775,15237542093418975084594),(777,32038674249289998237212676),(778,11806353092076256960529),(779,119989023840511190087385094),(780,807226369962101599172454383657),(784,1639371844329504812),(785,1639378441399271468),(795,1135039063399170220),(802,2576175535806559587752570792615984),(805,13503521126143398363182),(806,13503584176538181550126),(812,8892393607403165581487),(815,77078245480477032680243375),(816,1144046262788341966),(817,1080995317645164718),(818,1144046262788145326),(819,1144045712428351662),(844,262470492037476332790507159556),(851,1896081971496255592),(854,1022418282630906004),(856,9076901570639759335590),(904,1148554810553598136),(907,16712007864),(908,136904767438888),(914,14093884494344268242975),(921,136904768413877),(933,139104060407996),(935,1148536116574019782),(940,1720444884026638398),(941,38387453479834795660148768),(946,140203706269886),(947,14093884498192089202719),(949,1751936540138848260),(950,3481897),(951,1787965337157812228),(952,1121526065158439108),(953,15237379929192672763923),(954,1842008532686258180),(955,77078097897519443577815218),(956,126035128903311657187844116),(957,1544804497485185079),(958,3514653),(959,3547445),(960,15237542063728671211558),(962,3318029),(963,886458764233279465124794916902),(964,1751958533056086060),(965,1769972931565568044),(967,3252501),(968,1072180899965941583060912234534),(969,38387896309799845997486127),(970,3318043),(972,139104663568468),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(979,1652879341253935148),(980,139101979844796),(981,3252519),(984,1148555905367113890),(985,3547433),(986,2150173130585465956269840052797468),(987,14499618272979467206722),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(994,77077913371529709148717215),(995,262463237744553761983627837444),(998,18777597050402363529304283675741339692),(999,8265123243004034752597),(1001,3137847),(1004,63639366456409609746189441264746160166),(1005,5111771392894694571468327621066916),(1006,14093884489946423025695),(1011,1315111018065862660),(1012,3547457),(1013,3318087),(1015,3318111),(1017,126035018231867610875183154),(1018,130568490055422470280331314),(1019,14610298737421724516418),(1020,544759511306613043529272934545),(1021,13577312602189103489072),(1023,115759001155155279460712518),(1024,3449173),(1025,3514709),(1026,3383639),(1027,3449175),(1028,819742552349507638),(1029,3514711),(1030,1121523315238158504),(1031,139104060407987),(1032,4464580473187998277652),(1035,756685010740740136),(1036,80273342496852),(1039,3514721),(1040,864771401797632064),(1042,1134987379439861884),(1043,1143994578694602878),(1044,172884213875445638383925584918761343156265),(1046,3449191),(1047,3481959),(1051,1643872141999194156),(1052,37480722203628425615786028),(1055,1080944183911415920),(1056,8302030241949530955840),(1058,2576175539736601708340871393149008),(1059,73753182904654541010337960),(1060,3481969),(1061,123709488234655),(1063,124826092412252981700476978),(1064,963850593599782998),(1065,819735405523927094),(1066,1035908187637710950),(1067,1008886589873487968),(1068,810728206269186100),(1071,3121529),(1072,1099010815800656077),(1076,657604719426961424),(1077,1139511872942645421),(1079,11363748355934951743508),(1080,9408978994412817670198),(1083,15790975927630359339028),(1085,14130714927699797540944),(1086,299617157098853693286259228704),(1090,1044962120297414791),(1092,711647912471830561),(1093,11474167581912007573536),(1098,1121499673456427156),(1099,26296534901074886576562205),(1104,981897982155816976),(1110,11437373174605322534943),(1116,1400689310483333182),(1117,314473344264642967556124311583),(1122,5172623588276476220651126824099997),(1127,9334921797191528104095),(1133,1139543211976859805),(1134,711649014467035166),(1139,1085494518890414276),(1144,140202833838295),(1146,1148557009576632508),(1148,1441187618040832017),(1149,132506655137927),(1150,139104395854000),(1152,1134992872366907445),(1154,419247152002633912475140212974033521770502),(1155,132506252460177),(1157,14020097521897922011165),(1159,1085473625350774946),(1161,9408924972109419520162),(1163,37783433390982034291671069),(1165,990895282651873413),(1166,9335174030110164943016),(1168,4685968444011913281567),(1170,945899833727092297571810943031),(1172,314474553264218049226603929629),(1178,1117012568181407864),(1184,139100503318685),(1192,132506251755653),(1198,1148550411634393254),(1204,16712081623),(1205,13221945506),(1211,139101174407344),(1216,1148557009375109277),(1217,37782068102212808392048669),(1223,11363487112520941248532),(1229,136351723847800),(1231,11437512786193771020319),(1233,8560329705973257527462),(1234,1148550411701575856),(1235,1950123513998663730),(1236,132506252263620),(1237,1724943532630138930),(1239,38388006990255492161773599),(1241,1116972980930379896),(1243,38388007003766291043885087),(1244,1099008067021627588),(1245,1085498367651094733),(1250,14093884494344268242999),(1258,140203907670214),(1265,96716463925156081685487633),(1270,9334903781686459678748),(1276,139104395755684),(1278,9335047896876683018268),(1280,14610298723676822274079),(1282,76775091584778102184861822),(1289,11806208974138932191261),(1290,8855473083358559150134),(1291,123153423196244),(1292,15034138745),(1293,123159664599125),(1294,14093884498194169839678),(1295,14093884498192558907423),(1296,1148524020670759074),(1297,886458764233252442975060287526),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,14056855885013754445856),(1302,1071984270166614182),(1303,9335070436322008604836),(1304,140203706269907),(1305,2535581007852476998544656895000622),(1306,1396183512369315895),(1307,115463853326544816277274679),(1308,8302039248048467902494),(1309,1396180759832092725),(1310,1148557009576886492),(1311,3383679),(1312,14056991010045139886135),(1313,314474553264204533479919493149),(1314,314474553190408551085539557407),(1315,8859058206),(1316,101712879157288),(1317,1148557009912430812),(1318,1067452076055724084),(1319,130300450308180),(1320,16712007861),(1321,1139547611097432248),(1322,869299742987010207),(1323,1724945185656176744),(1324,1148557009576755388),(1325,810716110701101096),(1326,19275672069133640936976286897315938316),(1327,1396180759362314278),(1328,139104933036264),(1329,1148545463831830663),(1330,12950091770787864870978),(1331,16711614633),(1332,101712879058984),(1333,299617156655956188533887336477),(1334,111225640025578959729721392),(1335,2548021),(1336,36572293687334791633207316),(1337,3416405),(1338,9335151512112833773764),(1339,9076843046387410722982),(1340,1391648023146627120),(1341,14130642861308592652320),(1342,139104933036216),(1343,1148557009576886460),(1344,14093884496543291547703),(1345,3137857),(1346,1085495068646228104),(1347,2629943),(1348,16712081592),(1349,869296994543542434),(1350,869299742986715220),(1351,1085473625686319273),(1352,9150566960191495086200),(1353,16175079644),(1354,11363739315200122454036),(1355,1139548159779184797),(1356,3023207),(1357,139104395952316),(1358,262470492037476332793191841836),(1359,16711868597),(1360,139104663568436),(1361,16711606453),(1362,14020097521899197530204),(1363,1139538264241578153),(1364,968383332164452484),(1365,1139548159443738805),(1366,1148524020201029791),(1367,314473344264642967556929617951),(1368,136905372401833),(1369,123709018398917),(1370,139654620700759),(1371,76473561092628549555568802),(1372,81919253839900),(1373,127557107761288),(1374,105015844151461),(1375,3416373),(1376,101716167950390),(1377,1139543210634739869),(1378,16711868609),(1379,14020088509751603462195),(1380,38388006850631808615448607),(1381,1044936279962443912),(1382,3449209),(1383,3088705),(1384,299616552193046385068060434461),(1385,2454463750954141672437497559515153),(1386,3383655),(1387,1144051206965936168),(1388,14093884494344469831742),(1389,1139543212849692880),(1390,9335052421375286984858),(1391,140204444647608),(1392,140202833739935),(1393,139653412757623),(1394,9224371956933029240979),(1395,1040433780048076967),(1396,4464391319254735290388),(1397,1148553159809392795),(1398,14429487134),(1399,8859074590),(1400,139646836129846),(1401,8892199939422498898056),(1402,1139516820946288797),(1403,340323744132384214519458238325644525191302),(1404,309520675531348156986790510623),(1405,3121461),(1406,314474553374993101358482817084),(1407,11400650854583918886972),(1408,37783212016539602115731488),(1409,594528482898747425),(1410,16712106215),(1411,2576175539735826751410799137669158),(1412,38388006895667805359087654),(1413,9003056067342652514500),(1414,1099005867595538637),(1415,136901613486132),(1416,136901613240372),(1417,11400659830442998251558),(1418,136905708339384),(1419,314474552304843223513463832608),(1420,3121473),(1421,314474553190408538990710325280),(1422,101165606961285),(1423,9408924951217289207970),(1424,11437553347727475490847),(1425,74357940935341590908985522),(1426,309521886338902304169849667620),(1427,11363716812595618291732),(1428,13540387581146570522690),(1429,2271904730338006202848682145497134),(1430,1148557009711120606),(1431,38387896201690914952200230),(1432,7261870196599025378302320429162534),(1433,76171329727821077353693380),(1434,623994324093810174514053849224),(1435,1139514621721690274),(1436,14130768977492932526140),(1437,11363716799950899028004),(1438,15385147574505182167100),(1439,11437553318590417354790),(1440,9335151507164628623556),(1441,76473634987712128386293907),(1442,11437512784544503603238),(1443,9002880403865561612461),(1444,11437553318590417379366),(1445,1139514621251829917),(1446,2576165636820860997555478229082153),(1447,1099005867595431973),(1448,8560118009301033877637),(1449,76473634987712128990462130),(1450,14020097521899197399100),(1451,38388006895662307465281567),(1452,8892199939423438389405),(1453,1148555359436914878),(1454,16712122600),(1455,1116968032187777040),(1456,71939646596761015184359593),(1457,287221736446443471758726266900),(1458,1085498367650955437),(1459,1396163717401862197),(1460,869298094323564692),(1461,11437373174605322436639),(1462,309521886338974364513270726688),(1463,114852565098911132782436397),(1464,123709823778911),(1465,7121271971551219277981),(1466,129757942939685),(1467,127556503052325),(1468,869298094524981415),(1469,74357940935341591244529842),(1470,277331515939624790701357154348),(1471,9002857885867559002276),(1472,3547447),(1473,12953493637),(1474,7748358370276404975144018973212782),(1475,869298644079460514),(1476,851279847053607069),(1477,123314344747336099095494722),(1478,76473634987712128721838227),(1479,8892393620597305114799),(1480,1720444882952634419),(1481,1148557009711120574),(1482,8855148793948214386743),(1483,314474553190408551085203972127),(1484,15385147574505182167132),(1485,292173496603584993958035767328),(1486,14020088509750529458227),(1487,126035128903307808897146909),(1488,936828446616682629),(1489,8117553784115361456276),(1490,93696104744499372399837215),(1491,114852565098911132782338093),(1492,936835043887792261),(1493,12349415572),(1494,16711491732),(1495,11806208974137992675345),(1496,136905708339381),(1497,828761849185075333),(1498,35062058781549237465686036),(1499,2398355982998929981472),(1500,1044962121103302792),(1501,1144046262788087982),(1502,1013430876867526815),(1503,136905372655799),(1504,14093884498192089227295),(1505,1085498367650930864),(1506,2039992),(1507,11806353092076257116189),(1508,7121298997548305105041),(1509,13872496543863466237993),(1510,9408708775686396199057),(1511,11363716799950899027988),(1512,14093884496544566927454),(1513,314470926191642825358326612016),(1514,3137895),(1515,136904701427878),(1516,9408915964908889538722),(1517,72544367589844177684594832),(1518,136903627571381),(1519,127008694296791),(1520,77077839413399036888367252),(1521,9408965501208202059959),(1522,1032478869355459468289835941907),(1523,9408979023552627327135),(1524,136902151168181),(1525,314470321470415540720478142508),(1526,2393604140929220610521119093997616),(1527,16712122552),(1528,1071984270166646959),(1529,1085495068646211720),(1530,1098979476296319109),(1531,14093884498192089145375),(1532,12618104422856248574003),(1533,2576175538829575279709225532833823),(1534,2039991),(1535,9335178535359395365021),(1536,63477898215840277688793395428265082942),(1537,114852565098911130903347229),(1538,16980385997),(1539,1139547607875911861),(1540,2040001),(1541,8892199941622528753823),(1542,11437553347728146620469),(1543,132506252402895),(1544,123709018448029),(1545,123709958086813),(1546,123709756727453),(1547,136904834941012),(1548,12349317253),(1549,287228385649131817761157406740),(1550,9372081014208897974367),(1551,16711999672),(1552,1108007568553951367),(1553,869299194036609191),(1554,9335137974922451017890),(1555,8523251547150365376687),(1556,9334921797192467685538),(1557,9408708773487305965734),(1558,16912425077),(1559,139105000104124),(1560,1080990362929848404),(1561,9076843046387410083975),(1562,1022420481855627428),(1563,123709958095053),(1564,8781690634858913120422),(1565,1076466426565820591),(1566,1148524020133806237),(1567,8892393607402226122927),(1568,1085494518219325606),(1569,106115220627517),(1570,1085473625417883821),(1571,9076667380160534036655),(1572,1148557009174192318),(1573,11806208975238309740589),(1574,1130537662727880868),(1575,9372026932528314458153),(1576,299617157098853683939135225864),(1577,14093884496542821785631),(1578,1107989974287311011),(1579,9298023808193663434908),(1580,9076874545743393079471),(1581,2576145825245948775514051426254880),(1582,1044962121102721159),(1583,117659959279749),(1584,111225861386506744800010288),(1585,9408965512753543241791),(1586,1080943079768596521),(1587,38388006850642804872568861),(1588,14130498728526183006240),(1589,96718751334932020552007711),(1590,77078355904215403845820578),(1591,9408924972108614082722),(1592,9298239956233342033961),(1593,8855473062466562695209),(1594,1080943081043664937),(1595,1085494518890414216),(1596,7121271971551890391199),(1597,1148557009912316094),(1598,77078282265861195648344226),(1599,15101296735),(1600,1139516821281816738),(1601,11363433064927097757716),(1602,1135011022027219100),(1603,11437553330685045284895),(1604,1108016365787996358),(1605,1080969466973855761),(1606,15100272733),(1607,14093884498194169970750),(1608,16711868600),(1609,299617157098853693286393544736),(1610,9297978754048064987190),(1611,77078097884006443725979810),(1612,9298194926832661831741),(1613,123709957988497),(1614,111225344855152483302244369),(1615,14093884496544566927422),(1616,14093884496545103724606),(1617,981897982156251301),(1618,933445177517486532621052477519),(1619,132506252263593),(1620,9408924974859943280809),(1621,631425893670432554441829171358),(1622,8855473082259450224692),(1623,1144014365272825887),(1624,810733703222796349),(1625,1085491220154384591),(1626,139103322226845),(1627,77077913371512117231165602),(1628,1148524020201029807),(1629,9002857885867424759941),(1630,1148557009710989502),(1631,11806425149670160670752),(1632,15570878597),(1633,1396180759832092691),(1634,1148557008100319422),(1635,77078171589914098054824056),(1636,13577880060690558484528),(1637,15101296785),(1638,140202162667727),(1639,981897982156210240),(1640,11437512780695877263367),(1641,1144034165945630846),(1642,936845490053587077),(1643,1144046262788169905),(1644,932341889620869256),(1645,8043699247228908609669),(1646,1022575349041176426090307477557),(1647,1589840493758890039),(1648,1711506404651393084),(1649,14020088509750529458235),(1650,9408965508355497582782),(1651,14093884496544902029359),(1652,9408979023553500004542),(1653,14020088509750529499195),(1654,11437841578103627202598),(1655,9408924972660920287408),(1656,1139516820879220900),(1657,1148550411634589886),(1658,15973802199),(1659,1148550411634622679),(1660,114852565098911132446761005),(1661,108312969494662),(1662,134702322122836),(1663,139652406214782),(1664,14093884494345342009403),(1665,9408979023553701355727),(1666,1099005315826131108),(1667,8043748802220791185540),(1668,8744625990132632584365),(1669,15053047628335000698926),(1670,981902380337037398),(1671,9408947493957323702462),(1672,1117025212765765648),(1673,864795044384989340),(1674,92367097700392),(1675,9335169515514481582200),(1676,626471413061253001856599474333),(1677,1860056471401144375),(1678,77078097884006443927306402),(1679,15237582629114894598206),(1680,9335183041156771053688),(1681,1396180759362191379),(1682,1117025213370474616),(1683,314474553190408538990576066592),(1684,101167217647749),(1685,139650191532151),(1686,14093884496544365264951),(1687,1004420922860011550),(1688,70126220762173494038659208),(1689,1085473625552068770),(1690,1098981675520925859),(1691,9261364504478491115668),(1692,9297978721614351212598),(1693,108202698242201285109932073),(1694,1080983771162443888),(1695,1445720355733168178),(1696,16712007863),(1697,31132238211059700178690080),(1698,609136625549358428175966994566),(1699,1080995317645164735),(1700,2398324453952576552991),(1701,1144052860663341242),(1702,14093884498194169970782),(1703,8892267488468435869836),(1704,117659958976631),(1705,140204444647656),(1706,136353804632183),(1707,11437445232199360462895),(1708,11437512807084491948039),(1709,140202431144134),(1710,114852565098911132446892085),(1711,14093884498192558989367),(1712,15101190303),(1713,1013430876397756575),(1714,77078245493997728710770894),(1715,12349243537),(1716,15101296847),(1717,1035950524204638342),(1718,64684246774960295939055762),(1719,101167217574021),(1720,12349513861),(1721,9408979019151762096290),(1722,828754701083639848),(1723,139104932528311),(1724,1085495067304034468),(1725,1085495067505434800),(1726,17114800312),(1727,14130777986341454708796),(1728,76473782561670216627486877),(1729,1085491220154261661),(1730,101165607035013),(1731,950348591616041092),(1732,14093884491596093440062),(1733,828762948898160788),(1734,13577312602188096593959),(1735,12349243527),(1736,135805256892580),(1737,1148555360108077246),(1738,9003096603038974386349),(1739,1099008067021627556),(1740,14093884498192559169598),(1741,76775681939149551442460846),(1742,8560329705974398263431),(1743,1085497268139466928),(1744,16175079646),(1745,140202833838287),(1746,846776247694688404),(1747,1697921934396112934),(1748,9408965512753745240223),(1749,132506252460252),(1750,38388007003775087808012329),(1751,100617462030484),(1752,15101288603),(1753,11806353092075787255839),(1754,140203907670231),(1755,140204444647665),(1756,119860593524820),(1757,1148550411030225055),(1758,99515802632276),(1759,2474746160557239841457292339200020),(1760,114852565098911131373150253),(1761,17114833145),(1762,990895282651799685),(1763,123709958094993),(1764,1855549574849921128),(1765,86321663098964),(1766,1071984270166909094),(1767,9076870068535266394319),(1768,1148545463832297679),(1769,103366241099924),(1770,1148555360108077278),(1771,8892402629995650343087),(1772,544759511306613043529272934533),(1773,136905574121687),(1774,123709958095055),(1775,123709823836367),(1776,140203907670182),(1777,139105000104156),(1778,140204713058524),(1779,1148548761964372158),(1780,1148550411231813822),(1781,140202833797328),(1782,16175079557),(1783,16712007873),(1784,9335151512112833773732),(1785,114362497958021),(1786,1139534415481462938),(1787,93091568137790504300855325),(1788,1139538264241643693),(1789,1148555358832697527),(1790,74357461319984127709347974),(1791,1148548761964232863),(1792,1044962121572974728),(1793,140204712665261),(1794,886400735498763035595321565225),(1795,139103322087612),(1796,35665710034617308832743472),(1797,139104395993245),(1798,139104932782273),(1799,1950106471568433205),(1800,1144046262788145329),(1801,102766848650588350994481172),(1802,1148544913002610895),(1803,114362497933417),(1804,35665710034617308832743456),(1805,2040054),(1806,11806208975237504303121),(1807,2089209),(1808,9076843046387410583687),(1809,4685765761687045447728),(1810,1139516820744847508),(1811,314474553374984087561486917663),(1812,11806488200064943972400),(1813,76473782476094126723580058),(1814,9408852908469007302810),(1815,140201759989950),(1816,8523251547150365376678),(1817,9408911461862038323398),(1818,1396185707164516383),(1819,13960265861),(1820,1148524020133937318),(1821,2576128490155799620174094440783916),(1822,114362498449541),(1823,314473344264642967556124303389),(1824,616567892747024031441378246824),(1825,14093884494345342246999),(1826,170432154550327),(1827,15089819494550180372486),(1828,123709689569415),(1829,76473782561661418252648610),(1830,114852565098911131373051949),(1831,136350716928040),(1832,131957436235919),(1833,16980582583),(1834,1855518784765788208),(1835,1400655222401368112),(1836,14462751817976295047214),(1837,2576128491667288936085707345477676),(1838,1130537662728175812),(1839,11806488200064943783967),(1840,136905708437745),(1841,139104932921559),(1842,15938558905564990767164),(1843,2535600817613557656686692804059165),(1844,1116979029250982008),(1845,89464348038150891925479432),(1846,4259940559476217273453168278638742062718500924),(1847,11806208975238779363357),(1848,1099010816069132484),(1849,8892344050210917433480),(1850,136347495702615),(1851,1139516820946329776),(1852,11474446838078146199614),(1853,100617462104197),(1854,1148557008301646014),(1855,15033884793),(1856,1400686012485501032),(1857,2039989),(1858,16980582615),(1859,35665710025607360463233053),(1860,11363577191111095369757),(1861,127557308653639),(1862,1085498367919587473),(1863,11474383756343523115049),(1864,14020097521899197530172),(1865,9335119953376042066052),(1866,1950123513998663733),(1867,32040297801484556246286402),(1868,111225344855152482161532969),(1869,1724943532630138933),(1870,38388006967746290789048373),(1871,314474553079777614144354091056),(1872,36574359997418663529865266),(1873,36574359997418663529865269),(1874,1697921934865915954),(1875,11364045593509888409620),(1876,12349235336),(1877,14093884494345342033979),(1878,17613609726801645310645872814238875652),(1879,11806425149670295044137),(1880,14020088509751603486811),(1881,1396172513494884393),(1882,14020088509751603191861),(1883,14093884498193834369118),(1884,4686036011203080994878),(1885,11806425149670295044141),(1886,11806479219254303899693),(1887,933444573054567718107344601165),(1888,14905541226988472623148),(1889,77077507372002411715928232),(1890,981897982156111924),(1891,122105418783589787358388268),(1892,13289160873),(1893,981897982156128310),(1894,68010121075104613951520822),(1895,1135026966690889852),(1896,1135030815786934396),(1897,1035947774888738918),(1898,9408708777335999340706),(1899,9408708773487171674274),(1900,132506252247209),(1901,981897982156013608),(1902,76171329727821077353431204),(1903,9408699767386824523935),(1904,59243416400319521383055493),(1905,114852565071885135562416181),(1906,940927521757207821935511511076),(1907,3568538478916091037698768639644746277009375238),(1908,14905446628856040955950),(1909,6198808639032118452264),(1910,1098979476296196244),(1911,990895282651824275),(1912,981897982155915292),(1913,9335065931073784709160),(1914,869299743725289634),(1915,9371648620262064889941),(1916,111225344837137533896097839),(1917,869295345544487036),(1918,7121271974300468134024),(1919,9334921799391558148265),(1920,115457101795695841719599151),(1921,8302039248048468779060),(1922,7748672788607977055102741177139247),(1923,111225861386506744799559727),(1924,63473212919793457863606151971569352748),(1925,101167217844381),(1926,5152341178370962201361576002699430),(1927,623994323909180582197724250245),(1928,1013422629388877957),(1929,9150598491985956544632),(1930,72544367756494956485927066),(1931,6936754980772325261445),(1932,77078171598925696362324088),(1933,6789217066326187851933),(1934,132506252443793),(1935,1085491220020060319),(1936,1139541010336301218),(1937,3023169),(1938,63475626845966233275256259222273179710),(1939,604170356437472921030434726036),(1940,172884213733441533455185132102504478523436),(1941,623995533130310265680986349732),(1942,1013431426018943123),(1943,1148557008704356559),(1944,132506722082980),(1945,9408956494009484279928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613037,get4 s2613037 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613037 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b1279acadf1415 0x3c1279bc5150a36 0x130439e4f0586f2 0x9247834f39854a) (w 0x107423584069e0f 0xfa42d04f3b8832 0x24d279ec5ff0322 0x1dfc7734f3f892a)) (q (w 0x5bc3fa4f418fd2 0x34c479d47f59c8e 0x266c074819107d2 0x34c603a85ff05d2) (w 0x23ba404c0e31011 0x8b40df4e479836 0x3d160f281e11e87 0x2a727a3c475082d))) (q (q (w 0x18827a4c50f0a02 0x2acc76c4621906e 0x3c5241bc4a1194e 0x126c2c74ed98dfe) (w 0x3d3624b868e9e97 0x1cb46d88ed91b51 0x16342238e2f126a 0xe6c2af87650b12)) (q (w 0x3d3e2a889349db3 0x3a22558c3011561 0xa144564f51957e 0x1bc437a89729ea7) (w 0x3d5e1a183ce9eab 0x1a661f883ef0d31 0x19ea7a8cf510fa1 0x2f645164f59890e)))) (q (q (q (w 0x22925ecce31052a 0x3d6e120825519aa 0x126404f851919b5 0x90412a8f5b114a) (w 0x9541dd409f9246 0x17fc5314cdb82d2 0x3d6e04d80a494c7 0x125418e8ba30019)) (q (w 0x27c2c38e230912 0x31446482eb0a3e 0x24d204fc075017a 0x24d25d1c5150a36) (w 0x30142c48d610a2a 0xdac1b887c69ebb 0x3d8660289e69ebf 0x24d27b1cc471901))) (q (q (w 0x32727b2cd610aa6 0xdac7634f6784aa 0x3d767ae89e69d8f 0x316a7b4c37b1b11) (w 0x3d847b24c5b84aa 0x2ada7aec9e71eba 0x3dae57a835704b6 0x1d12091c1290245)) (q (w 0x1b6c31883e51cba 0x37407188209cbb 0x3dbe72989729edb 0x3dc628a851b1d95) (w 0x169a7b9c0c51199 0x8bc55b45a78306 0x3dde58289729eeb 0x1d8c7bcce031441))))) (q (q (q (q (w 0x3df61ab8a589ef7 0x1c9c3b084771979 0xf244358a549eff 0x35c47b64e779cee) (w 0x3e0625188909edb 0x16346b085151d99 0x145476d4ecd8b12 0x3e162a98eca9f07)) (q (w 0xb6616c8b790379 0x38aa5bccc831209 0x45a6d8c5531b62 0x19442e541178da6) (w 0x18947208c2e9c57 0xc0417c85d71322 0x174c36a870b1492 0x1be44c586b50d66))) (q (q (w 0x3e1e328868c9c83 0xf241e780b11de9 0x3bd461d8bf08163 0x165405883551902) (w 0x167474985a28163 0x147c7b54c3b8db6 0x3dae03189b29d27 0x3e261f481970b45)) (q (w 0xf94651848b0d1d 0x167c2ce87291a66 0x3e362c98d329f17 0x38c26f8c6db1be1) (w 0x2a2c0f14e31852a 0x1aec7c54f8f9596 0x189436d8c2f0b26 0x320432e8c489f17)))) (q (q (q (w 0x1d45654c499ef2 0x257c2ed892c9597 0x2a2c57381dc9f23 0x16540c6818f154e) (w 0x3e5617d8aca9f27 0x3e5e49e85db13dd 0x3e661f481911a09 0xbec03a8ae71f1d)) (q (w 0x2b5451f83c29f37 0x66c0bf8a709f3b 0x1ec0824f9f818a 0x17dc7c54105825a) (w 0x3e8602b84169f17 0x320247ec4a111f9 0x38aa7d1c6870ca6 0xf945a04e2b87f2))) (q (q (w 0x3e1e2458f869683 0x3daa316c62d03f9 0x45427c4f6b80d6 0x373a7d2c6af0d56) (w 0x8b43434dcf8ca2 0xd7c32b8d729f4f 0x8e47d34d739696 0x3ea65418b909f4f)) (q (w 0x30bc42382170b3d 0x189436d86b30d6a 0x340c5d14fab8bea 0x167a7d6cde50e06) (w 0x9ea7d7c847041e 0x199c1088477120e 0x3ebc35d8595185e 0x128434282331f5a)))))) (q (q (q (q (q (w 0x189436d89e711fa 0x306c475427b8bee 0x1ca428c874c9f5b 0x3e0e6028f828e9b) (w 0x1d5c3a9836f17d5 0xe7e1cf8ede9f63 0x1c4a6cbc5e11b2d 0x25e476fc6fd05da)) (q (w 0x3ed63318b929f67 0x30146b485531db5 0x358a7dbc51f196a 0x30645784d638912) (w 0x3c863958f2095e3 0x3ee631885210e89 0x1acc37e89fd0e91 0x3b3446b49fd8daa))) (q (q (w 0x32bc46b4ecd92e2 0x3b2c23e855317a6 0x3ee42c48d690b1e 0x22d42eb863b0a3e) (w 0x1d4436a89711eee 0x1f4c6c44bd384a2 0x30147664fbb83f6 0x10fc41c4ecd92e2)) (q (w 0x1d24790874a9f7b 0x3dfc7da4f219696 0x3efe18683609f6b 0x3dbc7e0c2851d11) (w 0xdd453c4fc39186 0x230c7b78fc3065a 0x3f161248ee89f87 0x3c0a790c51f1e41)))) (q (q (q (w 0x3c0e2c7858d0a36 0x11f47028a9907a1 0x3f1e7298f031296 0x1f327e4c65d17e1) (w 0x20c22c47cd8c7a 0x18c41f285210932 0x3d3e7a785889f97 0x2324452851f1995)) (q (w 0x3f364f3815902ba 0xada7e7c1810545 0x35a4690429f853e 0x279c28f8f610e92) (w 0x34867d48b62856f 0x3ea64b08e2312f5 0x12e2279c4f30235 0x2e4415240bb8176))) (q (q (w 0x1f7c3f08a3f157e 0x29e415244b9876a 0x23d253cc28506ea 0x1bec53e4fd18daa) (w 0x39ee1478e7a9fa7 0x3cc2404c0e51011 0x17ac7154f318bee 0x390e3768e429c57)) (q (w 0x3532691c6f51a45 0x1b245524fd58dc6 0x330e37a8cc2954b 0x2ffa785c2f51e15) (w 0x1bbc6064bff8daa 0x3e2636f8f88981b 0x373a7ebc6cd179d 0x1b6c7dc4dcf8bd6))))) (q (q (q (q (w 0x39363688e4c9f73 0x31825e5c6c91795 0x17647354fd98baa 0xf0637583c09cd7) (w 0x38120fdc6f303f5 0x1b445d34e058de6 0x3f6e14680ac974f 0x43277ec2ef1df9)) (q (w 0xbbc76b410d9712 0x3bfe1778efe9daf 0x3572438c2c110e1 0x1b447714d5d8da2) (w 0xee617a83b89dc7 0x30a2776ceed1e4d 0x17cc7cd4c2985c6 0x3c8636d8f209e4f))) (q (q (w 0x1e4a5cfc6d1173d 0xb6c76147938dde 0x28ce3058a329d87 0x3e4a1eac3d50d31) (w 0x1bac7ce46998bce 0x1f3630687cc9f27 0xf0a713c6cd1c4d 0xe6c46243c38dd6)) (q (w 0x3a4e17d8e92918b 0x24a7cdc6ef1f75 0x1bac7d8409382ae 0x3ec637982ca9f3b) (w 0x4ca14fc01d053d 0x175c7e341338dea 0x3f1e2588fda9f77 0x21c277fc3511dfd)))) (q (q (q (w 0xcec5cf487185ca 0x233e17d88ce973f 0x2c1234cc2ef0d31 0x18c45024fdb8daa) (w 0x28163a28d690b12 0x36827eec82f1c09 0x1f646c44fdf8a5a 0x1cac31647d98c76)) (q (w 0x18b65a587490e96 0x340e6818f711bc9 0x391a7b8cdc313d5 0x147c5ff8a05063a) (w 0x391e729897f0daa 0x3584602851519a5 0x233444b88ef140a 0x3eac50582511c8e))) (q (q (w 0x25244b2897f0da6 0x1b543878d530d66 0x13547b885fb1ca6 0x1bf417687149c8f) (w 0x3f862a38f689ee3 0x3f8e2e383ed0991 0x36443a483e31c25 0x5fc36a870f0d66)) (q (w 0x29cc15282a7063a 0x7ec3e88e13957e 0xa147ed89df1fcb 0x2ff42fd897106ea) (w 0x12a449d89570da6 0x35847794fe789aa 0x30147c28ecc9de7 0x1f4c7f04ecd9ac2))))))) (q (q (q (q (q (q (w 0xc745ff4f8596ce 0x27bc1288fc314f2 0x1b5449e8f771f56 0x3dde36986b31ca6) (w 0x27f2537ca6f03f5 0x3b324fec31d065a 0x151c25c4ecd8282 0x27f476688d7195e)) (q (w 0x1d4436a8fb304a2 0xa147f249fd9ca6 0x12a47d589fd06ea 0x3f6c3878f770da6) (w 0x2ffc45849fd8daa 0x3bca766c31d065a 0x3b3460d88d31b62 0x135436989fd125e))) (q (q (w 0x1c3c35b86b31ca6 0x27f636a8e471fce 0x151c2638fbb11a9 0x32b44af85d70fb2) (w 0x25641ba81a31f56 0x1c3c4fe892d1296 0x3f6c36a8e530dda 0x3f724fece471fce)) (q (w 0x17ec4fe4db1898e 0x391e604898893fb 0x3b366a98def132d 0x3bce36a89fd0bf6) (w 0x3dde0d187d10595 0x30244b34e139c26 0x1b4c1428e129f67 0x37bc38c898b129a)))) (q (q (q (w 0x394c7d986ed0952 0x3a9e55f8ea69c27 0x3bcc7ed85fb1c25 0x1f7c1d949fd93fa) (w 0x3bce2a38d1a9c27 0x131c3ef8ad51c09 0x27f674189fc9f77 0x27f27c2c3751f09)) (q (w 0x17dc53a49fd862e 0x7f435d8df894eb 0x8cc59b8593185e 0x23f431285f70d0a) (w 0x1254244800c9bf3 0x21c6ee800c9f87 0x4ec1758151021e 0x35428f835d027e))) (q (q (w 0x37762eb81ce82a3 0x1072326c7a70c99 0x9ec4bd47a7889e 0x2584369832d1836) (w 0x23ac70588c9075a 0x27f426a89e71eba 0x3e1c11681ba84f7 0x2e8a7eec5eb1c56)) (q (w 0x241c78e80a508f2 0x90412788a500e2 0x37e413d4f1d8942 0x13544f389230942) (w 0x128c18d427b93fa 0xc6e45284c300e2 0x23226fcc1630252 0x3f9618e832d056e))))) (q (q (q (q (w 0x394475837b0972 0x281c1288a0f09aa 0x1b4c36d894504f6 0x23aa7f3c9fd12c2) (w 0x283c7f3854701ca 0x3bbc4d94fe793fa 0x17942e580511cd2 0x1d644f883ed0c72)) (q (w 0x283c4a28f9b0992 0x3fa660c8961156a 0x151c7f5c2eb11d5 0x221c28f8c191fd2) (w 0x1f5c5c088c91016 0x29e4606831d065a 0x3f9c4bd830306ea 0x279c25489610da6))) (q (q (w 0x94450783ad09aa 0x27f44a2827b140e 0x39143e98a809fcf 0xeec1f68df90d26) (w 0x1f7c3fe84c9076a 0x23241ba8d1b0ef6 0x12a4072815112f6 0x2ad450784d513ce)) (q (w 0x17947f1415193fa 0x27c440287070b2a 0xeec31c863b0fbe 0x250446481590eb6) (w 0x1ff6507837b156a 0x2042cb81f51a31 0x105c20d80b309e6 0x128c6e3813b027e)))) (q (q (q (w 0x229428f80d500e2 0xc740ac815d1192 0x13241da83bb07da 0x25ec68d877b0fbe) (w 0x544475837b0ffa 0x13544f389230952 0x1b6c4fe8a0f156a 0x151c7ae88ea82a3)) (q (w 0x3f9c0a889fd09aa 0x251413d8a0704a2 0x30920a8c9fd141e 0x23ec7ee427b85ca) (w 0x2ed418e8f8a89e7 0x248c13d897b070e 0x264c7ae88eb141e 0x1b4c4fe84d502a2))) (q (q (w 0x1aec4b585a48b2f 0x3bd455e86330e8e 0xb941e783c90716 0x1b0c62347fd8db6) (w 0xfc426449418d6a 0x210c3bf880516f2 0x11f431d8677109a 0x174c2f2858f13e2)) (q (w 0x16942d18a2f0c36 0xfa407e80311282 0x2324110899b00d6 0x1ff418e83571902) (w 0x98445282530db6 0x26c44fd84a905ca 0x151c55a89451246 0x5444c98f5d11d6)))))) (q (q (q (q (q (w 0x1b4c50784d513ce 0xc64fe8597140e 0x232409180910635 0x60c1f686db056e) (w 0x202c15384c90302 0x1f5c55f8a730f3e 0x2ed45b3831d0fa2 0xc44bd8285070e)) (q (w 0x26c44fd84a90da6 0x23ac2a38ab5128a 0x283c26a89e71eba 0x54c2c6403193fa) (w 0x18c25180918426 0x8bc4d9827f156e 0x21ac1e480cf1f16 0xd4417882bf1706))) (q (q (w 0xc44b08aa112ee 0x279c49181511326 0x3d3a018c9fd09aa 0x156c29541239ad2) (w 0x3d840918ba302a3 0x1354018812393ce 0x34841db403193fa 0x3d747f28fac82a7)) (q (w 0x13140188d3112f6 0x13544b086d30db6 0x2894606431b93fa 0x3aa46b645978f86) (w 0x29244678e9301fa 0x1314698831b1326 0x70426a89e71246 0x27f436d803100ea)))) (q (q (q (w 0xc44fe89230772 0xfa42fd84188063 0x18047d5870e8637 0x175c14f43b98daa) (w 0x1f543b68fdb13be 0xe341288c0d1c46 0x255c4b8893b13c2 0xee472389e513d6)) (q (w 0x135474189570182 0x1f6214fc03117fa 0x4941dd43b98bae 0x210e26a89e6824b) (w 0xe9432f429f853e 0x13a43b2456d8ada 0x13743438525045e 0x26046f186250bee))) (q (q (w 0x1c9c6178b370cae 0x197e73d899a89bb 0xa7c26a8dc313cd 0x1a1e3e982c4853f) (w 0x25ae4a580c51169 0x230a4c0cf7312c9 0x28be4ac89fd818a 0x2a864a680c5116d)) (q (w 0x2ade45880c514b5 0x25e2623c3ed1f41 0x27b64bf89ed17a6 0x25644c58c731c45) (w 0x5744454bd393ea 0x22a44778caf16d6 0x1b547668a05189e 0x395c5a4488b9ca6))))) (q (q (q (q (w 0xee45264a0586ea 0x14b41ba8c65140a 0xe1c70743b98346 0x322c33b88d9109a) (w 0x333c449863b0aa6 0xee4720894d1322 0x27b45e981a31116 0x3d5408e85730e6a)) (q (w 0x11f46b482fd1ca6 0x128c2fd85890a5a 0x30145e282ff0b1e 0x1d1430d8bff063a) (w 0x147c36a8e1b0d66 0x234c7c289428773 0x24f452d8fb71492 0x2f141dc8949125e))) (q (q (w 0x147c48e82fd0e6a 0xdd47cd43b99ca6 0x175c31d8db10cef 0x3145a488c70faa) (w 0x3eec3ec488b8346 0x32b42eb8251024a 0xdd444588b312be 0x2adc51781a30de2)) (q (w 0x25ac17f8fab1542 0x26047298bc51c36 0xbf401887350772 0x4967418e1f053e) (w 0xbaa1dcc6430eb5 0x47c0a4488b9832 0x1f5c512879f0fbe 0x2e8c549411f82b2)))) (q (q (q (w 0x38d40d189f109e6 0x151c4a28f1d023e 0x3d7208fc3870582 0x526092829f0ae6) (w 0x18e44f885e517e1 0x5747d4875b18b6 0x22944c9837b04a2 0xc741ab8a0f140e)) (q (w 0x48c25084a30a5a 0x3c842c78589056e 0x258406288c90a3e 0x248c14f85730062) (w 0x52447586db128a 0x8bc3b242b7824a 0x156c24786550d16 0x379453f8ba3166e))) (q (q (w 0x13ce31286db1246 0x37b4449c99b12f5 0x283c46d88c9023e 0x3e2c4c9411f89e6) (w 0x1a14119811f166e 0x18942fb88fd0942 0x23ac491829f0062 0x47e09282b70292)) (q (w 0x224a279c5730245 0x17945c88f89115a 0x27c45128a3f0b2a 0x1d6c1dd863b0fbe) (w 0x15cc7e6837b04a2 0x38944c948938a8e 0x281c2798a0f1126 0x52447582b7023e)))))))) (q (q (q (q (q (q (q (w 0x248c14f8031017a 0x327a08fc125128a 0x22e46ab41258756 0x2eb20a4c3750c8e) (w 0xa7e08f8031017a 0x27a15bc8350bbd 0x3e146c488eb0a5a 0x3144648e0b140e)) (q (w 0x30345c0888706ea 0x279c5608123141e 0x29a4524803109aa 0x27e08f81c1053e) (w 0x128c1a58089027d 0x18e420c841b16c2 0x151c264875907da 0x16541758aa711d6))) (q (q (w 0x27c42f986db1f32 0x2e044058887013e 0x283c60683750fae 0x314464851f0246) (w 0x2b045348a491aaa 0x2f425484c505d2 0x13544f381c10062 0x2eac08f829f00ea)) (q (w 0xc601880bd023e 0x2262ea85d91285 0x1a1204fc3af10dd 0x30bc2508b370cae) (w 0x47e312872709ba 0xa7e28a85530b11 0x3bb21a5c4d70061 0x17544ac44dd81aa)))) (q (q (q (w 0x154469e44f392be 0x3b041dc87bc8bbf 0xee67e2831f0656 0x1ef241ac4910b0d) (w 0x312452c47858f0a 0xedc7e283ba90df 0x145428d8db89127 0xf247ba83ce9173)) (q (w 0x27b611781fc92d7 0x22f2502c4950839 0xcdc3de4a2f8a3e 0xa1c1524325864a) (w 0x296e251841c866f 0x1acc35d871b1e49 0x2a860c0813294ff 0x2a8255bc35712d5))) (q (q (w 0x2a861608067050a 0x2b0a560cae5002d 0x1e340644ae59ae6 0x2d123b5c38d0ed6) (w 0x22325b0c385033a 0x4a5d1c25104aa 0xb225d6c44508de 0x33442d38bd386fe)) (q (w 0x1efc68545a7850a 0x2fc061800497e3 0x1b6c6cb4325864a 0xf3c11a8c8097ff) (w 0xbfc4cb4c4f879a 0x31ce1a88f8a98b7 0x322e17f82f91299 0x1a2a657cf791efd))))) (q (q (q (q (w 0x3e544794d0b88da 0xbec03a8af29a33 0xd5451081d495e7 0x32cc23b868a83ab) (w 0x34cc32c4d21891e 0x37521a2c3451902 0x122c20d46598aa2 0x9745c781fc9a63)) (q (w 0x189435d872b154e 0x1aec15745f98bf2 0x378c5298a9b123a 0x1c4a157c5f50c4a) (w 0x384a389c6fd05ce 0x163248eca25063a 0x156c7974a538aba 0x35b61318c80971f))) (q (q (w 0xeea6d8cb650739 0x17ac7c34df98486 0x37e61bc8df89c1f 0x1aec1aa8351108d) (w 0x384e3128de31536 0x3e4a132c26503f9 0x34d447b4e258346 0x30c0d287749a6b)) (q (w 0x60464181cf017e 0x19ec21f84251072 0x1ecc31d8fd91c86 0x216c51f88670efe) (w 0x1b3438688631092 0x7c0c347758dce 0xedc1268ec69907 0x92c1de4e41877a)))) (q (q (q (w 0x179420e43318662 0x12642468eda9c8f 0x2bce0bc8af28933 0x4a609481271021) (w 0x2ee272bc63b1c85 0x3ba47204bb9891a 0x12347ad4e418f76 0xa662ff82989d07)) (q (w 0x3a4e46185d5118d 0x3b364c885d51315 0x38c67c7838b1c61 0x3bb61bc86470ea9) (w 0x150c230869d17a1 0x28fc56a87750cf6 0x1c34431884910b6 0x118631d86e70d9a))) (q (q (w 0x1dd669e8d6311d1 0x32737c32d1cdd 0x26b278ec48b092e 0x156c2ef45c38b86) (w 0x1ae43618d448bbf 0x25241ba892e9e43 0x3cbe2ab84d29e4b 0x3d3e1fe85f30b99)) (q (w 0x3d6e4e980ed12e9 0x1c327aec6cd0e19 0x35744c64f6190be 0x17dc0144f7392b6) (w 0x32263288c889eeb 0xf6a7bcc6af09a5 0x175c5f64f858052 0x199c0904bed84a2)))))) (q (q (q (q (q (w 0x4860f58427092e 0x255229cc5390b05 0x6747564f8781ce 0x1d543368d5c9d5b) (w 0x1f0c3bf8a3f10f2 0x1b4414282a514f2 0x3032336c6ef0e3a 0x3e5643c8f8f9702)) (q (w 0x6ea2aec55d1069 0x20d62e485c700aa 0x302c63c83411a65 0x8d46114341988a) (w 0x308e28a85889817 0x31e61428f511819 0xcb45574fa192f6 0x3eb66f189d69f53))) (q (q (w 0x1f2114c1630451 0x153c611407d8f0a 0x254c1a589548f0b 0x1ac635486b09f6f) (w 0xc64ec80310f31 0x20626fdc5511bf5 0x176c7d64fbb8696 0x27442f280b09f5b)) (q (w 0x163c23e867b0c76 0x1ca46fd89dd0a2a 0x24e461289d704a6 0x2434130889b1852) (w 0x1c3443188490f0a 0x255436686e31f5a 0x37ec4ee85151556 0xb9461489390e52)))) (q (q (q (w 0x2762058c785121a 0x1e1417280b11aee 0x1e6438989c88163 0x3d8a389c0b10696) (w 0x30c43a5880f0e0e 0x11f433e867b0c36 0x1c3443188490b1e 0x271c13085db18ea)) (q (w 0x30a449b827b05ca 0x3edc48489cd0d9a 0x2c41a587130dce 0x37ec3c285151556) (w 0x3bd41e440b18e52 0x33c416d83510326 0x1e661fb84d28e27 0x1a2a407c3ab0ea9))) (q (q (w 0x1b8c4ee4aab88e6 0x1e662aa8798984b 0xc7464082210209 0x3bc01483de99e3) (w 0x12241fb879901e6 0xe247804d778e12 0x3eb62aa852a9ec7 0x3b4c1ed8d0711cd)) (q (w 0x4c00b800d1a7a 0x3f1428d8e5c9f8b 0x3f362e985db0bb2 0x116c0ab80c519e1) (w 0x22fc4aa889b11c2 0x1ff407280ed1a1a 0xe3417280b104c2 0x3d6c28f84fb180a))))) (q (q (q (q (w 0x2432678c2c10696 0xd2c6788fdb81da 0x27042f2884699e3 0x1d0c64084611282) (w 0x26f44e38c7506aa 0x3eb413d82610ffa 0x24244e1893712a6 0x27244e68db9145e)) (q (w 0xb9472980b10e6a 0x1b6c602838d10e2 0x1b2c371870c84c3 0x394c07689d913ba) (w 0x1e5c566834b10e2 0x1c4a130c26119e2 0x98639a82611df6 0x24dc13d85db138d))) (q (q (w 0xd5672989c91212 0x24342ed827b13ad 0x3b4729893913b2 0x98613083550696) (w 0x3bfc754800b01b5 0x98403a8bab1852 0x3432130c2e50a3e 0x35a46dc834b01da)) (q (w 0x2c60588c0504c2 0x986686834b1b71 0x1c1426986c10ba1 0xd5636084d284f7) (w 0x36e2230c7011659 0x155464d4713893a 0x1e5e3548f788e87 0x1ff603a825b03b5)))) (q (q (q (w 0x3b4c296863904f5 0x94c0d18b910cf6 0xe1c45082c50592 0x105c576847d0946) (w 0x3400983db1a0e 0x37f2423c439002e 0x94c7358ed30e0a 0x211c02b80711142)) (q (w 0x2e043d98a3f1092 0x1c34433885b10c6 0x302c3fe8edb1f9a 0x3b2c37483e11a0e) (w 0x10e46dc86cb0162 0x24d40068013002e 0x38347d68785180a 0x39ac61c8ed28ffb))) (q (q (w 0x28fc424884700ae 0x216c4318b810f66 0x6ec7e6870d10ce 0x1ba41f08d071db6) (w 0x36e436580b11d96 0x24d40068013002e 0x32041e782411c1a 0x1e147d68c050872)) (q (w 0xf6c68386651d92 0x3400980170872 0x1e146028cd31a7a 0x2bd406d48479f5a) (w 0x21c65d58eff04b6 0x25dc1a88abd0791 0x7d43fe88710332 0x5c669884703d6))))))) (q (q (q (q (q (q (w 0x3eb43c28d3d001a 0x1c0479747fd980a 0x39c59088dc908f 0x22860d182ca90e3) (w 0x1c344338b8110e1 0x3b6c7628fcd050a 0x1ba43fe82fb05e2 0x36e436580b11d96)) (q (w 0x211c6698e0d126a 0x5c21c83df1a0e 0x1e14602800d0026 0x341c1ed89a91f5a) (w 0x10e400680170026 0x1ff63c28c051f5a 0x250636586cd12a5 0x1d02563c695158d))) (q (q (w 0x1d6239fc73f0d26 0x38ca576c5370c82 0x71a57ac65b0806 0x2a1c72241c78c3e) (w 0x2c861ba8b1b076e 0x2e4619983231cb5 0x223a605cec71c11 0x1546f04c2980e2)) (q (w 0xb945ac4c3993aa 0x33c619c8fce9937 0x134a104c209039d 0x36926fec3dd07be) (w 0x2b4446e4da5863a 0x2062704c8531042 0xd2c4b64e0d89b6 0x135c4c34e3392de)))) (q (q (q (w 0x2b34722870c9d93 0x39163ef87e3144a 0x188e3df883b0c45 0xfa41dcd1f0fbd) (w 0xcbc01f4d1f865a 0xa5614a8d329df7 0x28ca797c1bd079a 0xed2390c7210e3e)) (q (w 0x94474f4f79865e 0x3f3e1a183c89f9b 0x17327f1c34b137d 0xff47f2c17902fa) (w 0x3e127f3c90d0e0a 0xff4070841500a2 0x3fa628b84389f0b 0x21527f6c5f51629))) (q (q (w 0x2bcc793891f0c76 0x44005801503da 0x3f7c4884af383f2 0xdd41428b09165e) (w 0x1c7454482ed10a6 0x2ec47318859124e 0x5431d883f0c02 0x3c9e37d80110016)) (q (w 0x354c35586090ec1 0x1bec0fc81f30c02 0x17a436b8edc9fdf 0x17ec0be817703da) (w 0x1f6a7f7c2ed1fde 0x5dc0bd81ed0db2 0x3fbc64847db83f2 0x21540d18f269fdf))))) (q (q (q (q (w 0xbb440b85ef10a6 0x4400580150602 0x3fbc4958c9102fa 0x2c00a88210c72) (w 0x39e40fd4f278022 0x214c42a86ef06ea 0xbb440b85ef10b2 0x1c74648830105f2)) (q (w 0x2c00a882102fa 0x249a2f7cf270022 0x387c49585ef1d0a 0x3d1403782808bdf) (w 0x5dc00881ed03ba 0xa062fe81f302f2 0x1cd436b85e31db9 0x7b60be817703da))) (q (q (w 0xbb462a88090751 0x2c00a88530dfa 0xea60fc81f30022 0xaec3ed834b1b79) (w 0x440bd86d905f2 0x1f6e2f7890d02ee 0x3b9a62ac6d71cc1 0x2d2466181fb0352)) (q (w 0x21e43f48b810efe 0xdd438e82850e76 0x315437b892b0752 0x1b4419782fd10aa) (w 0x167c30d8625124e 0x5f40bb86d70bea 0x17bc48688211206 0x4449187db10b2)))) (q (q (q (w 0xa0262ac0150016 0xea416085a90602 0xa0662a89230ea2 0x2e0441788870249) (w 0x68c0fd85d70faa 0xea41ba8281102e 0x216441087510c76 0x5400580110fb6)) (q (w 0x24343788c55123e 0x3ed2092c9230bde 0x387c41342818dee 0x2c00a8923024a) (w 0x2ff442941258022 0x2f5c2f48f0c8753 0x1be40f689270bc6 0x248c62a8125122a))) (q (q (w 0x4960f9817d02f2 0x3fa20bec62517fd 0x295c3aa41ed8a3a 0x1b2438e86e30bdf) (w 0x2c00a88188df3 0x29942a547db8022 0x2ffe2ab846094cb 0x31561ba80ed10a5)) (q (w 0x3f9c73cc4d71031 0x4400580150bca 0x2bba48ac9151dbb 0x3b44298f0d86e6) (w 0x4400a800b10a2 0x49426b89089e4f 0x17640738e089e8b 0x540088019122a)))))) (q (q (q (q (q (w 0x136c4884e098016 0xc743658e089fd3 0x1cf427d85889c13 0x1764386885d1452) (w 0x3c9c1634fef8dca 0x68c2ab8fef0d42 0x176438688671702 0x5400588510dca)) (q (w 0xa2c54e4f278022 0x138428782430496 0x38a459f86f908ce 0x24ac1ba8d5f16aa) (w 0x28fc26d89111e4e 0x216c3f48b811452 0x249c386886710ba 0x17640d18e0906ba))) (q (q (w 0xaec18e82f5102e 0x240c0bb817b057a 0x214448a86e51232 0x3d143ed86cb1042) (w 0x2c42988f7024a 0x34d20bdc0150022 0x1f6c4288e0901f2 0x35400a80110016)) (q (w 0x2b44577492b91ee 0x214c3ed86cb1042 0xc7400a80110016 0x24ac47982f51a6a) (w 0x4447b80d50032 0x2b2a00cc00b002a 0x174c2ec88f305ea 0x24ac36f80189257)))) (q (q (q (w 0x5ea00cc91511ee 0x23dc7a280190dbe 0x3d1442880ed024a 0x6600880150016) (w 0x2bba0bdc727185d 0x1c344338b81174a 0x1764365800b0dca 0x208448a88170346)) (q (w 0x2c7ed88530fb6 0x30da565c0150022 0x7e43044e098a3a 0x3d1442881f31fb6) (w 0x1826008800b002a 0x542ea8f31107d 0x3c9e0bb80110016 0x1c8c2db84631539))) (q (q (w 0x327c31d8d890d3a 0x1c8e48c890306ea 0x4f466d808310d1 0x15ac46e811b06e6) (w 0x1c9c73e87691222 0x198c39188270e02 0x22bc2908ac3123e 0xcb418f832b124e)) (q (w 0x7cc408831d065e 0x10ec21385a903f2 0x28fc56a87e90856 0x219c5c08d5710b6) (w 0x1b2c3728f270e1a 0x440058853050a 0x1c04674413d802a 0x2d2446888270ad6))))) (q (q (q (q (w 0x2b0c0d48663174a 0xcbc7748927000a 0x440058015063a 0x16a448c890303e6) (w 0x246430941f9884e 0x2c78683b48c27 0x184c1b58a3a8e47 0x2cec56581c10402)) (q (w 0x31c74488af03f2 0xa146ab813d0182 0x1c34433877f1702 0x245437286091e4e) (w 0x1f6c365882110a2 0x3d1400c8fdb10a6 0x54008800b024a 0x22bc0fc87e90e46))) (q (q (w 0x304063877f1d12 0x2e041428d57027a 0x1f6c365870d10ce 0x3f6c42986091e4e) (w 0x1b947a288510032 0x544108125122a 0x219a09ec0110016 0x2bba0fcc70d1f1e)) (q (w 0xc0a304c00b1e8a 0x75c09a80fd0bfe 0x29404e84751bbe 0x442518071014e) (w 0x574488886903e6 0x284c1db88af02c2 0x904304814106e6 0x2084428870b0e46)))) (q (q (q (w 0x3d147ed88530536 0x54008800b024a 0x267c57741358032 0x1b9409a87df144a) (w 0x214c1428821122a 0x2c0928f451fb6 0x4d600c80150022 0x147c6ef87850871)) (q (w 0x1826060861688eb 0x249c45784751fd1 0x4f409a832f065a 0x3d1442887db0032) (w 0x2c00a8821024a 0x7ec40b40198022 0x4d62ec8d18824b 0x21443fe8e0d1221))) (q (q (w 0x4400580151f76 0x54706413d8032 0x2bba23ac0110016 0x4d2309c4c50016) (w 0x49209ac0190ba6 0x1be44338af31702 0x2c00a81350e1a 0x1b3437980190022)) (q (w 0x4f44938613070e 0x10e4275875e824b 0x111c6d08fad0cc6 0x4d62ab85890b1a) (w 0x244209ec70103e6 0x494413813d08ea 0x16a4008800b002a 0x4f673c890c824b))))))))) (q (q (q (q (q (q (q (q (w 0x440058015024a 0x184e6048018824b 0x248a30bc0bd01f9 0x49609287238c26) (w 0x54008800b0751 0x214c076813c8753 0x5400583a91366 0x20fa092c1250022)) (q (w 0xf04488852d1b42 0x2bbc1c38a27143e 0x135c42880ed10a6 0x54008800b1212) (w 0x24243658a56827b 0x23dc372892b027a 0x11d409a8910827b 0x249c09e88270e02))) (q (q (w 0x135c42885a903e6 0x5400581251212 0x1b7469a41358022 0x248a09ec8f706a2) (w 0xbc409e8135178a 0x49600c812511ee 0x4d648484d71219 0x216209ec37f1a01)) (q (w 0x18ec49041f39476 0x16e41f985b68753 0x11d6092885487e7 0x1f6e00a80110016) (w 0x1622410c3871f35 0x1b2c40c48af888e 0x184c76e89b291a3 0x11d400880150016)))) (q (q (q (w 0x4600a800b0022 0x2372481c3871d41 0x245629685591c4e 0x371a48cc6fb09a5) (w 0x128c20a491f8a3e 0x346c42d870d0ba6 0x2152493c6ef0d96 0x216440b86770bc6)) (q (w 0x1b5438782f90602 0x214c49389351fa6 0xf7421a80ed099e 0xf6c40c8429085e) (w 0x3da2267c52d0022 0x133c48f45e394ae 0x5640ae8ef110d2 0x10bc21a80e711ba))) (q (q (w 0x37f2267c0110852 0x209c38086778aae 0x2152267c011099e 0x18ec37c491f8e0a) (w 0x209c565c5d51257 0x134c382870110aa 0xf7c1ee89191366 0x246626788250022)) (q (w 0x220436485d50d4d 0x1c1450e89b310aa 0x3692353c6e10df6 0xed40e9828302fe) (w 0x1bc40b82510592 0xbe42e980fd00ae 0x206449389351762 0x1ecc606885901aa))))) (q (q (q (q (w 0x357c44387e91702 0x1a9c07688530dde 0x5640ae8ef110d2 0x155c2ac882711ba) (w 0x133c41289190a5a 0x10bc1ee83db086a 0x7a2267c0110852 0x10bc21a84cf1606)) (q (w 0x133e26280110852 0x1c044298375104d 0x315441346a78e12 0x13145814919899e) (w 0x2c0e280873c95e7 0x2464579867703d1 0x10bc21a84cf0d4e 0x19da267c0110852))) (q (q (w 0x17a233bc7010022 0x136c4d946078c0e 0x94440b86070d4f 0x19dc0f484cf0776) (w 0x4421a8429085e 0x2f5c42a46079032 0xb2416286f30336 0xa0c0ba82d110a6)) (q (w 0xf741f086d50d8e 0x1c9c380801107be 0x1a9c30387df144a 0x10a4217867703d2) (w 0x5d640c8011086a 0x3862168c5d31665 0x7a2303c285065e 0x10bc33b86a79c1a)))) (q (q (q (w 0x246600884350852 0x245c39e85070ed5 0xf401186970152 0xb1459d82c916c6) (w 0x28943688853050a 0x52c3f08a29157e 0xcbc1db87df0f3a 0xeea011c0ed11ba)) (q (w 0x2a7c42c403d9a7e 0x134c296856b0046 0x1c0426783df07ba 0x5d4412867703d2) (w 0x10d42178919126a 0x37f2011c0110852 0x214c1b988dd0ad6 0x8c008870101da))) (q (q (w 0x2a62968dfc8047 0x2062039c4a300e5 0xeec12a8869124e 0xf741ed8d1b0fbe) (w 0x8c41384cf0022 0x216406a8ef082eb 0x3f4412832f066a 0x205c037830114fa)) (q (w 0xeec12a825110d2 0x10d468d87df076e 0x24d40088429085e 0x3b42b7885302ea) (w 0x8c41384cf01ce 0x4421a842f0852 0x234438641758a5a 0x15be4408acd099f)))))) (q (q (q (q (q (w 0x26cc42a85d51b12 0x5d437086fb0e0a 0x5d601188270a5a 0x327c43386a1134d) (w 0x1b8c2ea856f124a 0x24d22b7c023104e 0x214c42a856f0df6 0x5d46fe87090e0a)) (q (w 0x4421a842f0852 0x5d41bd8aee82eb 0x8e2628023104e 0x3b4577838710a5) (w 0x8e43324175898a 0x38922b7c5cd0b8e 0x221c1e146778bae 0xf0e3ea8b81105e))) (q (q (w 0x8c66782e71921 0x442148435085e 0x1b5457b8a7c85cf 0x18e4412871b0ba2) (w 0x1d6450e875710aa 0xf7c1ee83e11b12 0xbcc0f945d18022 0x2154759881683e7)) (q (w 0x1b6438a8c1f0bfa 0x2e040f98a3b10b2 0x8c66785d1110e 0x214c37786fb02ea) (w 0x10d4214842f05ce 0x2af41e741f38022 0x2a40f942e78792 0xb42054c0110df6)))) (q (q (q (w 0x24ac42a41f38cd2 0x3ae429684d30e0a 0xf6c1f086df03e6 0x4421483df07ba) (w 0x209405489b302ea 0x8c3fe8cce83e7 0x442148435085e 0x2a44d986a703e6)) (q (w 0x4421a842f0852 0x17542b7885483e7 0xf741f086690ba6 0x175448f8011085e) (w 0xb4605489b30ea2 0x2e0451f8a350ea9 0x18ec267886710b6 0x1c24382885310aa))) (q (q (w 0x2a44d986e302ea 0xa1443844cf85a2 0x3ae429684d28ba3 0x174442980b1104a) (w 0x8c66783df07ba 0x442148435085e 0x219c5c084cf02ea 0x1b2c38681f310b2)) (q (w 0x2a44d986e305a2 0x10d4214842f0f9e 0x206405489b30022 0x8c5628cce8153) (w 0x442148435085e 0x209c2ab87ce82eb 0x10d4214842f0152 0x20640ba89b30022))))) (q (q (q (q (w 0x441ef83dd09a6 0x2a605488270e02 0x10bc0548e791a19 0x5d600884350852) (w 0x24d42fd86d71665 0x10d41f0866902ea 0x44214842f07b6 0x98441241758e6a)) (q (w 0x10a421780a902ea 0x19f20bac011086a 0x57456441f384a6 0xd2c3678a0c85a3) (w 0x7ac1cc8364899f 0x2c2c5994365861a 0x3f52353c4150ba3 0x1cea370c7fb0c82))) (q (q (w 0x1446154757867a 0x214216dc28f05b6 0x21423b5c0cf01ae 0x2142434c0df01d2) (w 0x214202ec06500ba 0x5d2438c06100d2 0x5c468cd3d001a 0x154448cc4951c92)) (q (w 0x247e2c48d690b1e 0x249639f8b19197d 0x2eba493cc9113b9 0x28a4772492b82d2) (w 0x5741de4a9f957e 0x100c6444ac5849e 0x2bce0d18a5e9593 0x3de257bc2511bb9)))) (q (q (q (w 0x174c3864b0b84a2 0x2f5e7108d44975f 0x4da60fc5951345 0x46a615c0af0166) (w 0x187c39f411b89da 0x1c4053433d867a 0x4e41b1813e89db 0x7160e282ca8273)) (q (w 0xd8e19a81630779 0x27d2473c3fd11cd 0x1f0c51288e71142 0x23344c0833b054a) (w 0xa14669844d0a3a 0x25fc695894909d2 0x3eb45498a1112ca 0xbc417282fb1b42))) (q (q (w 0x1b2c26b89dd0ffa 0x260662d8a0e9143 0x2602450c9971142 0x228645089eb09b6) (w 0x136c26a8927141d 0x2ddc7714927939a 0x24ac3f08a29153e 0xcbc20e84a51152)) (q (w 0x2844369850701f6 0x252417c89651cc6 0x136c50786010602 0x249c45084d513ba) (w 0x22841f48cfe9143 0x22864e684d513ba 0x3cf420e84951669 0x391c203492787d2))))))) (q (q (q (q (q (q (w 0x3862495c00700d6 0x26061ba86ef050a 0x57470e4b35866a 0x31560388bf296ef) (w 0x3d32492ccb11249 0xfdc006462f8c5e 0x2e345734c5b9a0e 0x1c145538f4f10b2)) (q (w 0x1b6c2ca8f991b3a 0x2a9e2e98f9109e6 0x13a423684471d89 0x252c07288d488db) (w 0x2b9e38e8a811782 0x28e25c6c3751d3d 0x32262c4858f0936 0x2c446588d7f1abd))) (q (q (w 0x1b3c28e8a891916 0x258c2968a3912ca 0x1284781858d15c2 0x504644895309f6) (w 0x32263e98e349473 0x376c4b289551782 0x28e42fa88d51aa6 0x252c18b892d0346)) (q (w 0xbf44ac86d71dbe 0x322e7db89629473 0x28e44af86870781 0x256418b892d0346) (w 0x354c4b2837505fa 0x253436b8edf1296 0x1bec64585fb1bde 0x28e636b85fb0e1e)))) (q (q (q (w 0x322e215851d1bb1 0x2a0211fc23f0139 0xdec58d4a819506 0x2c6e5ed87609507) (w 0xb425edc6411e91 0x38442c4cd3849e 0x111c20e4ce981d6 0x346666f85829a0f)) (q (w 0x1ac2468f471751 0x34d651c8956891b 0x34fe4b18e851f6d 0x1bac1ba81a30fb1) (w 0x20b45984d7f8bae 0x126c762482d9702 0x16242c7854f091e 0x258426b89529b4b))) (q (q (w 0x3e1c46a4dd99472 0x37f607388d49bbb 0x28cc54e8cf91fb1 0xe241c085410a92) (w 0x28fc4248eb71bba 0x216c4318ebf1452 0x1b245e586f910ba 0x1bac4ad894f0e3a)) (q (w 0x256449685d91bb2 0x28e44b0895f195a 0x33e43fe896299f3 0x199a67ccdd912aa) (w 0x367c6eec68504c6 0x13ec39c861b0942 0x21745148da5181e 0x1bac3a8871d0e1a))))) (q (q (q (q (w 0x33e44a0892d0bb2 0x25844ac8dd912aa 0x3e343474d9f9472 0x384c79b848f068a) (w 0x367c4b18a4d0db6 0xd1647b8cf90cd2 0x2554526c4d512a5 0x1e444364cf99922)) (q (w 0x38bc2c6479190f2 0x23162b588c49b3f 0x3d5a14ac295078d 0x1b5c6db4cb99972) (w 0x384e51c89609bb3 0x25826eecddd0d1d 0x20b44404e1d85fe 0x20b63778755110e))) (q (q (w 0x34d470e8cf912c1 0x125c6bd4cf992c2 0x136c4ab4d358bee 0x98c6408f8c9af7) (w 0x38860ae88ba9c3b 0x2b22634cc691439 0x189c7384ac98e0a 0x8fe23d823e9c4b)) (q (w 0x254a23dc4a109e5 0x391e4ab8e2f89b6 0x3cdc7234e798912 0xfa479d4e799cf2) (w 0x3b7626b89549d43 0x2f7c7624ee592a6 0x11ec7728ef18912 0x35ea23dc4471c8e)))) (q (q (q (w 0x254c26b89551de2 0x32c45684f03888e 0x32b437c4f0d8d92 0x39c46a8965070e) (w 0x3c9e076894b1ab6 0x253430d8f3d0689 0x23544b28f0d108a 0x134467480e70632)) (q (w 0x22cc4af89590d92 0x3b44a58f27081a 0x122476284eb0a2e 0x254c26b89551b42) (w 0x13ec23e8e2f12ae 0x39e44b1844708da 0x1da21a2cf0308f6 0x28c43a7440d9e2a))) (q (q (w 0x13461a28e1288f7 0x2116237846b08f5 0x3592268c4d112ad 0x1b5c17e870f0bea) (w 0x258421884eb0dee 0x34b2236c46d068a 0x28cc72c4a3186ea 0x33ac39c8dc10f16)) (q (w 0x1a4437584690456 0x28fc0a58a1d0eb2 0x207440d87a11452 0x14ec1bd85831046) (w 0x14cc573414b8e3a 0x8ae40d8a3f1a7e 0x253c073814b11a9 0x52e26f8d3f12b6)))))) (q (q (q (q (q (w 0x2554299822b0b05 0x13547c3414b8296 0x52c0b088d512a6 0x13ec23e846d12ca) (w 0x33e44a6896109a2 0x1cd42238523068a 0x258469f84d10ae6 0x944534414b868a)) (q (w 0x8ae67c894d0776 0x258411583731621 0x3aca115ccf9129a 0x28945888a6906e6) (w 0x33e44a6822b0fbe 0x28fc600422b92c2 0x2bf21a2c63b15aa 0x37f2234c6c90dc6))) (q (q (w 0x121c0b2446d8a76 0x254c47e8d7a82cb 0x34fc4b08fb7154e 0x16544ac44d18e6a) (w 0x174c4968faf0bb2 0x3edc3c289568a47 0x34fc26d89608d23 0x316c65348238e6a)) (q (w 0x1a446f1851b11ee 0x148c12e872b12ae 0x2a9c47b86db0c4a 0x1cd469f89611f6e) (w 0x25844a984db09a2 0x254a12ec7351a7e 0x37b46bd44d19046 0x34fc4b08fb719d2)))) (q (q (q (w 0x32b2291c9530e6a 0x32ba348c63919ea 0x1c047bd48238e02 0x13443fe8956929f) (w 0x5d2268c94d1f6e 0x2d416a8f211f32 0x3b1425986c700a2 0x17942e6865b1682)) (q (w 0x1b6c1fe8cf50b2a 0x3edc380852312be 0x2ffc72340b58e4e 0x3edc31c869112ca) (w 0x148c39a8d3f12c2 0x39f47d68d46954f 0x254c26d895717fe 0x34fc4b08fb7016a))) (q (q (w 0x37f205ac5230e6a 0x25847db86cb1c42 0x259412e87351a7e 0x257c12a8953016a) (w 0x1732573c4d10a46 0xff42ca85e50472 0x198633086650e0a 0x2b9c6748c291be5)) (q (w 0x2b9e7db83f70912 0x14b42ac85e311a9 0x134412e888f1b8e 0x25044b286e312be) (w 0x198467a89591e6e 0x25847db8523016a 0x23522f1c7351a7e 0x259412e8bbd1c42))))) (q (q (q (q (w 0x25847db8941016a 0x95479b87351a7e 0x1344291895f0bc6 0x11f416b867a911f) (w 0x2b9c2f18255111e 0x257c268825d1282 0x25943718aa70a46 0x1cd469f8961016a)) (q (w 0x9760318416816b 0x34fc4b080b51c8d 0x28d451840b58e6a 0x13460358d8685af) (w 0x178e32a856708c1 0x1622447c5e11591 0x347251ac58d0296 0x9e42084aa78e02))) (q (q (w 0x153c2aa8ec48823 0x2b9e3648e909593 0x2cb257ec72d0631 0x1c9c3b18e4b047a) (w 0x112c22a858697ff 0x30061ba86148897 0x322a11ec23d0cc9 0x251a332c00901a6)) (q (w 0x110c3dd4c298602 0x1cec39e85431d82 0x21e47218d4d0eaa 0x1bb43e1877f147e) (w 0x35640e34caf8e3a 0x2e043bf8a290e82 0x2044433885d017e 0x1ba436485d50e1a)))) (q (q (q (w 0x20620e3c33b050a 0x27b23a0c0e901be 0x33c2186c30d0422 0x1dfc3688b6f0d42) (w 0x27b642e8a2910ce 0x1e225b7cab51849 0x6e2612c37706da 0x2c8a696c7070802)) (q (w 0xb4c15c44b7896e 0x218400b42d3851e 0x268c2e484731776 0x2dc36387b10e62) (w 0x1b7c3838595051e 0x1cc60f781f5002a 0xc4c39880af05a5 0x165438380b70d8e))) (q (q (w 0x22f2169c6df051e 0xaf2189c985066a 0x64c2cf821d019e 0xa3c2ca81b703fa) (w 0x1cc616980150dbe 0x64c2cf821d0579 0x1ca400b48618dbe 0x13544ec4b239682)) (q (w 0x161450c89c913ce 0x10ac2788b330812 0x1b1c59182371a96 0x316417080ef016e) (w 0x21840fe8fc90b82 0x268c2e48473015e 0x1c1c00a82d30e62 0x8de36f828f0b2a)))))))) (q (q (q (q (q (q (q (w 0x2762169c5951a59 0x135c4d942e19432 0xcc69683da8857 0x16540c988610b46) (w 0x13c611b86df051e 0x206442887330855 0x16547c4823705a6 0x10ae36f8d9485a7)) (q (w 0x6e2398c175107d 0x18da0dcc707080a 0x167c00683490ca2 0xcc67d83eb057a) (w 0x101636f859507b6 0x2a441f867f0829 0x10142d1859d032e 0x6dc27881fd16f6))) (q (q (w 0x1c1c2e685c71fca 0x6e411b86df051e 0xb4c1fe859505a6 0x6de2598b528153) (w 0xda0dcc49d0149 0xd6c15e423781b2 0x2a2169c6df0326 0xd2c49c40a98bca)) (q (w 0x574471435b926e 0x3b744b04405913a 0xd2c4ec44f192a6 0x1404273467f9392) (w 0xf6466e44e78956 0x20f43db878b07ae 0x19bc22182070c96 0x338423384e1044e)))) (q (q (q (w 0xed43868b551aba 0x217443c8ca10eaa 0x2afc3bf8a3f0fc2 0x1b2439a86e30f86) (w 0x1062113c32f0e3a 0xf741ed87310bd6 0xf6624b841c87af 0x2cfa325c3511ced)) (q (w 0x1b8c35086931d02 0x39b42218b288e0f 0x1b8c36484690e76 0x1c7439e84e10e3a) (w 0x217451488670fd2 0x1b8c386885b147e 0x1be475c84670d92 0xae414981748e67))) (q (q (w 0x1ede15a86df032e 0x216241ec0111441 0x81c39d483f896a 0x163242cc333076a) (w 0x2c645aa48618a9e 0x268e1ba8335076a 0x28861428387165d 0x133a018c6d50061)) (q (w 0x1c2c5b744cf8d96 0x2260448f969647 0x21a2594c6fb1761 0xbcc5ee486981da) (w 0x2cce2a88c2285e7 0x2d0234cc0110d31 0x1cb46fd4b418db6 0x2dbe3688eb496a7))))) (q (q (q (q (w 0x4f24e2c6ef1389 0x159c422413d8dde 0x17e600885f8908b 0x33425bdc179189d) (w 0x147c55b4bb18dea 0xabe36b82ae956f 0x188a389c4910e25 0x1b4467846238c16)) (q (w 0x260048c8a9777 0x11ea5eec4951de1 0x18345f8447b8ace 0x47e2fb811e97e3) (w 0x3f12627c6e91c89 0x5e47c244398872 0x2a7e3688a9e9917 0xd123c8c6f30f21))) (q (q (w 0x1bcc3ec43458dd6 0x33463788f768fb3 0x412493c06d124d 0x1bbc2d3410582ae) (w 0x284118809c8b4f 0x38a44c34231814e 0x33ba66ec9dd12de 0x176c5044cf18942)) (q (w 0x1d477e4cfb928e 0x352e2ea89f29a8f 0x356647285d511d1 0x87e0b8821f0271) (w 0x5526a5cd4b1411 0x182c7b943118622 0x35ee1f28e249acb 0x1a242e4822d1069)))) (q (q (q (w 0x196639686589b0f 0x36566d084e91525 0x162e28b85530b15 0x14a26e0c39d192d) (w 0x1c0c6e04dfb884e 0x20f400c839c9b83 0x31be6378cee9bfb 0x1aec3d8822d0b91)) (q (w 0x3a5c3f94e138dfe 0xf9421c460f8c1e 0x16a4473888f17be 0x2f2c49c4e258cd2) (w 0x315e0f58c569c5f 0x390e38f84e10e79 0x264c722cec91309 0x89611281ce9c97))) (q (q (w 0x39662f283e90b45 0x39b607080eb10ad 0xc1e18383050591 0x1c142ca85e514ed) (w 0x63c2048d8694ef 0x365c2ca87050b8e 0x361e36f85e11ce2 0x1a8416188591d59)) (q (w 0x212a161c28d0516 0x27026cbc559115e 0x163a738c9d10696 0x35a47694e778a3e) (w 0x1e1428f8e77092a 0x39c4724e799ce2 0xb2416182c49d23 0xb0e160806706ea)))))) (q (q (q (q (q (w 0x3a5e17f8e891329 0xa141648c430549 0x3b1617e89f29d6b 0xe1c0ac890102a5) (w 0x299e533894682a7 0x29a764c28516c5 0x30a45334edd88aa 0x28940fd8ec494cf)) (q (w 0x14744658e970f86 0x299c7688ecf0b1e 0xdd417c8963050a 0xbfc4ca82ed12fa) (w 0x29e274bce1f1422 0x24042518c71018a 0x304c2c68da11196 0x299c3698e970aa6))) (q (q (w 0xbb44be8e1f1422 0xbe44b182ff132a 0x24065e289cb1ac2 0x106a6fdcdfb0ae1) (w 0x28242fd84a101f6 0x1b5c58289f31ed2 0x265425484c907da 0x202c60e86ef05fe)) (q (w 0x2d9c5c088870fae 0xe1c17c896313b6 0x24044768e1f1422 0x272c5e282ed12fa) (w 0x232c0628152960b 0x14b42aa8ecf0a3a 0xbfc4ca858d10c2 0x24044768e1f1422)))) (q (q (q (w 0x1b4c58282ed12fa 0x2f1417c89631396 0x35fc76241538b1e 0x153c767849b1412) (w 0x299c6b485890a5a 0xbb44be82ff132a 0x2c1470f8a11178a 0x3d44164486182a6)) (q (w 0x30761428c151196 0x31c4453815d0079 0x3074767848f0922 0x272c0a98861088e) (w 0x1bbc1c38285160a 0xbe44be899512c6 0x23b45e282ed05fe 0x299c70f8a111202))) (q (q (w 0x25f407288ec807b 0x2186066813a82a7 0x3182480cab317e5 0x2b545114a678bae) (w 0x288e433885b1702 0x13e2582ce0918b5 0x77260ec10f0a2e 0xbbc0c7818d1516)) (q (w 0x1c345678614831b 0xf426b8a0c85df 0x32dc314883c8c2b 0x27a2545c2751952) (w 0x103230ac61509aa 0x1d8a206c72d021e 0x101a630c72d0aca 0xc9454a4c718bd6))))) (q (q (q (q (w 0x272a192c6cd1676 0x136c4e54ca98c2a 0x32a44ed8e2513d2 0x251c67d85d913e6) (w 0x3ac0708824996f 0x20d62f0883499f7 0x15541fb823f04f5 0x68c1188ba913e6)) (q (w 0xb14251807f0336 0x219c5bb8b81114e 0x251c65b870d189e 0x1b2c26d89e91e16) (w 0x33ec03580eb0dd2 0x276c07388ed06e6 0x3ab213dc9cb0c2a 0x2e0416282c9051a))) (q (q (w 0x2b4443383310642 0x251c65b870d189e 0xdcc37489b513fe 0xbd46b7428d82b2) (w 0x1ac13d88cb051a 0x39c67d88ed0036 0x272c365861513b6 0xa363558d3684f7)) (q (w 0x33ea190c387146d 0x272c30a89db1706 0x3b413d897c8663 0x18544ed8331132a) (w 0x35c467d427b9396 0x276c13d8a0d05f2 0x2dda13dc9cb0c2a 0xdcc374870d159e)))) (q (q (q (w 0xfee1fd841a8663 0xf24435822f04fd 0x3bfc639835112ee 0x19ac5cc48a785e2) (w 0x24e45e586f910ba 0x3bf44ee871d1646 0x26d64ee8387121a 0x14444da85f713ad)) (q (w 0x106c2e988a713b6 0x3a4577805312de 0x22fc4c3847d121a 0x18c4de86cb01aa) (w 0x229e06780d710a2 0x1a942558e3b0591 0x2a605489d08957 0x2b824dac1b31c61))) (q (q (w 0x155c51a4a378942 0xd8e12a8362959f 0x2a9202fc40100bd 0x14c3984b9989f6) (w 0x16e265bcc191d52 0x38622dcc63f033e 0x6f267dc3230516 0x9c413241bd98b2)) (q (w 0x1b3c28889a284cb 0x268e2888d2684e3 0x31661f4806d0839 0x357a08cc6fb0231) (w 0x33e44a683750d0e 0x25640d18d3f0e16 0x32445888bfd101a 0x8aa343c119125a))))))) (q (q (q (q (w 0x253407388d502c2 0x28e44ab870b19f2 0x2ff440689591922 0x1b5c6db895f0232) (w 0x259423686868233 0x46651c89570232 0x8ae0d181611a91 0x255451c8a4d12ad)) (q (w 0x2e436341198232 0x3b4772446d8176 0x258a343c11912c2 0x39c27846c7816a) (w 0x4647238960901b 0x1b60368b5092af 0x29da4afc3710f11 0x2b3c4aa4a398336))) (q (q (w 0x4644b0895309ae 0x32c44d14a4d92ae 0x2594343894b12a6 0x258436488b3149a) (w 0x135c7c349a38232 0x268c0ac88d512a6 0x22ce459811912c2 0x145c5648b05194d)) (q (w 0x22cc4ab88f70a3a 0x161a459c52312c6 0x128465384cd899a 0x258477289571166) (w 0xb0a459c94d0232 0x1ba44ad8ce90036 0x4644b086871296 0x28a44338b810fd2)))) (w 0xb0e05a896310ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(4,8301958157964865077381),(6,119860593524869),(7,98966516703367),(8,163),(9,119860593524871),(11,119860593524883),(12,1573027),(14,10920940892388331790341),(17,7932757550916841644097),(20,127557309087877),(24,139104664338552),(30,138555177050236),(31,4685909879624235917343),(38,113260906135695),(46,963850594338021462),(47,1044962121102794887),(51,1491011),(54,1044936280432255109),(57,1013418780964233361),(62,262466260059102798556430442500),(68,1080990365681393769),(72,68010231751047860704125064),(73,47522051017484428944849675546907615249),(74,130857387352233),(79,762608242948684792899551109140),(84,963870937718767702),(86,15827675737901775355923),(88,139103321989303),(90,16980017204),(92,100067639189659),(93,14363025563),(104,9002857885867424587923),(130,386578382959305066761281567924922548912145),(133,1724914395572043808),(134,77075699505508196780597405),(139,1032478869355378396349382189109),(140,16711581748),(141,995397782834733202),(143,1148557009375109282),(144,76775681921134051743604901),(145,1148557009844371552),(146,1335399),(148,36573843384974869593858077),(151,314473646016437487651898409001),(153,3456759799952514301659015063176339587286056964),(154,14362632313),(156,623988277804270929959699251340),(158,1720444884026351671),(164,38387195225417763256680495),(165,121510062096436),(166,1008892638194090080),(168,17114603727),(169,138546787041310),(178,106389641527148872808505361),(182,26643054691),(183,27381252195),(184,138554573168781),(185,13872496543863466238055),(186,80273342496881),(189,140204713058492),(190,139104396042404),(194,1747420847360221188),(195,1315079681447600132),(198,8560158544446459527330),(202,1062977068563013765),(204,810742502202318980),(213,262460819745340580137078677510),(214,10847144912193109417990),(219,76473634987712128990503090),(220,8301958167859664371848),(221,819750800968704134),(222,609138741132487128346504085672),(223,1035927981531652230),(225,71946858883413538964472055771764768809),(226,93696104699460626541748233),(227,20771641885506934479092479140827562013),(234,77078356160951919358484642),(235,127557309087889),(236,1319612968828518444),(244,1008926177124515936),(246,1013431426018992285),(248,1112492474403037348),(249,111225344855152482161336337),(251,314473344338429959794820833318),(252,314473344338484008488108744757),(253,11437445230550093045801),(254,102266259734690),(257,2150158270771006118243477641109550),(260,89464347848995859083894822),(265,8154397711225463095432),(271,623994324093756124721187102868),(274,51513588722093454341494791137673920548),(275,765085332285368784425711026229),(276,299617156655956188533417549841),(277,31133418816191216472104991),(280,62871743390167550533894278),(283,59244043621148172366184581),(285,860283745827127432),(286,1144046262788145343),(287,131402243891334),(302,114362498449543),(304,1139530566855147724),(306,1085469776657268881),(308,761165517469425716),(310,7121289990349184581777),(312,38388006841624609830600733),(317,16912916604),(320,77078356174462170967818414),(326,1130504673687797908),(330,596745436616959224265984860322),(332,1139511872942579848),(335,139103322202271),(336,1387141674136010772),(341,136905774579798),(343,1139547611097432232),(346,846777897163456660),(347,1837534626181881896),(351,9334921797192333410452),(353,933471776025380901056231669801),(354,170428463505446),(358,6715317457704702353462),(360,38388006850631808615440401),(361,1139510223473844372),(363,945879886451055143739728576567),(364,4990042273254063605149242020479144),(365,1148524020133961863),(366,59243748473242993550229637),(368,136354475982934),(371,869298094659272869),(373,136350113235064),(375,2454463750953809599518973396066321),(377,136903627645109),(379,16712081601),(382,2040039),(387,1396180759765016631),(389,130870721258093759498174490),(390,105016045478050),(392,8191210156572640796814),(393,864776898751397949),(394,13245334237813953413158),(395,2039977),(396,77078245480486929828659406),(397,136902486327429),(400,115463853326544816277217311),(402,51177732271744540592822693277680771078),(404,14020088509750529450013),(408,299616552193046382318341840913),(411,11363716799951167463444),(414,14020088508101261893661),(415,307041168527758110209454997532),(416,8892199939423304171679),(417,869298643609600157),(418,124826276857169123924820030),(421,16979255381),(426,1108010317802823878),(429,139102583586856),(433,11806479219254303629329),(434,9408974489714014150812),(454,67),(462,1148522920622260386),(463,1148522919883980959),(464,9408978989464948195503),(465,1148557008301383839),(468,38387564200849226951163935),(469,108203399286036679835312166),(476,8194407950801318875095517702299680),(480,14093884498193834369086),(481,93998668456996079970009126),(488,111225344864159681416273961),(489,8818588628804915822788),(490,262474421489161483201370275844),(491,8523125425466923597956),(492,1085495067304034440),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(505,7261909810680282510471119617310798),(506,1468229558850871302),(509,1044949476651892871),(514,8264852992934283845665),(515,1035945575865442438),(517,129755728085129),(518,5172623587974540044272982874644637),(520,8892402629996791210129),(530,15053020595190753755202),(532,923326993851793540),(533,1085495068713197741),(534,1148555359906750654),(535,932334193106534532),(537,8597223167181031047312),(538,986377388634980484),(539,1139540463197888669),(540,68010121102126211715170406),(549,123709957972109),(555,1697926882869567526),(558,1468229559052197894),(560,1148557009174118615),(564,4686036011203080978492),(566,619044377583625476289812922523),(570,1035917534291869828),(573,1148548761293283526),(576,3568263527607189246879915393821370851401130001),(582,932352885542494341),(588,981899629007347752),(591,8892253978219175354504),(597,421971238869983582446028649446191353225260),(603,74357940935341589365407891),(604,2576153250165031468994611160416276),(606,1139543211641372845),(613,123709957996637),(614,1013430876867526855),(615,136347294294101),(616,116009349562505),(622,9002839869819178000541),(627,15385147559110341468186),(630,114361021636748),(631,15680241429891399680048),(632,136353804615732),(633,8855473082259047522356),(634,11363757332347545362452),(635,123709957054545),(639,20771337609745775615891122542405337132),(657,139104395624500),(659,138553499295900),(661,15101313231),(663,122408425186410819356295234),(666,1144031963700273247),(668,106389051208812818512216095),(671,122407650373614628820762655),(686,1013430876330254481),(689,1139531116677685405),(692,15101313105),(694,9408965512752537133215),(695,628947897750361596845895565510),(709,1013430326641549469),(713,139104395690171),(715,1391682108208373813),(720,129757942939812),(723,6287861445940965755745994382024722),(732,886400735609443500039457857577),(733,1135039063399170237),(735,93091568047714663261249556),(736,74357830281905344559308966),(737,13208949690512576405571),(741,1071984270166769830),(743,12148088979),(744,76171329727821077353734340),(751,9408920465212465315952),(753,1148557009375387855),(756,140204713124072),(759,314473646680628390387004538942),(760,15089914069593136472110),(764,1139548710608953513),(771,37783285587326621494714400),(772,14647097636781151133702),(775,4650267540636908862637956756983412243779043378),(777,2039971),(778,138546787311701),(779,12349145109),(780,807226369962101599172454383657),(784,33853944816841031409844268),(785,4575283464424686731308),(790,76473561187221733714968733),(791,1085495067303870637),(795,1135039063399170220),(802,2576175535806559587752570792615984),(805,9334921797192333410463),(806,311994441502579288907440308268),(812,1148550411634614491),(815,136351724249208),(816,1144046262788219086),(817,1080995317645164718),(818,1013422626704695429),(819,1144045712428351662),(822,2576175538828136249009048058765332),(827,124826276857168573564903465),(831,139104865665144),(835,12282396724),(840,8855405528265039667252),(844,1139537712271237289),(851,76171329727821077353644228),(854,1022418282630906004),(856,1103486374659940518),(867,12080611380),(880,7748791630851859145610763730280496),(892,4686036011203483729982),(899,38387933216799342725619750),(904,1148554810553598136),(905,1013429776952729684),(907,16712007864),(908,136904767438888),(912,37783470270965980770877486),(913,1335416),(914,14093884494344268242975),(920,131951194325124),(921,172884214037719771400932070998304895778876),(927,1711436585126035516),(928,12282003540),(929,123709488226449),(933,139104060407996),(934,9335151509363181977757),(935,1148536116574019782),(939,114852565098911132446728221),(940,1720444884026638398),(941,38387453479834795660148768),(946,140203706269886),(947,14093884498192089202719),(949,963869836059918422),(950,3481897),(951,1787965337157812228),(952,1121526065158439108),(953,15237379929192672763923),(954,72543851202622698260660254),(955,77078097897519443577815218),(956,126035128903311657187844116),(957,1544804497485185079),(958,3514653),(959,3547445),(960,15237542063728671211558),(962,139103322202327),(963,886458764233279465124794916902),(964,1751958533056086060),(965,1769972931565568044),(967,3252501),(968,14056914437307206393894),(969,4686022490505305563183),(970,3318043),(971,134705074331846),(972,1108009217821393103),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(979,1067480668995952776),(980,139101979844796),(981,3252519),(984,1148555905367113890),(985,3547433),(986,2150173130585465956269840052797468),(987,6936804533561963102321),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(994,77077913371529709148717215),(995,262463237744553761983627837444),(998,279808000370424893023302664236),(999,8265123243004034752597),(1001,3137847),(1004,314470925970277392872976605222),(1005,1884323),(1006,14093884489946423025695),(1011,1315111018065862660),(1012,3547457),(1013,3318087),(1015,3318111),(1017,126035018231867610875183154),(1018,4817127040286137966448878706248486562033737734),(1019,14610298737421724516418),(1020,544759511306613043529272934545),(1021,13577312602189103489072),(1022,139103322169537),(1023,115759001155155279460712518),(1024,3449173),(1025,3514709),(1026,3383639),(1027,3449175),(1028,10671390774),(1029,3514711),(1030,136351522742324),(1031,7748766872050815134043690043424806),(1032,4464580473187998277652),(1035,756685010740740136),(1036,80273342496852),(1039,3514721),(1040,314470925933343350887830331423),(1041,9408979006508989161634),(1042,1134987379439861884),(1043,1143994578694602878),(1044,172884213875445638383925584918761343156265),(1046,314473646274736963220564008998),(1047,3481959),(1050,609139345890729511514843496616),(1051,16175079593),(1052,37480722203628425615786028),(1053,11843381719552337100862),(1054,140200686117036),(1055,7933050310181522538548),(1056,8302030241949530955840),(1057,1117015860943970389),(1058,140202162659535),(1059,1148541614467727558),(1060,3481969),(1061,123709488234655),(1063,124826092412252981700476978),(1064,963850593599782998),(1065,819735405523927094),(1066,1035908187637710950),(1067,1008886589873487968),(1068,940931148534693700615275003949),(1071,3121529),(1072,990895282651873427),(1076,12282003542),(1077,1139511872942645421),(1079,77078356151939224357576866),(1080,963863238788849750),(1083,15790975927630359339028),(1085,14130714927699797540944),(1086,299617157098853693286259228704),(1090,1044962120297414791),(1092,711647912471830561),(1093,1116993873329234040),(1095,132506655056079),(1097,1000352269977598010409617891360),(1098,1121499673456427156),(1099,26296534901074886576562205),(1104,139654150996065),(1107,5152261932373729546321066820509760),(1110,11437373174605322534943),(1111,123709958004941),(1113,1085473075393536052),(1116,1139534415615606868),(1117,314473344264642967556124311583),(1122,631423777865749263454431338653),(1127,1139516819939541151),(1128,8855419053362740609158),(1133,1139543211976859805),(1134,711649014467035166),(1139,1085494518890553540),(1144,140202833838295),(1146,1148557009576632508),(1148,1441187618040832017),(1149,132506655137927),(1150,139104395993264),(1152,8892375602350572232840),(1153,314473344338484008487437615135),(1154,419247152002633912475140212974033521770502),(1155,132506252460177),(1157,14020097521897922011165),(1159,1085473625350774946),(1161,9408924972109419520162),(1162,2509137402431952530861754630559688489200705589),(1163,37783433390982034291671069),(1164,1080987620258488526),(1165,990895282651873413),(1166,11474726029915203174432),(1167,140203840512220),(1168,4685968444011913281567),(1170,3651220003732659028513435479777312),(1171,76171182117835839548760197),(1172,314474553264218049226603929629),(1173,7896143325533235085445),(1178,1117012568181407864),(1184,12080586869),(1191,77078356178955873983930530),(1192,132506251755653),(1195,15033860148),(1198,1148550411634393254),(1199,117571946960034927953240108),(1204,16712081623),(1205,76473561092631299072917666),(1211,139101174407344),(1216,4685765761687045447712),(1217,37782068102212808392048669),(1223,11363487112520941248532),(1229,136351723847800),(1231,11437512786193771020319),(1234,1148550411701575856),(1235,1950123513998663730),(1236,132506252263620),(1237,1724943532630138930),(1239,38388006990255492161773599),(1241,1116972980930379896),(1242,70126220802706441380372616),(1243,38388007003766291043885087),(1244,1099008067021627588),(1245,1085498367651094733),(1250,1720444882952609847),(1258,140203907670214),(1265,96716463925156081685487633),(1270,113945870693639722681868329),(1276,139104395755684),(1278,8486204891529061244949),(1280,14610298723676822274079),(1282,1044958822367002760),(1289,11806208974138932191261),(1290,8855473083358559150134),(1291,123153423196244),(1292,15034138745),(1293,123159664599125),(1294,14093884498194169839678),(1295,14093884498192558907423),(1296,38387896201687066527186975),(1297,113945612398711185963671590),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,14056855885013754445856),(1302,1071984270166614182),(1303,1139534415614607388),(1304,14093884496544365289527),(1305,309519165997544756919495245870),(1306,123709957767220),(1307,140203907621023),(1308,15503908903),(1309,1396180759832092725),(1310,1148557009576886492),(1311,3383679),(1312,14056991010045139886135),(1313,314474553264204533479919493149),(1314,314474553190408551085539557407),(1315,8859058206),(1316,101712879157288),(1317,1148557009912430812),(1318,17114234932),(1319,130300450308180),(1320,16712007861),(1321,123709018464415),(1322,869299742987010207),(1323,1724945185656176744),(1324,1148557009576755388),(1325,1044958821762605192),(1326,19275672069133640936976286897315938316),(1327,1396180759362314278),(1328,139104933036264),(1329,140203236073607),(1330,2150173131189928875084353894891550),(1331,111225861386506744732450857),(1332,101712879058984),(1333,299617156655956188533887336477),(1334,111225640025578959729721392),(1335,11400551742402673942569),(1336,36572293687334791633207316),(1337,3416405),(1338,1139544862318411972),(1339,15503909030),(1340,314471831225602389870454898708),(1341,14130642861308592652320),(1342,139104933036216),(1343,945862058669541020986787151934),(1344,11843381719550726250551),(1345,314474553190408538990575878175),(1346,1085495068646228104),(1347,2629943),(1348,16712081592),(1349,9408924972108614017186),(1350,869299742986715220),(1351,1085473625686319273),(1352,9150566960191495086200),(1353,16175079644),(1354,11363739315200122454036),(1355,1139548159779184797),(1356,3023207),(1357,139104395952316),(1358,262470492037476332793191841836),(1359,15385147558008749203492),(1360,421967749017621098016838501415330152333316),(1361,16711606453),(1362,14020097521899533074524),(1363,77077913330993465621053602),(1364,968383332164452484),(1365,8892393607403165769904),(1366,1148524020201029791),(1367,314473344264642967556929617951),(1368,16712081577),(1369,123709018398917),(1370,139654620700759),(1371,76473561115149296941154461),(1372,81919253839900),(1373,127557107761288),(1374,105015844151461),(1375,3416373),(1376,75566055071188231870718099),(1377,1139543210634739869),(1378,11806208974137992667153),(1379,1711436585126035507),(1380,8302039254097393516596),(1381,4686036011203685048382),(1382,3449209),(1384,299616552193046385068060434461),(1385,2454463750954141672437497559515153),(1386,3383655),(1387,1144051206965936168),(1388,14093884494344469831742),(1389,1139543212849692880),(1390,9335052421375286984858),(1391,140204444647608),(1392,140202833739935),(1393,139653412757623),(1394,77078356138414129341022365),(1395,14020097521899533074492),(1396,4464391319254735290388),(1397,1148553159809392795),(1398,14093884491595690663998),(1399,8859074590),(1400,1144015470958985270),(1401,11437512807084491972649),(1402,9408884439714182652111),(1403,89464680079549715785760804),(1404,309520675531348156986790510623),(1405,3121461),(1406,77078097879507244292989134),(1407,11400650854583918886972),(1408,37783212016539602115731488),(1409,114852565098911131306205244),(1410,68010268689594547740885149),(1411,2576175539735826751410799137669158),(1412,38388006895667805359087654),(1413,96718677764131257546350633),(1414,1099005867595538637),(1415,136901613486132),(1416,136901613240372),(1417,11400659830442998251558),(1418,136905708339384),(1419,314474552304843223513463832608),(1420,3121473),(1421,5172633493308611860998267505803408),(1422,101165606961285),(1423,9408924951217289207970),(1424,38388006873149807557795872),(1425,139652339015799),(1426,309521886338902304169849667620),(1427,11363716812595618291732),(1428,136904768676021),(1429,2271904730338006202848682145497134),(1430,1148557009711120606),(1431,38387896201690914952200230),(1432,7261870196599025378302320429162534),(1433,140204712927451),(1434,38388006751547119590703133),(1435,1139514621721690274),(1436,14130768977492932526140),(1437,11363716799950899028004),(1438,15385147574505182167100),(1439,11437553318590417354790),(1440,139103792021709),(1441,76473634987712128386293907),(1442,11437512784544503603238),(1443,9002880403865561612461),(1444,11437553318590417379366),(1445,1139514621251829917),(1446,2576165636820860997555478229082153),(1447,1099005867595431973),(1449,1148541614736023735),(1450,14020097521899197399100),(1451,38388006895662307465281567),(1452,8892199939423438389405),(1453,1148555359436914878),(1454,16712122600),(1455,1116968032187777040),(1456,93696437024583479422476329),(1457,287221736446443471758726266900),(1458,1085498367650955437),(1459,1396163717401862197),(1460,869298094323564692),(1461,11437373174605322436639),(1462,309521886338974364513270726688),(1463,1711436585125765173),(1464,123709823778911),(1465,7121271971551219277981),(1466,129757942939685),(1467,11806208975237504294929),(1468,419247152002633912475140212972383449022470),(1469,1139516820946288807),(1470,277331515939624790701357154348),(1471,9002857885867559002276),(1472,3547447),(1473,12953493637),(1474,7748358370276404975144018973212782),(1475,869298644079460514),(1476,851279847053607069),(1477,123314344747336099095494722),(1478,314474553079777614144219832368),(1479,1148557008704381135),(1480,21104029996757999467943174895263260718),(1481,1148557009711120574),(1482,8855148793948214386743),(1483,314474553190408551085203972127),(1484,14020520861364286070892),(1485,292173496603584993958035767328),(1486,14020088509750529458227),(1487,1878069769794920477),(1488,936828446616682629),(1489,756683909819277361),(1490,93696104744499372399837215),(1491,14020088513050473570349),(1492,936835043887792261),(1493,12349415572),(1494,1076480171736342663),(1495,1693481561117081716),(1496,11437373169107428777991),(1497,828761849185075333),(1498,35062058781549237465686036),(1499,2398355982998929981472),(1500,1044962121035686024),(1501,11363757328498919055401),(1502,1013430876867526815),(1503,136905372655799),(1504,14093884498192089227295),(1505,1085498367650930864),(1506,2039992),(1507,11806353092076257116189),(1508,7121298997548305105041),(1509,13872514559911377379369),(1510,9408708775686396199057),(1511,11363716799950899027988),(1512,14093884496544566927454),(1513,11437553347727743967282),(1514,3137895),(1515,74357498236005667501949096),(1516,5172588922931881048809895034667170),(1517,172884213875458018691234231915361341915180),(1518,8523409190181498421300),(1519,127008694296791),(1520,77077839413399036888367252),(1521,9408965501208202059959),(1522,1032478869355459468289835941907),(1523,9408979023552627327135),(1524,136902151168181),(1525,314470321470415540720478142508),(1526,2393604140929220606014768808468521),(1527,16712122552),(1528,33854018585804027250196524),(1529,1085495068646211720),(1530,1098979476296319109),(1531,14093884498192089145375),(1532,12618104422856248574003),(1533,2576175538829575279709225532833823),(1534,2039991),(1535,77078356160953570572337314),(1536,96718751479049957876768785),(1537,114852565098911130903347229),(1538,16980385997),(1539,1139547607875911861),(1540,2040001),(1541,8194385665763478767783038652121132),(1542,1396185707835744309),(1543,132506252402895),(1544,123709018448029),(1545,123709958086813),(1546,123709756727453),(1547,136904834941012),(1548,12349317253),(1549,287228385649131817761157406740),(1550,75566165760667020611018909),(1551,1044962120432017574),(1552,1108007568553951367),(1553,139103322226907),(1554,14352044306644888551455),(1555,8523251547150365376687),(1556,1135044007711178792),(1557,103364630306956),(1558,16912425077),(1559,139105000104124),(1560,1080990362929848404),(1561,9076843046387410083975),(1562,1022420481855627428),(1563,123709958095053),(1564,140203907670151),(1565,76473118397796776538341508),(1566,1148524020133806237),(1567,8892393607402226122927),(1568,1085494518219325606),(1569,106115220627517),(1570,1085473625417883821),(1571,114362363207689),(1572,9408979015304142626978),(1573,11806208975238309740589),(1574,1130537662727880868),(1575,1445722007819239479),(1576,299617157098853683939135225864),(1577,14093884496542821785631),(1578,1085495068646211729),(1579,1135012671898640540),(1580,127557308850309),(1581,981902929958592674),(1582,1044962121102721159),(1583,117659959279749),(1584,1148553159608090783),(1585,9408965512753543241791),(1586,1080943079768596521),(1587,38388006850642804872568861),(1588,2576175540340363448195508410384416),(1589,96718751334932020552007711),(1590,77078355904215403845820578),(1591,77077913376038258994585762),(1592,8892380099902751432838),(1593,1139543209829376162),(1594,1080943081043664937),(1595,1085494518890414216),(1596,4685855836428371927069),(1597,1148557009912316094),(1598,77078282265861195648344226),(1599,15101296735),(1600,1139516821281816738),(1601,1315079681447600137),(1602,1135011022027219100),(1603,11437553330685045284895),(1604,1724948479962562591),(1605,1044962121573073063),(1606,15100272733),(1607,14093884498194169970750),(1608,16711868600),(1609,299617157098853693286393544736),(1610,9297978754048064987190),(1611,77078097884006443725979810),(1612,9298194926832661831741),(1613,1085473625350619293),(1614,111225344855152483302244369),(1615,14093884496544566927422),(1616,14093884496545103724606),(1617,981897982156251301),(1618,933445177517486532621052477519),(1620,16912449623),(1621,631425893670432554441829171358),(1622,8855473082259450224692),(1623,420610109544301462175157514935315024281644),(1625,1085491220154384591),(1626,139103322226845),(1627,1080973324325200008),(1628,9408708773486836072605),(1629,9002857885867424759941),(1630,1148557009710989502),(1631,11806425149670160670752),(1632,15570878597),(1633,1396163717401862163),(1634,1148557008100319422),(1635,77078171589914098054824056),(1636,13577880060690558484528),(1637,15101296785),(1638,140202162667727),(1639,981897982156210240),(1640,15348154987920413311017),(1641,38388006850631808145678353),(1642,936845490053587077),(1643,1144046262788169905),(1644,932341889620869256),(1645,11806425167262682431505),(1646,792358399828260159625506553904),(1647,1589840493758890039),(1648,1711506404651393084),(1649,14020088509750529458235),(1650,9408965508355497582782),(1651,14093884496544902029359),(1653,14020088509750529499195),(1654,11437841578103627202598),(1655,9408924972660920287408),(1656,9408924972660920426672),(1657,1148550411634589886),(1658,15973802199),(1659,1148550411634622679),(1661,37783285587326621763166240),(1662,134702322122836),(1663,139652406214782),(1664,14093884494345342009403),(1665,77078356160951921505910838),(1666,1099005315826131108),(1667,1044956623343747208),(1668,8744625990132632584365),(1669,8892402629996657107120),(1670,981902380337037398),(1671,9408947493957323702462),(1672,1117025212765765648),(1673,864795044384989340),(1674,92367097700392),(1675,9335169515514481582200),(1676,314466089898014505589604278304),(1677,1860056471401144375),(1678,77078097884006443927306402),(1679,4685909879623765975069),(1680,8892393616749887086768),(1681,1396163716931960851),(1682,1117025213370474616),(1683,314474553190408538990576066592),(1684,101167217647749),(1685,139650191532151),(1686,1044962122311065735),(1687,1004420922860011550),(1688,1085495067438268552),(1689,1085473625552068770),(1690,16174915760),(1692,9297978721614351212598),(1693,108202698242201285109932073),(1694,1080983771162443888),(1696,16712007863),(1697,31132238211059700178690080),(1698,609136625549358428175966994566),(1699,106115020169378),(1701,9298240003512342618217),(1702,14093884498194169970782),(1703,8892267488468435869836),(1704,117659958976631),(1705,140204444647656),(1706,136353804632183),(1707,11437445232199360462895),(1708,8855473070164419616798),(1709,140202431144134),(1710,14020088513050138124341),(1711,14093884498192558989367),(1712,15101190303),(1713,123709823770783),(1714,14020390286112150470763),(1715,12349243537),(1716,15101296847),(1717,1035950524204638342),(1718,9335137974922786513058),(1720,12349513861),(1721,77078356138405333248000157),(1722,828754701083639848),(1723,8560302678328783331490),(1724,1085495067304034468),(1725,134156593717453),(1726,17114800312),(1728,76473782561670216627486877),(1729,1085491220154261661),(1730,101165607035013),(1731,72846562344937013604958389),(1732,14093884491596093440062),(1733,828762948898160788),(1734,13577312602188096593959),(1735,12349243527),(1736,135805256892580),(1737,1148555360108077246),(1738,16175079643),(1739,123709488210079),(1740,14093884498192559169598),(1741,76775681939149551442460846),(1742,8560329705974398263431),(1743,1148541614937465022),(1744,16175079646),(1745,140202833838287),(1746,8892344074404871176244),(1747,1697921934396112934),(1748,9408965512753745240223),(1749,132506252460252),(1750,38388007003775087808012329),(1751,100617462030484),(1752,631422266597870850167654506658),(1753,11806353092075787255839),(1754,140203907670231),(1755,140204444647665),(1756,119860593524820),(1757,1148550411030225055),(1758,99515802632276),(1759,2474746160557239841457292339200020),(1760,9408924967160140628130),(1761,17114833145),(1762,990895282651799685),(1763,123709958094993),(1764,1855549574849921128),(1765,86321663098964),(1766,1071984270166909094),(1767,1108018014988288207),(1768,1148545463832297679),(1769,103366241099924),(1770,1148555360108077278),(1771,8892402629995650343087),(1772,17114800369),(1773,136905574121687),(1774,628946386445513125418786996417),(1775,123709823836367),(1776,140203907670182),(1777,139105000104156),(1778,140204713058524),(1779,1148548761964372158),(1780,1148550411231813822),(1781,140202833797328),(1782,16175079557),(1783,16712007873),(1784,1139543212446990500),(1785,114362497958021),(1786,1139534415481462938),(1787,93091568137790504300855325),(1788,11806488200064071442464),(1789,628949710511852173540000514204),(1790,140200551833772),(1791,1148548761964232863),(1792,1044962121572974728),(1793,140204712665261),(1794,108202919607636518030991401),(1795,139103322087612),(1796,123709957972125),(1797,139104395993245),(1798,657599221734514785),(1799,132506654990512),(1800,1144046262788145329),(1801,631425288912419899384035377314),(1802,1148544913002610895),(1803,114362497933417),(1804,35665710034617308832743456),(1805,2040054),(1806,1139543209829343394),(1807,2089209),(1808,314473344264642967556124303377),(1809,4685765761687045447728),(1810,132506655138007),(1811,314474553374930038865783070751),(1812,11806488200064943972400),(1813,132506654990502),(1814,9408852908469007302810),(1815,930995593272624374633192104022),(1817,139102583701558),(1818,1396185707164516383),(1819,13960265861),(1820,1148524020133937318),(1822,114362498449541),(1823,314473344264642967556124303389),(1824,3568273057008844520987282489614878585668354080),(1825,14020088509750731038780),(1826,117660630065216),(1828,123709689569415),(1829,136353804714048),(1830,14020088513049064284205),(1831,136350716928040),(1832,131957436235919),(1833,16980582583),(1834,1855518784765788208),(1835,14093884491596093415511),(1836,1099005317839356037),(1837,2576128491667288936085707345477676),(1838,139103791972557),(1839,11806488200064943783967),(1840,136905708437745),(1841,139104932921559),(1842,15938558905564990767164),(1843,2535600817613557656686692804059165),(1844,1116979029250982008),(1845,89464975227449398050234376),(1846,123159731798112),(1847,11806208975238309601309),(1848,139103657705574),(1849,8892344050210917433480),(1850,136347495702615),(1851,139103322112157),(1852,1139537164662710374),(1853,12282404997),(1854,1148557008301646014),(1855,15033884793),(1856,1400686012485501032),(1857,932341890560434312),(1858,16980582615),(1859,35665710025607360463233053),(1860,11363577191111095369757),(1861,127557308653639),(1862,1085498367919587473),(1863,11474383756343523115049),(1864,126458266435614),(1865,8855473069064907989020),(1866,1950123513998663733),(1868,111225344855152482161532969),(1869,1724943532630138933),(1870,38388006967746290789048373),(1871,314474553079777614144354091056),(1872,8560325195772399239301),(1873,36574359997418663529865269),(1874,1697921934865915954),(1875,15385435801578570661908),(1876,12349235336),(1877,14093884494345342033979),(1878,2150098843603716459575852614696964),(1879,11806425149670295044137),(1880,14020088509751603486811),(1881,1396172513494884393),(1882,6288309606533677355386499949305876),(1883,14093884498193834369118),(1884,4686036011203080994878),(1885,11806425149670295044141),(1886,11806479219254303899693),(1887,933444573054567718107344601165),(1888,14905541226988472623148),(1889,9408875411621321023656),(1891,14905446628856175190060),(1892,287221736446443472858439221268),(1893,981897982156128310),(1894,8855473088856117289024),(1897,1035947774888738918),(1898,9408708777335999340706),(1899,1148524019999645858),(1900,77078171666480788405477496),(1901,981897982156013608),(1902,8154397742013869072520),(1903,16712106167),(1904,59243416400319521383055493),(1905,14020088505352482988085),(1906,117659824758836),(1907,3568538478916091037698768639644746277009375238),(1908,14905446628856040955950),(1909,6198808639032118452264),(1910,115457101795695841048535087),(1911,990895282651824275),(1913,15237582609869884022815),(1914,869299743725289634),(1915,9371648620262064889941),(1916,111225344837137533896097839),(1917,4686035998006323879967),(1918,869294245227544712),(1919,139101174407337),(1920,115457101795695841719599151),(1922,945882908765622199109221318703),(1923,111225861386506744799698991),(1924,63473212919793457863606151971569352748),(1927,623994323909180582197724250245),(1928,1013422629388877957),(1929,9150598491985956544632),(1931,6936754980772325261445),(1932,77078171598925696362324088),(1933,6789217066326187851933),(1934,132505782591621),(1935,1085491220020060319),(1937,3023169),(1938,9371765736939972976680),(1940,172884213733441533455185132102504478523436),(1941,623995533130310265680986349732),(1942,1013431426018943123),(1943,40878649500611398897027081660515287202),(1944,16174915748),(1945,9408956494009484279928),(1946,9187577558970179502192),(1948,7708078258235267946324730235494450),(1951,9150598490336890830968),(1952,589388334651804284785403324724320158236678),(1953,1035927981732978822),(1956,2535563671855448907461402672087084),(1957,132506252443853),(1961,11437373174605322559519),(1962,126456051982423),(1964,111225344864159682556985361),(1965,7181353014),(1966,1693419988264484917),(1967,2150098845719631841347876782391300),(1968,1715937986401435752),(1969,115457101795695841719476255),(1970,9150598493085333971064),(1971,111225344855152483302383633),(1972,115457101755155197461012511),(1973,136349240860792),(1974,864792295672897600),(1975,1139547610358267958),(1976,136905574121655),(1978,132505111412869),(1980,11806479192865823432752),(1982,9408979022452780179613),(1983,1148557009710866622),(1984,1013424827337719824),(1985,9335065932723052150824),(1988,127558516908165),(1989,1139543209829433506),(1991,1950128462002315317),(1992,8855247895680609230900),(1993,124826276857169123925016614),(1994,1715941281379049525),(1996,134155922120837),(1997,314470925933343354736255344681),(1998,63473212966837899587181743815665393708),(1999,413521845775871021164353986589),(2000,614073270296354555388532006941),(2001,5132046388157991857502107972534434),(2002,9039904516195933970589),(2003,1085497268139057319),(2004,2576165636215955190222519139557405),(2005,9335174033410109112488),(2006,15101255887),(2008,1396172513025081382),(2009,136901411995702),(2010,77078356160951372085706926),(2012,139104999809181),(2014,37480722203630075017445420),(2015,7084410015749225414812),(2016,11363577191111229612061),(2017,123709689569413),(2019,15827698258648691277843),(2021,139101979517073),(2022,314474553079777614144354091049),(2023,7121298997547835343005),(2024,1148557009912176828),(2025,139104932782264),(2026,14093884498194371297374),(2027,11363739317949035880468),(2028,111225861422538290866479152),(2030,8892371088853595127942),(2031,16175079519),(2032,115457101755155196991250463),(2033,139103254085719),(2035,127558852304982),(2037,136348301197342),(2038,136905708413112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613037 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c342ec8e2512b1 0x250426b89550586 0x255c4a586e912a6 0x258452689650d0e) (w 0x2534459892d0232 0x174c4738ddc8587 0x23541c388b39d72 0x15640a58453089a)) (q (w 0x25546d28c0f1592 0x1a1c4a5895309ae 0x148c4b18a350a5a 0x29344b2811912c2) (w 0x2b4a0a5c9570586 0xb0e374837302ba 0x2bf2291ca4d12c9 0x52c34848e78862))) (q (q (w 0x4644b08ee50a46 0x316441f87988d23 0x1c146ce8bdd0ade 0x16544a984d712aa) (w 0x4644b085d31f22 0x148c3a8814b12ae 0xe1c40688d4907f 0x148c41f880d8df2)) (q (w 0x1a1c4a586910d8e 0x2032348c11912c2 0x252c3488cad09e6 0x4644b0814b0d0e) (w 0x161a348c5230d8e 0x19ae23e866b1732 0x46434883fd09e1 0x2d4406896289e3)))) (q (q (q (w 0x148c65686871296 0x25840a584f109e6 0x1b2c38640b58232 0x106a08cc6e3137a) (w 0x10042f280631c92 0x18ec51989d109be 0x52e4ce86410c86 0x1746e3804b0425)) (q (w 0x19ec296847d114e 0x21441d6814b0ea6 0x1c743a880cf01ae 0x216c51f82410dc6) (w 0x28a455288631092 0x26f4288811910ba 0x287a109c0d5117e 0x243c470896f1fbe))) (q (q (w 0x13c6178890d0682 0x13c4194821313ad 0x217442d8a29147e 0x26f428886cb0232) (w 0x2e12109c0d5117e 0x2a9439e814b063a 0x1b8c365885d1452 0x52e38e89bd0a22)) (q (w 0x21740a58a290651 0x214417882130232 0x144436580cf01ae 0x46606a88bf137a) (w 0x24e44e881b50319 0x24342e985db0baa 0x1b2c52b81188297 0x21440a586e3137a))))) (q (q (q (q (w 0x28208cc0cf01ae 0x9fc248809700ba 0x14541178d0d011a 0x3bfc1e4886b0a36) (w 0x1b741a8897712d6 0x2434334811904f6 0x35c42880d505e2 0x23ec4e8405d819e)) (q (w 0x2a3c10989390bb2 0x28a439e831d079e 0x144438e84f110fe 0x1744eb8c7304f6) (w 0x35445f82f1121a 0x1b2c06780d710a2 0x39ec434405d937a 0x355437280a8812f))) (q (q (w 0x1ecc11240a993b2 0x2c7a08cc19d1702 0x387447e414b85e2 0x982109c9db031b) (w 0x3014112cb3302a2 0x1d94186868a8923 0x34342ad8655091e 0x189461785150a36)) (q (w 0xc36393890d1bc6 0x3f5a0a5c14b0169 0x13ce06284f18676 0x1bfc32785951069) (w 0x1a1e2a885888a47 0x16da348cb870169 0x17ac637446388c6 0x68c4e846c78942)))) (q (q (q (w 0x145428d8d0c901b 0xd461a880b4906b 0x20fe2a8855b1a19 0xdd40d187071059) (w 0x16542f0842a8e0f 0x1bfc39687628857 0x235628489ca914f 0x119c54e8f0116f9)) (q (w 0xd0a47bca1d0eaa 0x159c6634343872e 0x24b626a89c6872f 0x250607180dd0e61) (w 0x34f24a5cca913b5 0x239a2efc5df0a56 0x2bec726494d8ac2 0x1245f949539776))) (q (q (w 0x1262508ab31ad6 0x271a4aac235037d 0x154c60e49578696 0x281c26d89c692b3) (w 0x974398495b9812 0x213a12ec0e107fa 0x2e5451d44ab8956 0x34f2427c6e901ce)) (q (w 0x37ac3808495129a 0xcec57f496193ca 0x145c4e388c709e6 0x2bfa4b1c6cd09f6) (w 0x1b34279833b0a22 0x68c511870c92cb 0xbec4a180891347 0x27bc1f686e9196e)))))) (q (q (q (q (q (w 0x28d64b289c69447 0x161c2078a23118e 0xff4366854f12c6 0x28d2207c7fd1412) (w 0x22471349638e3a 0x14b42ac807511d2 0x258c4638e091446 0x282c38e840f18b6)) (q (w 0xff41fb8a0912c2 0x279436680110ffa 0x275c26b89c6881f 0x1c32207c40f12c3) (w 0x306442d82fb0112 0x258c3988a25118e 0x38450583870592 0x356c50488e901d6))) (q (q (w 0x275c3fe80e717be 0x1b3437489c709ae 0x385c3864963850a 0x1994006885b0912) (w 0x3844278731144a 0x39c36686e901d6 0x282c38e8965118e 0x12542ef484f9412)) (q (w 0x275c3fe884f1bd6 0x2794207896309ae 0x3024503895b138e 0x3840758730881f) (w 0x2584427cd710bbf 0x281c20780b505e2 0xbc4427440f9812 0x258e1448be492b7)))) (q (q (q (w 0x1cc2511c07f0461 0x249a51ac0f301de 0x17cc4da4a4d8bfe 0x3b44b045f385c6) (w 0x3024503840f12f2 0x9d4302806c881f 0xa5416c406d85c6 0xb667b08ae6852b)) (q (w 0xb8e2f583fd0051 0x12846bb86670d19 0x10c42948dde92c3 0x8743458667084e) (w 0x2c477a8391077e 0x98c79743bf8942 0x2d6438483bf079a 0x1d9435f81bc877f))) (q (q (w 0x1c241ca855717c6 0x1c241df8294837b 0x128417181bd0016 0x17dc4b0429580da) (w 0xa541c583911a66 0xb8c036800b037a 0xcec16c400b8942 0xb94005406d8d9a)) (q (w 0x1b9c37289d08017 0x9be137862e837b 0x1ac5f98c711e21 0xa561f38427000e) (w 0x13a42c7400b8016 0x11c47ba438b8b1a 0x12846ca800d0b1a 0x11c626b89cc877f))))) (q (q (q (q (w 0x2c1df462f93ba 0x14a4549400b881e 0xefe0588c9b1b2a 0x199e45f84d71179) (w 0x36e21dfc135077d 0x103a35fcd0d09ae 0x153c6d543bf877e 0xefe07683be8e13)) (q (w 0x3f9a0bbc1771e61 0x3bc21449618bd6 0x2702079c17701e6 0x10a20bbc9d109ae) (w 0x3cc09a80e901be 0x2e207800b077e 0x3ce5be8b6f1539 0x2a721dfc20b0541))) (q (q (w 0x39fa4dac3810712 0x143445e4a578016 0x3f8c4e74a8f8a0e 0x12de25b80169593) (w 0x16541fe83e90d4d 0xfae1f5800c8d4f 0x27a2567c6a11ab9 0x15444534ad3807a)) (q (w 0x196c201847a914f 0x127624e858e8807 0x1efa573c51f0e95 0x2b3c1524afd8666) (w 0x2bfe2ac8cb4959f 0x2d4645e834b117d 0x5d21c8c391184d 0x3f46c780df00ca)))) (q (q (q (w 0x46e08d813696b3 0x2dbe28e85170019 0x163a480c4a11201 0x1dfc43c8b5509f6) (w 0x13d25c2c32f0942 0xdac67d4b87865e 0x172c5d6841a972b 0xdd43364b998832)) (q (w 0x1b4c7ca8b548cdb 0x79c5be4bad865e 0x196c6f341e79656 0x70e14281c297bb) (w 0x1384221846703cd 0x9820f3cd5f0eaa 0x3400980170046 0x79c6ae4be38a36))) (q (q (w 0x21e44438b5519c2 0x19c377871d0386 0x79e368832f0582 0x2f964c3834b1309) (w 0x2f265e68ed51791 0x31720f3c37503cd 0xfa44954bcd9866 0x225644a80b49257)) (q (w 0x2e040e18bb11ebd 0xa1437a82c100ce 0x34a46c78022983b 0x8e17c80e101aa) (w 0x2d20f3c73503cd 0xe940aa40238046 0x20408640998132 0xf720aac099026e))))))) (q (q (q (q (q (q (w 0xa21d2cb6f1e5a 0x30cc20c4b6f9f86 0x3bac4a34c278802 0x1140288b989867) (w 0x110c5198b2a9733 0x33845b68e431462 0x1a5451f8d1b1452 0x2e5470c87df0fc2)) (q (w 0xb0403383b71642 0x2c861ba871d0dde 0x22fa595cc331261 0x23425cac987066a) (w 0x3cb428b88d18026 0x5c4684c338a3a 0x127460a874311a3 0x31661aa8bd68e87))) (q (q (w 0x28c2130c72904c1 0x159c5964c5d8fa6 0x1904519465b8cb6 0x1d2427488d098df) (w 0x31c639386d51fa2 0x292c5ff8631107d 0x2342653c90d0daa 0x2d8a654c5190a42)) (q (w 0xa5c25b4cad863e 0x1c7462e8c0c852f 0x3176193873c896f 0x19b2658c241014d) (w 0xdcc303466d865e 0x35a42a888d0996b 0x30ca24ec49d0b12 0x1f320a8c91f02a2)))) (q (q (q (w 0x10f633a867d087a 0x130a48fc25518d5 0xdd45b14c6b87c6 0x39241fd4cc7850a) (w 0x68c57b43fb91a2 0x33866a9894895ef 0x6524afc36b12bd 0x1c044734195842a)) (q (w 0x33a626d893a842b 0x3fb21a7c34f0169 0x29245e24cf98dee 0x34ce38583ad19f7) (w 0xbf437b855111cd 0x2d165c08b4491cf 0x34de49c84d5126d 0x159c3a784731659))) (q (q (w 0x136c4a2474f8e02 0x393a69fcd331a7b 0x32ec05a4d499a66 0x35246f5893a9977) (w 0x135c49b4d6f9292 0x25146b78d779272 0x2f7c4a64d6f9a66 0x19a422388451db6)) (q (w 0x135c49c87011ade 0x34cc4a28d491276 0x24e42ab85891292 0x24ec699894509ae) (w 0x35be49b89491a92 0x34cc4a28deb1aed 0x35bc4a184a11292 0x25126a4cd491276))))) (q (q (q (q (w 0x22ca6b7cd331aee 0x3b6c4a38453089a 0xe2c2c78f830a5a 0x234c1c387510b1a) (w 0x35246b784a11096 0x2514334800b125e 0x22ce6b78c0f1a66 0x25144598d151275)) (q (w 0x22cc6744d6f9a66 0x37326bfcd33128a 0x35b41e44d9d8bd6 0x2f42784d6d879a) (w 0xff42e98c589b4b 0x33d433084770e0a 0x35bc69989450112 0x28d262ccd490ea2))) (q (q (w 0x19842378c590052 0x174c04483fd19ea 0x25146a48d6f0ea2 0x2f7c5b74a359a66) (w 0x373626b893898b3 0x33c22a6ce430a99 0x28fc16b4cf18bd6 0xdd4433885b1702)) (q (w 0x2ef446942d78dde 0x385e07088169bcf 0x24ec49c80eb1bda 0x1c3404484db09ae) (w 0x1bbc4a289370d96 0x3b6c28d8f4a9c63 0x15546594e3b981e 0x195c6eb87609967)))) (q (q (q (w 0x391e07388d29baf 0xdcc3038a691921 0x24bc46986f302c2 0x1c2c4a380ed01ce) (w 0x34cc49882fd127a 0x1de636887789c9b 0x34da06ac0d50169 0x1bcc65a4d379c9a)) (q (w 0xa4e14980b49c9b 0x19ea626c6ab1899 0x2b22727c64319ce 0x242426284d9031a) (w 0xbc405a4e978696 0x20c6a78b4a85e3 0x3c7c2c58db91586 0x4745178909094e))) (q (q (w 0x15747e588d08b17 0x154c2c5811d145e 0x157608e8a2f1b8e 0x2d22c5c8451bd5) (w 0x62405a435986b2 0xbe617c80b48313 0x2d215dc2bb0169 0xd3405a42b98572)) (q (w 0xaf615e80b4869b 0x2d215ac2b50169 0x36405a46df8dbe 0x36e14d80da81b3) (w 0x2d2067c0cf0169 0x1b6405a40d781ae 0x1b7636e80b48db3 0x2d217ac2f50169)))))) (q (q (q (q (q (w 0xa3c05a42df85be 0xd9e14d8366851f 0x2d21b0c29b06c1 0xa4405a42ad855a) (w 0xd1e1a380b48523 0x2d21a4c3490169 0x64c05a418f831e 0x65e0cb80b48327)) (q (w 0x662181c29b0605 0xac405a41998536 0xace15980b48563 0x2d21aec35d0169) (w 0x2e2405a4b7f96fe 0x2e614d80b89713 0x2d2622cc450169 0x2cdc05a486b90d6))) (q (q (w 0x31b663680b4966f 0x2d25facbf50169 0x30d405a4bb39766 0x1ab635680b4986b) (w 0x2d2642c29b1909 0x2a5c05a4cfd99fa 0x353e6b880b4952f 0x2d258fcb1f0169)) (q (w 0x36f405a4d719ba6 0x36be6d780b49b7b 0x2d26c5cd8b0169 0x236c05a45cf8b9e) (w 0x34a669480b491b7 0x2d2007c29b001d 0x7c405a4b839706 0x374e73d80b483e3)))) (q (q (q (w 0x2d2689c29b1a25 0x2f8405a497792ee 0x39ee76180b497c3 0x2d2761cefd0169) (w 0x3b5c05a410d821a 0xafe15f80b49d8b 0x2d2487c90f0169 0x34405a4ecf9e36)) (q (w 0x3b467b680b481a3 0x30ea34cc6990169 0x197c05a4c3b8536 0x294652880b48cbf) (w 0x2d276ac29b1f55 0x47c05a4ed79f12 0x3b9614d8fbe823f 0x2d214cc2990169))) (q (q (w 0x2a8c05a43418682 0x2da65b480b49547 0x4e2594cb290169 0xbcc05a41398536) (w 0xb6e16d80b485e7 0x2d2492c29b1249 0xa6c6b2464b8c96 0x8de11b80b49acb)) (q (w 0x2d2169c2d30169 0xa6c10f47b78f6e 0x2fa65f480b4843f 0x2d26c3cd870169) (w 0xa3405a427b84f6 0xa6e14d846c851b 0x2d204bc0970169 0x17405a446d92b6))))) (q (q (q (q (w 0x2a605480b480bb 0x2d2427c84f0169 0x1dac05a495b98e6 0x137626e80b48ed7) (w 0x2d2639cd470169 0x301c05a442b8856 0x2f265e480b4980f 0x2d20aac1550169)) (q (w 0xbf44e040b5968e 0xa146fb4b479392 0x187c30e88f69a8f 0x19ac164867d0516) (w 0x28fc424852d0a82 0x3ae437c8b811452 0x217442d886304a6 0x1c7444d85db10ce))) (q (q (w 0x252c03889391c5e 0xe1c15f80fd1756 0x267448689d300ba 0x21a44b78d5115de) (w 0x20f202ec2f11a9e 0x1d9435486b9016a 0x14a431c84eb0ebe 0x125433d8c33106a)) (q (w 0x16242c6847d0912 0x21245e4889b04a6 0x24e42ed870d10c6 0xbc46a788691aa2) (w 0x275c02e862f1d8a 0x2d64de86cb121a 0x1c6c165842d1019 0x1a4439e82330d42)))) (q (q (q (w 0xda41e683c9063a 0x30cc333833d0126 0x12544a5858f09f6 0x156c41f843b180a) (w 0x1e8451480b50a5a 0x1c34433885d1702 0x2f2449c889b0bb6 0x25bc02e862f1d8a)) (q (w 0x353c4348aef1aa2 0x267448689d305e2 0x1764de86cb13ae 0x198c03585c51e21) (w 0xc3c3b088691c72 0x84464283670f62 0xe5438183cd0792 0x12542c78c33180a))) (q (q (w 0x107403a8938816b 0x25bc40885d30bb6 0x199c19d80c5016a 0x252c2c78c33089a) (w 0x156c41f8c05092a 0x1744de89d7121a 0x249c75483d6816b 0x274449c807514c6)) (q (w 0x20442e985d50bb6 0x2d4c19d80c512de 0x20d429486671296 0x163424484951866) (w 0x275c48680b50b12 0x226a05ac05d137a 0x1cc2a48389020a 0x101c0198bd10782)))))))) (q (q (q (q (q (q (q (w 0x17cc43488e113a2 0x38bc03a8bab01ca 0x3a43cd8a3f159a 0x25bc43c886d10e6) (w 0xcec06289650e7a 0x1b2c4ce89d30a22 0x306443440738e3a 0xa14481862e8517)) (q (w 0x275c02e80b50bb6 0xa2c4b78d510d96 0x24e44de8c1915de 0xe1c2ec8eb8861f) (w 0x156c7ee862f13a2 0x2a4c296894b1e5a 0x24e41878da11c16 0x25bc42880cd1756))) (q (q (w 0x101e60c8aef0516 0x10b625085f70835 0x5fc42d8baf03c1 0xe1c51d8ae9144a) (w 0x10b405a830f0c5e 0x11402980bd01aa 0x2bbc2038d8f00a2 0x30641458d5112de)) (q (w 0x363a029c9bd0d96 0x176c751400f801e 0x2bbc49c896f070e 0x3f45d5806b10d2) (w 0x2e043bf8eb48517 0x2932187c70d10ce 0xc3c2ed8939119e 0x275c48682c118be)))) (q (q (q (w 0x161c1fc8d6a861f 0x10c42448529082e 0x2c44a58073084e 0x2144019830f12de) (w 0x199c06280f7015e 0x18bc1458053001e 0x275c02e80b51646 0x632019c9bd0d96)) (q (w 0x148c4e8405d921a 0x1c7461f85d90c5e 0xcec4b284531022 0x31402e894b0a52) (w 0x2a4c25080530cce 0x25bc41b88b31b2a 0x26f401986690016 0xd044ad8dfa80bb))) (q (q (w 0x2a4c6ca805d163e 0x243402980331b42 0x18bc36389d08067 0x2594408871d0bb2) (w 0xbec49c890d0676 0xbc406282e512de 0x243410989bd0066 0x68c71589d080a7)) (q (w 0x1c744708a210336 0x20fc686862f1ac2 0x199c705851d1296 0x2a4c6ca852d00a6) (w 0xbec49c82f11b42 0x14e01982e512de 0x14b42ad8e270c5d 0x12246b0858d11c2))))) (q (q (q (q (w 0x275c2ed894b1866 0x24e4172896f00a6 0x17601982f105f6 0x23842c3852d1c4d) (w 0x12aa039cd630912 0x154c686843b02de 0x35343df88e10c82 0x14b433b89c5143e)) (q (w 0x1c7451f899d13a6 0x28cc25d8c5c816b 0x190431d861d0c1e 0x137c129867b0cfa) (w 0x371c468847d1136 0x1cc05a8e090b0e 0x216c4ce871d16c2 0x212442e8a291702))) (q (q (w 0x219c3bf8bbb10c6 0x1b2c4eb85db0e1a 0x12546864073850a 0x18bc2c78da30d0e) (w 0xbc44a5805d00e6 0x25bc6a882fb1272 0x14c4de803305ca 0x226c23e81f280bb)) (q (w 0x10dc665858f0c36 0x218c424805d0a3e 0x14c4eb85db0e1a 0xb946a882fb1272) (w 0x1764de86cb0066 0x1ce6b482610e91 0x238405ac3871475 0x18bc03988351ac2)))) (q (q (q (w 0xc7460286db044a 0x199c5cf8d4713b6 0x21745c0877f00ba 0x275c2ed870d10ce) (w 0x24e46a8896f00a6 0xcc17d82e505e2 0x3962019c9bd0d96 0x179461d80538b2a)) (q (w 0x26d202ecd050b2a 0x2992039c5490a82 0x1c743aa8a1d08ce 0x216c51f86e081ef) (w 0x3b820b7c8631092 0xe04532418d81a6 0x342431b41f39e92 0x36442cf844f0b76))) (q (q (w 0x21ec6c442138d6a 0x16242c7852d08fa 0x1b4c4de42618c76 0x367a145c0bd054a) (w 0x80a187c55b072a 0x19d4758830519ce 0x217451482d9194a 0x353437c88631092)) (q (w 0x1c3475f885b147e 0x80e38e86c90dc6 0x2762203c033139d 0x101e203842d97fa) (w 0x238221bc6cd1f51 0x1f82227c8df0696 0x2462255ccbf0ef2 0xd1c15e44eb8912)))))) (q (q (q (q (q (w 0xcec5da43478522 0x8522ddc6cf018a 0x16346d084eb17be 0x3cfc2c742158aae) (w 0x17167d68f13182a 0x17ce1bd825518d1 0x168a307c5111391 0x1a5c1d5466b8d5a)) (q (w 0x19de1918afc8757 0x9761fe8e3d04b9 0x19ee22384490e95 0x248c5068c490e95) (w 0x55404c8b888d0f 0x187c0ec87e68133 0x1434515890a82ab 0x165437f8bd683b3))) (q (q (w 0x1e860d18b168dc3 0x1ec619a86cf0e79 0x1b4455f8a29159d 0x10e433488d08fcf) (w 0x203619a8ad08873 0x22ce386877910b9 0x316a467c40f1321 0x212a47bc5150a36)) (q (w 0xbe4544484b8942 0x3b542fa8a609207 0x240c4e48ab11233 0x1a8c69d49279392) (w 0x216c5c08ad5058e 0x3a5c5a3495b90ce 0x2adc75480da936b 0x1a6417d80751756)))) (q (q (q (w 0x176c36d89371f32 0x2d1c48489b5138e 0x24421946999382 0x8bc724806307f6) (w 0xf244358dbd0a2a 0xd444bb82bf12d6 0x301448486dd05e2 0xa7c6b088d08123)) (q (w 0x219c5c08c8711be 0x273404886cd0e1a 0x1a644da8c05044a 0x2d1c37489c1137a) (w 0x38a2112c7fd0123 0x2424639422f9502 0xfee6a78940857f 0x10ce1788c071391))) (q (q (w 0x286411281a30fb1 0x176c26283870a8e 0x1a6432588de8d33 0x271c48482bf126e) (w 0x26f2219c43305e2 0x1d7a219c43308da 0x192e380872d0ac2 0x2612205c40b09a5)) (q (w 0x272c4df896d0162 0x18561a586148d33 0x25c2435c7fd0065 0x185443588e301ca) (w 0x301461188d090d7 0x21ac0a9496b9f5a 0x3c45f246998d32 0x54c34c88d912ce))))) (q (q (q (q (w 0x54e1bc8389070a 0xaea34cc66119e9 0x300a354c6a90d72 0x3d8a435c6cf0676) (w 0x34c466749778dc6 0x256a47fc8ff18b6 0x23224adc1a30de6 0xbc45e449b58cce)) (q (w 0x46e08d813e943f 0x2b21a9c1ef06a6 0x14a46b44a218202 0x37aa213c4270862) (w 0x1672218c557115e 0x14a61f286270bee 0x2962457c0331431 0xc1c19f4a2b8daa))) (q (q (w 0x1fa45c083b7181a 0x3862526c3750dde 0x2c2252cc285065a 0x3944704a638346) (w 0x298c4b78efb1503 0x136c4de4ab19272 0x2ac44e882fd13b2 0x17dc78e841c9563)) (q (w 0x22fc57389da956f 0x2b3e18e832d065e 0x27741558be711c1 0x7ec5a48ba506d2) (w 0xa1474487c3144a 0xbf44e881a30de6 0x2bf61558e1a95cf 0xeaa58bcc0913b1)))) (q (q (q (w 0x20b418ac6a1062a 0x20bc1d54b1f86ea 0x2f263ea882d175f 0x2f5e1ba8b490c76) (w 0x147c4de8ae7117d 0x2f5c4ee82ab194e 0x68c48c89d70bae 0x246617e89d11272)) (q (w 0x2b9e5098a871749 0x1c745838c8d165d 0xcbc3688afd06ea 0xbe4142891913b6) (w 0x3b7c4b781a3178a 0x24e436b82fd13a2 0xdd44164919930e 0x2c5c48c482d8346))) (q (q (w 0x24664ec831713b2 0x276257ec5071759 0x257c0c24317862e 0x31c3bf8e951676) (w 0x32a42b68b4a830b 0x2c5e39387450e8e 0x33e25d6cdb713b1 0x1f341d542ff85fe)) (q (w 0x2e6e1978b9a97cf 0x27641558e1b13b1 0x17d476a870e9807 0x68c6018bd713ae) (w 0xbf44e8842d12de 0xc418b893913b2 0x2ac41558e608063 0x24644e7803113b6))))))) (q (q (q (q (q (q (w 0x10b64ec83170dae 0x1cf41e8863d0e41 0xdc42bf85811dc6 0x21243ef8b0b197e) (w 0x1f443ea8a251452 0x275c165832f0da2 0x1bcc0d18285085a 0x276417e89d1133a)) (q (w 0x24644e783171272 0x25ba018c03113b6 0xc64ec803117fa 0x277476a8ab113b5) (w 0x275c36b8bad0e1e 0x274401885d30bae 0x24644e789d905fa 0x240c018c3171272))) (q (q (w 0x25ba216c9d713b2 0x353c4348aef0456 0xc417c82fd13a2 0x94448c89cf13b2) (w 0xc618b8939085a 0x1f52115cd8f0f6d 0x2f240fd4317975e 0x30244c3442d8346)) (q (w 0xc64ec80310b03 0x1c3e14686a91635 0x2142481c8fd1431 0x34466a80a50096) (w 0x1c448189db172a 0x93c4eb889b094a 0x1b7c018824104a2 0xae2481c31d075a)))) (q (q (q (w 0x23ec3b588510526 0x17644eb89d11bda 0x1f8c566870d0bb6 0x1c2c05483bb1432) (w 0xc44de86cb0dbe 0x2c6e06a80fc9563 0x56444d88bf00e2 0xdcc4b74bad82ba)) (q (w 0x2eb418e80971562 0x3545ca89da9563 0x35c42e788710532 0x240c5584299863a) (w 0xa661d682991272 0xa64481c0d715dd 0xad40cb8aee9563 0xa6614c831d1562))) (q (q (w 0x1c32481c1411205 0x7940cd85d31b4e 0x1c2c054824103b6 0x21c401889bd0d96) (w 0xa0c6c5896f0b9e 0x63c36f89030576 0x157c11987689563 0x22fc4e781db09ba)) (q (w 0x58c0b483690336 0xef41da8cdd0596 0x25bc1d687e91702 0x1c342e98ed689bb) (w 0x34a444d84dd10ce 0x1b2c38580a915de 0x21c414c8031137a 0x1aa414681410b9e))))) (q (q (q (q (w 0xaec1418d8b0d5a 0x2ac40c786df1206 0x1dac6c580f4851b 0xdcc62783b489bb) (w 0x7844b782410ba6 0x137402880e903b6 0x173c438828d11c2 0xa3614c8031031e)) (q (w 0x274426ec8fb1431 0x313c2ed85d913ae 0x39cc4e745cf8062 0x226c120816113ae) (w 0x2b141da83b71d5e 0x11457783730b9e 0x2142003c0070096 0x24e44b780071a9e))) (q (q (w 0xaec1498299051a 0x1b7c4b780070ed6 0x1e14689390532 0xdcc025cbad076d) (w 0xa64003819715de 0x276a2e7c09712de 0x152431c8adb1642 0x12844ee822f1462)) (q (w 0x275c5d68a191bc2 0x28fc2e985db0392 0x27442e787df189e 0x1a840cd819d0346) (w 0x1c2c05482c9058a 0xa3449c82990062 0x1c0cb8aef06e6 0x12a054c09712de)))) (q (q (q (w 0xdcc0548a250fbe 0x25bc003819715de 0x261a003c299012e 0xc4003804b915e) (w 0x2762117c2f10153 0x275c4c3804b05fe 0xa66350873a851b 0x3be217fc4490c6d)) (q (w 0x17944424245848a 0x105403183dc8b9f 0x14a40f446a9883a 0x343a356c6bb0e5a) (w 0x1b2439c47698d6a 0x22161ce876090e3 0x1b82457cf330b19 0x67c5bc46e18bca))) (q (q (w 0x21e42de877f034a 0x1c743bc873d1056 0x69619d86d10c76 0xaf23bcca330405) (w 0x1b342df41938326 0x240e53d8f688b7f 0x1dfc6578879174d 0x161253dc6d10e3a)) (q (w 0xdcc52c4ab189d6 0x2f041bd810a9643 0x2de637b8bfe8217 0x6a45c08cc31e81) (w 0xa146af8b2f110e 0x359c5d14bad865e 0x3a745c68a6901aa 0x22c43858bfd125e)))))) (q (q (q (q (q (w 0x21fc5148b550a22 0x2ebe49b86cf1d6e 0x8aa5e4c6eb02e5 0x2cac1978a6901aa) (w 0x25145d7822b863a 0x1b3c39a89311792 0x3adc4408acd126e 0x34cc0b98944975f)) (q (w 0x3adc4408acd175e 0x5ce37589370d9e 0x34cc4a287fd19d1 0x3c925d7c939126e) (w 0x1d644698c0381e2 0x216c51f8c079ed2 0x1d4449b86cb1792 0x1d446034bc98c76))) (q (q (w 0x24dc30a89390c76 0x6ae02081aa980f 0x24e45e48bfd1289 0x2ebc49889370c2a) (w 0x5cc49b8615128e 0x19d410683b49847 0x186c3a5424d849a 0x3b6a61dc31d128e)) (q (w 0x39041fb83e509be 0x1c459481d7083a 0x24fc241847f0bf6 0x24ea0ebc47d1266) (w 0x2e8c1d881d70b1e 0x30ec339867508fa 0x75e49b86151272 0xbe43a18fc11161)))) (q (q (q (w 0xec637d893714fa 0x8c3698185179d 0xec449d8bc71162 0x24fc0eb83b51746) (w 0x185449c89470cd2 0x1fa4126877f126e 0x24bc79287d9034e 0x221c44188491846)) (q (w 0x18ec3758751180e 0x2ebc4988bc9128a 0x5cc30a8939128e 0x3e3c4434023926e) (w 0x2ca44978f251b12 0x8c2e98c9105da 0x2ebc4988bc9128a 0x5cc30a89471272))) (q (q (w 0x2eb2011c751126e 0x24e417c892f1e4a 0x1c744b48a891ee2 0x17d415789470d9e) (w 0x1d4449b89330dae 0x24ba0b9c0231286 0x2b34718818581da 0x135c49c8a1d1102)) (q (w 0x3c920ebc945126e 0x135c49c81d701da 0x75e4a28751126e 0x345449d87851c75) (w 0x75c30a89471272 0x16a449b8173128a 0x5ce01189430dd6 0x250c0b98d7f1261))))) (q (q (q (q (w 0x3b6a011c9370046 0x292c2b385610c62 0x1b5c69b8b7906b6 0x25244798d15128a) (w 0x14443d841738046 0xabe2ab8c3683af 0x3b6a1d8c5571b55 0xabc1d8894d1bbe)) (q (w 0x8c4a487010b52 0x25120b9c1731276 0x5cc49c84d71c3e 0x8e49b80231292) (w 0x5ce38e87fd128d 0xabe03f80d9027d 0x2512100c2011675 0xec649b82fd1b9a))) (q (q (w 0x3845ef8b6f102d 0x24dc26d893b01d6 0xff42f282fd128a 0x205c0778d448907) (w 0x38942758b6f179a 0x1c142f2859517be 0x120c1d8474387fa 0xeaa011c023127a)) (q (w 0x18ec3758e4f1b1a 0x212442d8a3f15aa 0x119c75543b190c6 0x36aa3d8cb7d0c42) (w 0x24dc283893b0a5a 0x8c2a48e468fb3 0x29944bb81f29107 0x80c1e0861f1106)))) (q (q (q (w 0x13843ec89430c76 0x24cc49f85070a1e 0x216c51f84c50046 0x1bac49b86cb0e1a) (w 0x7ce38e8483127a 0xe1446980f1125d 0x152421240f18712 0x1efc72382038a82)) (q (w 0x3afc1e0830501e2 0x28fc499893f0c76 0x1c7439e820d10b6 0x1c3442e8a29154a) (w 0x3c637589370d96 0x1a2444682411c41 0x1be425086391b8e 0x14b429d837b1276))) (q (q (w 0x35bc49889370d96 0x205426d854a860b 0x1e2c20f84218842 0x33ac262893f0c42) (w 0x28a44a18d6f1262 0x3bb449b86cb10ba 0x17dc6b78931060a 0x83430d80f11286)) (q (w 0x1c740f9873d154a 0x28fc42e8a290046 0x24dc365870d10b6 0x3c6241893d0dd6) (w 0x1e2c34e87ed07e5 0x7ce3758d010eaa 0x1bac67382230755 0x1e2c2108622841b))))))))) (q (q (q (q (q (q (q (q (w 0x28fc09e8184860b 0x2ef449d418590b6 0x95c23e848707e7 0xc143e08fd90ce6) (w 0x218c42481850f16 0x1b2c386863b11a6 0x24fc26286eb126e 0x131449f81f31806)) (q (w 0x216c51f8ad50ea2 0x1bac49b86cb0e1a 0x188a12bc63b11a6 0x107c22f8673030a) (w 0x1c34431884904ae 0x18ec37589370d96 0x11f426d83f2830b 0x18ec469820714da))) (q (q (w 0x1b2c38688631092 0x33a2103c6eb126e 0x81c339847d1bce 0x1b2c38688631092) (w 0x81e31d86eb126e 0x136c27181530ea9 0x117c7ec843f1072 0x81c0c283b1041a)) (q (w 0x28fc56a89330c76 0x1c34431884910b6 0x61637589370d96 0x6144a18dab19d1) (w 0x120c49e80230a5a 0x3c1a0c2c0f1126e 0x9340f983b11f7a 0x2b5443387e906f6)))) (q (q (q (w 0x218c424885b147e 0xe1c49742078c76 0x24c40b980b10eaa 0x36ac4a1863b040e) (w 0x14ec2a085491276 0x28fc0788947030a 0x24cc49f870d10b6 0x1bac26280230a5a)) (q (w 0x24dc3658483127a 0x14ec6d5893a81e3 0x120c04480230a5a 0x12845de417381e2) (w 0x5cc4698ce9030b 0x120c49b80f10112 0x5ce37d8e1a81e3 0x3382078c0f1128a))) (q (q (w 0x2c3462d42078bf6 0x168c0138419083a 0xfa425986c10d5e 0x29b463183ba804f) (w 0x22345d1893b02d2 0x250c23e849909d6 0x17dc1fb8318841b 0x1c0435e88f3004e)) (q (w 0x14b424180f11292 0x21241068e3d0046 0x1c3443388630fd2 0xfa401385d30bee) (w 0x1c04011852d11e6 0x1af46a489311292 0x1b9449b86cb0966 0x3c43578207128a))))) (q (q (q (q (w 0xf7a013c483127a 0x23cc25a802701d6 0x28942e98dc8804f 0xa0c36182c91dae) (w 0x1cb427c8131057a 0x65c11b80871db6 0x1b2c011852d0dbe 0x3062043c3e9126e)) (q (w 0x333406980870606 0x38440b806b0e16 0x3084241893d0dca 0x3b449783730e02) (w 0x352449880230a5a 0x3c44a480e711a6 0x254449d4087804e 0x1b2c3868d150112))) (q (q (w 0x38440b806b126e 0x3084241893d0dca 0x1c04011852d004e 0xaf2098c0f11292) (w 0xedc164831d0506 0x4c443387e91702 0x296436f819701ae 0xdcc04388b102b2)) (q (w 0x39c07688d3125e 0x24f437280e1102e 0x30846a489310906 0x3c44a480270e02) (w 0x81a013c0230a5a 0x3c401389450dae 0x24ea043cd77004f 0x21c4a28d3718fe)))) (q (q (q (w 0x8e011802706b6 0x331a013cc670c29 0x34f2043c0c5065a 0xc0a078c93717fa) (w 0x385c0358c190636 0x17ec594413181d6 0x148462d8130840f 0x251469b82070a32)) (q (w 0x3c426a893909b6 0xeb4011893711e6 0x24bc369808681e3 0x34f449b8bfd040e) (w 0x22c4293816706b6 0x15cc011893701e2 0x25146e18d36810f 0x21e04389491a2a))) (q (q (w 0x24dc0438d3f1261 0x28a41158b54810f 0x8c27d8bd110fe 0x34cc49886cf0696) (w 0x338438e82fd127a 0x135c4a286d70bf6 0x35d2078c9370c2a 0x2ff44978e9d14d2)) (q (w 0x1854078854711a6 0x34cc49882fd127a 0x251436b85fb19c2 0x3d02078c93709ae) (w 0x2c1c43c80c10352 0xa145c28b5509ea 0x3c9453486cf065e 0x2a2470d86fd125e)))))) (q (q (q (q (q (w 0x354c67080f11286 0x1b5c2fd893d1262 0x135c4a282fd1a66 0x13ec49b89330c2a) (w 0x3c6043893b0046 0x8c28e85171db5 0x24e2098c0871276 0x38c2103c0f102e6)) (q (w 0x8c27d8b5510be 0x24ec07889390e86 0x24dc4a286cb010e 0x3c40768938841b) (w 0x83410a89488457 0x3c449c80871276 0x8365958947040e 0x836106822b125d))) (q (q (w 0x12240708e37102d 0x145447b8edb0457 0x3ac01188f30a36 0x3c449c80871276) (w 0x1c345cf885c84af 0x8346bf8a3508da 0x81c4a286cb0dca 0x1d0c49e89371162)) (q (w 0x21c49d80f11272 0x8aa103c257128e 0x147428b813118b6 0x3c449c80eb040e) (w 0x23cc01180871276 0x2b0c6eb8b4a8047 0x11ea043c4970c56 0x21aa078cc5b0caa)))) (q (q (q (w 0x1a9434f8e8915f6 0x4c643b88030986 0x81e2ab8b331561 0x2732106c51517c5) (w 0xca115c9dd0696 0x1ff424842578696 0xc663fe822a860b 0x1c644e44305860a)) (q (w 0x9847cd85d30baa 0x2462130c3ad0122 0x98212bc34b04ae 0x1d14227861b070e) (w 0x10cc2758729053e 0x2a4c2c7852d119e 0x95c18283ad0b12 0x1bbc74d8d8884c3))) (q (q (w 0xc6e74b8926853f 0xc6c467829f0865 0x1634227852d070e 0x98445c84891ac2) (w 0xc141d689bd0122 0x2463fe86db04ae 0x3b4a12bc2fb0045 0x24d2130c93505fa)) (q (w 0x1b34773429f8a9e 0xbee1608067050a 0xc1637a81591641 0x1c9c7da8d130e91) (w 0xd6e073867e8637 0xec62d284130b3d 0x2b5451f83ab193d 0x2f2c01143ab8c76))))) (q (q (q (q (w 0x25604a802287e7 0x399a209c71f1605 0x34e44b644218d92 0x2a3c46a88ca884b) (w 0xb36166896c8867 0x25ba21fc3e91c01 0x35e222fc96d09ae 0x211a1f5c00d07d6)) (q (w 0xd8c44c446d87fa 0x120e19d873c88f7 0xd2c44d449189f6 0x63c01144999132) (w 0x244058896e831f 0x23447dc836089c3 0x31840f581f518e2 0xbf41408f7f18f6))) (q (q (w 0xc20fac6f70e4e 0x31409842818e16 0xd866e78e708263 0x174c56d84770b19) (w 0x27642708987155e 0xc7418689dd0502 0x2382271c835091e 0x20d424784e314a6)) (q (w 0x138e14089d90d96 0x1ca46b485291a19 0x26f42718de30d76 0x1b6c29444e38db6) (w 0x226a27ccde30d76 0x3c7c13288e102ba 0x1cac27c8d0d1a42 0x261c4868de30e52)))) (q (q (q (w 0x996271862509c2 0x56427ccd6111c1 0x99428f8835117e 0x996270898709c6) (w 0x138e05482df12dd 0x2a6c41a848f14a5 0x18e42f7452184ca 0x149e347868b0ba6)) (q (w 0x90445d85d906c1 0x23840ac837b0a4e 0x17e436580230a42 0x1aec38d88bf091e) (w 0x147c41a89bd0d66 0x2c8c1328a9b185e 0x261c186862513ba 0x99614089d909c2))) (q (q (w 0x8a186c3871d71 0x33cc23a41e583ca 0x31142ab814b107a 0xd8617880e10e62) (w 0xc342ec8e2510a9 0x214c011852d11ba 0x295c41b8da11096 0x5d44d98361104e)) (q (w 0x1ff4070827b0e62 0x1b7c15c436185e6 0xd84070885688eb 0x8ba1b0c22f1706) (w 0x23321b0c36101d6 0xc3645588b5061a 0x237a270c4db1381 0xa4c15d452189b6))))))) (q (q (q (q (q (q (w 0x136c4b642bb819e 0xd845c18e0c8a4f 0xd8611780eb01c2 0xf5e1eb89610e61) (w 0x150607580e11365 0xbcc1b0822f1706 0x186c22c422f845e 0x1a543508b3c85e7)) (q (w 0xd861db8e190fc2 0x8ba22cc4d5045d 0x2fea2a5c9e71cea 0x28644f345ef8346) (w 0xb9c14884748bf3 0x15c2148c2f116d2 0x540a582e7884e 0xd4411784c501ea))) (q (q (w 0x566ca8da1069e 0x541a0813505d5 0x8bc26282f105ee 0x2a3438740159706) (w 0x28fc0bf8bf70c5e 0x237c63a885b18a2 0x1b2422f8bcb0bb6 0x3d601184c509ae)) (q (w 0x68c2e989b913e1 0xb2a09ac1cd03a6 0x1b844f881a3173a 0x289440284c907da) (w 0x4d43d787ad1452 0x13ac1f2858f08a6 0x1544799817f0566 0x2f843b2870f0a5a)))) (q (q (q (w 0x94c5cb8a0f06ca 0x229425484cf0a22 0x3d4475897b1392 0x8bc2628d55136a) (w 0x9ec1a6834f063a 0x1c402b802306a2 0x25041d688cf01fa 0xa4400a80110d22)) (q (w 0xbc45d58d8f1706 0x8ba00ac2f1178a 0x1b6456f405789ae 0x210a09ac2f101eb) (w 0x8bc09a81cd89ae 0x2b7c4e44135802a 0x131436f8a1905e2 0x4d600a8135045e))) (q (q (w 0x1cf45e886c9168d 0x207440d8a29147e 0x2a3c38e853302ca 0x8bc45e89cd1132) (w 0xd4413d834f063a 0x2f144f34165937e 0x594178822f09ae 0x13541488015026a)) (q (w 0x4d400a822f02ca 0x2ce46cc41658522 0xbde2eb85ee8567 0x5961788d6702c9) (w 0x131428385350565 0x152a159c71d0d9e 0x541178c0909ae 0xf3413189c6869f))))) (q (q (q (q (w 0xd3c484869114aa 0x594148834d05e2 0x5450b822e82cb 0xacc4e4426380ae) (w 0x279c4bd8a0f070e 0xc74117826311d6 0x54148835104f6 0x566048165026a)) (q (w 0x39ea09acbfd1391 0x2fa432f41659d8a 0x39446f4263802a 0x28fc5e885470567) (w 0x1b9c6d783f310b6 0x98c00a822f09ae 0xa441a8827b0e3a 0x5944e089c7139a))) (q (q (w 0x2424348890f0722 0x54147826309ae 0x56178822f0522 0x8bc26b80e91b79) (w 0xe143bc4165802a 0x395c1e0813d0a86 0x270c1c68a3f17a2 0x18ec2ea871d09ae)) (q (w 0xfcc0308ec284c7 0x1bc4092826310b6 0x25b4048827b1b7a 0x5411784d702ca) (w 0xa466ca82e684c7 0x271c173c3411b42 0x1314178875104c6 0x25b4048812501aa)))) (q (q (q (w 0x5411784d702ca 0x5543ab87b884c7 0xb2c1be83830d42 0x1643b78a47058a) (w 0x28a46918e6b039e 0x219c42e8b810f66 0x22444c8c750346 0x287c4e3802307e6)) (q (w 0x98c317814b1d8a 0x25b4048827b0d92 0x36f44e1803902ca 0x13141c684d70cce) (w 0x16a400a80d501ae 0x22611786f1024a 0x3d64e480f51399 0x16941d883e5115d))) (q (q (w 0xf3c1c78abd186a 0x1ce418e861b0792 0x310c08241658e7a 0x1e6c31f863d058a) (w 0x98e43c87911702 0x73c2dc80250f8d 0x1db44178a210986 0x1f443ea87d714e6)) (q (w 0x594350869d0596 0x175c3678329067a 0x23ac28881a313f6 0x23ac13186691db2) (w 0x3b640d1851104a6 0x25ec4da89fb114a 0x1314178838d15be 0x12a404486f1017a)))))) (q (q (q (q (q (w 0xb6c01c86690c2a 0x287c06b80cf02ea 0x49476280230bae 0x1b7c117801501aa) (w 0x946048a0e804b 0x96178808901ea 0x2245078a891415 0x3cd201cc02505e2)) (q (w 0xe40a58a070db2 0x22409282f1004a 0x19fc1738a06804b 0x8bc26282f11812) (w 0x224092801501aa 0x8a01cc0250ea2 0x221c5c08ec31d66 0x23ac031838717ee))) (q (q (w 0xe40ba8025024a 0x19fc13d80d7019e 0x25ec00a822f098a 0x33c0ba80e30112) (w 0x3a401c801501ae 0x35c067803902ea 0x961788bc5002a 0x73401cca171391)) (q (w 0x9460488428113 0xe411784d7045e 0x96012822f1812 0x31ca01cc0610045) (w 0xac41e240619246 0x173411e8e110426 0x165424485cb0dc2 0x3a420d80510dbe)))) (q (q (q (w 0x18422c89e711f6 0xd2c17880630802 0x35c4d985d3045e 0x15c4f88015019e) (w 0x9a43704057804a 0x35c4d9840101d2 0x135c4f88015019e 0x15e012822f00ae)) (q (w 0x21fc2e78a7318d5 0x283c07188eb17ee 0x3a44bd806300ae 0x26cc46489f10a22) (w 0x185425486cf09ae 0x35406b80bd045e 0x15e0128015019e 0x28fc5fb86e11399))) (q (q (w 0x237c15f83f310b6 0x1b9c112827b01c6 0x3a44b6822f168e 0x544e08dbd0802) (w 0x2241174061804a 0x271a030c05700c2 0x2d1c4e0806109ba 0x8bc26280571b7a)) (q (w 0x566048025002a 0x175c75b8bd51c09 0x1c7443540258c76 0x18629d81d880af) (w 0x26ba044c51d1e95 0x17f401140f58dde 0x1f0c5128a5e824b 0x5960f080228297))))) (q (q (q (q (w 0x5d626280e107ad 0xe641ca8a8b0a45 0x374435641cd9222 0x1d8435d86ab0bc2) (w 0x73632786ff039a 0x1bfc67b83fd06a9 0x78653b89de83b3 0x7a2109c9e50baa)) (q (w 0x1a5438642259576 0x8ba11ec373058e 0x21743748fe31eba 0x8bc11e8988845f) (w 0x21743e881a30dd2 0xdbc12587be845f 0x37e42f883b7077a 0x98e2338bf0847b))) (q (q (w 0x9a627484531a19 0x3554158c2fd13a1 0x46a15fc2c10de6 0x7bc1ac80811856) (w 0x229426b88988103 0x2a8c49a411b9136 0x10a4217843509ae 0xb7c6e980070e82)) (q (w 0x3a407683ad0032 0x12a44df400781be 0x7be44484048033 0xb6e25085f715b5) (w 0xb9e2b0856711a1 0x29d2178c0e71c65 0x1b7c2cf43418db6 0x31042048ab2869b)))) (q (q (q (w 0xf6c0bc87310fb6 0x206426b8722869f 0xd3e1ed834f10a2 0x215a1a8c61307b5) (w 0xd444d9834f1c1a 0xd463028022869f 0xd3c1f083410e61 0x1bd415f4355904a)) (q (w 0xd9625084ea857f 0x3dba1c2c557107d 0x447c5438f85fa 0xec63778b608723) (w 0x28ea1e0c6111ac9 0x1c044a643c58dd2 0xf6e37f865a87af 0x6320f6c1ed0749))) (q (q (w 0x1b545bc406580ca 0xe963748a5e831b 0x253a1f9c6cf0825 0x175c2dc44058e4e) (w 0x11663698d468827 0x2ada233c60d0c99 0x36844b5447587d2 0x13763818884899f)) (q (w 0x172274c60b0c41 0x175c122405d8db6 0x13ae36f866a848b 0x1b2291c0151da1) (w 0x1b8c16c406d8dc6 0x14d62dd861485b3 0x31ba21bc159086d 0xcbc3f3454b8c86)))))))) (q (q (q (q (q (q (q (w 0x16ee0ae891e8b73 0x10320aac60b02a9 0x1764383440d8aca 0x17f638e8f048bdf) (w 0x32d2302c5e50d4d 0x1bbc19046138dea 0x18860088b168643 0x2a822f9c15d0be5)) (q (w 0xcec09846238306 0x19361428c0a8263 0x8a1aac91506a9 0x195638b83018602) (w 0x8a301c6030045 0x9ac011426784ce 0x6260c4802284d7 0x8a12dc25b0045))) (q (q (w 0x9d4011427384e6 0x179e2f3802284eb 0x8a2ffc5ff0045 0x9dc01145ed8bda) (w 0x97e12f802284ef 0x8a037c06f0045 0x1a4011407580ea 0xba6174802280d3)) (q (w 0x8a0d7c1af0045 0x6d401141b18362 0x6ce0d98022836b 0x8a0c5c18b0045) (w 0xbd401141918322 0x7760ee802285eb 0x8a0edc1db0045 0x77c01141e383c6)))) (q (q (q (w 0x6ee0e081ba8047 0x9fa0ccc1c10331 0x70413e41df8382 0x7060e0830284fb) (w 0x1cc20d2c5d70349 0xd9420a427f8bee 0x662181c8190f9e 0x1b5c3b885a30432)) (q (w 0x1bec18087148433 0x2ca410c84158dae 0x9fc1a783e11366 0xf741a783028b47) (w 0x9fc21784350852 0x1062181c5a304ff 0xd4420c442980ea 0x95c65c442f80ea))) (q (q (w 0x8d611a81ba886b 0xc0c0bc8a770fb5 0x5e640c84d710a2 0xc0e1aa8557104d) (w 0x1c5a1aac3870789 0x10ba2d1c3010c06 0xbf43ed834f07ba 0x10be39881791366)) (q (w 0xf841a7821905f1 0x1c5c21781791366 0x26cc2fa81791366 0x8620bcc73102f2) (w 0xf742e342198bea 0xf84398864f0022 0x1bfc39885ed104e 0x1d40f1434f904e))))) (q (q (q (q (w 0xba403a816487bb 0xbfe34182fe87c3 0xe7c0a783591e2d 0x30244c540d981b2) (w 0x97c0fe414f85fa 0x269c426426b84d6 0x10be1b982850de6 0x15040c883e900c9)) (q (w 0x7ec5438db28b8f 0x2e9232dc37304a2 0x19e43ef85af144a 0x121c12a8f6719b6) (w 0x10bc32d85c7114a 0x14e2217c6f306e6 0xd6c506453988fe 0x6441f48f0e8b8f))) (q (q (w 0x1d41a8841a8cbf 0xa7e2aa829e8cd7 0x19ce1ba86ef0591 0x19e64de855911bd) (w 0x10e05380430145 0x1a0e4ed82d913b9 0x1a2675480e902f1 0x116344804502f1)) (q (w 0x1a24345c03902f1 0x219c5c083548d23 0x1b8c353c6cd0e1a 0x1b661958eba8d5b) (w 0xff4330846f0051 0x277c67a81b502ea 0x176c2ea821300ea 0x5e2370c6690ba6)))) (q (q (q (w 0x19842378bcd0052 0x1c1467a85e50b2a 0xd544b8402987fa 0x1b343718e8101da) (w 0x3843a8802888df 0x1bf61f484188cc3 0x19842f583fd1981 0x95c07e47079cda)) (q (w 0x3740bc470f9312 0x1fe444e471781c6 0x356c47181e90586 0x3841fe840301ce) (w 0x219c3d98af713be 0x25c42ed86e90e1a 0xaf416f82f502fe 0x1c6600a89890572))) (q (q (w 0x279415680eb0f6d 0x22746e28e6c8e47 0xad417a85db0662 0x39c4b888e30e46) (w 0x26244f28719051e 0x3a945e54719802a 0xdcc39182b505ea 0x32a447186e913d2)) (q (w 0xa3c66680e712e2 0x26244f282830d8a 0x28e44ef42b5802a 0x219c3d98af7039e) (w 0x176c12886e90e1a 0xb7c17a817f12e2 0x1c6415a82b9057a 0xad600a898913ca)))))) (q (q (q (q (q (w 0xdcc15cc0e711c5 0x2f2c43387e91d5e 0x213a362c6e913ca 0x3b44b886c505ea) (w 0x262418e835d13d2 0x1b7c15a435d802a 0xf1215ac6cb06ba 0x238c1aecb8106e6)) (q (w 0x1ba438680e710ce 0x68c0f046c592e2 0x1ba44338b810596 0x2141a941e1850a) (w 0x1c3c0f0870c810b 0x1b143748e6d00d6 0xad4076821312e2 0x78650c89bf0d96))) (q (q (w 0x25c43748e810749 0x892109c19b01da 0xff420183539ab6 0x176c2ea807513be) (w 0x84c0f046c58ba6 0x1b144df86cb056a 0x5320f0ca1913ca 0x78650c81e101d6)) (q (w 0x125c20e83e71cd9 0x19aa109c35100ea 0x4da15acc5b1e3a 0x7bc08a83c5123a) (w 0x90413b826b05ea 0xbc01a802302ca 0x456340864a805f 0x107408a81910045)))) (q (q (q (w 0x238c4b88373005e 0x39b415a80e701da 0x1d4488814d0e1e 0x28640f0821306a2) (w 0x7a2017ca1901d6 0x268a078c91101e2 0x277c4b886e50bb2 0x356c1f683fd01da)) (q (w 0x39b40358474822b 0x28640178137822a 0xbe0f089bf0d96 0x339209bc1370425) (w 0x3b40df89550cae 0x1584396805107fa 0xbc09b80f11ab6 0x28644df86cb03c2))) (q (q (w 0x3c630382f4805f 0x3b2209bc95b0e19 0x2a1c585414d86e6 0x10520f0c373174a) (w 0x387c4f34213824a 0x1a2a017c02f04d7 0x1eec32642b580d2 0x1cfc38f861d07cf)) (q (w 0x105619786d10e7a 0x2daa311c36b0c45 0x19360d183731d1e 0x2bda340c6cd1165) (w 0xb1c6918d570c46 0x1f0c3e48a250eda 0xb1e0d182850de6 0x279c2ed89d513c9))))) (q (q (q (q (w 0x20344c4462385fa 0x1c3442e8b9f002a 0x25c2345c6cb0dd2 0x279c34586c581da) (w 0x1c3e1fe862305fa 0xc7419686dd11e9 0xbf44f3871995a2 0x1ea433d825c8e3f)) (q (w 0x1c7c4c481cd1892 0x1c3c4f480ed12e2 0x7a407388e30c46 0x1b2c08a840307fa) (w 0x244417e89e71432 0x188e4df802f1182 0x1b6c1178ea711e9 0x27a2117c2850bb2))) (q (q (w 0x1764365822f0d16 0x8be4c48015018a 0x27a43e88abf09e5 0x24440f48823074a) (w 0x13cc11782b889e7 0x1b2c08a8989002a 0x2eda117c9df0346 0x7a42f189e504a2)) (q (w 0xdcc21089e90e32 0x8bc07388e302b2 0x277c2ec86e50346 0x1a0208ac6cb022a) (w 0x8be19680c50a22 0x230450c81150d89 0x45631189bf005e 0x18e43518ced19c9)))) (q (q (q (w 0x289456a8e051a76 0x9aa210c1a30de6 0x39c50c4115822a 0xc0458a426b93ce) (w 0x9ac279c1250dee 0x279a135c8e3022a 0x6d42e5462389e6 0xbf44ef467b8802)) (q (w 0xf1416489e70de6 0xdcc14287c3144a 0x26fc07689711f82 0x9ae01788c104d6) (w 0x45417a8d4f1cd9 0x2864311426b84d6 0x17e2135c11504d6 0x17e613589891812))) (q (q (w 0xe541cc80eb037d 0xffc0df4399839a 0x15840f480ed1576 0x75410b8c85154e) (w 0x78c0f28399078e 0x244403a8351134a 0x9d40e68701002a 0x262408a802f04ae)) (q (w 0x1d20dfc5f904d6 0xff41a941cd822a 0x17e408a8e150bce 0x100c1124217839a) (w 0x85c25985e707fa 0x85e0e685f9022a 0x27a419d88110d89 0x31460489e70baa))))))) (w 0x89600a88c1137e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1823994134176776196),(3,12281454644),(4,8301958157964865077381),(5,1013416031312355440),(6,119860593524869),(7,101165539844149),(8,163),(9,119860593524871),(10,1581108),(11,119860593524883),(12,123151745474643),(14,10920940892388331790341),(17,8560081975006121230376),(18,314474553079777630087809523753),(19,4685864854623413854237),(20,1144046262251348114),(23,140202766213216),(24,14362280022),(25,1013427576855535702),(28,9195020328),(30,138555177050236),(31,4685909879624235917343),(33,936845489248239751),(34,101167351873668),(36,72846340956983233328365767),(37,117655865049152),(38,113260906135695),(41,134155922079877),(43,14020097521897116704797),(46,1139537712472424501),(47,1044962121102794887),(48,314474552489378214395135647773),(50,882795697455374469),(51,1491011),(52,9195003944),(54,38388007003777839204311069),(55,9731907624),(57,314468810017930061362114166815),(58,1122344),(62,262466260059102798556430442500),(64,6383285104566225477684),(66,58337054081510423905058949),(67,631425893818114620361872261277),(68,132506252320925),(72,139103321989175),(73,47522051017484428944849675546907615249),(74,130857387352104),(75,12281626676),(76,5172564143275981133106339327909940),(79,762608242948684792899551109140),(84,117660092907572),(86,15827675737901775355923),(88,139103321989303),(90,11437553347727475515423),(92,100067571884085),(93,14363025563),(103,10000425012),(104,9002857885865813893172),(106,10537312308),(107,10000310324),(108,77076068386339328281845812),(109,702643465285042229),(120,458075597821178028334170570784),(121,517249969179152949875868089096489562128428),(122,4686035992508094652447),(123,4259615217133325877717608864581077478777798686),(130,386578382959305066761281567924922548912145),(133,38388006850631809420754975),(134,77075441242078467832651828),(138,140202765713449),(139,1032478869355378396349382189109),(140,1072091741169988442425332670500),(141,136353804320784),(143,1148557009374953524),(144,76775681921134051743604901),(145,1148557009844371552),(146,16712015912),(148,36573843384974869593858077),(151,314473646016437487651898409001),(152,309520072064697645889489379357),(153,3456759799952514301659015063176339587286056964),(154,12281905236),(155,2454463750953809626543319939473449),(156,623988277804234892915739033653),(158,1720444884026351671),(164,38387195225417763256680495),(165,1391677159734943782),(166,287221736372633977464543240212),(167,16710942784),(168,140203840512157),(169,4686031507602916499503),(170,309519165997400627436425879556),(178,8560118003803140194344),(182,26643054691),(183,933445177628180507861923258416),(184,138554573168781),(185,2040023),(186,1040449720550473860),(187,126458199482470),(188,9798992004),(189,140204713058492),(190,139104396042404),(194,1085491220020125855),(195,1315079681447600132),(196,95118829191208),(197,11611185192),(198,9408979025201693687970),(199,11073388584),(200,11074052136),(201,9002857882568352759860),(202,1044942877569163397),(203,11074052148),(204,774709854475821097),(210,11602063203521004759501972476541663822177571676180),(213,262464748901864310168371920935),(214,10847144912193109417990),(215,96218475716648),(216,127005338427432),(217,127005875298344),(218,127004801294376),(219,76473634987712128990503090),(220,8301958167859664371848),(221,819750800901324841),(222,126458199482487),(223,140203907612768),(224,9150449853405432553513),(225,8782575547291691768124030245576745),(226,93696104699460626541748233),(227,20771641885506934479092479140827562013),(230,140202766049376),(234,77078356160951919358484642),(235,14020088513048594620445),(236,1148550411634589911),(237,6789194543930004275240),(238,8560118009300832780328),(239,8855234388183684874281),(240,2535593388460282881308258346516511),(241,8560118009300832550952),(242,8560118009300698333224),(243,314474553042879622396837797929),(244,1008926177124515936),(246,8302030241950000717958),(247,1008893187613794337),(248,1112492474402897972),(249,4259929638372505564529667108835480893705797676),(250,631425893781194083677647396917),(251,314473344338429959794820833318),(252,314473344338484008488108744757),(253,11437445230550093045801),(254,102266259734690),(256,93091568025197764837515309),(257,123315119551120690450546719),(259,9408979020254092689623),(260,89464347848995859083894822),(262,9335065932723051700289),(265,16711868456),(266,17114603735),(267,140203236524128),(268,75264524619575470913396777),(271,623994324093756124719643525173),(274,623989487578699309975622967392),(275,765085332285368784425711026229),(276,299617156655956188533417549841),(277,139654957023358),(279,309521584181288433747623321629),(280,62871743390167550533894278),(282,860287595594170409),(283,59243416400315122732539956),(285,860283745827127432),(286,1012731670886960647221872500768),(287,131402243891334),(290,13577312601638340780073),(294,911220587149068666456068571181),(299,12953526312),(301,106114751782952),(302,1080990918592037060),(303,132503030849576),(304,981897982155620454),(305,33854018585813373099032620),(306,1139543211977130070),(307,106114751766568),(308,8744761115165628940374),(309,140202765713473),(310,7121289990349184581777),(311,1085495067304009901),(312,38388006841624609830600733),(313,106114751537192),(314,132504104607784),(315,132503030603816),(317,16912449588),(318,8855301943827497320489),(319,729663412976517241),(320,16711860310),(325,93095183987873621645631538),(326,1148535560240545856),(327,12282388532),(328,628949711175952977340832923804),(329,12013690932),(330,1085491219617390725),(331,74357940935334443680751763),(332,14020088509751603200051),(333,619044377583625476289812717621),(335,9150598493086072537208),(336,1387141674136010772),(341,136905774579798),(342,101716839407668),(343,8117414155483543019572),(344,136903559790678),(345,12281610270),(346,9799016488),(347,1837534626181881896),(348,123159731503134),(349,1098979475155214388),(350,9002857882567748780084),(351,14362271799),(353,299616552525263421529078882321),(354,170428463505446),(355,6267544374017579297857590547357737),(358,819740900598718518),(360,38388006850631808615440401),(361,1139508573870653492),(363,1697926885889548343),(364,38388007003782237519675452),(365,139104396099809),(366,59243748473242993550229637),(367,12416639028),(368,136354475982934),(369,1085494518219407493),(371,1148549861341847756),(372,12416639016),(373,136350113235064),(375,2454463750953809599518973396066321),(376,139100436029494),(377,8117504253867792105581),(378,12415565864),(379,314474553079777626238512078879),(380,16711622708),(381,435612607390971465481749575860554997841926),(382,2040039),(383,1135037412252459180),(384,16711622696),(385,37389060891150720877375519411327655989),(386,3210026233041367851037),(387,1396180759765016631),(389,130870721258093759498174490),(390,5152182697260149988047995743748124),(391,1148541613930717367),(392,8191210156572640796814),(393,864776898751397949),(394,314473948506191866878059012134),(395,11474428817081627369510),(396,1144053408674095230),(397,347130056084800880478640542393000296415285),(400,14094708658023879335967),(402,51177732271744540592822693277680771078),(404,14020088509750529450013),(408,299616552193046382318341840913),(411,11363716799951167463444),(414,14020088508101261893661),(415,307041168527758110209454997532),(416,139104396001476),(417,7121303503895436451997),(418,124826276857169123924820030),(419,9002853371271070253108),(420,139100906020916),(421,16979255381),(422,1062977070576205876),(423,8523053361275547402280),(424,16175145000),(426,11437553349376742957087),(428,103915459944500),(429,139104865214584),(430,15975425339125202853919),(432,309520677117813188271364562976),(433,11806479219254303629329),(434,15101280465),(435,9298010295745312423989),(450,1148541615004549206),(453,15101288656),(454,67),(455,139104931856438),(456,139104395731132),(459,9408956492909435781240),(462,1148522920622260386),(463,1148522919883980959),(464,9408978989464948195503),(465,1148557008301383839),(466,1396182408629755942),(468,38387564200849226951163935),(469,124826276857169123924754470),(472,11437553313092724973609),(476,8194407950801318875095517702299680),(479,11363685274753373151252),(480,1711473419906539573),(481,93998668456996079970009126),(482,1396182409099534389),(488,111225344864159681416273961),(489,8818588628804915822788),(490,262474421489161483201370275844),(491,1148549861811642583),(492,1085495067304034440),(493,1148557008704299215),(494,1044936280432230440),(495,950348591616016516),(496,1044935730005311528),(499,1315888261392278411975339895129120678389088300),(501,8892375598502147031173),(505,1711436583985127484),(506,1468229558850871302),(509,131953744666676),(513,140203236450511),(514,9408979010357816729762),(515,963876435411075158),(517,74357645769419814023233673),(518,631423777828923343596953002141),(519,16107708528),(520,8892402629996791210129),(521,108203214796074095909134377),(522,34712057843815907153570499981615663598148126113836),(528,68626567915882336072864278090709655593),(530,1135007168165814326),(531,138553566290076),(532,127556637982760),(533,132506654711860),(534,314470019275912664308439752745),(535,2765585073541882862867513450250576576320544799),(536,140202833797325),(537,138548934877277),(538,9408708769087849996328),(539,38387859353240412939870237),(540,8302016736099391078502),(542,500914421643819640010615308132436888911916),(543,1044962121572483205),(549,123709957972109),(551,139102583504926),(555,1697926882869567526),(556,11363577188362450542621),(558,1468229559052197894),(559,117659958976566),(560,1148557009174118615),(561,886400735498763035597200941135),(563,38085258954455229361668140),(564,4686036011203080978492),(566,1148544913673740498),(567,554662122048672636931133579295),(568,139646433435735),(570,132505781993605),(573,96719378794475643793317917),(576,3568263527607189246879915393821370851401130001),(577,114852565098911131373051933),(582,932352885542494341),(584,114856106887287382634569757),(588,139102583390224),(590,1148549861476106385),(591,8892253978219175354504),(597,2535581002713029497046704324870164),(603,4686036005153149476917),(604,2576153250165031468994611160416276),(606,1139543211641372845),(613,123709957996637),(614,1013430876867526855),(615,139103322226903),(616,116009349562505),(622,9408965508352879984802),(624,126451958202465),(625,117653515976756),(627,15385147559110341468186),(628,4132561606655657492524),(629,8560172056894273388596),(630,114361021636748),(631,15680241429891399680048),(632,93091900341310668878880788),(633,17114800168),(634,11363757332347545362452),(635,123709957054545),(636,1013427577794773022),(639,20771337609745775615891122542405337132),(656,86869539561502),(657,101165740589108),(659,100063679094838),(660,134156593676493),(661,15101313231),(663,122408425186410819356295234),(666,3210116308882340356125),(668,106389641527147772424486943),(671,122407650373614628820762655),(672,136353871331448),(677,314474553079813667132507963450),(678,63145428955143455159435026234436190238),(686,9335065898634903167060),(689,1139531116677685405),(692,15101313105),(694,9408965512752537133215),(695,628947897750361596845895565510),(704,136903559659584),(709,140202833797327),(713,139104395690171),(715,1391682108208373813),(720,129757942939812),(721,16712081448),(723,6287861445940965755745994382024722),(732,15385147566805177770004),(733,96718751551107552250159121),(735,93091752515155400356765716),(736,74357830281905344559308966),(737,13208949690512576405571),(738,1117016417075699832),(739,136350113169528),(741,1071984270166769830),(743,127006747459719),(744,76171329727821077353734340),(751,16107888772),(753,1148557009375387855),(755,15638257704),(756,140204713124072),(758,132506789404712),(759,38387859380282902230523945),(760,15089914069593136472110),(761,2576175540341064555076347834392593),(764,140202766680160),(766,945882908765635709908103430191),(767,1908776),(769,136905372803112),(770,9298258023415591657605),(771,37783285587326621494714400),(772,14647097636781151133702),(775,1116961435118444573),(777,37782141889190203077427231),(778,8322211925),(779,12349145109),(780,807226369962101599172454383657),(784,631425893670531660025265643677),(790,76473561187221733714968733),(791,139652339056761),(795,1135039063399170220),(802,2576175535806559587752570792615984),(805,140203706245335),(806,279805581928377254618731978783),(810,16712007720),(812,1148550411634614491),(813,279805582297312133344009723935),(815,76171182117793505129570344),(816,131956899242111),(817,1080995317645164718),(818,1013422626704695429),(819,117658214146076),(821,132505111412776),(822,38388006967725399397015572),(825,1396185707835744306),(827,15089999660526313381934),(828,1013432517476909086),(829,1071984270166253608),(831,139104865665144),(833,5152356025789320103266586926432316),(835,631424382144263702471448166520),(836,101167351791748),(840,828762946549088296),(844,1144046262251348174),(851,38387859416312248334196767),(852,8560226106686737367172),(854,4686017987455434006559),(856,1103486374659940518),(863,981902380337037433),(866,123159731503158),(867,9408924972110761697442),(876,11806425149670294986797),(878,16980549684),(879,2007092),(880,76775054655214422395265120),(892,4686036011203483729982),(894,127556637491333),(899,1040454673654341728),(900,1085491220020158679),(904,1148554810553598136),(905,1013429776952729684),(907,1302660),(912,37783470270965980770877486),(914,14093884494344268242975),(921,172884214037719771400932070998304895778876),(927,1711436585126035516),(928,12282003540),(933,139104060407996),(934,9335151509363181977757),(935,1148557007630516431),(940,1720444884026638398),(941,38387453479834795660148768),(946,140203706269886),(947,14093884498192089202719),(948,1148548762098712766),(949,963852242866847796),(950,3481897),(951,1787965337157812228),(952,1121526065158439108),(953,15237379929192672763923),(954,72543851202622698260660254),(955,77078097897519443577815218),(957,1544804497485185079),(958,3514653),(959,3547445),(960,15237542063728671211558),(962,139103322202327),(963,886458764233279465124794916902),(964,1751958533056086060),(965,1769972931565568044),(967,3252501),(969,4686022490505305563183),(970,3318043),(971,134705074331846),(972,1108009217821393103),(974,3383583),(975,3514655),(976,2576175535806817837663254319800352),(979,1067480668995952776),(980,139101979844796),(981,3252519),(984,34894767849227302456351525277814587190979089252396),(985,3547433),(986,2150173130585465956269840052797468),(988,1783483730447679532),(989,14942340130748496445506),(990,1819512527466643500),(991,1842030525603495980),(994,77077913371529709148717215),(998,279808000370424893023302664236),(1001,3137847),(1006,14093884489946423025695),(1012,3547457),(1013,3318087),(1015,3318111),(1017,126035018231867610875183154),(1018,4817127040286137966448878706248486562033737734),(1019,14610298737421724516418),(1021,13577312602189103489072),(1022,139103322169537),(1023,115759001155155279460712518),(1024,3449173),(1025,3514709),(1026,3383639),(1027,3449175),(1028,10671390774),(1029,3514711),(1031,7748766872050815134043690043424806),(1032,4464580473187998277652),(1039,3514721),(1040,314470925933343350887830331423),(1041,9408979006508989161634),(1044,172884213875445638383925584918761343156265),(1046,314473646274736963220765335593),(1053,11843381719552337100862),(1054,140200686117036),(1056,8302030241949530955840),(1058,140202162659535),(1059,1148541614467727558),(1060,3481969),(1063,131955825246260),(1067,1008886589873487968),(1068,940931148534693700615275003949),(1072,990895282651873427),(1076,12282003542),(1077,14020088513048594522141),(1079,77078356151939224357576866),(1080,14020088513051010891868),(1083,15790975927630359339028),(1085,14130714927699797540944),(1086,299617157098853693286259228704),(1093,1116993873329234040),(1095,132506655056079),(1097,1000352269977598010409617891360),(1098,1121499673254854708),(1099,26296534901074886576562205),(1104,139654150996065),(1107,1148544913673773246),(1110,11437373174605322534943),(1111,9408956494008477646968),(1116,1139534415615606868),(1122,631423777865749263454431338653),(1127,16107044928),(1128,131956026753228),(1133,1139543211976663092),(1139,1148554810285105371),(1144,140202833838295),(1146,1148557009576632508),(1147,9335065932723656384674),(1148,1441187618040832017),(1149,132506655137927),(1150,139104395993264),(1151,596757224676839743213832044608),(1152,1085495068646236296),(1153,21103786600415720133422095515993243679),(1154,419247152002633912475140212974033521770502),(1155,132506252460177),(1157,14020097521897922011165),(1161,9408924972109419520162),(1163,37783433390982034291671069),(1165,990895282651873413),(1168,4685968444011913281567),(1170,3164365417335621246404594833367072),(1171,139104395133012),(1172,314474553264218049226603929629),(1173,963884683292631173),(1174,131948912320599),(1178,1117012568181407864),(1184,16107430020),(1189,16913186940),(1193,37783433282871452972195881),(1195,139104327958615),(1196,9224385467181551575197),(1198,1148550411634393254),(1199,14352044306644888641580),(1201,1032478869355459468289835966483),(1202,37783433413493434687594525),(1204,16712081623),(1216,4685765761687045447712),(1217,37782068102212808392048669),(1223,11363487112520941248532),(1229,136351723847800),(1231,11437512786193771020319),(1234,1148550411701575856),(1235,1950123513998663730),(1236,132506252263620),(1237,1724943532630138930),(1239,38388006990255492161773599),(1241,1116972980930379896),(1242,136353804419100),(1243,38388007003766291043885087),(1245,1085498367651094733),(1250,1720444882952609847),(1258,140203907670214),(1265,96716463925156081685487633),(1270,113945870693639722681868329),(1276,139104395755684),(1278,8486204891529061244949),(1280,14610298723676822274079),(1282,1044958822367002760),(1289,11806208974138932191261),(1290,8855473083358559150134),(1292,15034138745),(1293,123159664599125),(1297,515045321852306619917969440901),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,1148557009912299708),(1302,1071984270166614182),(1303,1139534415614607388),(1304,14093884496544365289527),(1305,309519165997544756919495245870),(1307,140203907621023),(1310,1148557009576886492),(1311,3383679),(1312,14056991010045139886135),(1313,314474553264204533479919493149),(1314,314474553190408551085539557407),(1315,8859058206),(1316,101712879157288),(1317,1148557009912430812),(1318,71947041444919404058380947140167073820),(1319,130300450308180),(1320,16712007732),(1322,869299742987010207),(1324,35665710034614559919308829),(1325,1044958821762605192),(1326,19275672069133640936976286897315938316),(1327,1396180759362314278),(1328,139104933036264),(1329,314474552710815711071929016361),(1331,111225861386506744732450857),(1333,299617156655956188533887336477),(1335,11400551742402673942569),(1336,36572293687334791633207316),(1337,3416405),(1339,15503909030),(1340,314471831225602389870454898708),(1341,420610109544294034534921802653665629536309),(1343,945862058669541020986787151934),(1344,117660025798686),(1345,314474553190408538990575878175),(1346,1085495068646228104),(1348,16712081592),(1352,9150566960191495086200),(1353,16175079644),(1354,11363739315200122454036),(1355,1139548159778988084),(1356,3023207),(1357,139104395952316),(1358,262470492037476332793191841836),(1359,15385147558008749203492),(1363,77077913330993465621053602),(1364,968383332164452484),(1365,8892393607403165769904),(1366,1148524020201029791),(1367,314473344264642967556929617951),(1369,123709018398917),(1370,139654620700759),(1372,81919253839900),(1373,127557107761288),(1375,3416373),(1376,75566055071188231870718099),(1378,11806208974137992667153),(1379,1711436585126035507),(1380,139103255052384),(1381,4686036011203685048382),(1382,3449209),(1383,71334925355913894225748021),(1384,299616552193046385068060434461),(1385,138555176222816),(1386,3383655),(1387,1144051206965936168),(1388,14093884494344469831742),(1390,9335052421375286984858),(1392,140202833739935),(1393,139653412757623),(1394,77078356138414129341022365),(1395,292173496529775498564542390301),(1396,4464391319254735290388),(1397,1148553159809392795),(1398,14093884491595690663998),(1399,8859074590),(1400,1144015470958985270),(1401,11437512807084491972649),(1402,9408884439714182652111),(1403,89464680079549716725309476),(1404,309520675531348156986790510623),(1405,3121461),(1406,38388006895678801146470453),(1407,1139534415212568733),(1408,37783212016539602115731488),(1410,68010268689594547740885149),(1411,2576175539735826751410799137669158),(1412,38388006895667805359087654),(1413,96718677764131257546350633),(1414,1099005867595538637),(1415,136901613486132),(1416,136901613240372),(1417,11400659830442998251558),(1420,3121473),(1421,101165606961204),(1422,101165606961285),(1423,38387453524891682856165414),(1425,139652339015799),(1426,309521886338902304169849667620),(1427,11363716812595618291732),(1428,136904768675892),(1430,1148557009711120606),(1431,38387896201690914952200230),(1432,7261870196599025378302320429162534),(1433,140204712927451),(1434,38388006751547119590703133),(1435,1139514621251829812),(1437,11363716799950899028004),(1439,11437553318590417354790),(1440,139103792021709),(1441,76473634987712128386293907),(1442,15975411826677053300774),(1443,8053899348),(1444,11437553318590417379366),(1446,2576165636820860997555478229082153),(1447,1099005867595431973),(1448,139102583488540),(1449,1148541614736023735),(1450,14020097521899197399100),(1451,38388006895662307465281567),(1452,828762946683412593),(1453,1148555359436914878),(1454,16712122600),(1455,1116968032187777040),(1457,287221736446443471758726266900),(1458,1085498367650955437),(1459,1396163717401862197),(1461,11437373174605322436639),(1462,309521886338974364513270726688),(1463,1044958823239434373),(1464,123709823778911),(1465,7121271971551219277981),(1466,129757942939685),(1467,11806208975237504294929),(1469,1139516820946288807),(1471,9002857885867558862900),(1472,3547447),(1475,11363757335096324431892),(1476,851275997957562420),(1477,123314344747336099095494722),(1478,314474553079777614144219832368),(1479,1148557008704381135),(1480,21104029996757999467943174895263260718),(1481,1148557009711120574),(1482,7896071240446439505981),(1483,314474553190408551085203972127),(1484,1044962121774317703),(1485,309520675531379683284700413984),(1487,1878069769794920477),(1488,936828446616682629),(1490,93696104744499372399837215),(1491,14020088513050473570349),(1492,936835043887792261),(1496,11437373169107428777991),(1497,828760197904244788),(1498,35062058781549237465686036),(1499,2398355982998929981472),(1500,1044962121035686024),(1501,11363757328498919055401),(1503,136905372655799),(1504,14093884498192089227295),(1505,1085498367650930864),(1509,13872514559911377379369),(1510,9076843046387410665607),(1512,14093884496544566927454),(1513,11437553347727743967282),(1515,314470925970277376929588224038),(1516,5172588922931881048809895034667170),(1517,172884213875458018691234231915361341915180),(1518,1148544913673674942),(1519,127008694296791),(1522,139102583783488),(1523,487304788603388880635069062198890726785062),(1525,314470321470415540720478142508),(1526,2393604140929220606014768808468521),(1527,16712122552),(1529,1085495068646211720),(1530,1098979476094623796),(1531,14093884498192089145375),(1532,12618104422856248574003),(1534,2039991),(1535,77078356160953570572337314),(1536,96718751479049957876768785),(1538,16980385997),(1540,2040001),(1542,1396185707835744309),(1543,132506252402895),(1544,123709018448029),(1545,123709958086813),(1546,123709756727453),(1547,136904834941012),(1548,12349317253),(1549,287228385649131817761157406740),(1550,4828269244114166900325524046922763820886802436),(1551,1044962120432017574),(1554,14352044306644888551455),(1555,9076843046387410567303),(1556,1135044007711178792),(1558,16912425077),(1559,139105000104124),(1560,1080990362929848404),(1561,1080987620459790493),(1562,1022420481855488052),(1564,140203907670151),(1566,1148524020133806237),(1571,114362363207689),(1572,9408979015304142626978),(1573,11806208975238309740589),(1574,138004548583588),(1575,1445722007819239479),(1577,14093884496542821785631),(1578,1085495068646211729),(1579,1135012671898640540),(1580,8560329705424642687109),(1581,981902929958592674),(1583,117659959279749),(1586,1080943079768596521),(1590,77078355904215403845664820),(1594,1080943081043664937),(1595,1085494518890414216),(1596,4685855836428371927069),(1598,77078282265861195648344226),(1600,1139516821281816738),(1601,1315079681447600137),(1602,1135011021691519029),(1603,11437553330685045284895),(1604,1724948479962562591),(1605,1044962121573073063),(1607,14093884498194169970750),(1608,16711868600),(1609,299617157098853693286393544736),(1610,9297978754048064987190),(1611,77078097884006443725979810),(1612,9298194926832661831741),(1613,1085473625350619293),(1614,111225344855152483302244369),(1616,14093884496545103724606),(1617,981897982156251301),(1620,1139542661952815261),(1621,631425893670432554441829171358),(1622,287221736446438968159098896404),(1624,936828446482432049),(1625,1085491220020125903),(1627,1080973324325200008),(1628,9408708773486836072605),(1629,9002857885867223064628),(1630,1148557009710989502),(1631,11806425149670160670752),(1632,15570878597),(1633,1396163717401862163),(1634,1148557008100319422),(1635,314471831225602389870454767636),(1636,13577880060690558484528),(1640,15348154987920413311017),(1641,38388006850631808145678353),(1642,936845490053587077),(1643,1144046262788169905),(1644,932341889620869256),(1645,11806425167262682431505),(1646,792358399828260159625506553904),(1647,1589840493758890039),(1649,14020088509750529458235),(1655,9408924972660920287408),(1656,1148550411634614448),(1658,15973802199),(1661,136897251246120),(1662,134698496589876),(1663,139652406214782),(1665,77078356160951921505910838),(1667,1044956623343747208),(1669,8892402629996657107120),(1672,1117025212765765648),(1675,9335169515514481582200),(1676,314466089898014505589604278304),(1677,1860056471401144375),(1678,77078097884006443927306402),(1679,4685909879623765975069),(1682,1117025213370474616),(1683,314474553190408538990576066592),(1684,101164801630260),(1685,139650191532151),(1686,1044962122311065735),(1687,1004420922860011550),(1688,1085495067438268552),(1690,16174915760),(1696,16712007863),(1697,31132238211059700178690080),(1701,9298240003512342618217),(1702,14093884498194169970782),(1703,12349120564),(1705,140204444647656),(1706,136353804632183),(1707,11437445232199360462895),(1708,8855473070164419616798),(1709,140202431144134),(1710,14020088513050138124341),(1711,14093884498192558989367),(1712,15101190303),(1713,123709823770783),(1716,15101296847),(1718,9335137974922853679266),(1721,77078356138405333248000157),(1725,134156593717453),(1726,17114800312),(1728,76473782561670216627486877),(1729,1085491220154261661),(1730,101165607035013),(1731,72846562344937013604958260),(1735,12349243527),(1736,135805256892580),(1737,1148555360108077246),(1738,16175079643),(1739,123709488210079),(1741,76775681939149551442460846),(1742,1085498367583903910),(1744,16175079646),(1746,93092785803076889464971293),(1748,9408965512753745240223),(1750,38388007003775087808012329),(1752,631422266597870850167654506658),(1753,11806353092075787255839),(1754,140203907670231),(1756,119860593524820),(1757,1148550411030225055),(1759,2474746160557239841457292339200020),(1760,9408924967160140628130),(1761,17114833145),(1762,990895282651799685),(1763,123709958094993),(1765,86321663098964),(1767,1108018014988288207),(1768,1148545463832297679),(1770,1148555360108077278),(1771,77078245480487479987011759),(1772,17114800369),(1773,136905574121687),(1774,628946386445513125418786996417),(1775,123709823836367),(1776,140203907670182),(1777,139105000104156),(1778,140204713058524),(1780,1148550411231813822),(1782,16175079557),(1783,16712007873),(1784,1139543212446990500),(1785,114362497958021),(1786,1139534415481462938),(1790,140200551833772),(1791,1148548761964232863),(1793,140204712665261),(1794,108202919607636518030991401),(1795,139103322087612),(1796,123709957972125),(1797,139104395993245),(1799,132506654990512),(1800,1144046262788145329),(1801,631425288912419899384035377314),(1804,35665710034617308832743456),(1805,2040054),(1806,1139543209829343394),(1807,2089209),(1808,314473344264642967556124303377),(1809,4685765761687045447728),(1810,132506655138007),(1812,11806488200064943972400),(1813,132506654990502),(1814,9408852908469007302810),(1817,139102583701558),(1818,1396185707164516383),(1823,314473344264642967556124303389),(1825,14020088509750731038780),(1826,117660630065216),(1829,136353804714048),(1830,37782732185000561783078943),(1832,131957436235919),(1833,16980582583),(1834,1855518784765788208),(1835,14093884491596093415511),(1837,2576128491667288936085707345477676),(1838,139103791972557),(1839,11806488200064943783967),(1841,139104932921559),(1842,15938558905564990767164),(1844,1116979029250982008),(1845,89464975227449398050234376),(1846,123159731798112),(1847,11806208975238309601309),(1848,139103657705574),(1850,136347495702615),(1851,139103322112157),(1852,1139537164662710374),(1854,1148557008301646014),(1855,15033884793),(1857,932341890560434312),(1858,16980582615),(1859,35665710025607360463233053),(1860,11363577191111095369757),(1861,127557308653639),(1862,1085498367919587473),(1864,126458266435614),(1865,8855473069064907989020),(1866,1950123513998663733),(1868,111225344855152482161532969),(1870,38388006967746290789048373),(1871,314474553079777614144354091056),(1872,8560325195772399239301),(1876,12349235336),(1877,14093884494345342033979),(1878,2150098843603716459575852614696964),(1879,11806425149670295044137),(1881,1396172513494884393),(1883,14093884498193834369118),(1884,4686036011203080994878),(1886,11806479219254303899693),(1887,933444573054567718107344601165),(1888,14905541226988472623148),(1891,14905446628856175190060),(1893,981897982156128310),(1894,8855473088856117289024),(1895,6789185535631103860788),(1899,127558516514868),(1900,77078171666480788405477496),(1902,8154397742013869072520),(1905,14020088505352482988085),(1906,7084410015748688412725),(1908,14905446628856040955950),(1911,990895282651824275),(1913,15237582609869884022815),(1914,869299743725289634),(1915,9371648620262064889941),(1917,4686035998006323879967),(1920,115457101795695841719599151),(1924,63473212919793457863606151971569352748),(1927,623994323909180582197724250245),(1929,9150598491985956544632),(1932,77078171598925696362324088),(1934,132505782591621),(1937,3023169),(1940,172884213733441533455185132102504478523436),(1941,623995533130310265680986349732),(1944,16174915748),(1945,9408956494009484279928),(1946,9187577558970179502192),(1948,7708078258235267946324730235494450),(1953,1035927981732978822),(1961,11437373174605322559519),(1962,126456051982423),(1964,111225344864159682556985361),(1965,7181353014),(1966,1693419988264484917),(1970,9150598493085333971064),(1972,115457101755155197461012511),(1973,136349240860792),(1980,11806479192865823432752),(1982,9408979022452780179613),(1983,1148557009710866622),(1984,1013424827337719824),(1993,124826276857169123925016614),(1998,63473212966837899587181743815665393708),(1999,413521845775871021164353986589),(2000,614073270296354555388532006941),(2001,5132046388157991857502107972534434),(2002,9039904516195933970589),(2003,1085497268139057319),(2006,15101255887),(2008,1396172513025081382),(2009,136901411995702),(2010,77078356160951372085706926),(2012,139104999809181),(2016,11363577191111229612061),(2019,15827698258648691277843),(2022,314474553079777614144354091049),(2023,7121298997547835343005),(2025,139104932782264),(2026,14093884498194371297374),(2032,115457101755155196991250463),(2037,136348301197342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613037 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c11c85ff03c5 0x1c0441e8fb51726 0x85c4ef822504ae 0x17e40df89e5039a) (w 0x9ac01781151312 0x17e401782251c06 0x6fc4f2821713be 0xc82017c26b1312)) (q (w 0x8b40dd4115947e 0x7360708028837f 0x27ac00a86ad0571 0x30244f389e50dc2) (w 0x85e362802f1312 0x27aa112c4771a15 0x39b2135c02f0e0e 0x17dc10b43539982))) (q (q (w 0x7940c88e6c8733 0x4da1e3c25704ea 0x1b341e381378bb2 0x85c01789eb0dc6) (w 0x279c00a80ed12e2 0x9ac4ef89891812 0x85e1cc835307da 0x1b3410b813700e9)) (q (w 0x25c401789eb0dc6 0x30244f3801501da 0xfb413589df1312 0x66209bc39906a6) (w 0xe1c15c41218242 0xbc4f58137042f 0x279c50c80ed12e2 0xf6209bc9891812)))) (q (q (q (w 0x34c2135c3e50bee 0x7a648881e918b6 0xa0c0d182f51765 0x2e044ef8673058a) (w 0x1b2c386886700a6 0x1b7c06b8197137e 0x27ac1ba86e308de 0x238c7368137005e)) (q (w 0x79215cca1901ce 0x18a417f89e901e2 0x17640c885a113f2 0xff425289df03de) (w 0x1b8420c841d13ca 0x27ac1ba86e307d2 0x39c7368137005e 0x25c415c85d31432))) (q (q (w 0x72c59d40f19cfe 0x1b443e88e23157e 0xc0417c81fb065e 0x643f941cb86ea) (w 0x303425b87d10b56 0x4dc37582850da2 0x6601789eb0e3a 0x238a0f7c0d71765)) (q (w 0x23044df80e3004e 0x3f405780d502f2 0x1bec4e7801903de 0x27ac0e587150d72) (w 0xbf44ef8137005e 0x174c6a089710dae 0x2b2200cc0f113ce 0x279c00c89e91d0a))))) (q (q (q (q (w 0x10b4594401981e2 0x35044b88ac906ea 0x279431d81370bf6 0xbf44ef802f13d6) (w 0x27a400c80f113ce 0x18047318ac8815f 0x3c44f389e9015e 0x38e3d681d0815f)) (q (w 0x3c44f380af0425 0x1952057c9e91592 0x3c44f381cb824a 0x3c45fe89e683df) (w 0xd4e58d88c08573 0x1f445148b550a22 0xbc4f58375058a 0xae44b881a3026e))) (q (q (w 0xbe40f782fd13be 0x2bc36780f113ce 0x279c17c83528733 0xe644df435381e2) (w 0x4dc0578353066a 0x216422187b086a7 0x221c72187df1aba 0x2cbc5838a2510f2)) (q (w 0x1b4414281fb0386 0x191c31d8353065e 0x25c41ba81a3105a 0x2bc38e81ef0572) (w 0x4dc4f089a10032 0x279c17e89df0dd6 0x6601789eb01e2 0x8a057c1251a81)))) (q (q (q (w 0x39b2078c19b02fe 0x38a0f7c01900d6 0x238a071c5d71f26 0x227412782d101ba) (w 0x18c038806b10ae 0x6409b802f13d6 0x27a2031c1ef139e 0x18e0f780631592)) (q (w 0x18c00cc0750031 0x7947a1816480c7 0x3a406f8178826f 0xb4631d8a7a8573) (w 0x3afa19bc327066d 0x179c60f435388ce 0x191c64743998366 0x68c5eb43c786f2))) (q (q (w 0x16541a043d98bae 0xffe2358aaa8683 0x23120eac70103a9 0x111c6eb44198e02) (w 0x18ac47a8745166e 0x2ffa233c6dd0e4e 0x14642b18cab1f4a 0x19ea235c7010ac2)) (q (w 0x792237c3510c9e 0x6bc02381fd0312 0x18947d18390808f 0x17020c4ce1d0bc2) (w 0x2cc20d7c5ed0362 0x2b544338b810346 0x37cc0bc45ab90b6 0x134625a80eb09a2)))))) (q (q (q (q (q (w 0x34009801702f1 0x5e28d85150027 0x261404880b112d9 0x1d3c42284d08a2b) (w 0x4410388f7002e 0x81e25e8dc0802f 0x5e201ac0350331 0x13466f684bd81d6)) (q (w 0x17844dd451b81c2 0x17e65b28e128b83 0x2342300c64f19de 0x7f2218c3d70862) (w 0xf2c397865d04ce 0x10c21e5c7630eca 0x1cb400944318b16 0x3aca2c5cde90ec6))) (q (q (w 0x772311c8671702 0x123c0094047808e 0x17b413a8cef1786 0x7ea0eec64f0cb2) (w 0x25f44768655870e 0x1162339ca1113e6 0x303c00946818676 0x305404480128d17)) (q (w 0xc3c4684089981e 0x114c00946c596a6 0x114e7d6838b0b1e 0x1b6c319818b0b3d) (w 0x1c1e03481788dc3 0xa3c17a8bf50d21 0x9dc03781e48d23 0x1b7c06f86908e1f)))) (q (q (q (w 0x11c38381e48d23 0x354767834704be 0xbd436f82bb06a2 0x6a417d4047831e) (w 0xbee3728ba506e6 0x1272383ce791185 0xbd4054449d8a3e 0x1c7e1b988de8e33)) (q (w 0x3b44b680e7078a 0x1b3438688671702 0x18ae31580128e47 0x1afa395c2651295) (w 0x1cbe6f487630e5a 0x1cc63808d0312f9 0xe9a3a1c09b0025 0x192c716865715d6))) (q (q (w 0x1c042ab84b30a2e 0x1cb42598958874f 0x22f421981c68e93 0x3f3a3a7c9cb1332) (w 0x32e4133825b107a 0x3ac13f475584ae 0x4a13fcc191d52 0x1c9c2f1846b010e)) (q (w 0x9547ac40878e02 0x158428c820688d7 0x178c5728d730026 0xbe26d802e840f) (w 0x1c8c4c24519842a 0x270437289c70baa 0x21c45e47238a32 0x44197832d1396))))) (q (q (q (q (w 0x13a42dc4757930a 0x3b44b64337866e 0x5841b98e188b73 0xa143ab80e711be) (w 0x26fc39185b90582 0x14644e086e5130a 0x1d8428d87228ec3 0x1a223b0ca190e47)) (q (w 0x1d417487799832 0x197c17d8aee8f23 0xa14408828b0182 0xe847da428b88be) (w 0x3a24737828306d2 0x1c0c1748791136a 0x23843bf87e90e16 0x135c599836515c2))) (q (q (w 0x199c24e811a8743 0xe8422f8fc10586 0x2ccc1b28ae111c2 0x1c34433877f0e16) (w 0x135c4eb81bd0d9a 0x1e442ff828a8587 0x252c197822f0cce 0x135c0bb80750586)) (q (w 0x219c3bf8b810fd2 0xa2e0de86cd0e1a 0x1d4161c9010cd5 0x12761a883a18942) (w 0xe844eb428b8516 0x135c14585d30baa 0x3914391876102ee 0x22e42c7428b8e46)))) (q (q (q (w 0x26d473783691efe 0x3d4c4b687030f22 0x2ccc1b28ae111be 0x2e043f489bd0e16) (w 0x1e6e366870d10ce 0x1a24535802b1961 0x237c2518b5902b2 0x1fa41b180e51132)) (q (w 0x1d4366870d10ce 0x166c0f247ad85d2 0x56453582410d1e 0xd445708bf311be) (w 0x26d43d689c70942 0x1d438582e90f22 0x1a3e0de879b1396 0x291c3d6c5ff0cbd))) (q (q (w 0x3d4c05e88df146e 0x1a3c4e5896d170e 0x1dfc3b080750f36 0x1b3438688671702) (w 0x261439189bd037a 0xe8450c468f8516 0x1a3c2e985d5138e 0xa2e391828b1382)) (q (w 0x1cfa347c4d70e31 0x145c58247238a22 0x128c0378dc70836 0x1cdc21e47618022) (w 0x2e54391443d8a02 0x2a5a391c70b136a 0x17544eb47378e4e 0x7923cdc34b1ce2))))))) (q (q (q (q (q (q (w 0xbd458d425f84be 0x14409b47af80ea 0x17fc0c787b182ca 0x1a4414582f500ea) (w 0x15409b428b8516 0x1d413f405582ca 0x10c4019427f84ae 0x1a46145802f09ae)) (q (w 0xf5c3dbcfb90025 0x1f1e00887271046 0x1b6c1eb88f50025 0xca3e4c0111046) (w 0x1ba44b947cf89ae 0x2dd459d47d98dca 0x234418e83e50c62 0x4441187c907ae))) (q (q (w 0x1f6c13f874e8fb7 0x1dfc4df85ff0022 0x1b944b6870d10ce 0x103c34889c10baa) (w 0x9fe50c86cd0516 0x3a40768ea102f1 0x1d3e2ff807501be 0x369445e427f84fe)) (q (w 0x1d412b875501fa 0xeb428a89cb0022 0x1b9438688670efe 0x103c34889c10baa) (w 0x3f3a3edc6cd0516 0x9fa12dc3cd04b6 0x1d3c4b6427f8fb6 0xa2c00a869104fe)))) (q (q (q (w 0x18a420581e484ff 0x15842598aa70316 0x9d44d28d350026 0x95c0c5c70106a2) (w 0x2864008828b04fe 0x5d213fc27f093a 0x179c03a842907d2 0xa2e53b81b507fa)) (q (w 0xd3c205c19100a5 0x4c0fe84b31686 0x179c5a086db0dc2 0x29dc0d881b50b2a) (w 0x100c55d88d08363 0xff42f380751ab6 0x83c6fe8bd88853 0x1d417483e103c6))) (q (q (w 0xf7a1f0c1b30bce 0x11b45b784b51732 0x1afa1efcbdf07fa 0x1afa236cb331682) (w 0x2dc05983e51c5a 0x197c10f834f0b42 0x199c05e817f1866 0x1d447448b870546)) (q (w 0x117c14280750d96 0x11b44a5832f07c2 0xbc1ef85951ba2 0x2ce008827f0bce) (w 0x64478780f902c9 0xf141b98aef07d2 0x100405987c3144a 0x1d426b86ff0b9a))))) (q (q (q (q (w 0x374423683e108be 0xbc00883df0b2a 0xe9205bc27f0bce 0x6d405987c3144a) (w 0xf8422f80b70336 0x9fc2f3802f07be 0xd942c740b38022 0xf7c0598e4a816f)) (q (w 0x4438585e7005e 0x356c78e40b384fe 0x17b403a8c8b02ea 0xff43278d9d08de) (w 0x18a624d801288db 0x375435d860115ea 0x2a4a348c6590aae 0x1a143af855b04d2))) (q (q (w 0x193c37f84a10c02 0x17b4017869109ae 0x2ce008827f0166 0x23d42b08ca90a49) (w 0x312436d840510de 0xad2134c3db0022 0x10a21edc0fd01ba 0x179c1ef41dd83ba)) (q (w 0xbc0ee87ce880b 0x6c2059c27f0166 0x1bfc3a885951ba2 0x192c00941b18bce) (w 0x119e2f1846703bb 0x37440fe8297069d 0x1b7c6bd8053035e 0x1d442ca842b031e)))) (q (q (q (w 0x14e23785ed0dfe 0x9fc0d7c0110809 0x1a3a1a7c02f052f 0x14a059c34f0166) (w 0x10a413f40538022 0x2862202ca19069f 0x11b613f840508da 0x197c5234297852e)) (q (w 0x2ab463e83ca88df 0x1bfc2af839b1b52 0x441f043cb84ae 0x397400943e184fe) (w 0x14545c7820d1666 0x179c059846d138e 0x154435f452584fe 0x8c461980830b0e))) (q (q (w 0x22642518bb900be 0x184c182815d117a 0x11b41f0896d0282 0x1d413f85e7137a) (w 0x2cc29289cb052e 0x2e1c05e846e80bf 0x291a237c9cb00ea 0x1abc2e8864b87d2)) (q (w 0x1afc2c3872d12b2 0x237c2af8e091866 0x106c4958a468ba3 0x26d41b188990946) (w 0x1f842ca8dd10ba2 0x1c2c02f846f157e 0x11b41f0896d138e 0xa5c03a827f0bce)))))) (q (q (q (q (q (w 0x17e05985251396 0x3aa407e8c5f01b5 0x95c3aa83cb06c7 0xa5c03a805f130a) (w 0x2cc13f801107c2 0x17b41d0405f88da 0x9fc236805f052f 0xd943d386be80bf)) (q (w 0x2e3c1068b330e8a 0x271c02f87270dba 0x1d413f85e7080a 0xd321d0c34f0166) (w 0xd8430d8595031e 0xdcc1d089cb0626 0xfec4da88df02b2 0xd3c2f382f50f5e))) (q (q (w 0x17c13f870b075a 0x2cc1f0896d0dd2 0xd3400a8984869b 0x17c029805f0166) (w 0x2e04579405384fe 0x564535405f90ce 0x3abc30d8ace8167 0x32f431c83690cea)) (q (w 0x46a1a6c251165a 0x1ac456280fb0372 0x19d430d8a3d159e 0x8e411986391ca2) (w 0x9443858fb51726 0x8341c283a3089e 0x1764381834d0ab6 0x261c4eb805302ee)))) (q (q (q (w 0x3abc31a8ace8373 0xe140dc8369073a 0x261c4eb8011069a 0x1c0c02981770bb2) (w 0x8e607689728373 0x28ca1a6c431005d 0x13ec6198ee308b6 0xdb4562811b1b8e)) (q (w 0x2c2c197870b06ee 0x1fa442e8a291502 0x275c2ec870d10ce 0x19d404182f2869f) (w 0xdb456287cd0236 0x23841b2843b07ca 0x157c2a883851866 0x199c1f9834f0ab6))) (q (q (w 0x2e7c19789ed1616 0x1c2c22f81b91296 0x1f3c4c38251071a 0x219c3f484d713ae) (w 0x218c424885d1452 0xbc0bb85d90e1a 0x1b2c029834d037a 0x1c344338b8115e6)) (q (w 0xd340de81770bb2 0x22420dcc0530d96 0xbce0e088b51b0a 0x6e400885e507bd) (w 0x17945a0434d805e 0x18c451e434f8b2a 0x83459986bf0db6 0x2e3c26b87cf130e))))) (q (q (q (q (w 0xe140418230841b 0x2b040bc436180e2 0x1aac1f283e9070a 0x30cc10f859f0b42) (w 0xa8c33380bd02fe 0xcbc3658e89054a 0x17946e889871296 0xbc3e7820d0b2a)) (q (w 0x87e0dc834d09ae 0xd8625183611b8d 0x1cf408d866709f6 0x1f8443c8ac510d6) (w 0x1a5c10f8abf0efe 0xcbc365870b0d36 0x37440a089871296 0x1f3c10685950bca))) (q (q (w 0xd3402984d7005e 0xd8408d421f8372 0x21f4333815d1866 0x3744696821f045e) (w 0x1b2c38581410bca 0x252c19782510bb6 0x1f3c1068595130e 0xd3402984d7005e)) (q (w 0xd3426b8a810372 0xdac75683a4843f 0x219c4f68b810386 0x20445e580c1018e) (w 0xcbc10f845f1aaa 0x1b2c385820d1296 0x274c4ce85db0372 0x135c01787cf130e)))) (q (q (q (w 0x275a063c053069a 0xd3406381b989ae 0x8360758230818f 0x236210fc0e711ad) (w 0xd640c9422f81ce 0x31c27141938dbe 0x73a1a6c51909ae 0x2bba1acc1d11906)) (q (w 0xd862ca85e51dae 0x219c3f48eaf06e6 0x1b2c2ed86e90e1a 0x14c26b87cf130e) (w 0xf943bb8ca286db 0x2ec2cf859d055a 0x30cc09f813b02e2 0x2a42ca85e51ba2))) (q (q (w 0x1bfc06a87370dbe 0xd941c2858c8177 0x2b1a09fcb33180a 0x10f400f81c502aa) (w 0x2e041288af71cd6 0x217451488670f66 0x1ba438688631092 0xc8c19986cb0bb6)) (q (w 0xd861b089d0855b 0xeec1b88373055a 0x4fc4a5899d10fa 0x1ba438688670fd2) (w 0x261c12886cb0bb6 0xe7602984d70f9e 0x7c0e281550531 0xdc40bb8af71cd6)))))))) (q (q (q (q (q (q (q (w 0x2e04757836d06d6 0x252c42e8a290f66 0x1c3443387e9027e 0x94436585db0dd2) (w 0x14c26b87cf130e 0x16ac31f82ac82ab 0x1b2c2ed86e90e1a 0x71405d89d0838b)) (q (w 0x26740aa831d075e 0x1f3c4c3813f1296 0xd3402984d7073a 0x2ee0638519005e) (w 0xd840aac1a317cd 0xfcc30e861f0652 0x1c8c28881d702b2 0xe7405d88bf172a))) (q (q (w 0x2674063813f1296 0x146426b87cf130e 0x216c56a885d1452 0x176c1a686e90e1a) (w 0x2ee3658053005e 0x6e2063c46507a1 0x16e405dc5190176 0x36cc1b98c4e827f)) (q (w 0x4fc2ed80e711be 0x14c4e38251137e 0x2bcc4e041b98176 0x1c344338b8104d2) (w 0x1ba44e385db0d9a 0x6e44c2801500a6 0xc920e2c13f0176 0x219c3bf82850232)))) (q (q (q (w 0x46637486cd0e1a 0x1812134c2690f91 0x27041fe85df0f2e 0x1ba457942ad95e6) (w 0x19740dd43259702 0x29dc2f28595184e 0xd3638083e519ea 0xab417383251382)) (q (w 0x261400a8b810582 0x30b438688670372 0x2ec4e385db038a 0x85409f86e900a6) (w 0x15940878098827f 0x43e09f8a188133 0x1aa20dcca2f0b1d 0x32ec3a385990b36))) (q (q (w 0xb7c06f8c6d16fe 0x2ccc1b28727051e 0xdcc62783ba838b 0x56467e81c512da) (w 0x2b8446f81b90166 0x14541288b3306ca 0x271c2ed80111396 0x2ec09f89bd0dce)) (q (w 0x291a0dcc053021e 0x1e940c381c58036 0x544c289c312be 0x32c7e38eac851f) (w 0xabc04d8c328197 0x1c4c18e8a471752 0x2ae40b58099197e 0x15cc4e38011117a))))) (q (q (q (q (w 0x226446f8015130a 0x26e3fd854c8133 0x16d44b187210ce9 0x6b426485b307de) (w 0x2fe20b5c0030962 0x3243b782a50082 0x400e89048083 0x1eac0b580408003)) (q (w 0x32459384c8803b 0x74402d80030076 0x2b140a28001003a 0x176c19780b3197e) (w 0x1ecc3f4885d0d92 0x216c40288670efe 0x1b9c5e588631092 0x1e343c18a0106ee))) (q (q (w 0x353c3a04003984a 0x26644e1800305be 0x1154118400392da 0x32142c7806b03be) (w 0x3a41b281790422 0xc3c17283cd0792 0x2d4c06f8c3d0d8a 0x5040018985002a)) (q (w 0x43c4e380530022 0x4fc4de81b90e6a 0xe1b480bb12da 0x2e9a00ec9ed000d) (w 0x261400a84dd0e36 0x187c33a8639003a 0x2174514801103fe 0xaca00ec8631092)))) (q (q (q (w 0x2f2c4b6801d0006 0x6e409f89bd0dce 0x14c05d89c70bb6 0x7658580068007) (w 0x77c5d080e50139 0x163c1088c8508aa 0x11400783cd0792 0x1b1418782e506ca)) (q (w 0x2d4c1ca80df187a 0x1cd40088985002a 0x944001801c801f 0x219c3f4896d001e) (w 0x1b9c08781b91796 0x4fc4de8053138e 0x1ac52340038176 0x2e1c0e080bd01fa))) (q (q (w 0x1322007c3ad0582 0x2ac21184e50c32 0x1640658ead0212 0xcd404c828f03a6) (w 0x1e341b9836b1332 0x1fac3ca895f0f46 0xee0d189c31d8e 0x10622e80c707e9)) (q (w 0x18746e3847b0a25 0x12bc39e873b09f6 0x26c02084c90d3e 0x1d440d181a10076) (w 0x237c2af8573138e 0x1fac4af881306e6 0xd644e18ec70fde 0xee4e1895f0f4a)))))) (q (q (q (q (q (w 0xccc33e84f70e7d 0x157c007803b0c3e 0x176c385837311be 0x1ecc3f488650d92) (w 0x217451488670efe 0x218c424885b100a 0x1b9c08781b91796 0x4fc4de8053138e)) (q (w 0x4ca007c0030176 0x13c408c8001017e 0x163c61988bd0676 0x27044538bdd06ca) (w 0x270c1c1837d15e6 0x1ecc36485db1332 0x2eec5c08bb106d2 0x219c3bf8003050a))) (q (q (w 0x271c4de86e71796 0x5402981b9021e 0x2ec09f800f130a 0x37fc23e8cc88003) (w 0xda400088df15c2 0x2f2c43188490bb6 0x26f4373810f0372 0x2ec09f8053138e)) (q (w 0x15141a9853e8003 0x1ef43f880410992 0x6740d181a10cee 0x22b45b586a10d4a) (w 0x216c40288671702 0x3e19188631092 0x26644e181c51d59 0xed400782c50646)))) (q (q (q (w 0x176c4cc89c31d7a 0x2e0466187e90d92 0x271c3738bcb10ce 0x26145b38014801f) (w 0x2e043a88001001e 0x1b9c0dc8bcb10ce 0x4fc4de8053138e 0x1afa000c0030176)) (q (w 0x16341c5847908aa 0x128c05280a70b1e 0x41208c7500e2 0x14c05d813f021e) (w 0xe00a89668003 0x4c35d86ab0a51 0x155c38087630e5a 0x4017800f9bd2))) (q (q (w 0x193c1e9403b86d2 0x1284397876507ca 0x662020c0010bee 0x3cc469a8045841e) (w 0x37b404b8041070a 0xbc26b836900a6 0x17e2020c7030002 0x193c6c98cf10bd6)) (q (w 0x1044b740598942 0x21c201dc4d70076 0x10ec33484e90996 0x10642e8a290936) (w 0x10402dc0e711d9 0x1d8c38d872d0026 0x37a43808e7d0aae 0x106374870d0002))))) (q (q (q (q (w 0x193c0bb81a30f0d 0x1044708dff0c72 0xda41b9836b06e2 0x2b544338b810002) (w 0x14c374870d10b6 0x104007828c8083 0x135c36586690076 0xee1b48001005e)) (q (w 0x5da007c00f0001 0x442ec800f00b2 0x325a007c00100a6 0x4e2020c7010aae) (w 0x263c28e8083017a 0x564003811b0cce 0x252c19983bd158a 0x1c2c3f4877f04ca))) (q (q (w 0x1f3c334828d00a6 0x37042af88e1070a 0x3c01d81ff0082 0x41b4802f09ae) (w 0x1640de40978022 0x26600080110e1a 0x82c4a5810d0e45 0x68c0e782650302)) (q (w 0x157c6dd87c502ee 0x28a422f837311c2 0x219c42e87b3012e 0x10414687cf0132) (w 0x135c007803b03fe 0x14c0088369005e 0xee36580010cd2 0x1066f08c390469)))) (q (q (q (w 0x1cc204bc2851775 0x1cac017800101da 0x266017800109ae 0x1c3434d86971e71) (w 0x1f8c55f8a29159a 0x1b2c19783b50fc2 0x155c380858a8137 0x1a2c3a483a6813b)) (q (w 0x1c64a8d83013a 0x443387e9076a 0x2762ab8735075a 0x1c3407681d90fb1) (w 0x1b2c0008557013a 0xec01780990136 0x274003845e813b 0x26601d80990136))) (q (q (w 0x204dc51b0001 0x14741c2409d84ca 0x252c5ca8da11526 0x1fa41da8519013a) (w 0x264374870d10ce 0x135c01d86cb075a 0xa3201dc02f0002 0x4334803b0136)) (q (w 0x134201dc02f09ae 0x17640bb897301de 0xbc01d800100a6 0x1041b28db08133) (w 0x4404c864f0cb2 0x3c00080530ba6 0x5da04cc02f0076 0x14c00085d90a36))))))) (q (q (q (q (q (q (w 0xb04020802f0076 0xec017800f0132 0x338a007c00100a6 0x195c59b403b864e) (w 0x266380817b08ce 0x356c64584970025 0x1cb42b08b5a8137 0x1046c386270026)) (q (w 0x2c9204ec64f111e 0x3b741c240ab865e 0x9040388a93120e 0x146408d84a709ae) (w 0x3c029824f0e16 0xa32007c001005e 0x4334800f0a36 0x16e4007c02f09ae))) (q (q (w 0x18e41b485aa805f 0x47a059c461198a 0x400880b31eba 0x3c4e086e500a6) (w 0x39c38f82c48167 0x30b438688671702 0x27040d186e50166 0x324a059c053001e)) (q (w 0x3c00086cd0eae 0x20c10640bb875a 0x324c44c831300e2 0x47c61689cb05de) (w 0x58400984970176 0x15ac2b3856106e6 0xbc16080b31a5e 0xeb400080110ea2)))) (q (q (q (w 0x270437289bf00a6 0x26a017ca19001e 0x100c2f58d9d07fa 0x4017864f1432) (w 0x26e2e08012805f 0x70a059c3730c45 0xa543a040bb865e 0x36842ad85510026)) (q (w 0x3c000802f01da 0x1b3408f8c2c818f 0x28dc46f80b30e1a 0x401780530022) (w 0x3c063896d0dd2 0x270402080588167 0x4401780c70166 0xbe007800100a6))) (q (q (w 0x10632786590135 0x27546da83f91432 0x14c01785d91382 0x52017c00f0002) (w 0x261402986e500be 0x1764386800f005e 0x1ba400a86cd00b3 0x261450c80ed12da)) (q (w 0x26e0078053005e 0x193c201891303b9 0x4450c809b1382 0x4007802f130a) (w 0x145461680588137 0x14c007802f0136 0x2c4b640538dca 0x433489c100a6))))) (q (q (q (q (w 0x26c007802f130a 0xbc4c2809b0d8e 0x60088001001e 0x792007c0111045) (w 0xbe03485ff0322 0x292029cef71399 0x4a02cc49f0e86 0x9dc24f80590926)) (q (w 0x2ce178897c8137 0x18443068a311eb5 0x1d4c04f8758818f 0x15e411e8b8a813f) (w 0xa1c65640cb8a6e 0x1c9c7dc82e681bf 0x3c8c23540ef831a 0x494530410999b6))) (q (q (w 0x47e4bd810f8df6 0x4942f48ad70e29 0x2d8a09cc6fb0daa 0x355c0d485f10c12) (w 0x224c3ef8a25174a 0x1b4c5c587bb0fee 0x584142850509fa 0x150209fc6f306e6)) (q (w 0x2d8c18e81459b8a 0x18f408484c1114a 0x27c40b08373027e 0x27ec073842911d6) (w 0x47c1428139141e 0x3b403386d309f6 0x2bb4320887a8213 0xee43a587bb0c36)))) (q (q (q (w 0x15f42ba8cc7063a 0x13f436984fb0982 0x47e1ba89fb0a0a 0x58409cc0e711d5) (w 0x43c4bd811f027f 0x42607680670212 0x426084810f140d 0x2d1208fc6031cc5)) (q (w 0x1d643ad88870446 0x1bbc1ba85370c92 0x69c18b879282d7 0x5ee1428beb1aae) (w 0x23ac03785630135 0x26e0b48161114a 0x1dfc5a480f1054d 0x221c0b4c2411702))) (q (q (w 0x3ba429787590eb6 0xa2c4f88beb02f6 0x27ec66380df0656 0xd441ba82851362) (w 0x1b4c04d84c100ea 0x13f42828109023e 0x37c6f28a0e81bf 0x13ec084811f12f6)) (q (w 0x2d7c02c88a481bf 0x158c6928241048e 0x37e07680de80b3 0x130466385f1056d) (w 0x42633489fb0da6 0x1f7c47580590775 0x355c0a48a250a76 0x5ac3dd88330bba)))))) (q (q (q (q (q (w 0xa1450783750212 0x141427e897b010e 0x26c33489b113f6 0x3b400883ad01be) (w 0xc74260814c80b3 0x13ec217861b0e96 0x26e02c8a070da6 0x1cd404d85c711d5)) (q (w 0x26c0d889f08137 0x3b44bd409b8022 0x5a204dc09b0213 0x1904443875b0982) (w 0x3ba454e852f15da 0xa1428284fd0da6 0x47e18f832b06ea 0x1d6c3f2857709dd))) (q (q (w 0x47c12486430776 0xc743a580750c36 0x27ec27d83751302 0x26c50781091362) (w 0x16450380df0ba6 0x5841ad88ea80b3 0x44077405980b2 0x272410980588137)) (q (w 0x39c46f40598426 0x2722077c16101bf 0x16408fc8c90a12 0x6342b0862a80b3) (w 0x5a600885e31496 0xb9c18d86351dc9 0xbf4525818d1456 0x5ae00886d50df6)))) (q (q (q (w 0x5aa02cc21300b1 0x141c4e4416982d2 0x5ee02c8a0d02d7 0x2d1c09a8e4d0849) (w 0x3be02c850701de 0x3be077850701bd 0x1640778c291921 0x584726405982f6)) (q (w 0x4d421280df01df 0x5ee39a8507168e 0x2b740db82d50171 0x29dc57a80130966) (w 0x1c142ca85e5069e 0x4410380868173 0xa41cb80b8810f 0x27c407086db069e))) (q (q (w 0x2e60bd8a0d09f6 0xd020c0c35f0331 0x283405c854107d2 0x42205cc9f102f6) (w 0x16450380b90cb6 0x514452418d8272 0xc7c5f58921049e 0x26c401f831d0656)) (q (w 0x13ec0438139141e 0x5ec5068059075a 0x1424464850509fa 0x2e60c680b91392) (w 0x1aec6f880350ee1 0x7ac2fa86251bc6 0x3a144f940358c5a 0x51605c82fd02f6))))) (q (q (q (q (w 0x25b20c6c09b1399 0x6c61ec81ad97fa 0x25b20c6c9c7031a 0x5a402983d9026a) (w 0x13ec4e589c7031a 0x2e40bd8059075a 0x6c44e34053828a 0x63604d8a0a826b)) (q (w 0x1d645f5824b1895 0x1f7c44380cb138a 0xdd45a48a251702 0x196c02d41b18346) (w 0x23ba0dbcbfd084a 0x25fc32d81b981ce 0x13ec0db8e530136 0x26c0c68a088137))) (q (q (w 0x2cc46b409b89f6 0xf6412883a917fa 0x271478440b38136 0x1f7c443898f0196) (w 0x1f445128b81157e 0x25e40d183751692 0x2cc4d689f717fa 0x130428284fd0136)) (q (w 0xf645fe82cc8137 0x10cc4638169119a 0x13ec02985090136 0x2e40bd8059075a) (w 0x3a144e54053828a 0xd204dc17b0172 0x6c450840358daa 0x13f45df8dd9084a)))) (q (q (q (w 0x3a144ff838d0a0a 0x2e40a280530136 0xd2029c05902f6 0x39e44ef40358022) (w 0xd43018dda80b3 0x23c44e640358daa 0x26fc4b683d90137 0xbf402c8bfd138e)) (q (w 0x14c27d8035021e 0x163c3848628806b 0xd942c240b39966 0x25b474e809a8173) (w 0x2ff45a389c7137e 0x13ec01a8ad312d2 0x14c0f7403580a6 0x381c0c08c4c8137))) (q (q (w 0x19943188fb9088a 0x1e142c78d690026 0x26c530812515fe 0x4ba065c6fb09f6) (w 0x25e4474828506e6 0x4be1bd88d6821f 0x5161288fcd171a 0x1524125887901e5)) (q (w 0xdcc32287930386 0x27dc4bc88e9021e 0xcbc36986eb028a 0x12fc3fa40f38e3a) (w 0x7840e18a790342 0x9441bd82850dde 0x3cc4f788e512e6 0x1b4c17e871d01ce))))))))) (q (q (q (q (q (q (q (q (w 0xe342878501065e 0x3ce27d80b301da 0x25fc37981a303c1 0x23c44fa88ef1416) (w 0x3b405980f301ce 0x2b4c01a82fd09f6 0xd604d80530196 0x3ac04dcea902f1)) (q (w 0xc04065c0751832 0xf6445a4035806a 0x2cc09a40f3918e 0x27344df82fd1382) (w 0x271a087c9bf11e2 0x3a744e641358b46 0x4d45a38bfd12da 0x43c1808fd315a6))) (q (q (w 0x2b4a087c9bf11e2 0x4d646085111d0a 0x5a609a84fb0165 0x5ee7e0837514dd) (w 0x14b42ac812f0971 0x5ec4bc82510172 0x394c07980c5065a 0x3ca05cc6d30f0a)) (q (w 0x2e4569851101da 0x2e60b4813509f6 0xcb453c838f15a5 0x230c4fe82510a22) (w 0xbf40b480b913de 0x2e940dc40b98da6 0x68c7e087c3144a 0x2b4c729897f0de6)))) (q (q (q (w 0x2e446689f50a22 0x13ec09a88f105fa 0x13ec01a810f0426 0x28fc647403580a6) (w 0xa7c33285408173 0x14c4f380e70b12 0x283a087c03509f6 0x183c506412f91e2)) (q (w 0x27240768fa0826b 0x4bc01a810f1192 0x13ec029803513ce 0x26242838994806b) (w 0x2c44bd4053930a 0x264c09a80b18122 0x190c5ed410f806a 0x232452480ca825f))) (q (q (w 0x279c01a89c90a12 0x5a629d8820826b 0x25ec0b481cd13e1 0x283c07388eb01da) (w 0x281c27d86db1efa 0x272428488c9141a 0xd44c989e7026a 0x2a6c1ab811e826b)) (q (w 0x283409a899309f6 0x279c0b589e7006a 0x2322087c10f023f 0x43e08f810f0b8a) (w 0x43c6048e8500a5 0xe1c1174053806a 0x259c2eb863b085a 0x84c05980ed1322))))) (q (q (q (q (w 0x53c02988f1132e 0x13ec01a810f1812 0x14e18e8390806b 0x2ce19383390f71) (w 0x1af41ff822509a5 0x2a6c6178d170d66 0x441ab86251c3a 0x4163208104821f)) (q (w 0xbc2d081950c6d 0x1a43d6411f8bfe 0x5ae00881fc826b 0x2dca0c0c01114a9) (w 0x445c4418d8022 0x6c60088c808343 0x9b20dbc011166d 0x4468e41b98022))) (q (q (w 0x74e0088c5a8387 0x4320ecc0111de9 0x44624410d8022 0x7860088c9a83bb) (w 0xd0a0f5c011073d 0x446b641ef8022 0x7fe0088aa883fb 0x62a023c011008d)) (q (w 0x4420c418b8022 0x82e008825a840f 0x1802106c0110869 0x440ea420f8022) (w 0x626008818883ab 0xf2a06cc01101b1 0x4404c42238022 0x28c11f84108023)))) (q (q (q (w 0x76410d821d0086 0x129c0dc83cd0726 0x84220807c8087 0xedc095812d0612) (w 0x95412487e10efa 0x260c0988b9f10ee 0x1b4c4fd8a071602 0x3162010ca0d065a)) (q (w 0x56c030407d87fa 0x18ec3ee810880c3 0x39c475828b13e2 0xd42c1881b147e) (w 0x26607388eb0a76 0x29c07e802b0a81 0x11f424388a504e6 0x341c72e402b80ea))) (q (q (w 0x17fc007801307ca 0x264507842907ae 0x39c475815b0056 0x281c4648a4900ea) (w 0x23aa007c99313ce 0x3b4073897b02d2 0xc740a582a48133 0xa140d186f304d2)) (q (w 0x26450780ed12f6 0x3143698a0713e2 0x279c4c9800f1392 0x14ec09c400f9192) (w 0x52e330800e8147 0x97422484470d0d 0x7746ad89350f52 0xff40a58a0f0806)))))) (q (q (q (q (q (w 0x3e4c98735001e 0x3ac09b81910a81 0x29243a785ff00ea 0x2e7c3e88af28297) (w 0xfcc30e815482d3 0xcf401d873d0e7e 0x2e7c3bf882b10f2 0x1b444d8897b08b2)) (q (w 0x3b40aac5d70676 0xd44f8814b1392 0x23aa0a5ca071192 0xac0738a0f00c2) (w 0x264c5038a490852 0x24d4076834c8057 0x1860e684031ab6 0x28340a583fd0056))) (q (q (w 0x3e4f388c9001e 0x1b4c062814d0271 0x42419681671392 0x3e4f3800f1192) (w 0x3b43bf868112f5 0x854507805710f2 0x27244c987fd141a 0x39c50988ea8057)) (q (w 0x27247e08abf0fc2 0x2324007802b065a 0xb411d400f8212 0xf3c2a081db0362) (w 0x9d40378b7b03fa 0x1e403b8eac8057 0x2d5474a8878805b 0x1b44379832d06ea)))) (q (q (q (w 0x1ec3ce80928297 0xaa452e87c300f2 0x1b4c4528053050a 0x28344e4802b018a) (w 0xd44bd83871252 0x7940bf89fb1362 0x56c007835104ea 0x14ec4f886eb1192)) (q (w 0x1d407388eb141e 0x3c524818b01da 0x2894579402b9326 0xe4418e84590f86) (w 0x264c00788c91392 0x25ec4f88a0f0dd6 0x2722029c9e70056 0x242c43c877f08b2))) (q (q (w 0x25ec0298a0d0676 0x3b450789e71192 0x1e60ea839080a7 0x272403c81691419) (w 0x14c076897b0de6 0x3c46489930056 0x482015c9f113ce 0x17dc1358f3100d6)) (q (w 0x1dbc03b825880a7 0x8143c587b90f82 0x40c08081a90766 0x1bcc1968a5f06e6) (w 0x4ac09682851aae 0x2afc512877d0fc2 0x3147e087c30f96 0x27ec4d880351392))))) (q (q (q (q (w 0x59c196800f0cd2 0x39c47581091192 0x1de4f3802b13e2 0x1f0c5128ba50271) (w 0x68c37989c91f82 0xac03b81091192 0x624506402b93e2 0x25ec37783871252)) (q (w 0x28c07388eb1192 0xac4c989e7141e 0x283c0768d1f001e 0x39c47589e71192) (w 0x356c6928c8a80ef 0xff403b807992ba 0xae007802b0bd6 0x3e015851b001d))) (q (q (w 0x240a015c1810791 0x2c7203bc1610a76 0x29240708541056a 0x1f1c506407b801e) (w 0x2832049c00f1326 0x2140e140a3821e 0x283c04c807a810b 0x19c42174099940e)) (q (w 0x39c47580771242 0x3c01a80ed12f6 0x279c50780990c76 0x181c5064077940e) (w 0x371466c8d170133 0x336c12088a500fe 0x289418e87df1b66 0xdcc2a082c91c32)))) (q (q (q (w 0x1bcc07388eb02c2 0x3b403d897b050a 0x406503800f00ea 0x9142c185311465) (w 0x94c2438c9d0a72 0x2a42081c5d702be 0x1fc246823107ae 0x207c01d8103114a)) (q (w 0x1f543eb8a291092 0x2bcc03583e90fa2 0x26c401a80eb0a82 0x1bcc07388eb140e) (w 0x3b44bd80930da2 0x1dc4f38101001e 0x196c09c403b93e2 0xec0848101140e))) (q (q (w 0x264a01dc9e713e2 0x4e203bc00f0146 0x283c03b807f96ae 0x68c142803b13ce) (w 0x27c403d80ed12f6 0x11d42b0808480ef 0x3ac2a08e6900d6 0x1dc380820701c2)) (q (w 0x1de01d800f1326 0x1ee24583f70cd5 0x22942428ad90901 0x37142c187df110e) (w 0x150466f8d1b149a 0xcac18f8a0d1a2e 0xfc77d8149063a 0xd450783750a76))))))) (q (q (q (q (q (q (w 0xa1408e89fb1362 0x23ac0b0897b0de6 0x279c00780ed01ce 0x21c04c408580f6) (w 0x23ac0b0808506e6 0x3b44bd86f301ce 0x2161d689e7001e 0x3aa420d8c1903fd)) (q (w 0x22942fb8071094a 0x2cfc51287df1802 0xb0414281a30382 0x283c08483ad001e) (w 0x27c401d808513ce 0x68c57c409380ee 0x23ac0b081090de6 0x24c0438a0d01ce))) (q (q (w 0xec03b83ad010a 0x17144f8800f13ce 0x14ec68c400f801e 0x2d544d388788077) (w 0xcbc1b982850dde 0x216145800e80ef 0x21400783fd00c1 0x1bbc4d58a2680c3)) (q (w 0x11f41714085870e 0x264c0b085410076 0xe1c0428a0d0312 0x283c076897b050a) (w 0x18407388eb006a 0x1e201ac9e7001e 0x26ca01dc5eb07fa 0xd45ef88fb16de)))) (q (q (q (w 0xff403085eb0076 0xaa007c00f01c2 0x7aa015c18d04ce 0x4945ae40358c66) (w 0x18622d87208077 0x1bbc19780bb1cc9 0x1a0203cc6d106ea 0x296a042c05715f6)) (q (w 0x39c474408780de 0x3e0b9800e8127 0x27ca04cc1e713e5 0x28e4fa89c115fa) (w 0x82a05dc0530025 0x3d92015c02b03de 0x4062c78589161a 0x40e007867f1419))) (q (q (w 0x4260078e7513b1 0x3944133831106cd 0x1d94556802b0792 0x34c09a402b8736) (w 0x1c7441d801c821f 0xef458c8414803b 0xbfc20e4121865e 0x17fc01785a1032a)) (q (w 0x130c175817f07c6 0x1dfc40080750552 0x15c475887910e6 0x29244bd8285172e) (w 0x2764254833b0da2 0x283428880c5001e 0x4244f389930162 0x88c2af802a805f))))) (q (q (q (q (w 0xac03a83628057 0x23244e4802f141e 0x264c0588a49001e 0x2c72015c10913ce) (w 0xac52482eb00d2 0x82c133883c805f 0x335c0f14057841a 0x27c42f385cb0836)) (q (w 0x201c16784c90b66 0x21fc4408b81022e 0x2fdc1c38547110e 0xa146aa8a0f0e3a) (w 0x23ac25480b1141a 0x39a40288cb712f6 0x27644e4807501fa 0x3c015802f1492))) (q (q (w 0x15c08489e71326 0x127452489930056 0x1852015c10913ce 0x276450789c9010a) (w 0x23244bd802f801e 0x22942ff808680a3 0x4c401083e302c6 0x1b444e480c50a22)) (q (w 0x23240288123141a 0x86015810913ce 0x27241a5810f05d5 0x15e00789d90042) (w 0x30cc77180610e79 0x20c7998dc709f6 0x9041248a0f014e 0x22947bc8bc10946)))) (q (q (q (w 0x57451487df110e 0x184c3e88a251702 0x15c4758f5306e6 0x27243698615065e) (w 0x26c4503802100ea 0x4244f3800f13b2 0x4c2010c97b0056 0xb0a015c6d10a22)) (q (w 0x127401040578942 0x47a010c10913ce 0x17fc1f48191140a 0x1d433f899b00c3) (w 0xba408489e7001e 0x9c4e440218042 0x279c24e80208107 0x241c45240218212))) (q (q (w 0x9e402140879e66 0x564085404385ca 0xbe01788c8814f 0x21fc3be81051a99) (w 0x14445cf838910ee 0x272419d8a43018a 0x27ec4d880b1141a 0x151c55a810913ce)) (q (w 0x41600789d9141e 0x23ac08280831325 0x283c017897b01ca 0x2294503800f13b2) (w 0x3042d3402f9192 0x2e043bf84f51676 0x1c74368873d10f2 0xfe441489f08107)))))) (q (q (q (q (q (w 0x37cc4fd89b107da 0x122406e82eb1ed6 0x2c450685891866 0x3c4ec8a0f0042) (w 0x37608489e7140e 0x8406e81c11115 0x1ac17540dd92f6 0x38a082c5e5083a)) (q (w 0x27c40d18829188e 0x27ec4d883e5020a 0x1254010800f13b2 0x14b47b2810913ce) (w 0x40c4d788eb01ba 0x276455a8a0f12f6 0x4244f38a07001e 0xb9460c899a81bb))) (q (q (w 0x19fc5068cd31326 0xbc06e80e511d6 0x3c4ec8a0704a6 0xbe4528a0f0042) (w 0x662071c1631669 0xa542fb8f3104de 0x38c4c98da11eca 0x283446488a50042)) (q (w 0x4244f3802f0cfe 0x25ea071ca0f001e 0x19fa071c0e301ca 0x36841488105801e) (w 0x3c08489e701c6 0x36844f340e3805e 0xa54175410b8212 0x279c007810b1eca)))) (q (q (q (w 0x47e017810b8212 0x23ec71581bf1c1d 0x13243ae85b113e2 0x2e0408b880b110e) (w 0x2d9c25487d10fae 0x15c44bd89c9070e 0x334c4c98d9503c2 0x47c47585471b42)) (q (w 0x38c7058a0d0e3a 0x279c01088a5005e 0x276455a8a0f0212 0x6944f8402f801e) (w 0x105c20e83ed0bca 0x21dc40184c307c6 0x272425480c50a22 0x41450686d10676))) (q (q (w 0x844fd89b11192 0x3c4ec8ab5141e 0x1c408489e70946 0xbaa071ca07005e) (w 0x39406e824119aa 0x4244f3802f0946 0xdec00e40dd81c6 0x25ec3bc82e51326)) (q (w 0x3744758547135e 0x8450380e30206 0x3c4ec8ab5141e 0x315200ec02f00e2) (w 0x272401583e30bee 0x19fc50680431326 0x14400788c9003a 0x10e08489e7005e))))) (q (q (q (q (w 0x2832028c10b0039 0x144475867f01ea 0x37600789d9141e 0xed41208cd51335) (w 0x2f041bd88870fd2 0x25ec0f08993065e 0x10c02888eb01ba 0x128c00e867f141a)) (q (w 0x3c4ec8a0f005e 0x272200ec10913ce 0x28340b1802f9306 0x279c76c81231326) (w 0x281c129801d0212 0xb409640438042 0x28943b9877d0596 0x14d43e187cb06fa))) (q (q (w 0x12a406285110d02 0x2c4506833b1392 0x355414288971326 0x27644fd89b112f6) (w 0x4244f38021001e 0x55c017402d82ae 0x10c475867f141a 0x3c0108a0704a6)) (q (w 0x321410881de805f 0xe5417283cd0792 0xb433f802f1326 0x2294129804311d6) (w 0x281c00e8021001e 0x3940aa402d9192 0xf8c20e85e513e2 0x264c27d89c90056)))) (q (q (q (w 0x842af8ed91b8e 0x1c425188c9140e 0x279c0168123141a 0x105a010c109003a) (w 0x113411880a1009e 0x163c457842708aa 0x48c01080710946 0x7408489e7005a)) (q (w 0x16242958c328043 0x3ccc24a8c108057 0x279c00e80210056 0x1244d440218212) (w 0x36842ad85f70082 0x36845498f33089a 0x279c00e8021001e 0x3c646d0401d8212))) (q (q (w 0x3c01840219526 0x185429989cc8057 0xbf40078e70805b 0x30244c6402f803a) (w 0x12660489968087 0x27ca027c3d91399 0xbe00e82fd005e 0xb2a028ccfb0039)) (q (w 0xbf47aa80490786 0x13c0d185d7050a 0xb430a802f0396 0x18544b6802b003a) (w 0xac30a89c70056 0x746e1894a805b 0x72016c02d001e 0xb6016802f97fa)))))))) (q (q (q (q (q (w 0x1354027cc091309 0x2732058c01d0143 0x32fc3f08a291216 0x1e844bc40dd8676) (w 0x372071c9ef1416 0x72c07182511306 0x376286833b05fa 0x4ca071c4f30039)) (q (w 0x1a744e0896d0826 0x2a7c39e8329053a 0x1f845128ad51452 0x2fc061860b0fbe) (w 0x249465f8b011306 0xcec36882510956 0x24b417e8f5500ce 0x143405880dd01c6))) (q (q (w 0xb600e802b005a 0x2c2061c04f0039 0xbc015802d02ce 0x22fc26a88bc805b) (w 0xb6031802d001e 0x2b4c140834b0a29 0xbe00e8573001e 0x28ca058cc090039)) (q (w 0x4f439d80dd8a86 0x28fc43c8eb71cae 0x1e4c15287c30efe 0x1c7431d82850da2) (w 0x3d6604899081c7 0x1e433681271669 0xbe017802c8207 0x8aa082c1cb0039)))) (q (q (q (w 0x38cc73883d91c3e 0x2b4c17e800f020a 0xbc00e802d0ae6 0xd2c4e3801d17fa) (w 0x15cc0078ad30502 0x1602016c02d003a 0x122017c01d001e 0x13c7d980851c3e)) (q (w 0xb400e8bfd003a 0x25cc08189f48213 0x280c1638fc08207 0x27a085ce9d139a) (w 0x69416884c710fe 0x14445cf89830c76 0x25d44b6897f018a 0xcec36881030216))) (q (q (w 0x387c7aa825100ce 0xae00e82fd0056 0x271c0bd8e1f1415 0xbf401589ef12f2) (w 0x414084802d003a 0x2332015c01d17fa 0xbf44618e9d09e6 0x2c445b80af116a)) (q (w 0xac463802d003a 0x23345fe80f2805b 0xb436b85fb1aa6 0xac46180b1116e) (w 0x13a015c01d05fa 0x3c00e82810c2a 0x188401a81f4805b 0x196c11588df0dee))))) (q (q (q (w 0x1b540d6810507b2 0xbf44e58e71137e 0x7414086150056 0x271c01683ad001e) (w 0x3c00e82810c2a 0x239c39387b6805b 0x35a40e583d90456 0x16428a89c7035a)) (q (w 0xb42b9803d0a3e 0xbf400782810c2a 0x3ec2016c02b003a 0xd620a88791702) (w 0xdac1b8850b09fd 0xd201ecb9b0242 0xb1c04b803d0afe 0x1bc412882850346))) (w 0xf6057896e806b 0x27cc0911b1 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,100059853537332),(2,1823994134176776196),(3,12281454644),(4,8301958157964865077381),(5,1013416031312355440),(6,119860593524869),(7,14429388853),(8,1148557009375387700),(9,14631420108),(10,1581108),(11,1148557009308360919),(12,15033172008),(14,16643981365),(16,9408956502805711134840),(17,8560081975006121230376),(18,314474553079777630087809523753),(19,4685864854623413854237),(20,1144046262251348114),(21,131951865298997),(22,131949717815349),(23,65976469553205),(24,14362280022),(25,1013427576855535702),(26,1393950400152372483057443911321932195848167465),(28,9195020328),(29,16712122408),(30,1121513960731230248),(31,4685909879624235917343),(32,1148550411634614478),(33,16710983744),(34,797227852612673577),(35,132501687664680),(36,139654687866944),(37,117655865049152),(38,113260906135695),(39,136899801382942),(40,65974993068072),(41,9372031483412243456041),(42,574473698805677192465142054952),(43,1085495068645720104),(44,1139537160098857056),(45,138552894521374),(46,1139537712472424501),(47,13909376512961571889193),(48,76171182086288098947276840),(49,1835104),(50,882795697455374469),(51,1491011),(52,9195003944),(54,38388007003777839204311069),(55,9731907624),(57,314468810017930061362114166815),(58,1122344),(59,314474553190408538990240505887),(60,38388006873149807222235177),(61,132505581248552),(62,1044962122244219013),(63,5030569934310513977925313916977190),(64,6383285104566225477684),(65,21104029996757092699746448333064282153),(66,4686035991408583024669),(67,77078171670984388770725904),(68,132506252402845),(72,139103321989175),(73,131955824656414),(74,130857387352104),(75,11363757329598632009769),(76,5111736710925819524601047968817193),(77,101164197658756),(78,77077913371525861528207401),(80,136895707930688),(81,628949710769570595685823602741),(83,38388006850631809420746781),(84,117660092907572),(85,309521886338902306918628737060),(86,15827675737901775355923),(89,14610384314609596538926),(90,11437553347727475515423),(91,15101296858),(92,15237582630764162170942),(93,76775681912120255485222953),(97,65976335335477),(99,1720444883825246273),(101,118209849303080),(103,10000425012),(104,9002857885865813893172),(106,10537312308),(107,10000310324),(108,9408699752542410678324),(109,702643465285042229),(110,21104030014093391553518117065037660206),(111,14429093918),(113,21104030014091577869532688706720669716),(119,37782732329121247551463455),(120,8560081958505124519973),(122,136905304703040),(123,4259615217133325877717608864581077478777798686),(128,614092012520852296156463751288),(130,8053497896),(134,9408623198495705374772),(135,1135039058029879336),(138,15238406790593871536159),(139,1032478869355378396349382189109),(140,20106723629176317131498320186482860038),(141,136353804320784),(146,16712015912),(148,36573843384974869593858077),(151,21104030014093996422269803700605632556),(153,3456759799952514301659015063176339587286056964),(155,574473698252265853157117050920),(156,136353871233054),(159,9150553400457030017057),(162,3691789775305025165071558646399017),(165,314474552710793193073792163869),(167,16710942784),(168,140203840512157),(169,4686031507602916499503),(178,8560118003803140194344),(181,12483674284),(182,26643054691),(183,933445177628180507861923258416),(184,138554573168781),(185,2040023),(186,1040449720550473860),(187,126458199482470),(188,9798992004),(190,139104396042404),(194,1085491220020125855),(195,1315079681447600132),(199,11073388584),(200,11074052136),(201,801735851965055028),(203,11074052148),(208,103915527053364),(213,262464748901864310168371920935),(214,16710795318),(215,1148544913673740328),(217,127005875298344),(218,127004801294376),(219,139100905914420),(221,819750800901324841),(222,126458199482487),(224,9150449853405432553513),(226,5637390341),(227,20771641885506934479092479140827562013),(229,2039848),(230,139654084747479),(233,119861197504711),(235,14020088513048594620445),(241,8560118009300832550952),(242,8560118009300698333224),(243,314474553042879622396837797929),(244,596757224898214188945348034656),(245,140200551743647),(246,8302030241950000717958),(248,1112492474402897972),(249,4259929638372505564529667108835480893705797676),(251,314473344338429959794820833318),(252,314473344338484008488108744757),(253,11437445230550093045801),(256,93091568025197764837515309),(257,123315119551120690450546719),(260,89464347848995859083894822),(263,9408970013605063614672),(265,16711868456),(267,8265109688767195111479),(268,75264524619575470913396777),(271,118209714241566),(275,765085332285368784425711026229),(276,299617156655956188533417549841),(277,139654957023358),(279,118210385412126),(280,62871743390167550533894278),(283,59243416400315122732539956),(284,126458266435638),(294,911220587149068666456068571181),(299,12953526312),(303,72846340749790158718566440),(304,981897982155620454),(305,33854018585813373099032620),(306,1139543211977130070),(309,16174915720),(312,38388006841624609830600733),(314,132504104607784),(315,132503030603816),(317,16912449588),(318,8855301943827497320489),(319,140203168571432),(320,16711860310),(325,15503908904),(329,12013690932),(331,132506655137832),(332,14020088509751603200051),(333,619044377583625476289812717621),(336,1387141674136010772),(341,136905774579798),(344,136903559790678),(345,12281610270),(348,1499268),(349,1098979475155214388),(350,9002857882567748780084),(351,14362271799),(354,170428463505446),(355,6267544374017579297857590547357737),(360,420610109544294033325885302574594197520437),(361,1139508573870653492),(363,1697926885889548343),(364,38388007003782237519675452),(365,139104396099809),(366,59243748473242993550229637),(368,136354475982934),(369,1085494518219407493),(372,12416639016),(377,5030513005691731720777233460330512),(378,12415565864),(379,314474553079777626238512078879),(380,16711622708),(381,3568541233077613930657007818268912989440827410),(382,2040039),(384,16711622696),(385,37389060891150720877375519411327655989),(386,3210026233041367851037),(387,1396180759765016631),(389,130870721258093759498174490),(390,5152182697260149988047995743748124),(393,864776898751397949),(394,314473948506191866878059012134),(396,1144053408674095230),(400,14094708658023879335967),(402,15975425360015923781673),(408,299616552193046382318341840913),(411,567642165837551512716315800057129845751828),(415,307041168527758110209454997532),(418,124826276857169123924820030),(419,9002853371271070253108),(420,139100906020916),(421,16979255381),(422,9408879927317052702761),(423,16980435149),(424,16175145000),(426,11437553349376742957087),(430,15975425339125202853919),(434,15101280465),(453,15101288656),(454,67),(460,127006882062376),(469,124826276857169123924754470),(472,11437553313092724973609),(479,11363685274753373151252),(480,1711473419906539573),(481,93998668456996079970009126),(482,1396182409099534389),(483,115457101809206639930646575),(488,111225344864159681416273961),(490,262474421489161483201370275844),(493,101165741277224),(494,1044936280432230440),(499,1315888261392278411975339895129120678389088300),(501,8892375598502147031173),(505,1711436583985127484),(509,131953744666676),(513,140203236450511),(515,963876435411075158),(517,134155921825832),(518,631423777828923343596953002141),(519,16107708528),(522,34712057843815907153570499981615663598148126113836),(528,68626567915882336072864278090709655593),(533,132506654711860),(534,314470019275912664308439752745),(539,38387859353240412939870237),(540,8302016736099391078502),(543,1044962121572483205),(549,123709957972109),(551,139102583504926),(553,130307229147344),(555,1697926882869567526),(559,117659958976566),(561,886400735498763035597200941135),(564,4686036011203080978492),(567,51180389599220720981609355570940543006),(568,139646433435735),(577,114852565098911131373051933),(584,114856106887287382634569757),(588,139102583390224),(590,16175079464),(603,4686036005153149476917),(606,14429601924),(614,1013430876867526855),(615,139103322226903),(616,132506252402834),(624,126451958202465),(627,15385147559110341468186),(629,8560172056894273388596),(630,114361021636748),(632,93091900341310668878880788),(633,17114800168),(636,1013427577794773022),(650,139103321096256),(653,16175079639),(656,86869539561502),(657,101165740589108),(659,100063679094838),(661,15101313231),(672,136353871331448),(677,314474553079813667132507963450),(686,9335065898634903167060),(689,1139531116677685405),(692,15101313105),(694,9408965512752537133215),(695,628947897750361596845895565510),(713,139104395690171),(715,1391682108208373813),(723,6287861445940965755745994382024722),(733,96718751551107552250159121),(735,93091752515155400356765716),(737,13208949690512576405571),(743,127006747459719),(755,15638257704),(759,38387859380282902230523945),(761,2576175540341064555076347834392593),(766,945882908765635709908103430191),(767,1908776),(772,14647097636781151133702),(778,8322211925),(779,12349145109),(785,1697913688528707625),(791,139652339056761),(802,2576175535806559587752570792615984),(805,13221134366),(806,279805581928377254618731978783),(810,93696436957029485011869727),(817,1080995317645164718),(819,117658214146076),(821,132505111412776),(822,38388006967725399397015572),(825,6288175926842787762340842975961129),(827,15089999660526313381934),(828,1013432517476909086),(829,1071984270166253608),(831,139104865665144),(833,5152356025789320103266586926432316),(836,101167351791748),(844,1144046262251348174),(851,38387859416312248334196767),(854,4686017987455434006559),(863,981902380337037433),(876,11806425149670294986797),(879,2007092),(892,4686036011203483729982),(894,127556637491333),(899,1139537164662259740),(903,8892375579807630630952),(904,1148554810553598136),(907,1302660),(908,117653515960360),(914,14093884494344268242975),(917,1085491219616727126),(921,172884214037719771400932070998304895778876),(928,12282003540),(934,9335151509363181977757),(940,1720444884026638398),(944,70125999572398986744700968),(947,14093884498192089202719),(948,1148548762098712766),(949,963852242866847796),(950,3481897),(954,72543851202622698260660254),(957,1544804497485185079),(959,3547445),(960,15237542063728671211558),(962,139103322202327),(964,1751958533056086060),(967,3252501),(968,12282208296),(969,4686022490505305563183),(970,3318043),(972,1108009217821393103),(973,76473413563726246045360213),(975,3514655),(976,2576175535806817837663254319800352),(983,10536517672),(984,70126183868684796527968296),(985,3547433),(986,2150173130585465956269840052797468),(988,1783483730447679532),(991,1842030525603495980),(1001,3137847),(1012,3547457),(1022,139103322169537),(1023,115759001155155279460712518),(1028,10671390774),(1029,3514711),(1031,7748766872050815134043690043424806),(1046,314473646274736963220765335593),(1056,8302030241949530955840),(1059,1148541614467727558),(1060,3481969),(1063,131955825246260),(1068,940931148534693700615275003949),(1072,990895282651873427),(1076,12282003542),(1080,14020088513051010891868),(1095,132506655056079),(1098,1121499673254854708),(1104,139654150996065),(1110,11437373174605322534943),(1127,16107044928),(1128,131956026753228),(1133,1139543211976663092),(1148,1441187618040832017),(1149,132506655137927),(1150,139104395993264),(1151,596757224676839743213832044608),(1152,1085495068646236296),(1154,419247152002633912475140212974033521770502),(1157,14020097521897922011165),(1163,37783433390982034291671069),(1165,990895282651873413),(1171,139104395133012),(1172,314474553264218049226603929629),(1174,131948912320599),(1184,16107430020),(1189,16913186940),(1193,37783433282871452972195881),(1195,139104327958615),(1196,9224385467181551575197),(1201,1032478869355459468289835966483),(1202,37783433413493434687594525),(1204,16712081623),(1223,11363487112520941248532),(1231,11437512786193771020319),(1242,136353804419100),(1243,38388007003766291043885087),(1245,1085498367651094733),(1265,96716463925156081685487633),(1276,139104395755684),(1289,11806208974138932191261),(1290,8855473083358559150134),(1292,15034138745),(1293,123159664599125),(1297,515045321852306619917969440901),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1302,1071984270166614182),(1303,1139534415614607388),(1304,14093884496544365289527),(1305,309519165997544756919495245870),(1307,140203907621023),(1311,3383679),(1312,14056991010045139886135),(1314,314474553190408551085539557407),(1315,8859058206),(1319,130300450308180),(1320,16712007732),(1324,35665710034614559919308829),(1329,314474552710815711071929016361),(1331,111225861386506744732450857),(1336,36572293687334791633207316),(1337,3416405),(1343,945862058669541020986787151934),(1345,314474553190408538990575878175),(1346,1085495068646228104),(1348,16712081592),(1353,16175079644),(1354,11363739315200122454036),(1356,3023207),(1367,314473344264642967556929617951),(1369,123709018398917),(1375,3416373),(1376,75566055071188231870718099),(1380,139103255052384),(1381,4686036011203685048382),(1384,299616552193046385068060434461),(1385,138555176222816),(1386,3383655),(1393,139653412757623),(1395,292173496529775498564542390301),(1396,4464391319254735290388),(1399,8859074590),(1400,1144015470958985270),(1401,11437512807084491972649),(1403,89464680079549716725309476),(1406,38388006895678801146470453),(1411,2576175539735826751410799137669158),(1412,38388006895667805359087654),(1415,136901613486132),(1416,136901613240372),(1417,11400659830442998251558),(1421,101165606961204),(1423,38387453524891682856165414),(1425,139652339015799),(1431,38387896201690914952200230),(1437,11363716799950899028004),(1439,11437553318590417354790),(1443,8053899348),(1446,2576165636820860997555478229082153),(1447,1099005867595431973),(1448,139102583488540),(1450,14020097521899197399100),(1451,38388006895662307465281567),(1454,16712122600),(1461,11437373174605322436639),(1462,309521886338974364513270726688),(1464,123709823778911),(1467,11806208975237504294929),(1472,3547447),(1475,11363757335096324431892),(1480,21104029996757999467943174895263260718),(1491,14020088513050473570349),(1496,11437373169107428777991),(1498,35062058781549237465686036),(1499,2398355982998929981472),(1500,1044962121035686024),(1501,11363757328498919055401),(1504,14093884498192089227295),(1509,13872514559911377379369),(1510,9076843046387410665607),(1512,14093884496544566927454),(1513,11437553347727743967282),(1515,314470925970277376929588224038),(1519,127008694296791),(1522,139102583783488),(1526,2393604140929220606014768808468521),(1527,16712122552),(1529,1085495068646211720),(1534,2039991),(1536,96718751479049957876768785),(1540,2040001),(1542,1396185707835744309),(1544,123709018448029),(1545,123709958086813),(1546,123709756727453),(1547,136904834941012),(1548,12349317253),(1549,287228385649131817761157406740),(1550,4828269244114166900325524046922763820886802436),(1558,16912425077),(1560,1080990362929848404),(1561,1080987620459790493),(1562,1022420481855488052),(1574,138004548583588),(1577,14093884496542821785631),(1579,1135012671898640540),(1586,1080943079768596521),(1595,1085494518890414216),(1596,4685855836428371927069),(1603,11437553330685045284895),(1604,1724948479962562591),(1609,299617157098853693286393544736),(1612,9298194926832661831741),(1616,14093884496545103724606),(1617,981897982156251301),(1627,1080973324325200008),(1640,15348154987920413311017),(1641,38388006850631808145678353),(1646,792358399828260159625506553904),(1663,139652406214782),(1672,1117025212765765648),(1683,314474553190408538990576066592),(1684,101164801630260),(1685,139650191532151),(1690,16174915760),(1697,31132238211059700178690080),(1701,9298240003512342618217),(1703,12349120564),(1706,136353804632183),(1708,8855473070164419616798),(1709,140202431144134),(1710,14020088513050138124341),(1711,14093884498192558989367),(1712,15101190303),(1713,123709823770783),(1725,134156593717453),(1726,17114800312),(1728,76473782561670216627486877),(1735,12349243527),(1736,135805256892580),(1738,16175079643),(1739,123709488210079),(1741,76775681939149551442460846),(1744,16175079646),(1750,38388007003775087808012329),(1754,140203907670231),(1756,119860593524820),(1759,2474746160557239841457292339200020),(1762,990895282651799685),(1763,123709958094993),(1765,86321663098964),(1767,1108018014988288207),(1768,1148545463832297679),(1770,1148555360108077278),(1772,17114800369),(1774,628946386445513125418786996417),(1775,123709823836367),(1782,16175079557),(1783,16712007873),(1784,1139543212446990500),(1786,1139534415481462938),(1794,108202919607636518030991401),(1796,123709957972125),(1797,139104395993245),(1800,1144046262788145329),(1805,2040054),(1807,2089209),(1808,314473344264642967556124303377),(1809,4685765761687045447728),(1810,132506655138007),(1812,11806488200064943972400),(1813,132506654990502),(1817,139102583701558),(1818,1396185707164516383),(1823,314473344264642967556124303389),(1826,117660630065216),(1829,136353804714048),(1830,37782732185000561783078943),(1834,1855518784765788208),(1835,14093884491596093415511),(1837,2576128491667288936085707345477676),(1839,11806488200064943783967),(1847,11806208975238309601309),(1848,139103657705574),(1850,136347495702615),(1851,139103322112157),(1857,932341890560434312),(1858,16980582615),(1859,35665710025607360463233053),(1861,127557308653639),(1862,1085498367919587473),(1864,126458266435614),(1865,8855473069064907989020),(1868,111225344855152482161532969),(1870,38388006967746290789048373),(1871,314474553079777614144354091056),(1876,12349235336),(1877,14093884494345342033979),(1879,11806425149670295044137),(1883,14093884498193834369118),(1884,4686036011203080994878),(1886,11806479219254303899693),(1887,933444573054567718107344601165),(1888,14905541226988472623148),(1893,981897982156128310),(1894,8855473088856117289024),(1899,127558516514868),(1908,14905446628856040955950),(1911,990895282651824275),(1913,15237582609869884022815),(1920,115457101795695841719599151),(1929,9150598491985956544632),(1940,172884213733441533455185132102504478523436),(1941,623995533130310265680986349732),(1945,9408956494009484279928),(1946,9187577558970179502192),(1961,11437373174605322559519),(1972,115457101755155197461012511),(1973,136349240860792),(1984,1013424827337719824),(1998,63473212966837899587181743815665393708),(1999,413521845775871021164353986589),(2003,1085497268139057319),(2006,15101255887),(2026,14093884498194371297374),(2032,115457101755155196991250463),(2037,136348301197342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613037 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7400780a10061 0x291a050c063013f 0x3812057c3011832 0x18f41f783d11532) (w 0x2bc2eb803508fe 0x270c5fe896d01de 0xac00e82fd1382 0x3c018838d005a)) (q (w 0x284031803109aa 0x24b44f24035801e 0xd6007803513ae 0x2bcc2618f290785) (w 0xa9c2c88b4f07c6 0x334455f8a73022e 0x12a436880e30672 0x1e4c37881a3050a))) (q (q (w 0x18ec216837f0e3a 0x396c01240a18bae 0x1ce4304861d07e2 0x20c4a98a290166) (w 0xdfc05084c119a2 0x1c7431d8793085a 0x54436b85fb0092 0x1b446048967050a)) (q (w 0x53c2eb8043071a 0x30c028802f17fa 0xd4016802b003a 0x74155803a804b) (w 0xbc74e803c805f 0x7417e800f13a2 0x2022017c02d004a 0x235c18083db01a6)))) (q (q (q (w 0xf670f89cc8077 0x25cc07e80bd0cd9 0xbf43c8830100ea 0x17cc7c0841a8087) (w 0xc0403a8547196e 0x1bb4092832f0076 0xee3c880431d3a 0x2f44778c1b15e1)) (q (w 0x30640a880fd1282 0xbc01d830100ea 0xd4368802b003a 0xbe0168025065e) (w 0xbf44e08e9d0359 0x2ff471189728077 0x10e128832f05fa 0x3e740c183d50ffd))) (q (q (w 0xa8435182891cb6 0x1b4416882a5131e 0x18ec2eb86ed0e3a 0x94474f836f06f2) (w 0x396c2734051865e 0x41c30e882b00a2 0xfc43ca8bed0b6e 0x1a8c14489051d82)) (q (w 0x1bb436882a5131e 0xde41bd863b0bae 0xb441288e9f06de 0x3745334051865e) (w 0x28fc4248eb71cae 0x142041c86d10ea 0x20c5aa83c10982 0x10c74f837906de))))) (q (q (q (q (w 0xcbc1d686d10076 0x16f201dc38d04a2 0x1bc41ea83e70c7a 0x107c28784148087) (w 0x20c443c83f30086 0x2e1c0c180c1183a 0x68c1638bbb0546 0x1bc42eb897f050a)) (q (w 0x5444fa8bfd1406 0xe34018803b007a 0x94197802f04a2 0x47400e82fd001e) (w 0xd401686d10056 0xdd405e8bb4804b 0x1e4403a897901fa 0x282a017c30101ea))) (q (q (w 0x2e1a017c02f09e6 0xee14281a31626 0xf61768c190571 0x2cbc632852d1b8d) (w 0x68c1ba864509f6 0xf44bc828500f2 0x26b417e89ef0e3a 0x271c07a832f005e)) (q (w 0x1b44012800f13ae 0xd400e802b005a 0xb40a88a0a805b 0x960158035004a) (w 0x27d2015c9010835 0x19a400e82fd0132 0x18e4746402d804a 0x30043ac8a4f1132)))) (q (q (q (w 0x28945c087df110e 0x14cc1ba8a63167e 0xc40128669139a 0x6b40d18285001e) (w 0xbe00e82fd1382 0x1c7427d8b71165d 0xd6142837500f2 0xbf46b0838b0175)) (q (w 0xf601284a1003a 0x221c26485b10eb9 0x1f5c5c081171016 0x151c1c38e350fa2) (w 0x259c0d1803d009e 0x12a438e8a8905da 0x27c03180c30c2a 0x1bc40128049020a))) (q (q (w 0x30240078031029e 0x9400e8dd9003a 0x7460b802e8087 0x41402180250cd2) (w 0xbc4938ad2805f 0xd2027c01d004a 0xb40d189cd0942 0x940178063020a)) (q (w 0x6b4021804f0e6a 0x130401d402f803a 0xd2c016861500f2 0x10c0078031005e) (w 0x9044f1402d820a 0x11dc038868d1152 0xe2c55980130836 0xdcc51287df1b42)))))) (q (q (q (q (q (w 0x23bc35a82191ea6 0xf40298e1b1bda 0xbf401685fb0942 0x10c30a832f020a) (w 0xc401784d500c6 0xb6012801d001e 0x235c52284fb1525 0x414544803d05da)) (q (w 0x10c30a832f0da6 0xc401784d500c6 0xb4012801d001e 0x25fc1768a88801f) (w 0x9400e802d001e 0x3e00e80251bb2 0x226200ece7113e5 0x9645e88df0aba))) (q (q (w 0x1c941c081430615 0x28fc4338327050e 0x1c7400786e310b6 0xbe28a89ca805b) (w 0x3c36682990549 0xee000897e806b 0x4a01ec00113e9 0x450840438a9e)) (q (w 0x14600088ee809f 0x27aa029c001132d 0x38cc4be40798002 0xce41df80348107) (w 0x26636681f8806b 0x38a204fc00f0dc6 0xcac00786cd0402 0x2be1428bd28143)))) (q (q (q (w 0x230a058c6391375 0x26fa02cc9f300b2 0xc644f540b3805e 0x282a027c04f0002) (w 0xe644b640bb8002 0x31600089dc8187 0x203a06ec0010455 0x1b94323819f02a6)) (q (w 0x13c02940e38bb2 0x1d6434e8462809f 0xdd40638a3103e6 0x3ce00089cc81df) (w 0xd207ac0011199 0x217451488670efe 0x170c0398bd0806b 0x28a456a8a3f174e))) (q (q (w 0x1c3442e885b1d7e 0x19a431d85d51596 0x1c7400786e30d9a 0x2b625680ac80e7) (w 0xcda081c033130d 0x217400786cd006a 0x10a01ac8670efe 0x1bc3b0826b0aaa)) (q (w 0x284077404386a2 0x1e62037c00f0dc6 0x1c1434c8029096a 0x275c6f688688053) (w 0x416076806301df 0x78a083c0ed13a1 0x11cc03a80011c22 0x3c0d980950732))))) (q (q (q (q (w 0x19a4083810985d2 0x18a082c5d3020a 0x1dc57741078e56 0x89c15284c10217) (w 0x40c142832f06ea 0x25bc08389dd1bda 0x44de806313ae 0x45e00786cd0516)) (q (w 0x45a08fc20f1ba9 0x7b45604117820a 0x274428d89ee8243 0x42a08bc11713be) (w 0x19b445f84c1021e 0x19a43668735010a 0x43178103137a 0xa6c430410b801e))) (q (q (w 0x4c200872902f2 0x48e00780010ade 0x49e1fc84890835 0x5fc02e84091ced) (w 0x17600786cd1676 0x17418e891b0245 0x19a42cb856f0536 0x18bc081896f0b2a)) (q (w 0x147c36d800f0002 0x1761a780130e52 0x8c251804d0149 0x16ec0bf82410932) (w 0x25bc3668b3b19ba 0x18bc081803300ea 0xce227800f0002 0x13606681130275)))) (q (q (q (w 0x173c708859b0045 0x5e2011c1b50cf6 0x1d3402680230816 0x2afc3ef8033063a) (w 0x256460687d1144a 0x4c394805d0d6e 0x31e445f851f024e 0x42c4ed86db069e)) (q (w 0x44de81030c5e 0x174c031896f00ea 0x45c0078669020a 0x19b426080768047) (w 0x8a019c00f0d9a 0x43c57740238516 0x16438388c30066 0x25cc01e89df18f2))) (q (q (w 0x45c33489c1020a 0x26a019c023001e 0x3b343fe825700c2 0x274403a80eb0066) (w 0x45c334802313be 0x10dc4704023801e 0x17604c800e8067 0x1de4be87fd12cd)) (q (w 0x8c076805d12e5 0x3c0008ae3007a 0x29612b80ca8137 0x47a082c103001d) (w 0x275a085c48f0ab6 0x12744f7410f893a 0x422087c10f0516 0x8c04f41098bce))))))) (q (q (q (q (q (q (w 0x19a44e8810912de 0x3c08280c5021e 0x2141aa88de8047 0x1b3438688671702) (w 0x8a042c00f0dc6 0x25944e041058516 0x29438e88c30472 0x26c4c587fd13e6)) (q (w 0x26e011800f020a 0x8c04d828b0079 0x102011c063001e 0x37b43a040418216) (w 0x26c70883dc8137 0xba40d9809508e6 0x42f3845f0186 0xa5c0314095801e))) (q (q (w 0x26dc113846e8187 0x27341ba85e71296 0x3c26b80950002 0x8c03180c3098a) (w 0x5940da8dca820b 0x2ba42df817f0cce 0xdd414280bd01f2 0x273460687d1157e)) (q (w 0x3bba05ec00f0002 0x19ec7148179063a 0x199c51786390cde 0x291c2a383050eb2) (w 0x221c38680bd0816 0x28945c087df10b6 0x1d408286db181a 0xdd42f386e70d9a)))) (q (q (q (w 0x131404a8001139a 0x18c26b80c3138e 0x250205ec00f0046 0x95c03a849d00c2) (w 0x392c061c9b711be 0x25405e85150166 0x13143858001139a 0x3c011806309ae)) (q (w 0x8c262800f02ee 0x1ba40b38a58812b 0x3a05ec375001e 0x15cc50c410589b2) (w 0x3c2d480950213 0x4a43da410b8516 0x182c22185430a7a 0xb642348eb91926))) (q (q (w 0xcbc1c6800f0d9a 0x1364031410f86ea 0x42c13f84708227 0x192c5f94117801e) (w 0x43c74e85d3138e 0x117c26b8e4b136e 0x1c2c082809500c6 0x45c03a810b037a)) (q (w 0x1745f24095801e 0x175402b89c6821f 0x414564810f0ba6 0x252c00e86150106) (w 0x3c08581bd012a 0x30a02bc11700ea 0x414031845f09ae 0x15c08b800f0e6a))))) (q (q (q (q (w 0x185426c80b2812b 0x15c1d680950187 0x29c46f4057801e 0xcbc3c880e50cce) (w 0x3c38584d71c96 0x255a04ac11700ae 0x113c21b85d50136 0x2b243c880e50cce)) (q (w 0x7430a8be5020a 0x42c00780951296 0x1a2204ac11700ae 0x18c03a849d00c2) (w 0x15c1748735020a 0x3c04a83ad0186 0x2ac0788b0680af 0xa14007871d0d9a))) (q (q (w 0x16b45974095865e 0x12ec2c38dbf0a5a 0x27c04a84fb0982 0x90403a84a106a2) (w 0x3a7432289cf13ae 0x1b3457e832f06ea 0xa144e881bd071a 0x42c13f89dd0e3a)) (q (w 0x12c02b89bd001e 0x1efa04fc00f00ae 0x2abc101802d10b2 0x1c741c686cd06f6) (w 0x219c3f4832f001e 0x2a0a016c85d1452 0x199c470851102b2 0x1b34197879101ca)))) (q (q (q (w 0x42c13f89dd137a 0x15c04f896f001e 0x27e02b800f0096 0x1dfc56a8a3f00dd) (w 0x69c433885b0fd2 0x1e6c31d8bd70e1a 0x1b3450c826513ae 0x26f413f89dd037a)) (q (w 0x252c085805713a2 0x199a037c00f013e 0x1e443cd80e50066 0x1bc0418a1904ca) (w 0x3c085827f13ba 0x27c4a58057137a 0xce00780570096 0x110c1bd802d1d71))) (q (q (w 0x3574366832f0e7a 0x2174514800f0e3a 0x45718098805b 0x149c025c00f0216) (w 0x136c0074057801e 0x402b89cd00df 0x136c4e64057801e 0x26626d89848107)) (q (w 0x271a02bc00f00ae 0x27e4df88bd1c16 0x6ac6e388f91121 0xeac36c8eab0a5a) (w 0x25e431d8f69068a 0xdec45a851f1c16 0x31c43387e9086e 0x1b34386885b147e)))))) (q (q (q (q (q (w 0x1314085800115c6 0x8c10f800f0066 0x25f40198971098a 0x1a9a025c0570096) (w 0x3c085800115c6 0x12c055c967045e 0xa144cf404b8066 0x1c3443380531702)) (q (w 0x42c0008ae30d9a 0x30e007804b0076 0x30c063c0e700a1 0x12e019800f0096) (w 0x30341e3802d043d 0x216c51f88671702 0x457186cd0e1a 0x1314011800f0216))) (q (q (w 0xf0402b80ab0066 0x1c3442e8a290096 0xcc0008ae30d9a 0xbea055c00f0216) (w 0x3045c0832f0fd2 0x1c34433877f170e 0x42c0008ae30d9a 0xec02980c7001e)) (q (w 0x8c02580ab139a 0xcc00084c500ae 0x1d346dc404b801e 0x271c36d826b00f6) (w 0x1d44e588bd149e 0x270400785d50066 0x42c01f831d00de 0x3c26d80de807f)))) (q (q (q (w 0x12c01980bd007e 0x15e04f89ca807f 0x42c4f4851b1a95 0x2ae019800f0096) (w 0x1ee400286090159 0x51c18f8ee9011e 0x3fc47c815d1cbe 0x1940508df51146)) (q (w 0x2afc3cf87df001a 0x6c00483e90322 0x5e43e887d7144a 0x3ac07080f9181a) (w 0x382c6ef80cb13ee 0xa14019838d0a3e 0x19aa002c14106ea 0x1284135878503a6))) (q (q (w 0x2ac00c8005118e 0x8c2ea807500ae 0xcc262800f0096 0xcb47434005807e) (w 0x42c0008ae3000a 0x7a2002c00f050a 0x2794471826b0ac6 0x24a004c5d31182)) (q (w 0x39c455400d9c16 0x1d40558009001a 0x3c02580230baa 0xca004c033098a) (w 0x19e4267400d80b6 0x3400c8c79098a 0xfc00280090066 0x26293800e800b))))) (q (q (q (q (w 0x3b2c004878512e1 0x285403a826b00f6 0x42c007800512fa 0x3a002c04b0066) (w 0x1e144c4400d8132 0x1ec1358013001a 0x144ca8ecd00ea 0x12c00780330216)) (q (w 0x28c2d784b6800b 0x3c08580011612 0x3600287350096 0x22f40ae80431131) (w 0x6e01989c71c9a 0xcc25084cd0cd5 0xcc60a80b6807f 0x4c2a785868087))) (q (q (w 0x231c03d84a104d6 0x90404a84fb0086 0x1d400c801b0c8a 0x8c2ea85d3071a) (w 0x6e01984c5001e 0x2b9c3ef85af0171 0x4571801b1cde 0xdd4197800f0216)) (q (w 0x6e01984c50046 0x365c3ba8c15118d 0x25427d803f11d2 0xe3406f86450482) (w 0x3c01185d50ba6 0x6403a8033098a 0x61427d814a807f 0xfc4b288df138e)))) (q (q (q (w 0x8c2ea871d0032 0x6c0078033098a 0x36002804b001a 0x25b426d851b12e1) (w 0x42c019800d142a 0x161a006c04b001e 0x2624250854f1082 0x259447f88b700de)) (q (w 0x1d403d898504d6 0x1c7400689671d9a 0xcc085800f000a 0x33fa002c04b0ba6) (w 0x273403780791bda 0x144fa85d50176 0xcc000810b0096 0x1ab40074005801e))) (q (q (w 0x39c05288aa801b 0x3429040198066 0x6e01980e7001e 0x66c0bf861714e1) (w 0x233c13a81e303ca 0x3c12b83ad0baa 0xfe1c380750ba6 0x1382021c0a50065)) (q (w 0xfe007810b007e 0x9d46cd8fa703c5 0xfc4768d590c4a 0x4085807501ce) (w 0x174c12b800f0066 0x6200dc0050036 0x28a451f890b144e 0x3a4a01fc85d10b6)))))))) (q (q (q (q (q (q (q (w 0x66c49481e304ea 0x95c1c38b570a76 0x1b3438685d3050a 0x4571803f0086) (w 0x39c46f800f0216 0x3c01984db00ea 0x20a00dc0050036 0x6e00d800f0002)) (q (w 0x238c3fe808511d9 0xcc00680e70032 0x78c7cf89be801b 0x95c03a849d03ca) (w 0x175446782750ba6 0x3c01984c50046 0x233c24e88c1075a 0x8c02183ad0baa))) (q (q (w 0x85c01984c5001e 0x342ea88cf093a 0x131401183ad001e 0x1274467400d8066) (w 0x273407a8511038e 0x3402780790086 0x13141c6801b0046 0xeb400780330002)) (q (w 0x3c293800d800a 0x3aa403080da8033 0x95c03a849d01fa 0x644b880430ffa) (w 0x1600680050066 0x12006c437001d 0x142002c03301da 0x93c710401986ba)))) (q (q (q (w 0x1c2c60682f311ae 0x6e00780050d9a 0x5e400d80190075 0x219c07080e71702) (w 0x34ac0e0870d1b1e 0x400286cd0e16 0x66076811d001e 0x6406680d30979)) (q (w 0x1b8c02e88d68033 0xf1445a401b801e 0x2e0400d800d06f6 0x1b34371870d10ce) (w 0x8a4007401b801e 0x3b400d4023800a 0x3b44bf401b8032 0x14407a832d15a2))) (q (q (w 0x3c00086cd0036 0x259a00cc0e70032 0x1c344338b81016a 0x400c89970dc6) (w 0x2364076800f0d9a 0x277a00cc0e70032 0x10fc00dc00f09c2 0x1400785d90ba6)) (q (w 0x13444f740338032 0x17642ed85d300fa 0x5e40198005001e 0x6600c80eb01c2) (w 0xce03580e102f1 0x5d200cc01901d6 0x6a01fc03300fa 0x1954471401b8bb2))))) (q (q (q (q (w 0x3c03c89df12e2 0xe1c2904043800a 0x1c344338b8103f6 0x1436680011a56) (w 0x1c32004c009001e 0x3c00286cd00be 0x13e192803a8097 0x34ac38688670012)) (q (w 0x3c00286cd0002 0x25cc29d83208013 0x10c00488e513ea 0x216c51f88671702) (w 0x1b340008d2b0e1a 0x17ac37e4009801e 0xcc070817907fa 0x40e6804381d6))) (q (q (w 0xc32004c009001e 0x36842968a930922 0x1c3442e8a290112 0x3c36680011a56) (w 0xd5447240578012 0x1c344338b810096 0x3c00086cd1a56 0x235c03989728097)) (q (w 0x15c207804b12ea 0x219c5c086730e3a 0x43668d2b0e1a 0x243fe8005001e) (w 0x13c4fa404b8032 0x34ac38688670096 0x3c00286cd0002 0x23ec17183028097)))) (q (q (q (w 0xd94070800f1b42 0x4027c1cd17be 0x16e004804b001e 0x1dc38e80570399) (w 0x400c83ad00b6 0x15e004804b001e 0x12c02b804f0075 0x3b400780010012)) (q (w 0x3c002801b0013 0x5e401986fc8037 0x6c07083fd01d6 0xfa00dc0090ba6) (w 0x15542298ddd11f6 0x103c00d8da10942 0x1400485d30bb6 0x39c00c800f0002))) (q (q (w 0x46405f85a68013 0x2ec43bf838d09e2 0x2e040028285001e 0x2450c401990ce) (w 0x41c4eb401b801e 0x303408140338012 0x355438688671702 0x18bc22f86cd0e16)) (q (w 0x2400780010036 0x1afc0588fd4807f 0x36846b085f70a5a 0x3c000862f1b2a) (w 0x304435f404b8012 0x3c6ca84a11ac2 0x3034059404f8012 0x43178b810ae6)))))) (q (q (q (q (q (w 0x5b202bc00f0012 0x4cc02dc96315e6 0x141c686cd0306 0x1763dc8285001e) (w 0xfc64384d70389 0x355438688671702 0x18bc22f86cd0e16 0x17e00780090002)) (q (w 0x2a5402f805b0191 0x1e3c38e885d00ba 0x15c04b80af0f72 0xfc26b89c30efe) (w 0x400d862f0762 0x1c344338b8108be 0x1b34004870b1aaa 0x18ba02dc00f000a))) (q (q (w 0x15c4e180010032 0x117c00d803f09ae 0x1c2c6aa870d10ce 0x16c00786cd0012) (w 0x286c00489bc8033 0x21a201fc00f0012 0x3abc24c831d1b8a 0x37400c837b1c42)) (q (w 0x2c8c38688670fd2 0x40c12886cd0002 0x15cc0198005001e 0x276c01f8b510a3e) (w 0x39400c40578012 0x276c02b844f00b7 0x39422740578012 0x40c02b800d801a)))) (q (q (q (w 0x3c4ed80dd007e 0xd201fc0090032 0x219c3f485fd0982 0x26f419784690a1e) (w 0x2c8c386885b147e 0x101c4c3803f0d9a 0x6c31780190ae6 0xd6004800f0002)) (q (w 0xd4128816f1465 0x17f401680f706de 0x219c42d87e9147e 0x11a438685010a1e) (w 0x26f43178b230d06 0x101c4c3832f0002 0xe34366801b0ae6 0x274c00c800f000a))) (q (q (w 0x6e01f87350012 0xaa016c00f0226 0x1284011849900e2 0x1b9c004809f0bee) (w 0x6c26b89c70ae6 0x6c26b89cb001e 0x237a011c02d001e 0x2734366805b1c42)) (q (w 0x3c00d84d70002 0xae002802304a2 0x1d042f28bb91445 0x15747f08e7101d2) (w 0x126401284a300e2 0x28fc00c86670056 0x1b34373870d10b6 0x240118001139a))))) (q (q (q (q (w 0x3c00d84d71396 0x64004800d005a 0x135c4e58001139a 0x1afa006c00f0036) (w 0x2f0415940238aa6 0x216c51f8019001a 0x273436686e70e1a 0x3c00d84d70002)) (q (w 0x340178a18801b 0x24007801b09ae 0x39140058112804b 0x6c00c8009001a) (w 0x30643a0400b801e 0x152c7ea402b85ca 0x28fc1c685470e4a 0x140c036800b10b6))) (q (q (w 0x273438e833b0e7a 0x217451484d70002 0x1b3400d86e70e1a 0x199c1598025001e) (w 0x2400c8e450056 0x3c00d84d7001a 0x3c00481088017 0x5f402288fc801b)) (q (w 0x18c01989571bda 0x244a5801d001a 0x3c00585d90bb6 0x28a42414019800a) (w 0x2a4c43f866709f6 0x26dc46f804b009e 0x79c08188cf09ae 0x18c22f862f0e3a)))) (q (q (q (w 0x243668019001a 0x1400585d90bb6 0x3ba00cc00f0002 0x3403180190bb6) (w 0x2c002800f0012 0x135c04d89c68013 0x176c00680630012 0x6400780050016)) (q (w 0x141a48592800b 0x2e00287188013 0x3619a81670f41 0x32007c63b1059) (w 0x1417a400d8a1a 0xa2c03a87b08033 0x6e0028351031e 0x760bc8069026d))) (q (q (w 0x6e00580190035 0x6c00c8005109d 0x17645a6401b8016 0x136c4b689c1004b) (w 0x10c6168d2b1142 0xb6141807e8057 0x1e845aa857b1481 0x1b7c01682bc8067)) (q (w 0x65c2a0402d800a 0x68c18e802d006b 0x1400688c901aa 0x3409f87a0801b) (w 0x27244bd8a0f0a0e 0x9ec021802b13e2 0x37a015c0050036 0x17640d181f70a76))))))) (q (q (q (q (q (q (w 0x136c4e689c106ea 0x34ac2938043005b 0x1161f48540807f 0x14025c03513f2) (w 0xae00d802b007e 0xfa41278d110839 0x17dc2a080fb176e 0x39c475816106e6)) (q (w 0x1a843c0404f8002 0xdcc50989170fbe 0x68c0274057866a 0x44bd809d13e2) (w 0xae002801b0056 0xca01fc001007d 0x283c02189f1001a 0x364e486cf0a0e))) (q (q (w 0x142fb804509d5 0x15c46480d5006a 0x27c447586f30346 0x27243678db501ce) (w 0x9ea006c00d000a 0x25ec002800d0096 0xb8400d802b007e 0x734016400d8ae6)) (q (w 0x4695801b0002 0x149c2b98a19001a 0x3e2eb800e8057 0xdcc0b082511a85) (w 0xff46ad8260805b 0xce4f88403069a 0x283c019802d0271 0x68c2eb8314805b)))) (q (q (q (w 0x7344f8863b001e 0xb401aca070ea2 0x281c4ec897b0036 0x262006c00d0056) (w 0x6e002800d002a 0x3400d80151325 0x97c0db400d800a 0x37c400e8c350072)) (q (w 0x1b7c15d835102fa 0x3200dc005031e 0x360068e7509b2 0x342fd800514a1) (w 0x363c6948178801b 0xeaa015c00501aa 0xa02016c3750346 0x30b4012403f8c2a))) (q (q (w 0x3cc37988db008e 0x10e0028015130a 0x66c44c8163176d 0x7940b2824104ee) (w 0xbd415d801d0072 0x16a436f818f06a2 0x544c280f306ea 0x344df8043117a)) (q (w 0xb6c13d4043800a 0x10c2f786391b5a 0x261400689bf01e6 0x2a22021c005002a) (w 0x2262022c005161e 0x1c745b681630e1e 0x30b445e83130c36 0x6c023859f04f6))))) (q (q (q (q (w 0x261436f818f05ea 0x1144e480f3002a 0x194c16d401b800a 0x10ac13d800902d6) (w 0xc74026404b800a 0x7247158e290d7e 0x358c011404d8336 0x2e040268b6b11be)) (q (w 0x328475c88870fd2 0x26f42c381790a5a 0x37b425088fb1af6 0x26141ba86df1c4a) (w 0x26fc079871d002a 0x344e389c1000a 0x6ec116868c8047 0x194424788fb1c56))) (q (q (w 0x8c28e85170026 0x27042f0800d137e 0x29c5234023938e 0xc4c7128ded137a) (w 0x6c0258023117a 0xdd44e085950bc2 0x1144e480f30086 0x271c4df8015130a)) (q (w 0xaf200dc005001a 0x140674023800a 0x11600280d68087 0x1b7a025c0050525) (w 0x140c3404f800a 0x16e002819680af 0x68202ec0051621 0x1419f405f800a)))) (q (q (q (w 0x1960028d4e80c3 0x7c2034c0051129 0x14086406d800a 0x1ce00280d080df) (w 0x3b5a03bc0050a45 0x1411b407b800a 0x1fe00282d280fb 0x1daa041c00504f5)) (q (w 0x142154085800a 0x23e00282f88113 0xd1a049c00501a9 0x140544095800a) (w 0x266002818e812f 0x20200ac0050029 0x140034081800a 0x26e00282ba800f))) (q (q (w 0x1eba023c005008d 0x1458d409d800a 0x28600283fa813f 0x42051c00501b1) (w 0x140014011800a 0x1600281928007 0x26c2ff80eb0039 0x29604c804f0032)) (q (w 0x1854053c5a90016 0x1fc0b540a98036 0x10e119804b0086 0x23f416d84d10012) (w 0x92055c06300ff 0x41a012c6f30d96 0x3400d86150156 0x10c26840ab8106)))))) (q (q (q (q (q (w 0x281a021c8fd05b6 0x2444c880251d0a 0x2a405589e513ae 0x6c30a8083001a) (w 0x4402189ea8153 0x340048615020e 0x26054801b0106 0x2ec5058e1f140d)) (q (w 0x18a004c0a90012 0x7401c8055150a 0x3402780190136 0x461a880990b52) (w 0x14200ec00d00c5 0xe607382c506e6 0x18bc72584570e19 0x1bcc38580010bb2))) (q (q (w 0x1d9a021c1a30d9e 0x23c54440519912 0x26e6f6871680ab 0xdd4028805511d6) (w 0x21a054c0310346 0xecc120824f1a6a 0x844da833502b2 0xdcc5b58a250fbe)) (q (w 0x1545078a3711d6 0x10c01881a30152 0x4400e851b002a 0x392a008c01b0012) (w 0x7428d801100aa 0x3cac6c84011802a 0x4945ae86b500da 0x8600c8099009e)))) (q (q (q (w 0x8450384d7014d 0x4400487350036 0x40128a0a8087 0x1c5a036c0151322) (w 0x144474806580ca 0x3cd41ba817313ae 0x68c0368a07011e 0x4400a89910086)) (q (w 0x2600d804f0012 0x20a008c22102d5 0x20c30a826500fe 0xc8c19982628087) (w 0x1463998eb90df2 0x72036c1591a4d 0x5fc011407f8a36 0x67418e87b3039e))) (q (q (w 0x14439988670486 0x452028c3750e1a 0x1f7c577852d144a 0x199c28b804d0b0e) (w 0x72471582710026 0x392c000862f0336 0x135c250870b002a 0x3282026c8fb02f2)) (q (w 0x48429682c50fa6 0x23ec1ba8c77024e 0x18bc38e86b301f6 0x1c2c00a8e4b0002) (w 0x4a043c8fb02f2 0x25c0438dcf0716 0x13c6bd85e10b2a 0x226a009cded0942))))) (q (q (q (q (w 0x9c4120824f09da 0x1340098667011a 0x2140bc804b00a2 0x23ec6bd8ded0942) (w 0x10c3678067009e 0x392c000862f1a56 0x2c4e9870b002a 0x135c03f89d10112)) (q (w 0x4e004801d0036 0x1b3c288833500d9 0x16c60a83ea8097 0x23242a0888f0bc2) (w 0x1044758a0f0096 0x27c44c985e101ce 0x23aa026c01512d2 0x11c4da802700ca))) (q (q (w 0x17840208a0f0032 0xfb463b404780aa 0x1dec45284c900e2 0x26c475854719a6) (w 0x17840208a0f06ea 0x11c25482bf00aa 0xc4026805513e2 0x2400d8043009a)) (q (w 0x1544c98013003a 0x275a009c0150026 0x281c00084d70052 0x7400989ef05fa) (w 0x2362004c01b0012 0x392a009c8ed0122 0x25e200dc98b05fa 0x2400689710a36)))) (q (q (q (w 0x117c02a897a8083 0x2600489790082 0x292020c6ef060d 0x2433480438052) (w 0x17ba023c01d0ea2 0x162026c9c11862 0x13436580251c7e 0x1462ed866904a2)) (q (w 0x262c36586230e19 0x341c38051130a 0x11c00485db0dde 0x14600e80830122) (w 0x19a402680251d21 0x9602880470012 0x14401280e70025 0x3a1401a4013803a))) (q (q (w 0x20c02380090cd2 0x947428992804b 0x4c00e80830122 0x3c043508b3e8027) (w 0x28941ba86ef033a 0xa40094025947e 0x24334801d0ea2 0x3eb470484388027)) (q (w 0x2433480291932 0x3a642a584df0a5a 0x212475783230ad2 0x219c431852d0fd2) (w 0x176c5e586f91d72 0x74377875100ce 0x11c00783750e6a 0xd600480130e3a))))))))) (q (q (q (q (q (q (w 0x3c01a817313e1 0x11c00480130e3a 0x1d4400486690052 0x544c54035803a) (w 0x2401a83871596 0x544c240138026 0x4c00a822e808f 0x743a88029006a)) (q (w 0x264a009c0090cd2 0xd4009801502e6 0x66c0ac8bb68027 0x59446f80358482) (w 0xdd433380a103ca 0x11c00c809d00ea 0x2a028c5ff0132 0x24334805109ae))) (q (q (w 0x72c4e440518026 0x23ac00c80a080ab 0x264c02589b480b3 0x8402c8015013a) (w 0x4c018834b0c2a 0x24334805100aa 0x252c01f867e8097 0x314c3e988ac807f)) (q (w 0x1c3452386930d2a 0x1464de86ef10b6 0x1ec0288ef3148d 0xbc02685950bca) (w 0x242ed801d0cd2 0x13600989bd0096 0x14ac21d8c130d7d 0x357c5c883130a5a)))) (q (q (q (w 0x941d683751d5e 0x216c02387e9147e 0x26f40268bcb10ce 0x1bbc00480671386) (w 0x11e0258013003a 0x28b420e859b0045 0x128c03880931b02 0xb5c24c86670c72)) (q (w 0x29fc02783311c7e 0x216c51f83750bca 0x822026c6ef0e1a 0x10402680610336) (w 0x2e044e98aef1c7e 0x1bbc38688670f66 0x252c03d831d0206 0x3abc01285950bca))) (q (q (w 0x9441ba88670fd2 0x1c3442d802d13a2 0x12c2ed86ef0d96 0x11c26b80090206) (w 0x328a020c013003a 0x80c26f83e509f2 0x1874519859d0b3e 0x19dc09788710c36)) (q (w 0x3ae40b78ebd0646 0x1794020871d0df2 0x9475789d10b2a 0x216c3f48a29005a) (w 0xdd4128886710ba 0x1b2c4e981030e1a 0x13c2ed804709ae 0x74377800900ce))))) (q (q (q (q (w 0xba012c04b0026 0x37bc4c2402d963e 0x175c016871d001e 0x2d1c2fd81a30c76) (w 0xac44ec402d9392 0x13242518e8a805f 0x334c2a3811b0ef6 0x402020c3750dde)) (q (w 0x1044758d611e26 0x26d42ca85e5009e 0x12a4128827113e2 0xfc38e800f005e) (w 0x4c0258025005a 0x227a020c009003a 0x27c472807119a6 0x230c17e808f00ca))) (q (q (w 0x944138804105fa 0xfc38e800f005e 0x2400e804b005a 0x392a007c013004a) (w 0x3c009802f802a 0x236404780768083 0x37bc4c3801b05ee 0xb401f80410bf6)) (q (w 0x4c012801d0096 0x2722007c00f0012 0x4021401381e6 0x2c00dc0090cd2) (w 0x9603c89e6803b 0x7450781af0149 0x2e00680250016 0x1f843508a2903ad)))) (q (q (q (w 0x2e007800a803b 0xd2012c0c513b1 0x26d40b281e506e6 0x6404e80751c96) (w 0x17fc2628059002a 0x135c00486690132 0x2e005800f0026 0x84c388822b0041)) (q (w 0x4940048669009e 0x2e007800b0602 0xf45c081a30071 0x1b2c386802910ce) (w 0x19a40008d2b0bb6 0x2c004800f0026 0xdcc2108e548033 0x211c18e88eb07da))) (q (q (w 0x1b0c360802301ce 0xdc0b88c4d0b4a 0x5e4022805b07d2 0x5c07585d71ed6) (w 0x283c019855701c2 0x3c334804f0032 0x18c005800904a2 0x14c4c94017801a)) (q (w 0x6400b80248033 0x1e2200bc00f002a 0x2543d280810022 0x7440bf801f00ae) (w 0x5743b6811b15ee 0x350c3ea83230666 0x23ac1b98b6b0c9a 0x392c12889fb009e)))))) (q (q (q (q (q (w 0x175c0d18015098a 0x103446840118126 0x169462686b50ada 0x1f416e817100de) (w 0x28c07d805b07d2 0x157c0328e090e2e 0x19a402780930022 0x3a0c33140118b52)) (q (w 0x7ac045827d0ed2 0x1b0c011821b18ae 0xdc0b8844b0b4a 0x11402d806b07d2) (w 0x1934475855f0e2e 0x16a400889b5066a 0x19a41a58615009e 0x4600a84c51c96))) (q (q (w 0x8c420e84511e65 0x128c0388dc7179a 0x4ea00ccdd10dfe 0x5e402f816b0222) (w 0xa0c200865d000a 0x66c16485cd0b92 0x5743ef8bb7144a 0xdcc00c811b16ee)) (q (w 0x131472586f511d6 0x179403d86ff002a 0x30cc38b80930b2a 0x16542f2807b1ba2) (w 0x284c00e8e86800b 0x6630a83350dea 0x1ec00289b51fd6 0x444f885950bca)))) (q (q (q (w 0x4c26b8a0f0cd2 0x5c2628e4b04a2 0x340078063002a 0x5cc002c00b0012) (w 0x233404980688023 0x27d43268019063a 0x194477401385fa 0x27345f786b90026)) (q (w 0x3c0048049011e 0x44002870b0062 0x160028e1f0016 0x25c4109801b12f5) (w 0x182005c005001a 0x2b2c757824d01c6 0x176c128837b1c7e 0x2124755821f0c76))) (q (q (w 0x18ec3f48ad5147e 0x25cc433885b10c6 0x176c36580290e1a 0x25ec0008d2b0076) (w 0x25b4004866902e6 0x25c4005800312ea 0x82000c00d000a 0x25ec71980090cd2)) (q (w 0x2e002800108be 0x224418e80730055 0x9c6698145116a 0xc02e8d7d12fe) (w 0xfc4b78009009e 0x25ec17e897312da 0x235c005800108be 0x1740324003800a))))) (q (w 0x14000845f12f6 0xe07680018006 0xc01780070001 0x117fa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h75 h76 h80 h100 h106 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1077 21),Z4159,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1801 100),(R u100 Z2690 100)⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,Z1232,Z2020,Z2895⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,(R u76 Z1440 76),Z2335,(R u121 Z3037 121)⟩,⟨⟨Z894,Z4065,Z894,Z894⟩,Z1569,(R u44 Z2453 44),Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u37 Z1875 37),(R Z2776 u50 50)⟩,⟨⟨(R Z401 u80 80),Z3913,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1309 u28 28),(R u100 Z2054 100),(R u57 Z2925 57)⟩,⟨⟨Z678,Z4011,Z678,Z678⟩,Z1503,Z2375,(R u57 Z3112 57)⟩,⟨⟨Z944,Z4085,Z944,Z944⟩,Z1597,(R u114 Z2590 114),Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u37 Z1912 37),Z2814⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,Z1341,(R u44 Z2130 44),(R u121 Z2942 121)⟩,⟨⟨Z724,Z4029,Z724,Z724⟩,Z1527,Z2398,(R Z3184 u64 64)⟩,⟨⟨Z989,(R Z4117 u106 106),Z989,Z989⟩,Z1637,Z2626,Z3546⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3861,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1216,(R u37 Z1961 37),Z2853⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3971,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,Z1424,(R u37 Z2278 37),Z2999⟩,⟨⟨Z787,Z4047,Z787,Z787⟩,Z1547,Z2420,(R Z3259 u128 128)⟩,⟨⟨Z1039,Z4135,Z1039,Z1039⟩,(R u101 (R u65 Z1704 65) 101),(R u114 Z2674 114),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1081 21),Z4163,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u100 Z1845 100),Z2700⟩,⟨⟨(R Z296 u69 69),Z3897,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R u100 Z2042 100),Z2908⟩,⟨⟨(R Z642 u5 5),(R Z3996 u106 106),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1461 21),Z2342,(R u121 Z3041 121)⟩,⟨⟨Z920,Z4070,Z920,Z920⟩,Z1573,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3401⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 Z1890 101),(R u114 Z2792 114)⟩,⟨⟨(R u1 Z411 1),Z3917,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1313,(R u57 Z2067 57),(R u121 Z2930 121)⟩,⟨⟨Z687,Z4015,Z687,Z687⟩,Z1510,(R Z2380 u106 106),(R u121 Z3137 121)⟩,⟨⟨Z956,Z4092,Z956,Z956⟩,Z1603,Z2594,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,(R u101 Z1934 101),Z2826⟩,⟨⟨(R Z481 u12 12),Z3958,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1364 u11 11) u28 28),(R Z2196 u11 11),(R u57 Z2947 57)⟩,⟨⟨(R Z747 u11 11),Z4033,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1533,Z2402,(R Z3207 u128 128)⟩,⟨⟨Z996,(R Z4121 u106 106),Z996,Z996⟩,(R (R Z1655 u80 80) u128 128),Z2642,Z3568⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3866,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1220,(R u37 Z1974 37),Z2859⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z3977,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,(R u76 Z1428 76),(R u101 Z2304 101),(R u57 Z3003 57)⟩,⟨⟨Z797,Z4051,Z797,Z797⟩,Z1553,Z2426,Z3263⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4139,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u114 (R u100 Z1754 100) 114),Z2678,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1104 85),Z4167,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u100 Z1854 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z308,Z3902,Z308,Z308⟩,(R u121 Z1268 121),Z2046,(R u57 Z2914 57)⟩,⟨⟨Z650,Z4000,Z650,Z650⟩,(R u85 Z1481 85),Z2348,(R Z3100 u128 128)⟩,⟨⟨(R u114 Z925 114),Z4075,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1584,Z2488,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u101 Z1895 101),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z437 65),Z3943,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1331,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨⟨Z705,Z4019,Z705,Z705⟩,Z1514,Z2386,(R u121 Z3150 121)⟩,⟨⟨Z969,Z4097,Z969,Z969⟩,Z1620,Z2606,Z3512⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3835,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1200,(R u101 Z1938 101),Z2838⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R u75 Z1370 75),(R u75 Z2216 75),(R u57 Z2953 57)⟩,⟨⟨(R u75 Z763 75),Z4037,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1539,Z2411,Z3211⟩,⟨⟨(R Z1014 u28 28),Z4126,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1659,Z2646,Z3574⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3875,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1224,(R u101 Z1995 101),Z2875⟩,⟨⟨(R u75 Z557 75),Z3981,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u76 Z1432 76),(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4056,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1558,Z2434,Z3322⟩,⟨⟨(R u85 Z1064 85),Z4151,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1785,Z2682,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,(R Z3907 u106 106),Z334,Z334⟩,Z1282,(R u100 Z2050 100),(R u57 Z2921 57)⟩,⟨⟨(R Z669 u69 69),Z4007,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),Z2365,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z930,(R Z4081 u106 106),Z930,Z930⟩,Z1588,(R u114 Z2580 114),Z3456⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R u85 Z1168 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R u65 Z449 65),Z3947,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R Z2112 u106 106),(R u121 Z2938 121)⟩,⟨⟨(R Z719 u80 80),Z4024,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1518,Z2391,(R Z3179 u64 64)⟩,⟨⟨Z982,Z4101,Z982,Z982⟩,(R Z1630 u64 64),Z2616,Z3521⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,Z1205,Z1957,Z2842⟩,⟨⟨Z502,Z3966,Z502,Z502⟩,Z1389,(R u44 Z2229 44),(R u121 Z2976 121)⟩,⟨⟨Z780,Z4043,Z780,Z780⟩,Z1543,Z2415,(R Z3235 u64 64)⟩,⟨⟨Z1034,Z4130,Z1034,Z1034⟩,(R u37 (R u1 Z1678 1) 37),Z2656,Z3579⟩⟩,⟨⟨⟨Z261,Z3879,Z261,Z261⟩,Z1228,(R u101 Z1999 101),(R Z2883 u64 64)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3985,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,(R u76 Z1436 76),Z2325,(R u121 Z3027 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4061,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1562,Z2439,Z3331⟩,⟨⟨(R u85 Z1069 85),Z4155,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u100 Z1797 100),(R u114 Z2686 114),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1078 21),Z4160,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1808,Z2691⟩,⟨⟨Z288,Z3884,Z288,Z288⟩,Z1235,Z2025,Z2901⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,Z1442,Z2339,(R u121 Z3038 121)⟩,⟨⟨Z897,Z4066,Z897,Z897⟩,Z1570,(R Z2459 u64 64),Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u37 Z1879 37),(R Z2778 u50 50)⟩,⟨⟨(R Z403 u80 80),Z3914,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1310 u28 28),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨⟨Z681,Z4012,Z681,Z681⟩,Z1504,(R Z2376 u106 106),(R u57 Z3117 57)⟩,⟨⟨Z945,Z4086,Z945,Z945⟩,Z1598,(R u114 Z2591 114),Z3469⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,(R u37 Z1913 37),Z2815⟩,⟨⟨Z476,Z3954,Z476,Z476⟩,Z1352,Z2142,(R u121 Z2943 121)⟩,⟨⟨Z728,Z4030,Z728,Z728⟩,Z1529,Z2399,Z3204⟩,⟨⟨Z990,(R Z4118 u106 106),Z990,Z990⟩,Z1643,Z2630,Z3563⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3862,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1217,(R u37 Z1969 37),Z2855⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z3972,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,Z1425,(R u37 Z2290 37),(R u57 Z3000 57)⟩,⟨⟨Z791,Z4048,Z791,Z791⟩,Z1548,Z2421,(R Z3260 u128 128)⟩,⟨⟨Z1040,Z4136,Z1040,Z1040⟩,Z1712,(R u114 Z2675 114),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1083 21),Z4164,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u100 Z1848 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3899,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1248 57),(R u100 Z2043 100),(R Z2909 u128 128)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1470,Z2343,Z3052⟩,⟨⟨(R u114 Z922 114),Z4072,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1580,(R (R Z2485 u80 80) u128 128),Z3408⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1145 21),(R u101 Z1891 101),Z2793⟩,⟨⟨(R u1 Z424 1),Z3940,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1314 u28 28),(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨⟨Z694,Z4016,Z694,Z694⟩,Z1511,(R Z2381 u106 106),(R u121 Z3138 121)⟩,⟨⟨Z957,Z4094,Z957,Z957⟩,Z1605,Z2595,Z3501⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3830,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1193,(R u101 Z1935 101),Z2829⟩,⟨⟨(R Z485 u12 12),Z3959,(R Z485 u12 12),(R Z485 u12 12)⟩,(R (R Z1365 u11 11) u28 28),(R u75 Z2209 75),(R u57 Z2949 57)⟩,⟨⟨(R Z749 u11 11),Z4034,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1536,Z2404,(R Z3208 u128 128)⟩,⟨⟨Z1002,(R Z4122 u106 106),Z1002,Z1002⟩,(R (R Z1656 u80 80) u128 128),Z2643,Z3569⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3868,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1221,(R u101 Z1985 101),Z2862⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z3978,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1429,(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨(R Z799 u12 12),Z4052,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1554,Z2427,Z3317⟩,⟨⟨(R u85 Z1060 85),Z4140,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u114 Z1757 114),(R u100 Z2679 100),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u100 Z1856 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z309,Z3903,Z309,Z309⟩,(R u121 Z1271 121),Z2047,(R u57 Z2915 57)⟩,⟨⟨Z651,Z4003,Z651,Z651⟩,(R u85 Z1482 85),Z2351,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u114 Z927 114),Z4076,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1585,(R Z2511 u50 50),Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u101 Z1896 101),(R u114 Z2797 114)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3944,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1332,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z707,Z4020,Z707,Z707⟩,Z1515,Z2388,Z3155⟩,⟨⟨Z971,Z4098,Z971,Z971⟩,(R Z1627 u28 28),Z2610,Z3515⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3839,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1201,(R u101 Z1939 101),Z2839⟩,⟨⟨(R u76 Z496 76),Z3963,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u75 Z1375 75),(R Z2217 u108 108),(R u57 Z2956 57)⟩,⟨⟨(R u75 Z768 75),(R Z4039 u106 106),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1540,Z2412,(R Z3232 u64 64)⟩,⟨⟨(R Z1015 u28 28),Z4127,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2647,Z3575⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3876,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1225,(R u101 Z1996 101),(R Z2880 u64 64)⟩,⟨⟨(R u75 Z558 75),Z3982,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1433,(R u101 Z2317 101),(R u57 Z3014 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4058,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1559,Z2435,Z3325⟩,⟨⟨(R u85 Z1065 85),Z4152,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1787 u36 36),(R u100 Z2683 100),Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,(R u85 Z1110 85),(R (R u100 Z1869 100) u108 108),Z2753⟩,⟨⟨Z335,Z3908,Z335,Z335⟩,Z1288,Z2051,(R u57 Z2922 57)⟩,⟨⟨(R Z670 u69 69),Z4008,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2369,Z3105⟩,⟨⟨Z936,(R Z4082 u106 106),Z936,Z936⟩,Z1589,(R u114 Z2586 114),Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),Z1905,Z2811⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1338,(R u44 Z2118 44),(R u121 Z2939 121)⟩,⟨⟨(R Z720 u80 80),Z4025,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1519,Z2392,(R Z3180 u64 64)⟩,⟨⟨Z983,Z4102,Z983,Z983⟩,(R (R Z1631 u28 28) u64 64),Z2618,Z3522⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3858,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1213,Z1958,Z2849⟩,⟨⟨(R Z510 u106 106),Z3967,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1421,(R u44 Z2235 44),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z781,Z4044,Z781,Z781⟩,Z1544,Z2416,(R Z3236 u64 64)⟩,⟨⟨Z1036,Z4131,Z1036,Z1036⟩,(R u101 (R u65 Z1692 65) 101),Z2665,Z3596⟩⟩,⟨⟨⟨Z262,Z3880,Z262,Z262⟩,Z1229,(R u101 Z2000 101),(R Z2884 u64 64)⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z3986,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,(R u76 Z1437 76),Z2329,(R u121 Z3028 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4062,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1563,(R u44 Z2442 44),Z3333⟩,⟨⟨(R u85 Z1073 85),Z4156,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u100 Z1798 100),(R u114 (R u100 Z2687 100) 114),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1079 21),Z4161,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1811,(R u100 Z2692 100)⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,(R u57 Z1239 57),Z2026,(R Z2906 u128 128)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,(R u21 Z1449 21),Z2340,(R u121 Z3039 121)⟩,⟨⟨(R Z906 u50 50),(R Z4068 u106 106),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1571,(R (R Z2482 u108 108) u128 128),Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u37 (R Z1888 u5 5) 37),(R u114 Z2790 114)⟩,⟨⟨(R Z404 u80 80),Z3915,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1311 u28 28),(R u100 Z2056 100),(R u57 Z2928 57)⟩,⟨⟨Z683,Z4013,Z683,Z683⟩,Z1506,(R Z2377 u106 106),(R u57 Z3118 57)⟩,⟨⟨Z946,Z4089,Z946,Z946⟩,Z1599,(R u114 Z2592 114),Z3488⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3827,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1189,(R u101 Z1932 101),Z2823⟩,⟨⟨Z478,Z3956,Z478,Z478⟩,(R (R Z1362 u11 11) u28 28),Z2170,(R u121 Z2944 121)⟩,⟨⟨Z734,Z4031,Z734,Z734⟩,Z1530,Z2400,(R Z3205 u128 128)⟩,⟨⟨Z992,(R Z4119 u106 106),Z992,Z992⟩,(R Z1653 u80 80),Z2639,Z3564⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3863,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1218,(R u37 Z1970 37),Z2856⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3974,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u76 Z1426 76),(R u37 Z2291 37),(R u57 Z3001 57)⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1550,Z2424,(R Z3261 u128 128)⟩,⟨⟨Z1041,Z4137,Z1041,Z1041⟩,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z2676 100) 114),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1085 21),Z4165,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u100 Z1850 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R u100 Z2044 100),(R Z2910 u128 128)⟩,⟨⟨Z647,Z3998,Z647,Z647⟩,(R u85 Z1475 85),Z2345,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z923,Z4073,Z923,Z923⟩,Z1582,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u101 Z1892 101),Z2794⟩,⟨⟨(R Z429 u11 11),Z3941,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1316,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨Z697,Z4017,Z697,Z697⟩,Z1512,Z2382,(R u121 Z3143 121)⟩,⟨⟨Z962,Z4095,Z962,Z962⟩,Z1606,Z2598,Z3508⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u101 Z1936 101),Z2832⟩,⟨⟨(R u76 Z486 76),Z3960,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1366 u11 11) u28 28),(R u75 Z2214 75),(R u57 Z2950 57)⟩,⟨⟨(R u75 Z761 75),Z4035,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1537,Z2406,Z3209⟩,⟨⟨(R Z1010 u28 28),(R Z4123 u106 106),(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R (R Z1657 u80 80) u128 128),Z2644,Z3570⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3873,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1222,(R u101 Z1986 101),Z2863⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3979,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,(R u76 Z1430 76),(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨⟨Z830,(R Z4054 u106 106),Z830,Z830⟩,Z1556,Z2428,Z3318⟩,⟨⟨(R u85 Z1061 85),Z4149,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1765,Z2680,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3904,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1274 121),(R u100 Z2048 100),(R u57 Z2918 57)⟩,⟨⟨Z654,Z4004,Z654,Z654⟩,(R u85 Z1487 85),Z2358,(R Z3102 u108 108)⟩,⟨⟨(R u114 Z928 114),Z4077,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1586,(R u121 (R u114 Z2516 114) 121),Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u101 Z1898 101),Z2799⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3945,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1335,(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨Z715,Z4021,Z715,Z715⟩,Z1516,Z2389,Z3158⟩,⟨⟨Z972,Z4099,Z972,Z972⟩,(R (R Z1628 u28 28) u64 64),Z2613,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R u101 Z1940 101),Z2840⟩,⟨⟨(R u76 Z497 76),Z3964,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u75 Z1381 75),(R u44 Z2224 44),(R u121 Z2973 121)⟩,⟨⟨(R Z774 u80 80),Z4040,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1541,Z2413,(R Z3233 u64 64)⟩,⟨⟨Z1020,Z4128,Z1020,Z1020⟩,(R u37 (R u1 Z1672 1) 37),Z2652,Z3577⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3877,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1226,(R u101 Z1997 101),(R Z2881 u64 64)⟩,⟨⟨(R u75 Z564 75),Z3983,(R u75 Z564 75),(R u75 Z564 75)⟩,(R u76 Z1434 76),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4059,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1560,(R u44 Z2436 44),Z3327⟩,⟨⟨(R u85 Z1066 85),Z4153,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1788 u36 36),(R u114 Z2684 114),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R (R u100 Z1870 100) u108 108),Z2767⟩,⟨⟨(R Z352 u69 69),Z3909,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1296,Z2052,(R u57 Z2923 57)⟩,⟨⟨Z671,Z4009,Z671,Z671⟩,Z1500,Z2370,(R u57 Z3106 57)⟩,⟨⟨Z941,Z4083,Z941,Z941⟩,Z1592,(R u114 Z2588 114),Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1170 85),(R u37 Z1907 37),Z2812⟩,⟨⟨Z459,(R Z3950 u106 106),Z459,Z459⟩,Z1339,(R u44 Z2121 44),(R u121 Z2940 121)⟩,⟨⟨(R Z721 u80 80),Z4027,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1520,Z2394,(R Z3181 u64 64)⟩,⟨⟨Z985,(R Z4114 u106 106),Z985,Z985⟩,(R (R Z1632 u28 28) u64 64),Z2619,Z3524⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3859,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1214,(R u37 Z1959 37),Z2850⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3968,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,Z1422,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u121 Z2979 121)⟩,⟨⟨Z785,Z4045,Z785,Z785⟩,Z1545,Z2417,Z3237⟩,⟨⟨Z1037,Z4132,Z1037,Z1037⟩,(R u101 (R u65 Z1698 65) 101),(R Z2672 u36 36),Z3602⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,Z2011,(R Z2885 u64 64)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z3987,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1438,Z2330,(R u121 Z3029 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4063,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1565,(R u44 Z2446 44),Z3337⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4157,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1799 100),(R u114 Z2688 114),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1080 21),Z4162,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1817,(R u100 Z2693 100)⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,(R u57 Z1242 57),Z2031,(R Z2907 u128 128)⟩,⟨⟨(R Z639 u5 5),(R Z3995 u106 106),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1452 21),Z2341,(R u121 Z3040 121)⟩,⟨⟨(R Z908 u50 50),Z4069,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1572,(R (R Z2483 u80 80) u108 108),Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z1889 101),(R u114 Z2791 114)⟩,⟨⟨(R Z405 u80 80),Z3916,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1312 u28 28),Z2057,(R u57 Z2929 57)⟩,⟨⟨Z684,Z4014,Z684,Z684⟩,Z1507,(R Z2378 u106 106),(R u121 Z3132 121)⟩,⟨⟨Z954,Z4090,Z954,Z954⟩,Z1600,(R u114 Z2593 114),Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,(R u101 Z1933 101),Z2824⟩,⟨⟨Z479,Z3957,Z479,Z479⟩,(R Z1363 u28 28),(R u44 Z2175 44),(R u121 Z2945 121)⟩,⟨⟨(R Z745 u11 11),Z4032,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1532,Z2401,(R Z3206 u128 128)⟩,⟨⟨Z993,(R Z4120 u106 106),Z993,Z993⟩,(R Z1654 u128 128),Z2641,Z3566⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3864,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1219,(R u37 Z1972 37),Z2858⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3976,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,Z1427,Z2299,(R u57 Z3002 57)⟩,⟨⟨Z793,Z4050,Z793,Z793⟩,Z1551,Z2425,(R Z3262 u128 128)⟩,⟨⟨(R u21 Z1044 21),Z4138,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1751 100),(R u114 Z2677 114),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1103 85),Z4166,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u100 Z1851 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z305,Z3901,Z305,Z305⟩,(R u121 Z1265 121),Z2045,(R Z2911 u128 128)⟩,⟨⟨Z648,Z3999,Z648,Z648⟩,(R u85 Z1478 85),Z2346,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u114 Z924 114),Z4074,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1583,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R u101 Z1894 101),Z2795⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3942,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1325,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨Z704,Z4018,Z704,Z704⟩,Z1513,Z2385,(R u121 Z3144 121)⟩,⟨⟨Z968,Z4096,Z968,Z968⟩,Z1609,Z2601,Z3509⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,(R u101 Z1937 101),Z2837⟩,⟨⟨(R u76 Z488 76),Z3961,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1367 u11 11),(R u75 Z2215 75),(R u57 Z2952 57)⟩,⟨⟨(R u75 Z762 75),Z4036,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1538,Z2409,(R Z3210 u128 128)⟩,⟨⟨(R Z1011 u28 28),Z4124,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R (R Z1658 u80 80) u128 128),Z2645,Z3572⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3874,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1223,(R u101 Z1987 101),Z2866⟩,⟨⟨(R u75 Z554 75),Z3980,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1431,(R u101 Z2313 101),(R u57 Z3012 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4055,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1557,Z2432,Z3321⟩,⟨⟨(R u85 Z1062 85),Z4150,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1782,(R u100 Z2681 100),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3755,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3905,Z333,Z333⟩,(R u121 Z1280 121),(R u100 Z2049 100),(R u57 Z2919 57)⟩,⟨⟨(R Z666 u69 69),Z4006,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1490 85),Z2359,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u114 Z929 114),Z4078,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1587,(R u114 Z2579 114),Z3454⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R u85 Z1167 85),(R u101 Z1901 101),Z2803⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3946,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1336,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R Z718 u80 80),(R Z4023 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1517,Z2390,Z3178⟩,⟨⟨Z980,Z4100,Z980,Z980⟩,(R (R Z1629 u28 28) u64 64),Z2615,Z3519⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,Z1203,(R u101 Z1941 101),Z2841⟩,⟨⟨(R u76 Z499 76),Z3965,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u75 Z1386 75),(R u44 Z2226 44),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z779,Z4041,Z779,Z779⟩,Z1542,Z2414,(R Z3234 u64 64)⟩,⟨⟨Z1026,Z4129,Z1026,Z1026⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3578⟩⟩,⟨⟨⟨Z258,Z3878,Z258,Z258⟩,Z1227,(R u101 Z1998 101),Z2882⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3984,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1435,(R u101 Z2322 101),(R u121 Z3026 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4060,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1561,Z2437,Z3328⟩,⟨⟨(R u85 Z1068 85),Z4154,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z1796 100),(R u114 (R u100 Z2685 100) 114),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u37 Z1873 37),Z2768⟩,⟨⟨(R Z400 u80 80),Z3911,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1305,Z2053,(R u57 Z2924 57)⟩,⟨⟨Z677,Z4010,Z677,Z677⟩,Z1501,Z2371,(R u57 Z3111 57)⟩,⟨⟨Z943,Z4084,Z943,Z943⟩,Z1595,(R u114 Z2589 114),Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1171 85),(R u37 Z1908 37),Z2813⟩,⟨⟨Z465,Z3951,Z465,Z465⟩,Z1340,Z2124,(R u121 Z2941 121)⟩,⟨⟨(R Z723 u80 80),Z4028,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1525,Z2395,(R Z3182 u64 64)⟩,⟨⟨Z988,(R Z4115 u106 106),Z988,Z988⟩,Z1634,Z2620,Z3525⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3860,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1215,(R u37 Z1960 37),Z2852⟩,⟨⟨(R u76 (R u75 Z541 75) 76),(R Z3970 u106 106),(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u76 Z1423 76),Z2276,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z786,Z4046,Z786,Z786⟩,Z1546,Z2418,(R Z3258 u128 128)⟩,⟨⟨Z1038,Z4134,Z1038,Z1038⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2673 u36 36) u50 50),Z3614⟩⟩,⟨⟨⟨Z284,Z3882,Z284,Z284⟩,Z1231,Z2019,Z2888⟩,⟨⟨Z618,Z3988,Z618,Z618⟩,(R u76 Z1439 76),Z2332,(R u121 Z3036 121)⟩,⟨⟨Z883,Z4064,Z883,Z883⟩,Z1566,(R u44 Z2448 44),Z3339⟩,⟨⟨Z1076,Z4158,Z1076,Z1076⟩,(R u100 Z1800 100),(R u114 (R u100 Z2689 100) 114),Z3708⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
