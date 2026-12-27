import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2543418 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874400) (lf 155653) (lf 155653)) (lf 106114751783057) (lf 991319) (lf 3522845)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 108203214782563847118798918) (lf 3285391)) (node (lf 88521223348365) (lf 106115691389105) (lf 62129722499121) (lf 100066161770526)) (node (lf 127005338443943) (lf 14027432133) (lf 14020088513050675347548) (lf 12080472116))) (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 12148170899) (lf 68725718605853) (lf 3326251)) (node (lf 3556941829) (lf 33538661785629) (lf 57731273269289) (lf 3473785)) (node (lf 1318945) (lf 112713432342661) (lf 958563) (lf 12214255651)) (node (lf 10920940892388331913224) (lf 16040845519) (lf 14093884496544365527102) (lf 139650191573046))) (node (node (lf 11208417415) (lf 846777897163571364) (lf 69825498701911) (lf 3350935)) (node (lf 118208171532435) (lf 69823350956091) (lf 16175177933) (lf 3506559)) (node (lf 53330676293649) (lf 118211393151111) (lf 8121131061) (lf 1335403)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 141304224751857) (lf 14362894422))) (node (node (lf 900812293645844612) (lf 855785096552530070) (lf 1144036915530023070) (lf 3178845)) (node (lf 32437673631771) (lf 106115691372719) (lf 132507192058063) (lf 100066027552796)) (node (lf 10773096719422698307588) (lf 114362699792520) (lf 2039992) (lf 117659019165736)) (node (lf 16040452263) (lf 14094467220) (lf 3383707) (lf 13422559304)))) (node (node (node (node (lf 1335429) (lf 16643981408) (lf 1335429) (lf 1335429)) (lf 132504104607917) (lf 1549304248956272712) (lf 3178789)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 108203214782563297027211302) (lf 3457393)) (node (lf 8117414157133615890572) (lf 141300197695665) (lf 13577312604388730732592) (lf 109961766567966)) (node (lf 127005338427527) (lf 15906480325) (lf 14020088509751603462204) (lf 139650057355316))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 6863008549520194945170) (lf 12839492374438441746460) (lf 3473717)) (node (lf 10537312389) (lf 95507501207548606221221916) (lf 909419) (lf 3375485)) (node (lf 6509830175) (lf 1679557) (lf 1007715) (lf 1597475)) (node (lf 101716168335497) (lf 1712209) (lf 141304358887647) (lf 117660629778496))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 69825364451359) (lf 3473729)) (node (lf 118209782210711) (lf 35738356146207) (lf 16980484301) (lf 92368640737296)) (node (lf 1335331) (lf 8486430125394151096454) (lf 8121147447) (lf 16643981347)) (node (lf 7315234829) (lf 1761491) (lf 1157564759124345024) (lf 15436636262))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 12986944728738600452128) (lf 3375457)) (node (lf 87421711769747) (lf 105015911309471) (lf 140203773452463) (lf 109961632350236)) (node (lf 12148088997) (lf 12175328519692063703106) (lf 8389615707) (lf 131952670539816)) (node (lf 1450033) (lf 6376054855) (lf 3326221) (lf 131954818023496)))) (node (node (node (node (lf 1597575) (lf 131956831289446) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 14832853203) (lf 3424553)) (node (lf 12013707411) (lf 68723570860085) (lf 130857387704486) (lf 3391859)) (node (lf 86441664369572614550765582) (lf 680003) (lf 141303419347153) (lf 131951999451166)) (node (lf 8486322024707295297670) (lf 6375989319) (lf 141304224522429) (lf 109963377180726))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 11363716799950764785700) (lf 16980353229) (lf 3408183)) (node (lf 1237015) (lf 139101174472885) (lf 1958123) (lf 3473789)) (node (lf 4362346525) (lf 98530627489893313900199942) (lf 2056419) (lf 13423108168)) (node (lf 792726454291169416) (lf 62128917192777) (lf 1153061708313116862) (lf 15772155968))) (node (node (lf 79791760605864921497911300) (lf 11437512784544503578646) (lf 140202699612375) (lf 3293511)) (node (lf 2214780949) (lf 69823216705567) (lf 1957999) (lf 117657408552976)) (node (lf 811043) (lf 5436416009) (lf 7986798679) (lf 17046683683)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 3227907) (lf 16107724912))) (node (node (lf 96217938927759) (lf 106115288703145) (lf 15839543492) (lf 3539297)) (node (lf 102815008776339) (lf 140200551833775) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 6641602578041397330052) (lf 1695939) (lf 17114833147) (lf 100067638165556)) (node (lf 62125695672361) (lf 122609976533143) (lf 3424537) (lf 14362083414)))) (node (node (node (node (lf 1089541) (lf 16107044971) (lf 1089541) (lf 1089541)) (lf 3959873587) (lf 16846151899) (lf 3195179)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 66528037642343) (lf 3375481)) (node (lf 8191210140627843104918) (lf 1728707) (lf 1085498367919390896) (lf 11274616867)) (node (lf 57727649128485) (lf 16040730831) (lf 2089087) (lf 12214689846))) (node (node (lf 10134560903) (lf 11363716799950764670996) (lf 1135028616763637916) (lf 3522871)) (node (lf 3691241495) (lf 9298023808193998979228) (lf 68727060930637) (lf 3383707)) (node (lf 53330676293661) (lf 127008023060679) (lf 1859763) (lf 1335392)) (node (lf 1433773) (lf 114912858284177) (lf 141304359002305) (lf 139650862661696))) (node (node (lf 110510650499205) (lf 101717107957911) (lf 122609976598687) (lf 3293515)) (node (lf 270357) (lf 96114251527134608856825886) (lf 69826572574767) (lf 10469269532)) (node (lf 1859747) (lf 114362699792580) (lf 1693419988264583272) (lf 105564391079976)) (node (lf 4228243495) (lf 14161584277) (lf 3350935) (lf 16913031292))) (node (node (lf 1187857) (lf 864792845495992488) (lf 15839297700) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 1441187619047702576) (lf 62129856946257) (lf 10603487262)) (node (lf 56628540153895) (lf 1679437) (lf 17114816699) (lf 109963242962996)) (node (lf 62125695639569) (lf 122060220711062) (lf 3293467) (lf 131955757547606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876640) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766697) (lf 794697) (lf 3359007)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 108203214782563847118798886) (lf 3375473)) (node (lf 121506840682645) (lf 106115691389089) (lf 13577312605488510992464) (lf 105563719991326)) (node (lf 127005875314855) (lf 14832771277) (lf 14020088513050675347516) (lf 131953475846196))) (node (node (node (lf 9463472261) (lf 17046683755) (lf 9463472261) (lf 9463472261)) (lf 12550856883) (lf 68725987057693) (lf 3375413)) (node (lf 99516339626131) (lf 68723570810925) (lf 66528037642281) (lf 3539321)) (node (lf 2214846493) (lf 1646789) (lf 958515) (lf 12215148598)) (node (lf 101716168335525) (lf 14966972559) (lf 14093884494345342271550) (lf 12885450816))) (node (node (lf 13355901063) (lf 846777897163571348) (lf 69825498701903) (lf 3375425)) (node (lf 118209782145171) (lf 35738356211759) (lf 16175177901) (lf 3539327)) (node (lf 88521357631633) (lf 127007486173319) (lf 8389566517) (lf 1925283)) (node (lf 3288703013) (lf 132505178546321) (lf 141304224751809) (lf 786499))) (node (node (lf 42333143932933) (lf 828762948696850582) (lf 1144036915261587614) (lf 3293533)) (node (lf 50029859676187) (lf 140200686117047) (lf 132507192058031) (lf 105563585773596)) (node (lf 10773132750418740527108) (lf 114362699776136) (lf 17181909176) (lf 11275075624)) (node (lf 12819226767) (lf 120960373522580) (lf 3293449) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 16912449632) (lf 1597573) (lf 1597573)) (lf 106114751733905) (lf 1794139) (lf 3309861)) (node (lf 1543675923) (lf 1548349) (lf 127008828350631) (lf 3482023)) (node (lf 34636696870935) (lf 141300197695649) (lf 141303419363565) (lf 117658348077086)) (node (lf 127005875298439) (lf 15906611405) (lf 141304224768237) (lf 105565330604086))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 16980353243) (lf 3506485)) (node (lf 12147990677) (lf 106115557187765) (lf 876643) (lf 3391869)) (node (lf 53328528793617) (lf 13758931077) (lf 1007667) (lf 1335363)) (node (lf 97318121808009) (lf 62128917192783) (lf 140204578824383) (lf 12885688384))) (node (node (lf 2751537157) (lf 1499191) (lf 69825364418591) (lf 3506497)) (node (lf 118209782145159) (lf 69823350956079) (lf 16980484269) (lf 98965710602256)) (node (lf 303139) (lf 8486466157489704943750) (lf 8523800679) (lf 16644333688)) (node (lf 11879686309) (lf 1794259) (lf 1157563659344281792) (lf 1925187))) (node (node (lf 112711552868493) (lf 106115288719529) (lf 1859683) (lf 3408225)) (node (lf 102815008792731) (lf 140200551866551) (lf 131407143362735) (lf 117658213859356)) (node (lf 11342749829) (lf 1695949) (lf 8389615675) (lf 136350717116456)) (node (lf 62125695688745) (lf 5839052823) (lf 3293455) (lf 136352864600136)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 16846135515) (lf 3457321)) (node (lf 14161191059) (lf 68723570860061) (lf 127008761233574) (lf 3473779)) (node (lf 122606218043535) (lf 811075) (lf 141303419347121) (lf 136350046027806)) (node (lf 1384489) (lf 7449731087) (lf 1153060609606910172) (lf 117659958689846))) (node (node (lf 1006706695) (lf 11363716799950764785684) (lf 14832738461) (lf 3424567)) (node (lf 2080563219) (lf 139100905971869) (lf 1925347) (lf 3506557)) (node (lf 6509830173) (lf 118211393167559) (lf 2056403) (lf 14362001443)) (node (lf 828759099802157192) (lf 62127843385361) (lf 1148555359906676926) (lf 131954281152576))) (node (node (lf 110510650499207) (lf 11437512780695877238806) (lf 122610245099679) (lf 3342663)) (node (lf 188437) (lf 69823216672815) (lf 69826572574823) (lf 9664462864)) (node (lf 1351843) (lf 114912455614661) (lf 7986798647) (lf 17046986878)) (node (lf 4228259887) (lf 14698569875) (lf 3252619) (lf 16643981379))) (node (node (lf 113810124972175) (lf 136902151184565) (lf 15839543460) (lf 3359079)) (node (lf 120409073901723) (lf 9371810785588751548590) (lf 9372026984762365821102) (lf 136349911810076)) (node (lf 1368103) (lf 1794255) (lf 16980599003) (lf 105565196386356)) (node (lf 62126769446957) (lf 122060220809414) (lf 3490073) (lf 126458199326806)))) (node (node (node (node (lf 872488965) (lf 16108052592) (lf 872488965) (lf 872488965)) (lf 3691405331) (lf 14698569883) (lf 3244331)) (node (lf 1220629) (lf 35738221912093) (lf 62129454243913) (lf 3408249)) (node (lf 8191210140627843104910) (lf 1859779) (lf 1153054011597390000) (lf 11275624488)) (node (lf 10920940892388331929636) (lf 14966972615) (lf 14093884496544902529118) (lf 131953610063926))) (node (node (lf 11208302727) (lf 101716973740197) (lf 1826911) (lf 3178813)) (node (lf 3691175943) (lf 1564735) (lf 68727060930605) (lf 3408255)) (node (lf 4362346513) (lf 118210990497927) (lf 1728691) (lf 15435874339)) (node (lf 1532077) (lf 132505178595473) (lf 141304358969585) (lf 13422362691))) (node (node (lf 110512261111941) (lf 105015777091751) (lf 140202699579551) (lf 3342667)) (node (lf 270345) (lf 96114251522628260181950494) (lf 69826438291503) (lf 10940022812)) (node (lf 1351717) (lf 936859236700815496) (lf 2097401) (lf 11274838056)) (node (lf 7449468943) (lf 14832672917) (lf 3416479) (lf 17046683715))) (node (node (lf 26939175854089) (lf 4228341787) (lf 61029808365607) (lf 3539303)) (node (lf 85837127663781805736230924) (lf 1441187619047702560) (lf 62129856946225) (lf 10940039198)) (node (lf 56627600613383) (lf 6241787981) (lf 16846119099) (lf 117659824472116)) (node (lf 62126769446929) (lf 794711) (lf 3391773) (lf 136353804124246))))) (node (node (node (node (node (lf 1106053) (lf 1925216) (lf 1106053) (lf 1106053)) (lf 97318390276241) (lf 991329) (lf 3490079)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 108203214755541699262988326) (lf 3408241)) (node (lf 121506840682637) (lf 141300197744825) (lf 13577312605488510992432) (lf 10603749406)) (node (lf 127004935774343) (lf 15906513101) (lf 14020088513050675216444) (lf 136351522422836))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 12839366271999406604316) (lf 3391797)) (node (lf 10537312403) (lf 68723570810909) (lf 62129453998121) (lf 3187075)) (node (lf 35736342749213) (lf 13490495621) (lf 1007735) (lf 12885426211)) (node (lf 92919941079177) (lf 16040714383) (lf 141304358985967) (lf 13087801408))) (node (node (lf 13356032135) (lf 828761849185206420) (lf 53332689936415) (lf 3408193)) (node (lf 100615985488007) (lf 35738356211743) (lf 139104396091597) (lf 9663963152)) (node (lf 106113677910173) (lf 127008023044231) (lf 8523817079) (lf 16107044899)) (node (lf 4094042157) (lf 1080978823360118984) (lf 141304224686273) (lf 1597536))) (node (node (lf 9887797121270329483268) (lf 855784546461073558) (lf 6510338081) (lf 3211615)) (node (lf 10404369013426366930962) (lf 106115691307167) (lf 140203907735759) (lf 10469531676)) (node (lf 95119098552453) (lf 745549) (lf 2056315) (lf 126455112319016)) (node (lf 16040583343) (lf 14765555860) (lf 3178765) (lf 13422649416)))) (node (node (node (node (lf 1204359) (lf 17046683744) (lf 1204359) (lf 1204359)) (lf 132504104607913) (lf 6241869851) (lf 3375401)) (node (lf 10134659219) (lf 35738222026805) (lf 131407143297191) (lf 3539313)) (node (lf 52231030431771) (lf 1597507) (lf 132507192107217) (lf 10603986974)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 141304224768221) (lf 12214362166))) (node (node (node (lf 13221666949) (lf 138555109113976) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 14832853149) (lf 3522869)) (node (lf 12147925125) (lf 139100906021045) (lf 1007723) (lf 3416479)) (node (lf 53330676293663) (lf 1613957) (lf 811059) (lf 1597603)) (node (lf 101716168319113) (lf 62128917192781) (lf 1153061709118554334) (lf 126456722931776))) (node (node (lf 2751602697) (lf 11437260579116744491030) (lf 69825364353055) (lf 3522881)) (node (lf 819742003734659206) (lf 69823350956063) (lf 15906480301) (lf 13087408144)) (node (lf 319523) (lf 1646665) (lf 8523800663) (lf 16912449571)) (node (lf 15906218149) (lf 1728659) (lf 3162371) (lf 1597547))) (node (node (lf 9961593105863934074886) (lf 136902151184567) (lf 1892579) (lf 3490145)) (node (lf 120407194837147) (lf 140200551866527) (lf 9372026984762366017742) (lf 10469769244)) (node (lf 12148121765) (lf 1679555) (lf 8523833435) (lf 138549740404776)) (node (lf 62126769446959) (lf 122609976631495) (lf 3375385) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 14832853147) (lf 3522857)) (node (lf 12013723795) (lf 35738221977645) (lf 130857387475110) (lf 3539315)) (node (lf 7010483411371519295630) (lf 1614019) (lf 132507057660081) (lf 138549069316126)) (node (lf 26940786663461) (lf 14027448519) (lf 1153060609606779068) (lf 12214599734))) (node (node (lf 4764803079) (lf 11363716796102272647188) (lf 16980353181) (lf 3473719)) (node (lf 3691175955) (lf 9298023808194401697948) (lf 2056427) (lf 3539325)) (node (lf 35736342732817) (lf 127007486189767) (lf 2056371) (lf 14362632278)) (node (lf 385069) (lf 62128917192721) (lf 141304359002361) (lf 136352327729216))) (node (node (lf 110512261111943) (lf 11437512784544503480342) (lf 140202699612319) (lf 3162443)) (node (lf 270359) (lf 69823216672799) (lf 62129856897103) (lf 9664552976)) (node (lf 1368227) (lf 110514274869385) (lf 7986667575) (lf 98967321215016)) (node (lf 3288719375) (lf 14832787653) (lf 3293443) (lf 16644595832))) (node (node (lf 113810124955783) (lf 136901614280873) (lf 15168209060) (lf 3408231)) (node (lf 1286173) (lf 9371810785588751483038) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 30239724216359) (lf 1794243) (lf 16980598971) (lf 12080144436)) (node (lf 35737416572945) (lf 122060220809366) (lf 3522841) (lf 14362173526)))) (node (node (node (node (lf 1409359877) (lf 16643981419) (lf 1409359877) (lf 1409359877)) (lf 12282405043) (lf 9224371956933029675162) (lf 3260715)) (node (lf 3556941843) (lf 68723839311917) (lf 62129454243881) (lf 3424633)) (node (lf 8191210140627843072142) (lf 13758963909) (lf 974965) (lf 12080021539)) (node (lf 10920940888539839889416) (lf 16040714439) (lf 14093884496544902529086) (lf 136351656640566))) (node (node (lf 13355786375) (lf 101716973740181) (lf 69825498701915) (lf 3211583)) (node (lf 5838921751) (lf 35738356244535) (lf 13429788191944845393964) (lf 3441023)) (node (lf 6509830161) (lf 127007083520135) (lf 137454121795762) (lf 15436374118)) (node (lf 1532079) (lf 132505178579145) (lf 141304358969537) (lf 13423370312))) (node (node (lf 110512261177481) (lf 101717107859607) (lf 1144036915530088654) (lf 3211609)) (node (lf 1261025489326342152) (lf 106115691405495) (lf 110620845065368920025317422) (lf 92369446043676)) (node (lf 29140078370853) (lf 936859236700815496) (lf 17181909176) (lf 13087604776)) (node (lf 11879702695) (lf 14765670596) (lf 3514795) (lf 17047249022))) (node (node (lf 44533509398543) (lf 12819341499) (lf 65428391780391) (lf 3342701)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 62129856716849) (lf 92369580261406)) (node (lf 56628540203047) (lf 5436448781) (lf 9372081034554964132026) (lf 12080382004)) (node (lf 106114751783081) (lf 8120885321) (lf 3440925) (lf 138552827412566))))) (node (node (node (node (node (lf 1204357) (lf 16107044960) (lf 1204357) (lf 1204357)) (lf 106114751766673) (lf 991305) (lf 3522847)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 108203214782563847118569510) (lf 3441009)) (node (lf 8117414157133615939732) (lf 141300197728441) (lf 13577312605488242360368) (lf 13087522846)) (node (lf 127005875364007) (lf 14832738501) (lf 14020088513050138345532) (lf 138550545711156))) (node (node (node (lf 11074084997) (lf 136355548954736) (lf 11074084997) (lf 11074084997)) (lf 12550824083) (lf 12839492374438441861148) (lf 3424565)) (node (lf 12147925139) (lf 68723570745373) (lf 893035) (lf 3219847)) (node (lf 4362346527) (lf 13490495621) (lf 974899) (lf 12886237248)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 141304358985951) (lf 109964048269376))) (node (node (lf 1122313) (lf 846776247694688404) (lf 69825498701855) (lf 3440961)) (node (lf 118208171532423) (lf 69823350956087) (lf 132507057627309) (lf 10939924496)) (node (lf 105563922071696) (lf 7896134315035445444742) (lf 8121147495) (lf 16107462768)) (node (lf 7315267629) (lf 1080978823360118928) (lf 141303956250817) (lf 15435874371))) (node (node (lf 86321394720901) (lf 106115288719541) (lf 6510321697) (lf 3318163)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 140203773452495) (lf 13087506460)) (node (lf 11611218085) (lf 745551) (lf 8523849851) (lf 11275165736)) (node (lf 16040452239) (lf 1761367) (lf 3293453) (lf 15772221512)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 14967087323) (lf 3408169)) (node (lf 10403094675) (lf 68723839311931) (lf 130857387704518) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 581699) (lf 141303419363537) (lf 126454441230366)) (node (lf 8486285992611741450374) (lf 1695823) (lf 141304224653533) (lf 13087719478))) (node (node (node (lf 13221798021) (lf 139654620758136) (lf 13221798021) (lf 13221798021)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3359031)) (node (lf 810733704834072708) (lf 106115557138605) (lf 1941739) (lf 3441021)) (node (lf 2214830097) (lf 1630279) (lf 111830139851395718072385586) (lf 13422362659)) (node (lf 828759099802173604) (lf 62127843418129) (lf 1153061709118423230) (lf 12885778496))) (node (node (lf 4899282953) (lf 11437512784544503578662) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 963870385950048390) (lf 69823216705591) (lf 9298240007368015970476) (lf 109960827043856)) (node (lf 417827) (lf 4899528713) (lf 8523800631) (lf 16912769148)) (node (lf 15906349229) (lf 14698602707) (lf 3187075) (lf 16107044931))) (node (node (lf 87420906365063) (lf 136901614297257) (lf 15906414757) (lf 3514795)) (node (lf 120407060603027) (lf 105015642808479) (lf 9372026984762366017710) (lf 126454307012636)) (node (lf 12148056197) (lf 1794253) (lf 8523833403) (lf 139649252048936)) (node (lf 35737416605737) (lf 118211661586583) (lf 3408153) (lf 139651399532616)))) (node (node (node (node (lf 873787397950718084) (lf 139653412798566) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 14967070931) (lf 3162411)) (node (lf 14161207443) (lf 35738221977629) (lf 1071983720075411622) (lf 3252619)) (node (lf 8191075032088930599054) (lf 1630403) (lf 1153054011731837136) (lf 139648580960286)) (node (lf 57727649128487) (lf 14966989007) (lf 1139548160517701820) (lf 126456051843126))) (node (node (lf 4765048839) (lf 93091568025196665124454420) (lf 139103053652125) (lf 3506487)) (node (lf 2080563207) (lf 9298023808194401632412) (lf 1941613) (lf 3359103)) (node (lf 53328528777233) (lf 113812943986823) (lf 1859795) (lf 786467)) (node (lf 10994736881380318609442) (lf 132505178595529) (lf 141304359002353) (lf 138551351017536))) (node (node (lf 92918464454789) (lf 101717107957927) (lf 140202699579599) (lf 3195211)) (node (lf 188425) (lf 69823216607263) (lf 62129856897071) (lf 136349106503696)) (node (lf 1466531) (lf 114912455614601) (lf 2039929) (lf 100066832859176)) (node (lf 7449485359) (lf 14832787605) (lf 3326211) (lf 16912449603))) (node (node (lf 927837190414786694) (lf 136902151184553) (lf 129757540286628) (lf 3424615)) (node (lf 85835946946058649289785356) (lf 1581121) (lf 1974385) (lf 139648446742556)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 17114816731) (lf 13087703092)) (node (lf 62126769446953) (lf 118211594469526) (lf 3277083) (lf 15772336214)))) (node (node (node (node (lf 2483101701) (lf 16644923512) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 1810525) (lf 3309867)) (node (lf 3557007381) (lf 68723839311901) (lf 66527500754985) (lf 3449251)) (node (lf 8191210140077751713934) (lf 13758963909) (lf 1007733) (lf 12080930868)) (node (lf 10920940892388331929608) (lf 13893165199) (lf 14093884496544902398014) (lf 138550679928886))) (node (node (lf 13355835527) (lf 101716973625493) (lf 53332690034719) (lf 3277119)) (node (lf 100615985488019) (lf 35738356244511) (lf 16980517101) (lf 3473791)) (node (lf 6510092321) (lf 127008023109831) (lf 8389599349) (lf 1925155)) (node (lf 1532067) (lf 114912724066449) (lf 141304358904001) (lf 14362001475))) (node (node (lf 756683911430455428) (lf 855785096552530086) (lf 1144036915530088606) (lf 3293529)) (node (lf 17044376608787) (lf 106115691405471) (lf 140203907735783) (lf 98966515908636)) (node (lf 29139809902597) (lf 110514207752328) (lf 17181909176) (lf 109962437656616)) (node (lf 12819226791) (lf 14765670548) (lf 3547567) (lf 117661166649416))) (node (node (lf 26939175837705) (lf 16845873339) (lf 61029808136231) (lf 3211631)) (node (lf 121506572230797) (lf 1441187618913386528) (lf 62129722695729) (lf 98966650126366)) (node (lf 56628540137479) (lf 7315496973) (lf 2072701) (lf 126455917625396)) (node (lf 97318524493969) (lf 712777) (lf 3490077) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x494419c2c505f5 0x20de10e8260906b 0xb5441cc5670b3d 0x115c1f9483b8a9e) (w 0x20fe35c862e907b 0x1aaa420c4471075 0x211633588438d5a 0x6dc1698175049d)) (q (w 0x174c304861b02c2 0xc2e685d10b9e 0x79c03b45cd8a9e 0x211e269859c8b9f) (w 0x167c424c52b04a1 0xb405280169097 0x942426c3dd07be 0x15c42c9484f8426))) (q (q (w 0x214e35c86b690a3 0x2b442ac32507c1 0x1604421868490af 0x27c11948598a06) (w 0x21762da885090b7 0x1eaa42fc2750ac1 0x702430c80b0b86 0x17ea16fc2df05ca)) (q (w 0x1ae434c42e58d5a 0x16e42ca45fb8d6e 0x1a7c2fe48638ae2 0x1ab432248658c4e) (w 0x16f42da87b690cf 0x20c42e187b890d3 0x1a9c32b486b90d2 0x1784347852e8caf)))) (q (q (q (w 0x1a3e2da855a8bc3 0x188a436c69f0c4d 0x12fc238486f907e 0x3ec432823690e3) (w 0x219619c8492846f 0x1892336c66f0cd9 0x19b4234487390ce 0xce41fb46c18d82)) (q (w 0x21de18e83dc90eb 0x116c43cc33b07f1 0x21f6163859e90f7 0x190a43fc6b90c85) (w 0xbf41278881907e 0x80e10181c09107 0x8d2442c31d07c9 0x166c16d48878426))) (q (q (w 0x8ba444c52b042a 0x1a0a117c2390a46 0x222e33982398d72 0x19622eec5dd0bfd) (w 0x6dc1b4861f0cce 0x29c11082428bff 0x223e0538016911b 0x1882448c33b002d)) (q (w 0x1a6a310c1b70bb2 0xf7a449c6250d5a 0x89413048958792 0x226621a83de912f) (w 0x226e216843306ed 0x22761af838106c1 0x5a44fc6ad0c49 0xfda3eac74b0faa))))) (q (q (q (q (w 0x2941f248a18676 0x702451c31d0866 0x21fc35b48a585d6 0x224618b889090ff) (w 0x167a453c6b90ce5 0x187c0db456d8ada 0x8e611c86b68c3f 0x3be1e980ef0839)) (q (w 0x189412885db0c61 0x15242a088870426 0x1bec38380168d6f 0x1c1e21180fa8df7) (w 0x221e19f83350fbd 0x5a454c88105f5 0x104c29e8095065a 0xf7c1f0838706ee))) (q (q (w 0x11d2455c7e702aa 0x23400b802d0056 0xf240aa83f51156 0x22b643686ae9157) (w 0x108c15285850466 0x2132457c543013e 0x1a7c357484d9136 0x22c645685849137)) (q (w 0x2b444748b3845e 0xe2c1c38470911f 0x22d63f3840f06ee 0x14f420c832906ed) (w 0xf7401680170122 0xf2445588b507be 0x55418b87e7068e 0x1612455c48b008a)))) (q (q (q (w 0xe2c1bb48b58846 0xac1f083e50796 0x11d40d181cd02e2 0x1fdc0aa832308e2) (w 0x9c12348b78ac2 0x10c41c182b706c6 0xddc00b831d07ca 0xade29d83cb079a)) (q (w 0xddc11084130a79 0xf7c192831d002e 0xade44782b707c2 0x9a40c681b9037a) (w 0x3d445b827304ea 0x223e2b087f702aa 0x10cc18e80a907c9 0xf2c1e68377002e))) (q (q (w 0x223c37588b7909a 0x221c45583390fee 0x1140aa83170806 0x10cc44248878916) (w 0x223e1e58377110b 0x8ca455c32307c1 0x16ec3ff48b990e6 0xbec0fb82c70ff2)) (q (w 0x4dc23448bb85fe 0x22f619683e0826f 0x161245fc83f0d51 0x190c35482fb08ce) (w 0x153c127862f0d72 0x93a233c567058e 0xb1c2a78585117e 0xe1423848bf8ace)))))) (q (q (q (q (q (w 0x230e163824e9183 0x153c16388a9049d 0x219e43386aa918b 0x1a7c32348c785f6) (w 0xc8c23a48c98c22 0x23362bd853c9197 0xadc42680ab111d 0xade0c681b9037a)) (q (w 0xa9421188b10461 0xfec443488f8a86 0x9d413482b6910f 0xade2b0815504e6) (w 0xc5c1a383c91099 0xbf2426c04502aa 0x15c42d648cf859a 0x1af434f863291a3))) (q (q (w 0x234e2cf824f0c67 0xc30d86970ba1 0x11d40e684ce8d2f 0x1a7c30848d588e2) (w 0x235246cc68711af 0x84c11848db865a 0x237e10e824491bb 0x220e2a782c71105)) (q (w 0x10be076842f0839 0x11c2470c54f1185 0x84c12748e38992 0xbca473c54f11cb) (w 0xa0608e81170502 0x262179c5d90bad 0x88c29e45d78442 0x23a62b385808bb3)))) (q (q (q (w 0x234a473c2c711cd 0x15cc29e48eb858e 0x23be2b3858491db 0x153c22382d511a5) (w 0x56c11a48f18ace 0x23d6354858491e7 0xbea47bc8c70b09 0x23e6119887390e6)) (q (w 0x69e0ee81a70319 0x160a0eec5790381 0xa642a182ff10ce 0x23f625d858291f7) (w 0x17d247fc4fb0b05 0x174400145f58bbe 0x3ac08c45d18ba6 0x24061e788cc8ba7))) (q (q (w 0x1852481c21d0481 0x177c31c46158bbe 0x702482c24f0c73 0x177c31649078302) (w 0x18b634b81b68bbf 0x6da34bc26911bd 0x14b4127461b8c36 0xaae15581c091bf)) (q (w 0x1a22484c8670b11 0x16ec41446898d16 0x1704415490b8b6a 0x1072485c90b1062) (w 0x24362bb845501da 0x11ca41bc269106d 0x2e412a490f8996 0x4cc37149118a9e))))) (q (q (q (q (w 0x14ac2cf4913827e 0x2442461c8c3122b 0x1a2c309491185aa 0x77625a81dc8c27) (w 0x17c248bc4550b65 0x5540d345f18d3e 0x954293824c834f 0x1ea41368792849b)) (q (w 0x2466109825284ab 0x246e04d841f07bd 0x11418b8335056d 0xcb423a42b78916) (w 0xb1c29188f6923b 0x23ea48fc567118a 0x3a4083492183ee 0xc5c45b8346820f))) (q (q (w 0x161245bc04502aa 0x1aac491c2330a56 0x23e22edc5db0c4a 0x14f42d982110576) (w 0x2132355c3cb0aee 0xf9245bc8b70672 0xc8c1ee4925865a 0xf34112853c924f)) (q (w 0xbb617685b29253 0x150c359862b1245 0x23ae2a788ea9247 0x18bc495c6b90c19) (w 0x24b643982308c5f 0x1602497c3c907e9 0xa1429e4931883e 0x84c4784285850e)))) (q (q (q (w 0xda432b8664850f 0x63417585b28caf 0xbae0aa81bd0af2 0xbfa176c57905d9) (w 0xa94371457983ea 0xaae15782aa8ccb 0xabe15a81bb0571 0x93215ac86f0465)) (q (w 0x157215cc2fd1102 0xe2423948f184d2 0x24d6443880c9267 0x1f8249bc29905fd) (w 0x24ee3f8893987fe 0x24f6443833f066a 0xfd4238831f068d 0x14cc2bb8377099a))) (q (q (w 0x55417585b30382 0x12342458045062e 0x64c4438935100a 0xd8a175c187127a) (w 0x22dc376493f804e 0x22de4438805013e 0x24a41c2893f002d 0xddc18f847508e2)) (q (w 0x14f41f68417068e 0x96c12e82eb0b4e 0xc5c0aa856104ae 0x24d4402848b008a) (w 0x96e49e88870ab6 0x8ac175c2790ac1 0x156c49a85bd04b6 0xf241f0425b8326))))))) (q (q (q (q (q (q (w 0xa7c09882fe8b4f 0x1a7c37686471283 0x12940cf8611109a 0x20140b987e1009e) (w 0x96c3be82b703ee 0x20142dd8807127a 0x16f43d585b51016 0x96e2ad8935110e)) (q (w 0x84c45b82b504a5 0x202c0b985430532 0x1e542de87ab0b6a 0x221c12d87630306) (w 0x1df215ac55b126a 0x155405e82b510be 0x96c3b181830f2a 0x1fc449c8335110e))) (q (q (w 0x217c3b142b5910e 0x74215bc88704b6 0x15940358583096e 0xbb42d983770382) (w 0x7ec22d86d30d56 0xbec17f870d0576 0x1bb41578131106a 0x15840d381a3109a)) (q (w 0x1ab434f86450d5e 0x22dc11986250c4e 0x1df42a182990426 0x11418b8155056e) (w 0x16ec403848d0916 0x1eac2da880b100a 0x60c3ca81810b7a 0xce419f825b0ec6)))) (q (q (q (w 0x221c2ad8935056a 0x2fc078811e80d7 0xb342cf40f185d2 0x13c0cf411f8896) (w 0x134c2cd4183894a 0x38407185fe834f 0x96e11c850683a3 0xbd215ac69f0d79)) (q (w 0x124a15bc1b90376 0xf441fb42ed88da 0x1f52245c0c305eb 0x11413146118186) (w 0xe7427946258086 0x141444584808c4f 0x1abe23684908d57 0x19dc282869f0d0d))) (q (q (w 0x14a424046878906 0xad615a8676909b 0x3e233cc68b0cf1 0x24ac339468b821a) (w 0x1a7644d869c8ce7 0x222e2cd83e9090d 0x124a44dc2e304bd 0x14e412048b7807a)) (q (w 0xbcc001453988e6 0x1c6038811c85e7 0x2292495c06f010d 0xcf41b042f185e2) (w 0xaec26885b2914b 0x1936327864c926b 0x1faa1d3c073074d 0x10412f493d87fe))))) (q (q (q (q (w 0x19de34f867684bf 0x1a7e260831f08e1 0x181a4a1c46d091d 0x159c08f46078c9e) (w 0x1fb414f86e8823f 0x173e1d285ce928b 0x15f2114c1570451 0x12c427a44b5896a)) (q (w 0x13b625884ec89eb 0x13c21a5c3170695 0x12c427744f18962 0xd2618b834889df) (w 0x6321a3c317068d 0x5540c8418d82aa 0x63e0aa818e8323 0x133a279c4b109e5))) (q (q (w 0x54c0b844cf895e 0x12c6258862682e3 0xcc225ec4a70979 0x12a426e4331861e) (w 0x5860a5816089bb 0x21ea0b1c14b02c5 0x152c423457d818e 0x21ee2a7887c8c4f)) (q (w 0x47a43ec26f0ac1 0x153c469411f8a9a 0x2226109888891a7 0x1732445c5511115) (w 0x175400145cd8296 0x175630b81b68007 0x6da30bc619036d 0x19541b441b78c3a)))) (q (q (q (w 0x187632c83688c33 0x14ba1b4c65b06d1 0x1a5429746558d22 0x14be349852e8cb3) (w 0x1952301c6b90c05 0x19bc2f946558d5a 0x181633786048be7 0x1752300c64f0c01)) (q (w 0x1a9430c45d58d4a 0x185e35386168c33 0x178a0dbc681036d 0x199c2f345e38cce) (w 0x17ae33385ea8bcf 0x19422fcc6670bf1 0x199c32f464f8cce 0x196e33386628ca3))) (q (q (w 0x1872001c6670005 0x19042f4461d8cce 0xdc61b880168bd3 0x5a18cc319002d) (w 0x1ca400b4315862a 0x197e3e680168c83 0x5a186c30d002d 0xc6c00b4317862e)) (q (w 0xdb61b680168637 0x5a1bac375002d 0x1ef400b46638eba 0x19be3d280168ccf) (w 0x5a340c7d9002d 0x1f4400b46918fba 0x1a563e080168d27 0x5a352c78f002d)))))) (q (q (q (q (q (w 0x1f1400b46a78f92 0x1ae63bb80168d5b 0x5a366c6cd002d 0x541bb40178dce) (w 0x1b9e3968376802b 0xdda005c00b06ed 0x1d0c37340118022 0x19060a4864086ef)) (q (w 0xc3232fc7410cbd 0x56418d430d8e56 0x198e38d86628637 0x19ba333c7310ccd) (w 0x1d3c340466f8e4e 0x1a463a986908d03 0x1a52349c7470d25 0x1c8c35246958e6a))) (q (q (w 0x1a9e39e86a68d4b 0x1ae2356c7390d59 0x1b1c36646b98e3e 0x5e36d80168d8f) (w 0x1bd2366c5271111 0x18b236dc2970532 0x57c373c217042a 0x1f52394c22f0466)) (q (w 0x207c0058011002a 0x156444982328e57 0x134c3bf472d8426 0xb143d0473d8f06) (w 0xa7c36f4741859a 0xb143c847438532 0x2c41fb474f8e12 0x5dc0bd862c8ebb)))) (q (q (q (w 0x81c10081c08c5b 0x1dde05a85d08403 0xda22b6c43d0ad9 0xfda3c7c3ab075a) (w 0x7dc17f47a58a66 0x5340a5819a8f7b 0x114c1e7842e8f83 0x30404c442f8ae6)) (q (w 0x3a4110809987a2 0x86c12840a38146 0x99c48140e9816a 0x1f16228872a8437) (w 0x1f2616a84470b45 0x1f3605380ad0619 0xf7a3e8c33706b5 0x1f7621a87d98156))) (q (q (w 0x21da40fc3331079 0x2b41ef48898862 0x1164229872a9127 0x4400a866e9207) (w 0x2c41fa49478016 0x2c00886909293 0x164044494b904a 0x14c495408980ce)) (q (w 0x99e13382609257 0x94a3bbc0bb0eed 0xf240a6814f1292 0x253605c82509293) (w 0x212a43cc0c710f1 0x19c4334863910a6 0xaa631d82a89097 0x228231dc4ad0b01))))) (q (q (q (q (w 0x15ac2c2494f818e 0x1f52149c29312a3 0x1842495c0891256 0x75c2d146118196) (w 0x3241fb41d783a6 0x255619c83f292a7 0x18ea4abc5b711a1 0x7142c4463b894e)) (q (w 0x25661478950838b 0x256e381845b0f71 0x2576418845b0e29 0x1924afc04f0339) (w 0x12a42cd437d86fa 0x7540884961895a 0xce424741d383a6 0x258e16082fa83ab))) (q (q (w 0xc52133c21d04cd 0xafc17d4965805e 0x840ce4967851e 0x7160e381c492d3) (w 0x25920e3c3c910e9 0x324132496582a6 0x25b621d83f892d7 0x25b23d8c7b1128d)) (q (w 0xe1c21c4947865e 0xeec042496d87c2 0x5418b496f80e6 0x258e147896292e3) (w 0x25ce27181870921 0x5400580110d29 0x50c49547f78fee 0xb6e31f82da9257)))) (q (q (q (w 0x232617e88c9033d 0xfd24bac5310b65 0x32c1fb46118c22 0xc741ad49778676) (w 0x25ee32682fa92f3 0x16862d185250b41 0x1c4a2d1c2fd10fe 0xad42d0497d8192)) (q (w 0x944295887a92ff 0x6724c0c83f10a6 0xf244aa498382f2 0x2c419783f8930b) (w 0x262619c8360930f 0x24444c5c6331081 0x231e46388ee9223 0xa7c47b498d858e))) (q (q (w 0x10f430e48f78846 0x544a5461d8886 0x153c2ce4825904a 0x20fc42988c29297) (w 0x116c38448c38a9e 0x16ec2ad498f8fde 0x264e42988389323 0x18dc4cac5f301b9)) (q (w 0x26661ca83c4932f 0x25c24cdc5f101b9 0x1a4a4b8c3330676 0x267640d80150022) (w 0x267e321883f04a1 0xc5a4c0c54f1301 0x153c42549a1814e 0x268e1e488569097)))))))) (q (q (q (q (q (q (q (w 0xc861df832106c5 0xa7425d890905fd 0xccc22c83f29213 0x269e1dc8360934b) (w 0xc5c0ab88ed06ed 0xb1c4c049a98636 0x123c0f0818c9303 0x16419049ab8926)) (q (w 0x26b61e183608643 0x26be1b0802906b1 0xf8215cc1790571 0x5e446449b1814e) (w 0x26d60f284f09367 0xc624dbc4130969 0xea423449b987a2 0x26f62b3859a9377))) (q (q (w 0x1316262843110a1 0x111c428c2cd0b45 0x1c2e05c870a937f 0x1faa4e0c39909e5) (w 0x9424e1c4050806 0xcc24e2c0b9058a 0x5f41274037806e 0x94a4e3c5530586)) (q (w 0x186c001877702fe 0x8c04249c98c3e 0x11441f94023810e 0x2e4162824c810b) (w 0x27262a989c89397 0x1664247806b0921 0x273614c858280d7 0x158a4e7c39d0691)))) (q (q (q (w 0x159c42c49d18b8e 0x78c03b485989a6 0x11e203bc119022e 0xec45b41e3896e) (w 0x274e260851a916f 0x11a24eac5bd0abd 0x170c2af4845908a 0x27661da850893af)) (q (w 0xfdc1fa839b0691 0x16824eec3d113b7 0xb3422389df89a6 0x278e28f859e93c3) (w 0x2796261816d08e5 0x14ec2cb846f07c5 0x12424f3c2430a6a 0x11ca4f4c48f110e))) (q (q (w 0x11b423849eb88da 0x27be1e483f693db 0x198a4f8c32307c9 0x20da4f9c0ad014e) (w 0x1bf212fc21d04be 0x11b44f4483788b6 0x69e2a581a693eb 0x134c0d382390a05)) (q (w 0x27de1e483dc8473 0x93a4fcc0cb13dd 0x14f2127c14d029e 0xb41ef49fb88da) (w 0xb1417e49fd87ba 0x28061fd87c293ff 0x1aa417c88ff0b39 0x19542f086450d76))))) (q (q (q (q (w 0xc4c18882130532 0x27d247fc2c70ace 0x28162d08a0389a2 0x281e054832507c9) (w 0x123a504c4050f85 0x178447a4a0b866a 0xc4c18882130532 0x23d61e488aa8bc3)) (q (w 0x283600a800b0619 0xd7a507c1cd02e1 0x2a41864a118672 0x284e23688ca861b) (w 0x158a50ac32308f1 0x100c3dd4a1784ee 0xfd41cd83f69433 0x2876109894c9437))) (q (q (w 0xf8250fc4351129 0xf7a1c3c3df070e 0xcfc41e496d92da 0x288e22b83f49443) (w 0x1202512c99f05f5 0x159c43d4a2789a2 0x189c15a84809453 0x28ae189830f09a6)) (q (w 0x158a516c2d51439 0x10c1fa4a2f84e6 0xd041fc4a3187e6 0xf245184a33818e) (w 0x28ae24e8a2a946b 0x4251bc34505d9 0xfdc1fc8397079e 0xec0208361113a)))) (q (q (q (w 0x28ee02083f69473 0x23fa51ec4cd02e1 0x26d42d748ff8a86 0x18e447049b58b5a) (w 0x28ac244852b0cf6 0x5e4189830f09a6 0xc8c2384a2b858e 0x84c2a18232947f)) (q (w 0x290e04d82329483 0x2222522c2970465 0xedc1b14a478792 0x106c20a83de9493) (w 0x106e2998a30882b 0xbea525c09b1155 0x84c1194a4d8262 0x294609382fa949f))) (q (q (w 0xf244934a53858a 0x295e1e683de94ab 0x28363e580111419 0x11d252cc3cd1155) (w 0xc8c1ac4a5b88da 0x17862b385e094bb 0x23f247fc54f11fd 0xb1c12848fd853a)) (q (w 0xf3c5184a5f8426 0x298e20187c294c3 0x8c2532c1f70a0d 0xe2c1f24a678532) (w 0x22ac052830c94d3 0xf244208705129e 0x22bc32a86e50d76 0x153c2b382130a86)))))) (q (q (q (q (q (w 0x16f413987db0eea 0x1f0c3c683130622 0xc3650087bf0ab6 0x28c41c584511419) (w 0xf7411f87cd08f2 0xf24191881f1156 0xbb451c89aa8cab 0x1f2c13a846d0dcb)) (q (w 0x1b923e5c7bf0672 0x28aa372c46d0672 0x28643e148418a9e 0x18e43618a049457) (w 0x2614058843b04a2 0x84c3e18a2b10ea 0x153c50087bf0792 0x1e8c2da87db058e))) (q (q (w 0x28163c6855b0b86 0x11e419981ad06bd 0xf74215858f141a 0x100c3dd8a470646) (w 0x1f1c420875b0ac2 0x16d43d187db140a 0x1e342ad87c30b86 0x281650087bf0792)) (q (w 0xbfc27d84ff0901 0x191435a8589027e 0x188c44f85df114e 0xf7404d841f0466) (w 0xc4c18783231156 0x1efc1e482130f86 0x1e342a985431402 0x286450287d70532)))) (q (q (q (w 0xc343dd44fb8f86 0x120424d8561061b 0x159c269852f0cf2 0x13ec3d185bd0fb6) (w 0xc4c188830f0aa6 0x150c3c682130ab6 0xc32187ca050fae 0xc363eb856114c6)) (q (w 0x27d42d489851431 0xc3c3e3830d0b92 0x156c27b87c3140a 0x1f6a186ca010f7e) (w 0x1e8c3e386551082 0x9d413987cb0eb6 0x1dd453187bb0ac2 0x1e3450087bf061a))) (q (q (w 0x22ac4a787cc861b 0x5e448887050792 0x1f6c3ad87c70fae 0x264413a87cb0b82) (w 0x1f0c3c685610ab6 0xc3e1f3830d0f9e 0x1e8c3ed854f0bc1 0x225227dc5c70b76)) (q (w 0x196420f85df1486 0x159c14c854309f6 0x1f6c3d187d70a9e 0x156c4c885c70b82) (w 0xc4418787750426 0xc343e7878d0626 0xc3450087be861b 0x1f4a186c7c31432))))) (q (q (q (q (w 0xf72186c30d1412 0xedc52e430f886a 0xd241f943118666 0x13ee1e783f48627) (w 0x11c227fc53708e1 0x14be29b8475141e 0x157a2f0c09b11e5 0xdbc230455f8b6a)) (q (w 0x196614c82fa8cab 0x26e2382c05906b5 0x1e361fc83f5068a 0x9060b4821f0481) (w 0xd2a0fec1fd0405 0xd641b1839d007a 0xb3c16985fe8407 0x1f2e01781708f8f))) (q (q (w 0x9121d3c3b9074d 0x91610e82690156 0x1f36291851d04a1 0x164c0e7827d0381) (w 0x2c4ce427d8b2a 0x10cc21687cf9036 0x1b9e37382329037 0x22d2042c3cf0109)) (q (w 0x1612420c567054a 0x8140d848b58546 0x13c202bc05702ca 0x1f020b2c1e7074a) (w 0x299a0f3c8e10c5e 0x21cc102c14b029e 0xe9638e85430532 0x8120f3c1f703cd)))) (q (q (q (w 0x19fc26e42058a86 0x19fe046864089bb 0x120a439c2690ac1 0x40404146738ce6) (w 0x134c2414101810e 0x52c0a6895e91e7 0x26761e1836292bf 0x1cda357c1870d5d)) (q (w 0x21cc4dcc749080a 0x28160fb87c09403 0x282631a86790905 0x2c00880150c81) (w 0x7f40c081ae941b 0x9c40b482410382 0x128c24c87190e76 0x52425f84cb0e8a))) (q (q (w 0x94a0a4c2b10e7e 0xfec39b41af817a 0x906201872e83fb 0x26e2507c5371195) (w 0x5a429c4a198ab6 0x75623681d48a73 0x93e17e8881049d 0x1c6413881490a71)) (q (w 0x170c3a287490946 0x52650c82b10b8a 0x9d4138c4050e91 0xac42b089b88563) (w 0x4fc12742b18e6e 0x1d443a282c703ee 0x10143a485b50b82 0x52439282b10e32))))))) (q (q (q (q (q (q (w 0x286439b8a010e42 0x1d440f387448293 0x170c2da85c10e4a 0x1c84138814f029a) (w 0x52450c87371402 0x79e4bf84828293 0x5260a482b10e31 0x153c3a485b50ea1)) (q (w 0x1c8450c81490a92 0x236428341499402 0x1cbc25283b10306 0x5344fa86e509a2) (w 0x1cec2aa87330e7e 0x1d140fb87370aa6 0x1c9442f87190b76 0x1c842a787510b7a))) (q (q (w 0x261a158c55b1402 0x1be4129848508b6 0x1834162883f114e 0x7dc2e487c1049e) (w 0x5440a7814d09ee 0x5243928a010e42 0xcbc4d6872e849f 0x6742428047009e)) (q (w 0x7d430986790d8a 0x1d4447088830c6a 0x156c12787450b76 0x5440a5814f029a) (w 0x1c9439b813f0562 0x1c8413a871904e6 0x224320424f9402 0x21e40a183c30146)))) (q (q (q (w 0xa7c21d86c50db2 0x1be446981e903ea 0x24441638883118a 0x1cbc4c887510ace) (w 0x93c24e84a10e8a 0x2804390814f029a 0x5243a682750e32 0x9cc3928737027e)) (q (w 0x93e319859c8113 0x22439d86e50481 0x280439f82750e6e 0x14e629983f48113) (w 0x28322e2c8a70905 0x1b1639f845308b2 0x6ba044c0890ac1 0x23ca0d7c14f029a))) (q (q (w 0x15820a8c151029a 0x2814392874984e6 0x217c38c86c30c2a 0x159c220859a8c2b) (w 0x23662de8a2e91a7 0x2814306883f035d 0x6be3a888d90e4a 0xac4500872111a6)) (q (w 0x1cdc30a885f0e32 0x5243a680890e66 0x1c8426981ae8c2b 0x217c38c82b11402) (w 0x6be30a80890e66 0x13440d789f50e75 0x29a20d7c7370c2a 0x11b446588d5047e))))) (q (q (q (q (w 0x1274191873b13da 0x1cfc2b082750e32 0xac60d784f70292 0x6bc252885f0e31) (w 0x6bc158872e835f 0x159c22088ea835f 0x53c0a689910ea2 0x2243998a010e42)) (q (w 0x1d3439b81af0e8a 0x9cc4e840898292 0x6bc3a280890e4a 0x5263ae82528113) (w 0xd1a044c0891371 0xac624881af873a 0x110604482050e39 0x1cfc219842d1419))) (q (q (w 0x1d7619183e28c2b 0x110246cc5bd0ab5 0xe141b148e1913e 0x5460a8873a91d7) (w 0x275a479c4df00d5 0xb3417d497f84da 0x1576136855c930f 0x16121d2c0890749)) (q (w 0x12844af49ad8d6a 0x25dc1a2872f0e76 0x27f4052864113f2 0x1b64477841f112a) (w 0x183c44787210d6a 0x23842b384670bbe 0x1d442a18299040a 0x17042dd874d0e6e)))) (q (q (q (w 0xf240a5814f029a 0x22438e81fd0e66 0x4fc1d242058ab6 0x1cdc3a882c70e9a) (w 0x156c4c887210b82 0x816102871910fa 0x1c941d2c5c70ab5 0x26941204205840a)) (q (w 0x26c36c83df0c2a 0x159c11a86f9115e 0x1cdc3a88543050e 0x156c2e185bd0e9a) (w 0x53c0a6826d0e42 0x7f439983c90296 0x1cda120c0890e3a 0x1b1449742878806))) (q (q (w 0xbf416686f90192 0x1cdc397813f148e 0x156c2da82870ea2 0x1ccc3e086130c92) (w 0x64c044827903fa 0x1d34102874503ee 0xa1e12087250882 0xc8c52a858f13d9)) (q (w 0x12742ad872f0e76 0x11043a68287094a 0x8143a282410e4a 0x9062b081fd0e66) (w 0xce4390854f02a1 0x23641af826d0ea2 0x1cbc39283230ac2 0x6744af81f7008e)))))) (q (q (q (q (q (w 0x1d140a5814d0f82 0x229c0fe8733040a 0x90431486130c46 0x1b9412e82ec82a3) (w 0x1cbc39d81c70672 0x544252849d0ac2 0x7f4399873f0326 0xd7a0a8c2050e8a)) (q (w 0x81619c82ed0352 0xfdc01280390cfd 0x9060fe873306be 0x272c4a4845b0df1) (w 0x8bc3a88623107e 0x1b640988297118a 0x154c12083330c2a 0x295404d82050e76))) (q (q (w 0x53c0a688ab0646 0xf24044871d0296 0x9dc392887d0e42 0x1c640fe87330ac2) (w 0x1cdc201872f02a2 0x52e023819c8113 0x2952044c08904e1 0x22439b414d883e)) (q (w 0x53e134825e8113 0x1f220a8c3c91445 0x344ee41fd8a9e 0x9062a18840840b) (w 0x230a12fc5490e59 0x4e447b4271858e 0x110609689be850f 0x118a233c1f31211)))) (q (q (q (w 0x234a22fc45f06e6 0x150412f44638a9a 0x1dac02a87d484bf 0xbd604682f48c2b) (w 0x1ea20f3c54b03cd 0x237c241464187f6 0x1b1605689a08cff 0x70c0b146d987be)) (q (w 0x1be62d2853c8387 0x161238cc5b511a1 0x267c17c471d853a 0x1c86163854f0426) (w 0xfe203ec07d08d1 0x1562392c039007a 0x96c2d045fb8bf6 0x1c16192870484b7))) (q (q (w 0x742396c5c10ab5 0x22439441d18112 0x18b6044862c8e53 0x1742179c08905e5) (w 0x22400145d18112 0x187e044861e8007 0x186a310c0890c41 0x2242ea461b8112)) (q (w 0x185e04486168bab 0x17fa0dbc089036d 0x2243bb45ff8112 0x1cce04489c88e5f) (w 0x1b9a39bc0890f8d 0x1cb43b540898112 0x294239dc5450dcf 0x234331473f859a))))) (q (q (q (q (w 0x22540e389fd12ee 0x100c20f875f0792 0x111c2d084fd08d2 0x1cec3b487630e8b) (w 0x153c3b087650eae 0x49c166854d0a96 0x1d361fd87608e77 0xb344f087650e8a)) (q (w 0x1d8a3a2c763024e 0x1d143ab4751880a 0xa643b6873b143a 0x49c32282fd0e7e) (w 0xb34318866b0d76 0x1dde05286628e8b 0x167c2b284350b29 0x1dac2e08763088e))) (q (q (w 0x1cec3a287690ea2 0xa6414b876d0dba 0x1aec39f82fd0516 0x49c16686450cd6) (w 0x100c525875e8e77 0x1d161fd87610792 0x294331897705d5 0x1b7421a889913fa)) (q (w 0xbdc14c82970eda 0xf24201875f0456 0xfec3b084050ed6 0x1f1e29389148f83) (w 0x1f1c119851d13c5 0x1f0439f864310a6 0x227c22382cd0e8a 0x4b447c473b8e76)))) (q (q (q (w 0x111c2cf851f0f8e 0xf243fd4745859a 0x20b437983fb1132 0x111c41c809f080a) (w 0x1f063a2809b059a 0xe6c3e4c40f08c1 0xc8c3ef484187ee 0x1b82447c89507ca)) (q (w 0x10d444748c390fa 0x21f43cf488f9186 0x6dc0ae873b111e 0x44407281db0bee) (w 0x100c0698a1d021e 0xb3404e809f07f6 0x26c254812d088e 0xbec3218603107e))) (q (q (w 0x15b441c85a1025a 0xb34223859f0ade 0x4b449687c10e8a 0x111c2cf851f0f8e) (w 0x7544e1456d859a 0x1f8a2b7c7fb1026 0x167e3f9840311ea 0x71c19c825d0929)) (q (w 0x27d42cf45f78ac2 0x15142b788f90136 0x15b428e854d0a96 0xb342d087c709a2) (w 0x1b0a2b6c12d088e 0x4b4166856d12f6 0x7340e585188adb 0x584001860a8adf))))))))) (q (q (q (q (q (q (q (q (w 0x2c00886ac8007 0x120a0b0c805002a 0x18e445382530a5a 0xb4c12788e48b3f) (w 0xfd2301c17d09b6 0xd6a305c3d10186 0x27f4012873b8706 0x241a3a2c31d070e)) (q (w 0x8400147c182aa 0x124a001c2310466 0xd6a447c185068a 0x2f412848c3804a) (w 0x28fa462c2130aaa 0x123a257c4b3095e 0x2392259c491008a 0x2e412648d382f2))) (q (q (w 0x159c42348df82f2 0x23862028160908f 0xc4e51a83c90625 0x67a47bc4bb0bfd) (w 0x27a40b0490782f2 0x11cc3e584709213 0xb404783168f97 0x245619d86c4805b)) (q (w 0xbce19882f30ca5 0x190c48380db05f9 0x93431a883f0c26 0x11451d433182f2) (w 0x241e02283488ca7 0x23124a4c4d70bfd 0x159c2c148a99152 0x12bc20187e6918b)))) (q (q (q (w 0x22c00144af900a 0x84c469823304a2 0xa6447388fd02fe 0x177c31c85670a86) (w 0x211c35d88430d86 0xb1c4d94003858e 0xe2a580028117 0x1cca01fc03f0691)) (q (w 0x1cbc30d4733813a 0x20162b381a68fcf 0x14fc2a285fb1071 0x257e2fd880491fb) (w 0x140a32cc13f0cb1 0x210c25c858106f6 0xdee35086890d36 0xb0616582c10c3d))) (q (q (w 0x2492165c84d0c4d 0x5cc24346a18152 0x267e294848292f7 0xb624d0c4d3034e) (w 0x62c35642d98c7a 0x26e60c584928c7b 0x173200ec01d12d1 0x250a2e6c21302ba)) (q (w 0x7ac30d496989be 0x18b424149bf83e2 0x16e62dc87aa9393 0xa860ae82a1045d) (w 0x121a4e8c2e30b5d 0x132c0b849dd82f2 0x278e0fb85088997 0xb7a0e0c4af0381))))) (q (q (q (q (w 0x12bc46d42df895e 0x235625788d491b7 0xbc2155c4af0555 0x12bc00542f1895e) (w 0x80625782008017 0x52008c4af0021 0x12bc4b84015895e 0x9f6257827c92e3)) (q (w 0x1f02372c4af0dc9 0x2c35c44af895e 0x2806161861e8f83 0x1a92154c5d50551) (w 0x201a502c00b002a 0x443e04a0d8b7e 0x130c23947c1802a 0x543314a1982ce))) (q (q (w 0xa642c44a238016 0x28be29582309457 0x28e614682950c3d 0x161251dc29f0db9) (w 0xba40e04a2f945e 0x4400b42e985de 0x288a177c00b002a 0x445024a238022)) (q (w 0xb7616e81c0940b 0xb72283c4d70a0d 0x31435642dd85c2 0x174c0e040bf817e) (w 0xac424945d385d2 0x28fe25884908563 0x1dfa521c1650235 0x166e0d3859b1406)))) (q (q (q (w 0x1242487c167121d 0x134c4264a0389c6 0x11cc1c484ce9497 0x1674268849094a3) (w 0x1eac35682c7030a 0x18c41284a63901a 0x29a6295859c94cf 0x29ae3d685bd102d)) (q (w 0x11e247bc4b911ed 0x702536c4c1063e 0x12bc501421f843e 0xe541a544af8382) (w 0x16ca501c35f06c6 0x11e208ec11d02ca 0x23520b2c16b064e 0x189418b4a6f8a6e))) (q (q (w 0x146e1de851a8c4b 0x5060a081fb05f9 0x277a500c2bd1401 0x1740d94a71859a) (w 0x17360af85cc94e7 0x1ca20d7c1af1355 0x9b43b847298542 0x9cc4eb4a7584e6)) (q (w 0x16562b9859494ef 0x132e23884cb08e9 0x29e6193816f08e9 0x296a020c0410925) (w 0x268253dc32702d6 0x124a53ec8a710a6 0x28241294a3f947e 0x199a291c5230a42)))))) (q (q (q (q (q (w 0x282600a800b0022 0x682471c31f11c5 0x138441241a191ae 0x138450544df89be) (w 0x1f1e43f87c69417 0x5c253fc1310dd9 0x10dc2c94a81800a 0x18cc4ef45938992)) (q (w 0x7b451c4a8391a6 0x2a1e27486ae950b 0xe324a4c4d51291 0xc7c21b83bf00d2) (w 0x574118438d8992 0x1f1e3e388f8886f 0x297a474c53f11d1 0x15045274a5f8a9e))) (q (q (w 0x22d62a188b4949f 0x234a423c54b108d 0x154c4ee48d38aa6 0x27362a189cc93bb) (w 0x180a515c5431455 0x129c47b46038a9e 0x29f62a58a7c91ef 0x2522291c5530a45)) (q (w 0x152c4d049498952 0x2a0e2a78a829343 0x2ac124843513cd 0x19e44ee42498566) (w 0x1b0c29689048567 0x79e26989df03ce 0x129625284a11021 0x992159c3e90565)))) (q (q (q (w 0x1c42e943e98a6a 0x12740cd407185d2 0x174e0af82348a6b 0xbea0d0c15b0341) (w 0x134434347c78f8e 0x139c0354905896e 0x13642d149e788da 0x1d8c24f880089b3)) (q (w 0x54005831a9513 0x136430f4a8b8022 0x2a1414682950582 0x163c01589f089b3) (w 0x232c2ad84710996 0x1f8423684cb8646 0x2022546c3fb07fe 0x2a365468a8f87f6))) (q (q (w 0x2a4621584311445 0x2a4e05283cd1131 0xcb448e802b07c9 0xbec54282fc952b) (w 0x2a40844a858582 0x1004546406780ce 0xb6e0db82da8213 0x2a3621584310e55)) (q (w 0x4241fd887d1011 0x2a5e1fd87948213 0x9dc4eb41098212 0xb060f982c09533) (w 0x2a6e236816b1239 0xb0617d82c105fd 0x2a1416081b51471 0x4262008108836b))))) (q (q (q (q (w 0x1ae2160c2cd0f8d 0x2940834a85814a 0x7fc2368a3e820f 0x6140d8820f0362) (w 0x56c03381070d5a 0x10d411982350516 0xb1409388a8841f 0xfec2008808953b)) (q (w 0x11b453d8a62953f 0x1741078a930a3e 0x4ec09886d30dda 0x218434782130242) (w 0x298a550c57f0ab6 0x83c033851f08da 0x1b4c21a8a930286 0xa5c02381fb0dda))) (q (q (w 0x22a406e82fd0516 0x201c10985551542 0x18c444f82c70e5a 0x20fc32186370be6) (w 0x203452f86390d86 0x15fc2ad88610d1e 0x17ac0364067817a 0x75c019839300f6)) (q (w 0x37417e81b50b42 0x1c34093844b0222 0x181432186c300ce 0x18dc41f86390be6) (w 0x20344018a5f058e 0x156c3f0880710c2 0x15fc54f872d0d1e 0xfec08480bd0aaa)))) (q (q (q (w 0x2a64404403387fe 0xce20083fb0066 0xcc033c3fb0ef9 0x9e42b08a8e8067) (w 0xcc20081090496 0x1ee2e1855a8067 0x24f2019c033153e 0x5418a41098802)) (q (w 0xcb419483770022 0x75e2008784836b 0x1bcc21a89f10211 0x75c04f809b0802) (w 0xddc18b41d78066 0xc9418e83cd0796 0xd8c1ef8335067a 0x55418c420f86c2))) (q (q (w 0x14dc1e68493116e 0xf7c1f2802906aa 0x18f4249420f841e 0xf9429b8353064a) (w 0x10d45498899041e 0xfec3ca86ed0fc2 0xcc04f809b07fe 0x124c0c286ac8aab)) (q (w 0x14dc13c832506a6 0x22642e183e5041e 0x156c3f084351526 0xffc1fd85610dda) (w 0x26c04f85550496 0xce03381d70066 0x238a0ebc4310f81 0x10ac0eb420f8a6e))))))) (q (q (q (q (q (q (w 0xb4c0ba88e483af 0x7dc0fd86c882eb 0x18160fc86d28aab 0x42037c06f0101) (w 0x22aa040c3810732 0xe0625f832309fe 0x10ac31ec3cb07b9 0x22661e5853c8d93)) (q (w 0x4418c80af07c5 0x6d41bb80150016 0xedc1b043e38992 0x10ac2188160927b) (w 0x293e04f8a4e94c7 0xc6254cc08d015d 0x12743f14a9f86ee 0x582252c4a50fd2))) (q (q (w 0x2fc1324aa1863a 0x2fe15d82c70f2a 0x280253ec17914f9 0x280617f82fb03e6) (w 0xa6e14d81ef05fd 0x2222551c32306b9 0x564465420f841e 0x2f452f4aa582a6)) (q (w 0x2aa619186c8954f 0xd62486c3cb1219 0x992555c363007a 0xef40054aad818a) (w 0x6b41b14aaf876e 0x2ace1dc835a9563 0x91a556c18b1559 0xb1c3ab4ab588de)))) (q (q (q (w 0x248440c4ab78ede 0x129c2da85bb1042 0xf2445e4921895a 0x2ae613689d4917b) (w 0x21cc3c089210ab5 0x21f43d78767027e 0x1e64202881d1572 0x1a742ac48239046)) (q (w 0x208e41188028d3b 0xe5455dc3c907e5 0x2afe2708942957b 0xf24560c1b507b9) (w 0x30c065865e9587 0x2b1e20187e4958b 0x200c43984051039 0x2b2e20288029593))) (q (q (w 0x1ebc566c26d0ac1 0x12743554acf827e 0x1644ce46ab83ee 0x208447d81f50daa) (w 0x1aac2ad88190b82 0x9b43b387af064e 0x12b4253856104de 0xcbc56784ab0952)) (q (w 0x1aae19c880f0a96 0x1d9c3d781970b45 0x994137826d0576 0x1224240817304c6) (w 0x10ec4b086bd0cee 0x2b1432f82250c16 0xcec407854b0d56 0x12ac254832f0672))))) (q (q (q (q (w 0x24c44fe4197959e 0x10ec4b086bb1086 0x129c4bb83f30cbe 0x150c0cb848b095a) (w 0xe5c46144898792 0xc94364800b07c2 0x25dc1f9865f148e 0x122c24488210792)) (q (w 0x1f244fe4197832e 0x17dc0648ac50742 0x203c1e48985038e 0x207456381970a96) (w 0x200c56487811596 0x1e643fa88230b32 0xdd4305834a832f 0xf40128373081e))) (q (q (w 0xf741ac83630872 0x56429b85111156 0x284c4658a6d08f2 0x130421c44898646) (w 0xf9429b83cb08e2 0x15ba254c3231156 0x6e41b583bd09ea 0xf0c0a380768957)) (q (w 0xdcc20784f50ade 0x99415b84ab0872 0x6e426189ed031e 0x894046808f07ba) (w 0x2bc2978171001a 0x158413c84890056 0x1de25483230b76 0x104c49789fb0695)))) (q (q (q (w 0xf7421c8373081e 0xc5c1e6808d0122 0xd641b1805b007a 0x12a419185110982) (w 0x103c1fa408f954a 0xe541de80150696 0x34046835f06c6 0x15841ee80af035a)) (q (w 0x11c423c853702d2 0xc8c047816513da 0x8fc03b408f8952 0xc8c2e384790ac2) (w 0x11a203bc08f0952 0x11a2047c6210f1e 0x12dc4e64169888a 0x25242e28622856f))) (q (q (w 0x205c1188179093a 0x84c23c89ed02b6 0x122629b83dc888b 0x120c0ad846b08e5) (w 0x12a630986790336 0xd221bfc37f00c9 0x12b61fa83f708b2 0x124424780450319)) (q (w 0x17162a78a2c89eb 0x14f22fbc25d0921 0x1e820abc15702b2 0x197e3dc87171066) (w 0x1f7a355c04504c9 0x13243fb46d5880e 0x1e6600280cc8993 0x161e2c3851f0b11)))))) (q (q (q (q (q (w 0xc522c4c42d1219 0x293a407c0cb0186 0x22043e64823854a 0x20ce16388c705f6) (w 0xe1a151c2a3086d 0xc641f944378a76 0x19f425e48c3862e 0xa5c2b644bd8c42)) (q (w 0x15b614c856c8cfb 0x23ee2b5856911ed 0x157217cc29905f1 0x4ec2bc455d8b8e) (w 0x14ac15b84788af3 0xa64117823302b6 0x5540ac8492856f 0x1cd639a8339121b))) (q (q (w 0x24c622b84510f81 0x25862b883c902ad 0x159c2a285fb0b39 0x3c158499d8a7e) (w 0x113a158c15902aa 0x54c239444f8cae 0xccc4d4465782b2 0x26a600780090026)) (q (w 0x28b6229845906ed 0xd22527c8ad0481 0xe2c23b4ac5872a 0x104c25a881f06ee) (w 0x1a541e4815707ba 0x3c004801307f6 0x6fe0df815902a6 0x1cc223bc4050fa9)))) (q (q (q (w 0x1cc41918403037e 0x134c22041bf8806 0x198c35381f7158f 0x25fc43e848f0cde) (w 0xddc37d80cd0742 0xfdc1f98573145a 0x25844d481570ea6 0xfec34a8a470792)) (q (w 0x56400780090026 0x11dc0df84030e62 0x55e00780090026 0xde24180370901) (w 0x1ce20acc2d51505 0x4ec17f415782ae 0x125c35341bf83f6 0x134c4ce437782e6))) (q (q (w 0x4fc0b044978932 0x55c1b6837106ea 0x258602e835e8df7 0x267610982991449) (w 0x23524d4c45b1185 0xdb418a831b09ee 0x332516c57f02ae 0x116c2af853d04b2)) (q (w 0x10141f983f70e56 0x58451686810ae2 0xdc418b83750636 0x157e0ab831906da) (w 0xdc41ba84611185 0xc5c4a9855f02ae 0xdda516c1570632 0x168c13889df09a2))))) (q (q (q (q (w 0x214c0ab83170636 0x9c616382fd0c86 0x9c41bbc43b1185 0x1a4437d815703ee) (w 0x2a0e51686a50abe 0x5821bbc15706ed 0x25845044ac98806 0x9c40fd86c71592)) (q (w 0x1a94541866306ee 0xc5c18a8375145a 0x1bec0ab836d06e2 0x2382138c55f0d22) (w 0x55c1b6837106ea 0x1b1e20387d486ef 0x124c24781e109e5 0xc5c18d84f70df7))) (q (q (w 0x23862cc815706e2 0x1ec41bb87490e55 0xdd41b6837104e2 0x127453e496182ae) (w 0x285c2e188d49413 0x1ec418a831b09ee 0xdc41bb872b04e2 0x9c60ab836d06ea)) (q (w 0x18e433c86c31341 0x84c0a443778c6a 0x230c21d83768293 0x198c24e81790292) (w 0xc6418b86a504e2 0x1ae447086a70a96 0x11820a4c15712c2 0xc6418b88c312a6)))) (q (q (q (w 0x16640ab837506e2 0x157c34841498292 0x1741e341498292 0x582138c35906be) (w 0xdd40a487f707f6 0x5260ab836d06e2 0x1f522afc31b1355 0x15dc44c43fd87fa)) (q (w 0x226646088d48d4f 0x9c1ae48c186b2 0x11c40e6838502e2 0xa9c2c1435d91aa) (w 0x522310c62111ee 0x1ba3e7c7cf0016 0x210c2c348e180a6 0x219c3de49538c8a))) (q (q (w 0x4c44b0c58710cf 0xfec3ff49a1853e 0x227c4218a2e942f 0x28be19f8abe945b) (w 0x23d453ec4030fdd 0x1e2411f83fb0ffe 0x2a0e406882f0ac2 0xac191852f124d)) (q (w 0x2b343d0492793e2 0x15a419184451597 0x12e425d85250a52 0x161c2c2882b096e) (w 0x1ad42ad85c70526 0x27c152822f0bbe 0xa4e2a1876f0fb6 0xcdc309814b06bd)))))))) (q (q (q (q (q (q (q (w 0x127411a86910c52 0x26c01580a502f2 0x14dc23688ab102e 0x1e84109832311aa) (w 0x15fc3b7815b04da 0x171c41588250a86 0x10b4219855b0ac2 0x107c0ad82930dee)) (q (w 0x52c435855a8297 0x1ef4485414b8f72 0x12dc03b882a8527 0xa4c51587bd0afe) (w 0x227c322876f0ab6 0x56c11785df0d6a 0x27c406813f052e 0x5e448c44458dee))) (q (q (w 0xfec18887fe8fb7 0x28b432287bd1056 0x20c441285430532 0x111421a842d0866) (w 0x1dbc0ad814b027e 0x203453e841f101a 0xc8c297414b905e 0x52c4938a7c888b)) (q (w 0x11c20a5c80d0456 0x1114455490b8982 0x14d60fb8534888b 0x24b248cc45309f5) (w 0xbe2496c5430532 0x84c49642f983ee 0x15823a0c7a10e82 0x2b3e3dc892d84ee)))) (q (q (q (w 0x2b4606080c70d21 0xf24017802b07c1 0x2b465688a1695a7 0xe1c20784591049) (w 0x2b561e48895125e 0x2bc1b189ed0409 0xf7421983830716 0x11642298825036a)) (q (w 0x15844978ad5035a 0x2b441fd87ff0792 0x52c0b5880d0456 0x2032568c82f1506) (w 0x295453e4ad587f6 0x203456a87ff15af 0x21f43a04ad5886a 0x20c449687b9024e))) (q (q (w 0x52c417815b15aa 0x48c32f47418e2e 0x227c322887d0e2e 0x56c17b8297045e) (w 0x1d0437b8acf013e 0x20bc541814b15a2 0x52c202880c8297 0x103c1cd81b48297)) (q (w 0x197e1e4878d07ee 0x1d0624783a107e5 0xe861ce83a107f1 0x26aa4c1c04f1305) (w 0x10b400540418082 0xa941174a838866 0xf344d84acf813e 0xa9c25d85869363))))) (q (q (q (q (w 0xa7c09a82fe854f 0x2b4622981b4826b 0x20bc1b185110ab5 0x1b1454c8405004a) (w 0x10b41fa8a3107e6 0x1d4c1888825081e 0xf7423c83e114da 0xc8c0a588cb0a6e)) (q (w 0x209628883628ea7 0xf7a3a9c753142d 0x1d4c53e4a17885a 0x22ac29b84748ea7) (w 0x29c1ef4ad58646 0x27c47c4ad9879a 0x150c16382130262 0x131c28d4adb853e))) (q (q (w 0x146e2028784898f 0x2b761b583730871 0x1dea56fc05d0d95 0x22244b88ae187f6) (w 0xd5435c86c9079a 0x1dea571c71f007a 0x2b8a572c3390066 0x1d54191836300b6)) (q (w 0x2974572877f093a 0x22241c284fe95c7 0x13dc1ca8353078e 0xe5c4978ae089ff) (w 0x2964444808d04e2 0x16c02a86b9079a 0x12743aa832306be 0xf1a138c4f70efe)))) (q (q (q (w 0x291c4c28ae7872e 0x13fc13880330ef6 0x1de4571807909ee 0xccc00540798806) (w 0xfcc364827192e2 0xd8a27fca470646 0x1d54191807915be 0xcd41ca877f093a)) (q (w 0x1e41dc86ca92e3 0x1f0203cc97114ba 0x1e419186c9041e 0x247203cc4030ef2) (w 0x126c3bf820f88da 0x6e40c8805692e3 0x13dc03c83c7099e 0x26940b2877d000a))) (q (q (w 0x9bc49780cd130a 0xe0c00280070ac2 0x1de4192805b06c6 0xf244fe8ad312e2) (w 0xd7c207827080af 0x16c1b1838300ae 0x2b4c4b88779064a 0x15e1e4871f13fa)) (q (w 0x103c1cb83830f81 0x25c616688c680f3 0x1dc256fc68f0f0d 0x190c24a898104ba) (w 0x111c22082fd09a2 0x1e1a24ac0b1059a 0x3245704ae380f6 0x114c13883f695d3)))))) (q (q (q (q (q (w 0x2bae1e48a47125e 0x1c7c3be8ae915c2 0x2ba613c87790f0e 0x1dec3be8495038d) (w 0x1e243c3803315ca 0x1256093877915be 0x12543bf89e10ef9 0xb3417e864310a6)) (q (w 0x7dc57486ff024e 0x1e243c3872d0f06 0x2b8c3b9875515be 0x27f435c44958ac2) (w 0x253c4d280c103ae 0x75e1e4871f15d6 0xc8c364827106bd 0x190c0a086cb00ba))) (q (q (w 0x1bfc05c84471302 0x1dcc3be82c703ae 0x1cb45238ae30f06 0x2b7c3c487870e3e) (w 0x1de424a887d0ee2 0x75e4c086428283 0x100c0a080670ef5 0x31c06088c28283)) (q (w 0x1405744958f1a 0x18e433b867e93c3 0x2b7e06482788cff 0x233a0a0c1410ef9) (w 0x214c2cd48cf824e 0x1dc22cdc5670cd2 0x166c0a04ae38192 0x1ad42cf86a88b37)))) (q (q (q (w 0x2b9620187788b3f 0xaa2574c8d90f09 0x1ae2154c2cf05a6 0x31c08980c10046) (w 0x2772089c3f707e6 0x19dc52e8aeb865e 0x1cf424e88050d7a 0x1b943bf81410f06)) (q (w 0x9b457487890752 0x1de413b875514ea 0xfec3bd83a50806 0xefc3e046778f0a) (w 0xce418484530226 0xf244d2855b130a 0x12ec15485848227 0x8e429181e70b3e))) (q (q (w 0x1dfc39e8179093a 0x4f437f86cb0226 0x48406a81290266 0x1e0c2cd867708d2) (w 0x1e042018779074a 0x1d540a0856705ee 0x1e2453a854f04ee 0x1e141fd877b15d2)) (q (w 0x79e22c8ad08227 0x8e60bc89110dfe 0x28d411c8a370efd 0x27f405286b90ca6) (w 0x1b7c1e4889507ba 0x8e60a0841f0846 0x10ec24a8ad3041d 0x44c38f84470dfe))))) (q (q (q (q (w 0xfec3bd8a750472 0x2ba43c482770eaa 0x19fc35e420f8f0a 0xaa62a7859d0d86) (w 0x148c184c0b1125d 0x1a240f885048b37 0x16041d686b10e6e 0xb4c47b859b10b2)) (q (w 0x1cf424e82a9059e 0x1dfc0bc83a50f06 0x10ec21e8443041e 0xfec3bd82390226) (w 0x1dd413b8a750eaa 0x2ba43c485670f02 0x1e12089c7850282 0x44e3be81130ac2))) (q (q (w 0x14f2107c3bd13a5 0x23404883f50832 0x197c04a853c8473 0x8e41ef83e10826) (w 0x27b204ac46d0792 0x10143be42398982 0x2145308348887b 0x167e52185b28b37)) (q (w 0x197e21e855b0f09 0x137233bc2c71295 0x160438e861711ee 0x152c1c981db12b2) (w 0x44441c85a10a3a 0x19a4303884310a6 0xb3423486710cd6 0x29ba0edc567088e)))) (q (q (q (w 0x2aea1c9c8ab0646 0x1bfa26ec3831332 0x4e40ed883315c6 0x24bc36f87430162) (w 0x107c3c08775085a 0x1e240edc40b0282 0x1f0432f84dd0b76 0x19c3bd8383157a)) (q (w 0xea403c81130ee6 0x14763be843d0f0a 0x140a334c4b71429 0x193434482fb126a) (w 0x19a42c386b50d62 0x1e242dd878300ae 0x76c569874315be 0x3041ba842d0ac2))) (q (q (w 0x197c20f83a90e3e 0x147427d8a610826 0x50455e87c1027e 0x1df4033877b0706) (w 0x10f43c281130ee6 0x1a2c17d405780f2 0x169c36f87430136 0x11a40a0841f085a)) (q (w 0x1acc32686010cda 0x1dcc09f841f0d6a 0x161a0edc7850226 0x1d0c54c802b03c6) (w 0x1bfc0ed842d0b4e 0xfcc27d835300ae 0x2af43e084110a3a 0x1dcc3be80670ef6))))))) (q (q (q (q (q (q (w 0x10f43c281130282 0xea420f80790706 0x229c42982ca80af 0xed409b406789a6) (w 0x4de288859680f3 0xd620edc05714a9 0x78e523832304e2 0x1202165c27107f1)) (q (w 0x7842494503865e 0x13b4279833908da 0x147621e878489db 0x19da300c57f0282) (w 0xdac32a465f9092 0x139422b89568cab 0x19a6236888e89cb 0x98a338c34507ed))) (q (q (w 0x1d7233fc2250186 0x2a8a345c3cd014a 0x2282358c055066e 0x1f403646b38792) (w 0x3941b3840d0812 0x187c2f585f90ca2 0x43c14f829d03a6 0xbf44b180e90222)) (q (w 0x190c31c860705f6 0x28a44c0884b0d86 0x10f40898773024e 0xf9c3c0854f05aa) (w 0x1dc401886010f0e 0x31c37f80b112ee 0x1de4518843b0d66 0x15c1ee40318792)))) (q (q (q (w 0x1e24498831d06b6 0x1acc01c8a310062 0xc61e487790676 0x155c08985990b91) (w 0x1b62ad81410afe 0x13ea03ec0a91509 0x9421c8a99081e 0x15c03b83630716)) (q (w 0x2954191803100fa 0x5042bf834d11ea 0x24bc046831680ef 0x2b92072cabb146a) (w 0x156c036877d00ee 0x344f0406d8a36 0xf74016841c80ef 0x1b6036877c805b))) (q (q (w 0x26d2074c53f1189 0x21dc3bc410f8aee 0x16dc26241118806 0x24c4088877c83a7) (w 0x107c03687890792 0x9f40f288d08223 0x225213ec5710b5e 0xa761e489fd01ca)) (q (w 0xa721b3c5b704f9 0x44638f841f0222 0xc8c54c802506c5 0x14a4343440d91ea) (w 0x154c16384d30552 0x10f60f284f2883b 0x71a262c2c705f9 0x243a2dbc325101e))))) (q (q (q (q (w 0xd5452d45eb88da 0x11b40d481ad0926 0x18061df88e08353 0x14ec197897b12d5) (w 0x181e06483f507f2 0x2ce05980b70ba1 0x2de16482bf0ba9 0xafe2148365084d)) (q (w 0x23321b2c33d1371 0x9742eb43d387a6 0x992121c21d0486 0x7960c386af03ca) (w 0x30c00a869f068d 0x1244132839d0962 0xa0c2bd800d0926 0x8741e6853d03ba))) (q (q (w 0x6ec0de801308da 0x109c0538242884f 0xf3429e828504fe 0x91a121c21d08da) (w 0x5b423981cf014e 0x87423681870382 0x10f20c3c2430026 0x8fc2d584730986)) (q (w 0x994131853d0382 0x874046809303ca 0x124c1ce82430026 0x24e23681870922) (w 0x5b423981cf048d 0x238c2b98014839f 0x98c4db86d884c7 0x30c04b83470a7a)))) (q (q (q (w 0x73c0e08a8703ca 0x124c248839d0126 0x340098243030e 0xac2049c21d08da) (w 0x242c0084097954a 0xa0c29e83cb036a 0x12341a3804304ca 0x25cc4f281c1043a)) (q (w 0x61e270809708da 0x90e23a891d0629 0x199c28588f107f9 0x62c121816f0d2a) (w 0x11b404981870926 0x90c4b28471012e 0x11b40c384930316 0x90a0c3c0970126))) (q (q (w 0x123c0c5831702de 0x25c049846d0922 0x9fe0a4869284c7 0x11d2141c24302de) (w 0x14f40b681cf07b2 0x99425885ab05e2 0x62c249804303ca 0x24c10e846d0506)) (q (w 0xd620f2c263012e 0xc8c18b84710a1a 0x7940c3836514f2 0x24c236809704c6) (w 0x25a40648460812f 0x2614141837506e2 0x29e419c8735038e 0xf9c049846d06ca)))))) (q (q (q (q (q (w 0x23c43634187812e 0x199c238848f0a16 0xa0c0b78965062e 0x61c23680930486) (w 0x23c4203874a8127 0x195c39884910a16 0x24c0aa81570e8e 0x26e2049c18708da)) (q (w 0x25c0498155868a 0x55c3a3409388da 0x55e1e788ec812f 0x42608486d50ff5) (w 0xb74155816d0435 0x79622585a2830f 0x86e27386a70021 0x1da121c1b508e1))) (q (q (w 0x14ec21b83dd0866 0xf74216807684c7 0x296a142c3cb07c2 0x11b40da8243147a) (w 0xac60fa81348557 0xb7618e83bd06c5 0x16ca178c34907ed 0xff62b28529144e)) (q (w 0xdfa075c0eb0235 0x2ac03e411b8392 0x61e170818680fb 0x12f2001c8ff0005) (w 0x150c15141c9894e 0xb8619f87408547 0x1c21bfc3971579 0x150c51640718286)))) (q (q (q (w 0x10a62508982884f 0x8e2033c54b00cd 0x10944744239863e 0x159c29f88f70c42) (w 0xda630c866106d2 0x1cfa0ebc1d7130d 0x216a08fc11f10fe 0x11d2212c543054a)) (q (w 0x11b44324437864e 0x169c56a893a887b 0x112e0b7832d015a 0x2354246c343157d) (w 0xe2c1e583190022 0x11b41f283e11362 0x242c24680108927 0x1a4300448d88da))) (q (q (w 0x12f60528a56894f 0x792105c20b14e5 0x265431541e5859a 0x18e435f865e89cf) (w 0x1596163867b0cf2 0x131609d81fb0989 0x19da2d5c38b13d9 0x12a22ebc49109a2)) (q (w 0x153c0fb841d096e 0x107624e84d302f2 0x18d2254c23f1425 0x10760bc824d083a) (w 0x932184c43b0611 0x156a0c1c1830c5e 0x14dc4d5460190c2 0x15dc076859e8c33))))) (q (q (q (q (w 0x7d60fa88c881db 0x11b4509832306b9 0x35c0d084788b3f 0x12741c587bd0c8e) (w 0x1e0c1ee874303ee 0x264418e807d0efe 0x100c3bc8031038e 0x146c4978931070e)) (q (w 0x4fc1e4806d0f12 0x26443c241a18162 0x1b603687888a37 0x10141fd851b0ef6) (w 0x188604d88f48a37 0x4d2317c51b0f05 0x5dc241413583f6 0x86451244d789ae))) (q (q (w 0x15c2064219851e 0x9c427d829d085a 0x156c2e489310e3e 0x44c0a0857f09ee) (w 0x17244988abb0aae 0x5042bf84f70ab6 0x2302147c5570226 0x11e2206c3f30a6e)) (q (w 0x22741ac81ad070a 0xe2c52a465f863e 0x76c1b181ad08f2 0xa3e2b0828f063e) (w 0xa3c3c1899100d9 0x26ea147c77d15ca 0xc7c32583590cda 0x26443c181f705fa)))) (q (q (q (w 0x155c08987730efa 0x2b9414787550222 0x116c37f812d058a 0x1dcc21d877d1262) (w 0x44603685570226 0xf2401887450d71 0x122c3be8ae5069a 0x1b408887711262)) (q (w 0x191c023899a8223 0x1b7c02b894106c6 0xc740fb807d07ba 0x100c3bc862f0062) (w 0x4b40d083870136 0x1df4498845b0dfe 0x155c08987730282 0x4441f6828f0eaa))) (q (w 0x92c175403180da 0x15e14785570226 0x1dc430583270d71 0x15e19d803100ae) (w 0x158413c8327101d 0x44c38f805707f2 0x15e018828f0aae 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,38388006967746290789048373),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,10920940888539839766533),(17,7674638256168252850309),(22,5071152112789361013403091452731526),(24,1121518917191630900),(25,139103724535895),(27,59489565169092874325779411905010057288),(31,1035941177416278159),(32,8523413684433464918167),(43,9187446933141381873716),(51,124826276857169123924820030),(53,1148554810150936802),(55,62870046294216368882516103),(56,549700692145365843257385468049),(59,98966516703367),(60,106389641527148872808505361),(61,16980582593),(64,1076480171736342663),(66,140202431144134),(68,419247152002633912475140212974032112369668),(69,2576123542324171682469133957726216),(71,3925084980185476507737997389529068100477354016),(73,15503646901),(74,8523382168580579811460),(75,1966243),(76,7932901679850289528979),(81,968373436358566035),(89,1787965338030366724),(91,14352044306644888551455),(95,440756830273768545390720196671),(114,999917325649092740),(116,14020097521899533074492),(117,67102393593621030745907342),(118,5172608729671458909241187981582493),(119,9224371956933029240979),(120,8191196642473344655502),(128,62870636581021727692275848),(131,8117414157133750182035),(132,16644751560),(135,77380661375804228358594766),(137,106114952658996),(141,1207024624592855044),(142,5172633491494854327299237135769750),(143,4686035992508765798431),(154,11806479219254303629329),(155,77682819088773634267422908),(160,136901278269492),(164,80273342496881),(165,17047003262),(166,14430052445),(167,1121500773102297223),(168,140202162643094),(170,1040455773166428295),(171,1139534965237276850),(172,314470925933343350887830331423),(176,119860593524832),(177,1315079681447600132),(178,129755862343813),(180,106389051208812818512216095),(184,810742502202318980),(186,93696437024583479422476329),(193,279796514062347898620161081366),(195,869299743725363362),(198,819750800968704134),(199,1035923583082487942),(200,1035927981531652230),(203,7181353014),(211,14093884496544566927454),(212,1040442027257700489),(215,591805162583386717836973244550),(218,14631420101),(219,1806001728584532012),(223,1441214007528095761),(224,102266259734690),(225,1315079681783144452),(226,14020088509750529368109),(227,127008023060630),(228,4575283464424686731308),(231,1017913033534840980),(232,2150128559605231334346751075393563),(233,140204713058509),(234,130857387614409),(235,314465182133594509408584589334),(237,968388832340115508),(238,1148555905367113890),(241,9335034404227260162210),(242,38387453448309597328900127),(243,122609976516767),(250,257511175503508768520681955336),(254,14093884489946423025695),(256,869296994543485073),(257,8818579612809165349060),(258,1035946125218201747),(261,7416460413525734752401),(263,1153054009516957872),(268,309520675531379685483857838102),(269,77077839584555615481380999),(271,815249950523097250),(276,837769598330101906),(279,1387141674136010772),(283,19275672069133640936976286897315938316),(284,132506654974153),(288,14020097521897922011165),(289,129757540466894),(290,1121496924677243037),(292,139100570427549),(294,1396149973036613654),(295,11474446838078146199614),(298,9187442420738211446838),(301,314470926191642825358326612016),(303,4464580473187998277652),(305,923345687831535751),(307,869299193969549462),(312,8043748802220925706402),(318,9445881522747390787746),(319,131951194325124),(320,5152281742740121736583994464714894),(321,8855455068413045653638),(322,120409678053511),(323,37783433390982034291671069),(327,1121514516796219444),(329,6491007449609008630123751442554912),(333,11806208965891655467037),(334,122060556394658),(336,11363433064927097757716),(337,11363757328498919055401),(339,14020088508101261893661),(340,314473646274736963220564008998),(341,69823509791015207464927364),(343,1135012671898681500),(344,11806479192864413949969),(345,1052282282689999326292407148585),(346,3137895),(347,940927524376686025993389252628),(348,255035295425001063863829135382),(351,1567320846489067548),(352,2576153250165031459983562205552660),(357,67103426737414140121596054),(364,118479379190005248588890142),(365,311992928758686608703401328670),(366,132504910110856),(367,869299742987010207),(368,1040455773166649551),(370,3416349),(372,860288145685758111),(373,1121501872546807976),(374,15503769766),(375,981897982155915292),(376,69521167673662057521266822),(377,212949263467218831024366600196),(378,118210788761747),(380,96718677764131257546350633),(388,14429184023),(390,1491011),(391,139102315380893),(392,132505581248713),(393,1035949974515990728),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(400,112713431916677),(408,257522660409570156879196528662),(419,963883583378350214),(420,1035941177416278150),(421,1035945575865442438),(430,5111761499650803220531328954204325),(434,1040455772226904199),(435,9408979020803647176866),(436,34712080154090341327987238397894703216697601900590),(438,923326993851793540),(440,932334193106534532),(442,986377388634980484),(443,93998668456996079970009126),(445,933444573054567718107344601165),(446,9887819639268466335748),(447,14430118095),(448,139104395796628),(451,14094540948),(454,1139523419156750481),(457,1135039061184553108),(464,131406069620886),(466,16712081601),(467,71939277553794800009076881),(489,1017933924859789459),(497,76473302838228012242469020),(500,1130507972356915350),(510,7261734054629726861080875672330310),(518,76171182072794346858004676),(522,14698111124),(525,138003609215111),(526,314470925933212750347061501974),(530,1387177408264028189),(531,15385147558008749203492),(532,10920936402533539455012),(535,1139531116677685405),(539,124258304163973),(542,127008023060646),(544,4685968444011913281567),(546,905322492423471236),(549,12147794016),(551,2150173131189928875084353894891550),(559,139652943757470),(561,14093884498193632993367),(563,37783212016539602115731488),(571,1116972980930379873),(580,15235514564),(581,118210789040275),(582,1085494518420635783),(585,623993417177922392425212575876),(586,8523395679379462021252),(587,4686036011203685048382),(594,1080990367828746281),(595,61964864567030738534408327),(596,1040442027257798805),(597,76775681912113108325081253),(598,69521167673658756234920070),(599,72846304045459243500118178),(600,1144046262788087982),(601,130857387704455),(602,1144052860663316666),(606,14765236371),(610,11806488226453558583313),(611,9445818445962918887597),(612,9335119974269850337366),(613,9335174021862552666280),(615,1135039063399170220),(619,886400735609443500039457857577),(620,8194407950801318875095517702299680),(622,8855437076008326013128),(623,8892407130847169839230),(626,1148557009375387855),(627,1391629878520086536),(630,9372026984761090752713),(631,1144046262788341934),(632,1080995317645164718),(633,1144046262788145326),(634,8781690634856698331304),(637,122060489285782),(639,9335052418625903861922),(641,108206203191135883687157858),(643,111225344837137533896097839),(653,132503231537204),(654,16644472884),(657,35365138975855109248172054),(663,950367285595668612),(666,89464680079549715785760804),(668,138003609215126),(682,756683909819277361),(686,136905372475575),(687,69822771813145524778877060),(690,108505778314892924187762710),(694,4686035998006323879967),(695,1085498366040055973),(700,1441187618913329169),(702,1148536115969646727),(707,1711436585126035516),(708,140202430685341),(713,1153060609606656157),(714,1153060607593504956),(717,77077507502626044510847176),(719,76171182113319046721470632),(720,1720444884026638398),(721,38387453479834795660148768),(723,14430011540),(725,127008425746628),(731,8523364146487838040226),(732,1157565308946088000),(738,1396185707164639263),(742,421971238626495623837783361260723659489286),(743,131401304367238),(744,1787965337157812228),(745,93091567993669817861308421),(746,1751958533056086060),(747,945856013818789263539807199287),(748,1126024165750956215),(749,126035128903311657187844116),(750,3514653),(751,3547445),(752,11363937525265001259058),(753,3318025),(755,3318029),(756,3350797),(757,139103724478633),(760,3449113),(761,3514649),(762,3547417),(763,8781690634856899731607),(764,3318043),(765,1724945185656176744),(767,262470492037476332793191841836),(768,136897519943744),(769,4686022490505305563183),(770,648580475191173161),(771,59487456038678643604649163526769541223),(773,122060220588179),(776,74961592138865116760277112),(777,3481897),(778,74960817064825511073480744),(779,1769972931565568044),(780,8523346130439054360710),(781,1783483730447679532),(782,122408425186410819356295234),(783,1819512527466643500),(784,14430052373),(786,60150848751903525773131908),(787,14093884496544566927422),(790,2150190453584585897409895756611588),(793,3137847),(796,3547447),(797,1711436585663029340),(798,14765744324),(800,117660629868608),(806,3547457),(807,3318087),(808,3318105),(809,118211594215559),(810,139652943683742),(811,1933475),(812,11806479210458210877493),(813,3318109),(815,923348437818613929),(817,756685010740740136),(818,7084252354570109820981),(819,900800198816596040),(820,127008022798471),(822,3514721),(823,864771401797632064),(824,1040449725516660871),(825,89767096033440752204529702),(828,3481959),(830,4685909879623765975069),(831,968375087236694163),(832,1134987379439861884),(836,3481969),(837,120959769223315),(839,17114833145),(840,1143994578694602878),(842,963850593599782998),(843,1121496924677243028),(846,1715937986401435752),(847,132506319429833),(848,14765236357),(850,819735405523927094),(853,7342659925882862485639),(854,80273342496864),(856,936862535436804231),(859,36572293687334791498874900),(860,810728206269186100),(864,14130642861308592652320),(866,896315842521899142),(868,16980336836),(870,7748667831708851914846762539794462),(877,1134992872366907445),(882,1040449724912943272),(883,1139543208151154728),(892,9482775003198496850098),(893,9372026980363782439110),(898,936859236700397701),(899,703187724824897537175839735820),(901,963857187447693335),(908,1148557009912447198),(912,38385793119740276307787798),(914,122060220211335),(916,419247152002633912475140212972383449022470),(917,1117012568181407864),(918,16980582641),(919,1787965339640979460),(921,3456759802610970293228846919682433648594952196),(925,8154384229017440518280),(927,1441221704109490207),(930,945868635180155013),(932,16711688373),(934,117659019255848),(935,7379517371482253041727),(936,11275280424),(937,139654150996065),(955,6198813155830516449320),(966,8523395679379461947524),(967,123314603042287727034376258),(972,819742003734659205),(978,138003139313814),(984,981897982156210240),(990,11806425149670160670752),(994,77078171589914098054824056),(995,2576153250165031468994611160285204),(996,1144036915731349662),(997,1062973768954380456),(998,1396180210076278806),(999,8855419053362740609158),(1000,7674777890300112208007),(1002,1116972980930379896),(1004,120960373399709),(1005,93696104915636158239940630),(1006,139102315258013),(1011,262463237744594295481530769412),(1019,981902380337037398),(1026,14093884498193834369118),(1031,7932987261437885997188),(1037,1080985420429500528),(1039,1148536116574019785),(1041,11363757365882650009629),(1042,9482711951702524199048),(1049,314474552304843223513463783446),(1050,11806208974138932191261),(1051,9408843898517549547550),(1052,14093884498194169839678),(1053,14093884498192558907423),(1054,1148536116574019782),(1055,3383607),(1056,76775017788799556296884374),(1057,3416445),(1058,14056855885013754445856),(1059,14093884498193834369086),(1062,108203399286036679835312198),(1063,11437512784544503603222),(1064,38387453479834794720493599),(1065,3383679),(1066,115462211010693),(1067,115462211281029),(1070,1148557009912430812),(1071,16711590057),(1073,1148557007965921468),(1075,14056927926662725967904),(1076,1157565308677881920),(1077,1157562001888608320),(1078,3449141),(1079,2548021),(1080,139104396001476),(1081,16711606453),(1082,1040449725517078678),(1084,999917328266420359),(1085,14093884496543291547703),(1086,16711606441),(1087,3137857),(1088,2629943),(1089,38385793097219529056239648),(1090,112713432014996),(1091,1121523314164293729),(1092,139102315454665),(1093,7748766872050962707996279720042534),(1094,103366442524819),(1095,1040455773166313607),(1096,7933005284632488460420),(1097,120960373399685),(1098,14765711508),(1099,855785096552300691),(1100,1135039062661013700),(1101,9408708773487305965734),(1103,3416373),(1105,112713432014995),(1106,1040445876621869191),(1107,3383655),(1108,26296534932603932728795168),(1109,14094508180),(1110,3121461),(1111,4612235510911798231069),(1112,11400650854583918886972),(1113,309521886338902304169849552916),(1114,14020088513049064284205),(1115,127008760733831),(1116,11843332145867213127700),(1117,53174333027223593664052744058267050016),(1118,14429618309),(1119,2576175539735826751410799137669158),(1120,9298240001318487376068),(1121,8191322731717166416004),(1123,314474553190408538990710325280),(1125,15168250020),(1127,1441221704109391903),(1128,1153061709319880926),(1129,11437445230550093045801),(1130,1135039062660972740),(1131,3449129),(1132,17114800321),(1133,1135039062660972677),(1134,11363716799950899028004),(1135,11437445230550092947487),(1137,139103389196489),(1138,11437512784544503603238),(1139,11437553318590417379366),(1141,1067465825119142024),(1143,14020097521899197399100),(1145,1148554810352263394),(1146,14430052500),(1147,309519165997544756919495245870),(1148,287221736446443471758726266900),(1149,37783470270965980770877486),(1150,4686036011203080994878),(1152,1017933926738911410),(1153,9150589481488032718968),(1154,4848082714518851612796906927161382),(1155,1035941177416278183),(1156,75264413961645525239972044),(1158,15503769763),(1160,4686035998005652668447),(1161,105563586043937),(1162,7933005284633763659925),(1163,9408965508355296051359),(1164,120410952949910),(1165,14093623317),(1166,15167946885),(1167,314474552304843223513463832608),(1168,636378258400646363513207726112),(1169,15790975927630359339028),(1170,14765162629),(1171,990902431021072549),(1172,137454121574547),(1173,5030552625516973389041000359534712),(1174,16711688361),(1175,14899929238),(1177,124258572869796),(1179,11806479192865219412000),(1180,13422559319),(1182,1085481323140268168),(1183,936859236566343813),(1185,15973802182),(1186,9298059818841827450941),(1187,118207567093831),(1188,279808000370424893023302664236),(1190,11437512784544503578655),(1191,968389382095757447),(1192,14020088509750529458235),(1193,1445724207111176252),(1194,1040453574143393993),(1197,8228216236355917185054),(1198,9298163434072474353694),(1199,2576175541247943486333639845535838),(1200,309519165960660268824102510624),(1202,108312969494662),(1203,11806479192865621934111),(1206,1135026966958932116),(1207,72845418376549429549342860),(1208,314474553190408538990575878175),(1209,1085494518957400239),(1210,1148548762098712766),(1211,968389382095954055),(1212,936861435925414024),(1214,9150553435095270621214),(1215,139104932602039),(1216,15237582613718174720022),(1218,127008492937417),(1220,1040449725382860936),(1221,11474446839726003904543),(1222,314474553190408538990576066592),(1223,8228216240753963761694),(1224,17114800369),(1225,15237582630764162039870),(1227,1400637077774827528),(1230,309520675531379683284700364822),(1231,108203399286036679835312166),(1232,37783101313557161721536541),(1233,118210990350469),(1234,968389382498754719),(1235,932355637073027208),(1236,77076953830054865602134148),(1237,8523413684433464918150),(1238,15938549896716468584508),(1239,114362699792517),(1240,13154820243),(1241,2109625634075198725154377962881032),(1243,1144052860663341242),(1246,14093884498194169970782),(1247,14610330271413866733609),(1248,1144046262788169902),(1249,16644636769),(1250,11437512786193771020319),(1251,11437445232199360462895),(1252,32702415028987521927355516847590045967915260461060),(1253,1396151622304055327),(1254,14020088513050138124341),(1255,1076486768202145926),(1256,9445881521098123124919),(1258,140204444229816),(1259,139104932602040),(1260,111225344855152483302244369),(1261,8486470663288422318214),(1262,108202919607636518030991401),(1263,14093884491596093440062),(1265,111225344855152482161532969),(1266,132506319233197),(1267,140204444541135),(1268,1121527164602957921),(1269,15839584420),(1270,15839584452),(1271,14430027926),(1272,14765596820),(1273,815243901531111464),(1274,136905171460193),(1275,14765711556),(1276,118210789040263),(1277,137454457340082),(1278,14765670533),(1279,11806208971389683367967),(1280,1000352269977598010409483690016),(1281,8486466154740724072582),(1282,981897982156128310),(1283,120959769223301),(1284,124826276857168573564903465),(1285,1085494518957596873),(1286,1157565304919687264),(1287,14161617060),(1288,1040449724913057928),(1289,15503794340),(1290,15839338660),(1291,120410617389204),(1292,132506319167657),(1293,118211594543254),(1294,11437512784544503603231),(1295,139102650605716),(1296,1148544913002610895),(1297,981897982156013608),(1298,292173496603584993957834391574),(1301,14020088505352482988085),(1303,132506655056079),(1304,122060220809351),(1305,999917328669073543),(1306,14899929223),(1308,14905446628856040955950),(1309,6198808639032118452264),(1311,9372026980363782176934),(1312,11363757332347545362452),(1314,93091568047714663261249556),(1315,139102650998985),(1316,1085481323140251784),(1317,886403456061535570322036416582),(1318,1441187619047702557),(1319,11400659863431165681693),(1320,9298240001318218727588),(1321,1441187618913443871),(1322,14765711561),(1324,13490094227),(1325,15503753380),(1326,13960290502),(1327,11437553318590417379350),(1328,122060489285767),(1329,139103053660256),(1330,111225344864159681416273961),(1331,15348222528170928521238),(1332,14093884494345342009395),(1333,9482747976646218530880),(1334,132504910110884),(1335,1135039061654339780),(1336,115457101755155197461012511),(1339,139104932602037),(1340,124258304303237),(1341,127007083274373),(1342,139651399532641),(1343,85768349949985),(1344,810742502202318983),(1345,121509860581509),(1348,1035920281392980064),(1349,124809201172684),(1350,1139547059999326328),(1351,16643981399),(1352,1139532215585407016),(1353,16979828883),(1354,15168405637),(1355,12214526006),(1356,810733704968315012),(1357,15503532165),(1358,3210026235790281318431),(1359,65894242622850078675615876),(1360,981897981954924640),(1362,1646755),(1363,11437553330685716389941),(1364,16980336841),(1365,114362699776135),(1366,8523251546600273862791),(1367,1085487370991116421),(1368,7674750865952830988453),(1369,7637857378905661513864),(1370,8744644003431160627348),(1371,9371765736939972976680),(1372,140204444229815),(1373,14899929286),(1376,120960910508238),(1377,120960910549198),(1378,1035942826683719814),(1379,38387564200849226951163935),(1380,119860593524809),(1381,1144051207502807094),(1382,16711688375),(1383,1387177408263913501),(1385,14429757573),(1386,13490225300),(1387,1144035266060599393),(1388,14765432979),(1389,4686035980413466746909),(1390,138553297854620),(1392,117659824562228),(1394,109963243167796),(1395,1080986520142839952),(1397,108206203155103788065808425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543418,get4 s2543418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c036c0250b4d 0xcec30586b903b6 0x15fc2b0840d04f2 0x155c08980310282) (w 0x1df428d8057051e 0x1df4570877d15ca 0xf744938a0e8063 0x14bc01388ca80af)) (q (w 0xfa42d9407d8a6e 0x11c41c588d48223 0x50626682428227 0x24ba018c0310a39) (w 0x4420d0c0c908b6 0x120424284d102e6 0x76e16185d48223 0x11b42bd8a19095d))) (q (q (w 0x43e1b9810e851f 0x1fda01fc39f007d 0xfa61c28395872a 0x1fb21f6c46d13c9) (w 0x364520440d8806 0x297c5128631113e 0xa641098549058e 0x81c16f80ea899b)) (q (w 0x115c3e240eb8402 0x81e2db835e8403 0xc216fca4b034d 0x41c13f451b8e92) (w 0x26944a7881b13fa 0x1b9440841078792 0x14763b4879b02f2 0x147448881070e21)))) (q (q (q (w 0x159c10988af0de2 0x9b43cd83fb0ff2 0x20a42de882b060e 0x29413f41078b86) (w 0x41c2b043078152 0x146c3f488070ab6 0x14760548854820f 0x41e1d2892d020d)) (q (w 0xa8e15188ad1169 0x1c242dbc98b0b89 0x198652087928c5f 0x156a33bca4f159d) (w 0x41e08385610616 0x24ba185c405100d 0x147413f467b8182 0x1a1e1e488790cf6))) (q (q (w 0xc2e083830b104d 0x15dc22880ef1121 0x1714319883a81df 0x1a9e22884fa8d27) (w 0x2302357c33706b1 0xe8c08a46b388da 0x30c13f41158232 0x1a7407441198196)) (q (w 0x131a074c541054a 0x31408a42098412 0x21c01180ff00c2 0x8e1dd807312de) (w 0x3162938525115d 0x3fe20284010fe1 0xe8e2e385bd09e5 0x1e421ddc5c90ab5))))) (q (q (q (q (w 0x1e5446584c78806 0x296a0b3c46d02ce 0x131a34ec46d14a2 0x11bc267838506c6) (w 0x11c419184c688df 0x1e5434e81ad08de 0x59c2b0846d0d1e 0x11bc13b83ba88df)) (q (w 0xe2c1f1446f8ac2 0x2545498a050486 0xcc3c9888f0292 0xbb4248839d08de) (w 0x9d4391846d0346 0xf8e54d879b0ac2 0x22540a480910a79 0xcc3c9888f0792))) (q (q (w 0x11cc34e858b0b1e 0x156c2368a9b07c6 0x1e6c0b3856104ea 0x214c231879287c7) (w 0x8c43528623068a 0xbb429e8211044e 0x56c0d1828f0796 0x138423982431536)) (q (w 0xa644f484d10a16 0x1e843cf87950a86 0xf8c2dd85c1095e 0x9dc018878b02ce) (w 0x156c391846d04ea 0x5c434e41678ac2 0xf8e54b8792851f 0x29e411f849313d9)))) (q (q (q (w 0x15842368a130646 0xd14020867088c7 0x6d44d882aa868b 0x1c8c3528095140a) (w 0x59c1e4834505c2 0x2b4c48e416788da 0x59e1f1846d02ce 0x1f7a155c3d30029)) (q (w 0xf8e19183d38806 0xfd420cc4190969 0x259411283d113f6 0xfec1f18155101e) (w 0x1f2c0a9802f0376 0x156c285847108e6 0x27a404988f310fa 0x5541e943e388da))) (q (q (w 0x16aa237c46d06ca 0x11b454a88db065a 0x11bc263c27f0927 0x11b44f485a51252) (w 0xbdc1f1855b0b92 0x100c3af43e387f6 0x11b449484c688df 0x16ae26787ca898f)) (q (w 0x9fa265c87d0995 0x162c2c78929152a 0xb8427981b90f96 0x21f42ad81550792) (w 0xf4a34ec46d0126 0x1ae604983e30066 0x132c35c868f0d39 0xf8c23689e90126)))))) (q (q (q (q (q (w 0x59c1f1872d02ce 0x8941e889fa87c7 0xf46236815512ca 0xf8c265c4030f4d) (w 0xfda34ec1670aba 0x10f419c83cf04ba 0x8e43d886410ac2 0x59c2ae84e10d3a)) (q (w 0xf3e1f1846d13d2 0x156c26385a50b91 0x1ec21b2c46d06ca 0x5060ee85770282) (w 0x13a427584ed0995 0x50434784c683bb 0xf2417081dd09e6 0x59c1fd87a902aa))) (q (q (w 0x25c1f1846d13d2 0x5060b38acd079e 0x27b40e68ad302e1 0x16aa0aaca5b0126) (w 0x1be40ab84b10372 0xbb419f83ef0016 0x156c2b0825904ba 0x17dc08c809308da)) (q (w 0x11b408c832b0ac2 0x55c2e441dd82aa 0x156c2b08257036a 0x1ac2488155159a) (w 0x55e236848f067e 0x6e43d285a50961 0x11b423987cb07a2 0x214212bc55b0126)))) (q (q (q (w 0x10ec12cc70d024e 0x1a9c27d8919101a 0x201c3d581f702c2 0xe8412b83890ec6) (w 0x5540ee815709a2 0x5560b38141159a 0x156c3f880330b91 0x27320abc093159a)) (q (w 0xd9449c41dd8a56 0x2b340ab868f0fe2 0x734249817082af 0x95e52d809313da) (w 0x131a195c0330fe1 0xdcc2d581bb096a 0x24c236834706d6 0x1ac0c582570646))) (q (q (w 0xcac0ab8491091e 0x5040aa809308da 0x10444fd415582ce 0x10643c641578af6) (w 0x11cc01783d1101e 0x23cc0dd84c308e2 0x24040b0402f88da 0x1f2c0e084c10446)) (q (w 0x25cc0498a2f005e 0xbe39c872d08da 0xa2420b8071055d 0xba4079857b0bb2) (w 0x2a5435640718446 0x5841cd839f01e2 0x19342bc86d300e2 0x123c55686b504ba))))) (q (q (q (q (w 0x142c11189cd0922 0x70417484b70982 0x1ce423689730f96 0xc43d582990ec6) (w 0xc8c49c40718126 0x158403884c308e2 0x47c38685670ab6 0x23cc406802f0fe2)) (q (w 0x202c3d5829908da 0x24c0188acd0e5a 0x8441ea853c80e3 0x11c4239815b0462) (w 0x177c0dd84c3136e 0x203420f88ef0d6a 0x3c640582990a86 0x10e419a81430045))) (q (q (w 0x88c247815702c2 0xba4260850b0a26 0x1b4c07887cb0382 0x23bc35a864d0af2) (w 0x47c3868071083e 0x203414c802f0fe2 0x156c39c87630f56 0x25cc396880b0a86)) (q (w 0x11b4566815511e6 0x5040b380930062 0x522011c16710fa 0x19c2017ca07097a) (w 0x7741194071818e 0x3c621189a08127 0xb02079c1010da5 0x2a0c4fe4141824e)))) (q (q (q (w 0xd8428789c082ab 0xbb44d581e10076 0x59e23680230496 0x62e1f280ad04f1) (w 0x203453e814b1425 0x77614c8a408377 0x21ea10cc2bd0431 0x1252111c43b0a3e)) (q (w 0x214c2eb423188b6 0x23bc45f86a902e6 0xb1451242578ace 0x16843198a5e8513) (w 0xfcc1fb843b0162 0x89c4fd42af858e 0x12c40b342c18aea 0x11b4011824b09ea))) (q (q (w 0x116455d42e98ab6 0x6e41474365867e 0xe7e1e58a16851f 0x87e274821f0df1) (w 0x22921e7c93314b5 0x16d413e43d1916e 0xf8e21a86ea84fb 0x1c2a0b3c1671285)) (q (w 0xfec3fe43ef817a 0x14dc14144119016 0xd7a20bc097079a 0x242220cc33d116e) (w 0x2a7a258c3bd0a1e 0x20cc32044b58016 0xa0414583ef0822 0x9c0a385cf048e))))))) (q (q (q (q (q (q (w 0x8c0dd824b00b2 0xfec34a40599226 0x27a42718059028f 0x166011824b019e) (w 0x2f414f81311065 0x202c3f887ab0dda 0xd8c25a843300b2 0x16ec0dd845d0962)) (q (w 0x26ac20b83350e5a 0xf341eb83d50832 0x14ec29b83cb0792 0x156c42f80230496) (w 0x16620f856104e6 0x26c4067c1470d59 0x215c19c833d0646 0x28ec3b6405980b2))) (q (q (w 0x156c2da8462828f 0x24342ad885f02ce 0x62a02cc03100b2 0x2042474167864a) (w 0xf7c1f285370796 0x157c52e85610952 0x1584139816715b2 0x206011824b10be)) (q (w 0x20419c833d019d 0x9cc02c8ad902ce 0x217c011824b0ac2 0x142c32b40598062) (w 0x221c2ad84910103 0x1ab418d827f062e 0x59c056892482cf 0x1864449416795b2)))) (q (q (q (w 0x59c42f80230496 0x8c12581670abe 0x17220b3cad910be 0x27ec239858b0a16) (w 0xf7c11e823f0df2 0x11b42b082730ab6 0x13840da848c8317 0x14ec1ec8ab4847b)) (q (w 0xf9411f8a5a848f 0xab412385968503 0x73c10d81c10b92 0x8f414083d90652) (w 0x62c299853b0796 0x11b44a182ed0312 0x3c2b0855b04e6 0x6d4140418982ce))) (q (q (w 0x6241a183cb0ac2 0x62c24841cf82ce 0x62402281cf08da 0x51c3ac404582ce) (w 0x1ea414f86ea828f 0x116022803082cf 0x1aa0c4c0110f9d 0x1ab42e482210df2)) (q (w 0xf24170834514c6 0x62e42f80230496 0x112c0c583ff0fe1 0x156c23687490fc2) (w 0xf5411d89fa8317 0x16342c789ed08e6 0xe2c12141cf88da 0x8ec10f821b0796))))) (q (q (q (q (w 0x1ba20b6c46d02da 0x3c6201840d01e2 0x3c410dc4030fd1 0x5b423984b70996) (w 0x25c011824b035e 0x3c64fa81cf08da 0xf2413f822113f5 0x16a42d280f1146a)) (q (w 0x2b7442f818b13ea 0x73c24987490b92 0x11bc3b140f18ab6 0x55a078c85f01e2) (w 0x27ac12181c10476 0x11b4271850b0cae 0xa7c48f415787da 0x1eac40581730262))) (q (q (w 0x55c4fa84910dda 0x2b7420f802308da 0x1cb42ad85bb0376 0x1143a4856101e2) (w 0x27ea02cc03100b2 0x6f411083cd136e 0x138425984f50d5a 0x8c125844b02c2)) (q (w 0x13840ab40f188da 0x16ec2b080f113ea 0x6d2078c85f0ab6 0x156c46a85c913ce) (w 0x10b421980f108da 0x1143a48059086a 0x540c440458062 0xcfc02083a080b3)))) (q (q (q (w 0x3c623683ce8083 0x1620abc0110969 0x2a040c6416d881e 0xe7427582ed0346) (w 0x11411580230496 0xf2c2b989fa8313 0x62c26482428317 0xf34160418b8452)) (q (w 0x10ac2188058831b 0x1b0c31c85c48347 0x73e04a81b4835f 0x19a454d89f70d5a) (w 0x158417082790346 0x92c19583c908da 0x25c022822b0046 0x1fda10fc07b0e5a))) (q (q (w 0x6a40c486c91422 0xcc509832311c6 0x158423680450456 0x340c541898bd6) (w 0x1bec2798347037a 0x63434a418b88da 0x13ac51f81c1030a 0xcc011824b0316)) (q (w 0x1cb404b80450456 0x62454d85eb08da 0x9fc0e789f68067 0xf2417086690346) (w 0x27d413c8a9b0066 0x156c2da846d0ac2 0x8c125821f00f6 0x1cb404b80450456)))))) (q (q (q (q (q (w 0x270404280588067 0x6041b0850f0732 0x75421e865f0352 0x8c12583390dca) (w 0x23520c0c55b0ac2 0x61623680330646 0x61418f88eb13d9 0x92c2de82790352)) (q (w 0x1584022822b0046 0x24fc0b841858ab6 0x1f2c18f80f1070a 0x24b417481b90b56) (w 0x11411581850b92 0x3c62ad846d0066 0x6a42ad882513d9 0x8c12583a504f2))) (q (q (w 0x6162b080450456 0x6261a9850f1285 0x4c25782270555 0x6140c483d1019e) (w 0x282c13c8a7b1432 0x60407883a50472 0x92c23685610ab6 0x33e01180450456)) (q (w 0x1c32078c09b073d 0x20d43d541818d26 0x156c11885bd0e1a 0x191415289910926) (w 0xcc4058425113e 0x1ce401180450426 0x12542298242830b 0x160c2368493096e)))) (q (q (q (w 0x1ad4152854309ee 0xd942b387390bbe 0x6140dd85c50e1a 0x202c2128623107e) (w 0x11401182130066 0xe9456d87aa8313 0x6140dd8189100e 0x202c02280230fe2)) (q (w 0x33c1e941858066 0x25920c5c1850313 0x11cc2d4809514c2 0x124c4fa855b036a) (w 0x161c25b89ed08da 0x9040dd8a211322 0x177c20186b50e62 0x84c21282a50846))) (q (q (w 0x33c0198023008a 0x33c206418d8792 0x6140c58033031a 0x286c1b280cc830b) (w 0x92c003800502aa 0x1ec20aac3c90046 0x19bc04a84bd0866 0x158417082790cd2)) (q (w 0x1c9c1e4815508da 0x8ac011824b0dc6 0x10cc00a418b808a 0x137a0c6c095097a) (w 0xc5c1b68375055e 0xf24268818d04fe 0x20604080968353 0xbbc121838b13ed))))) (q (q (q (q (w 0x6a400b8095036a 0x2a6c2ad82e10102 0x11b402280230792 0x27d40c580178cd2) (w 0x114115824b05d6 0xe8a040c1850046 0x156c2498041051e 0x8c125846d13ea)) (q (w 0xe9401980450456 0x1ab2020c081125a 0x24b41a282e1031a 0x1ce437683c902aa) (w 0x206011824b08da 0x55400b83450351 0x114011824b0792 0x11b44f3806b08da))) (q (q (w 0x2043d586ed0e72 0x9e43348314802f 0x5542b089f7097a 0x5c0dd8257083e) (w 0x1ce437687ab0532 0x8c109822b0496 0x114019880b0a86 0x614020846d0102)) (q (w 0x5c0c487f0802f 0x8e162899c802f 0x2902019c4030fe1 0x1062a18583115a) (w 0x33c00b83fb0fc1 0x10200bc01707fe 0x202a020c09f054a 0xc2022c7ed0806)))) (q (q (q (w 0x21fc423406b84ea 0x211a040c2cd0e7e 0x171416a86390d86 0x33e163899c812b) (w 0x55610982c711f1 0xef418f8ab114d9 0x6260bc8534830b 0x281a0c5c2bd03b5)) (q (w 0xb41ef418d886a 0xa72016c5730856 0x100c3af83331522 0x114451141a98e36) (w 0x6f613980308377 0x27da0e0c9fd0cc5 0x16dc3ab41cf8866 0x15843a4826d0062))) (q (q (w 0x2940a441db8ec6 0x84c45786dd0a3a 0x1d2413680310eae 0xe943b488f50ac2) (w 0x76c37e894f0ace 0x1d841e488d90ede 0x1d8c201875f07f6 0x6be0d781fc8293)) (q (w 0x1db20edc1a31585 0x23420a4c14900f6 0x7f622b883d073a 0x87e0a484050ed5) (w 0x13c2113c43314a9 0x133c0dc81cd1426 0x87e10f87628453 0x8c650e886f1045)))))))) (q (q (q (q (q (q (q (w 0x6ea11cc0a90eed 0x1c6c272836703a6 0x1d1417a86628377 0x1cea0e9c3c9070e) (w 0xc740e983dd0072 0xf2440f8a2313de 0x10ec14e41d3810a 0x190c20f87611302)) (q (w 0x51c5268833023e 0x33c01880ab0dba 0x153c2bf871b0172 0x47e09382f705aa) (w 0x47e08f821f0eb1 0x29040e989150061 0x100c322875f113e 0x1dbc04d871b14a6))) (q (q (w 0x47c10f87590ec6 0x2ae0558030823f 0x1d642bf81470532 0x1d8c08f874c8477) (w 0x288a08fc21f0476 0x27da10fc6a71436 0x1ad4477841f0652 0x5243ac85430532)) (q (w 0x9945368906847b 0x8bc119815b0422 0x1f1c15d823d0bbe 0x3244f7892f0876) (w 0xdac00b81550eae 0x15b437e85430532 0x1d643b689910ede 0xf241c3809b0292)))) (q (q (q (w 0x8f60a48759027e 0x268c4a789b10cc5 0xc423783c9063a 0x51c219829c848f) (w 0x20e4361864d0e7e 0x1bf423082cd088e 0x152c1b7836b0e36 0x5c3b289910ede)) (q (w 0x91c0a487590eda 0x214c3664147847a 0x18fc2b486a9115e 0x6dc0e885ff0b0e) (w 0x9ec0f6850109fa 0x4fc233865905fe 0x176a0dbc3ab0a86 0x6dc234423d8a86))) (q (q (w 0x19400c80e50876 0x9ec0f6861f0bce 0x191432c81bf05fe 0x19b438380f9047a) (w 0x248c23386dd0bba 0xc744fb841f0866 0x1d9c3ad854308de 0x8ec04d83790e36)) (q (w 0x1d6409f83c9070e 0x294c41b41b78292 0xaec0a78757156e 0x53e0a4875905f6) (w 0x1dbc3af833b03a5 0x190c42988050806 0x27cc072843b029e 0x4fc0db8031015a))))) (q (q (q (q (w 0x1da41e483870476 0x1d943b6871b028e 0x1d340a48759002e 0x53e4c98642828f) (w 0x114c37e873f059a 0x24bc50d843b1446 0x152c1e481490eb2 0x53a0dbc0170eca)) (q (w 0x53e39f82cd088e 0x27cc3ab80cf0061 0x53c37e80c70192 0x1d942a581b70162) (w 0x8ec3ac813f002e 0x27cc175414f8292 0x116c4978a350192 0x43404741b78292))) (q (q (w 0xbfc07c81f30592 0x17743b4865912ce 0x248c4c886450cd6 0x10e420f840b047a) (w 0xc405489fd0dba 0x23406589f30cc6 0x4fc04d87670eb6 0x52411d83c90eb2)) (q (w 0x6dc37e811f0eae 0x1db40a3814f0ede 0xf240a7876f043e 0x23e3a681470eda) (w 0x47e1b984510b35 0x23e04788f508dd 0x23e20a3c2210061 0xa5c14381390a56)))) (q (q (q (w 0x9a4018414f8a86 0x2be11580ae836f 0xc2053c0a70061 0x8fc01840ad815a) (w 0x87610e803083a7 0x9e20b7c16f0061 0x8ac0b8421f8456 0x88634b803082e3)) (q (w 0xc211dc7dd0061 0x99c01840a38146 0x91e42b8030847f 0x14ba12bc9f30061) (w 0x268c01842678456 0x916122803084d3 0xc2139c6c50061 0x29dc01842498492))) (q (q (w 0x9e653c803084eb 0xc2140c22b1531 0x8ac1ae428795b2 0xaae4d88030851f) (w 0xc2156c88d0061 0x8ac1314187830e 0xa0e141803084c7 0x1da142c22b0509)) (q (w 0x8ac2cf40778456 0x15e11580568583 0xc203ec22b00f9 0x8ac22242e190e6) (w 0xc63ec80308457 0x162174c4250dd5 0x1ff2175c42d0866 0xba6218843305d2)))))) (q (q (q (q (q (w 0x84c12981750fcd 0x134c339819c82eb 0x35c0ce42ed893a 0x184c2148107093a) (w 0xb3c2e642ef8c52 0x20fc177825285eb 0x154c0de82130c46 0x1fcc13b876102f2)) (q (w 0xbbe17b8255002e 0x239417a88d90ffd 0x2ec17787f50f7e 0x188c41f8253016a) (w 0x1d840bc85530426 0x95400b87f304ee 0x1fe205ac1bd05ee 0x11ac24140bb874a))) (q (q (w 0x1ffc17484d311aa 0x1f7c19188d900ae 0x94c31a86790066 0x5e42a981bd0426) (w 0x2d403d82f704aa 0x1fcc05d849d09ee 0xbbe13b8761002e 0xba408a80fd0725)) (q (w 0xc8c182805705d6 0x2ec27b82770ab6 0xbbc1f781450162 0x1ff405a84250dd6) (w 0x9540de821300f6 0xcc3ef40b585ee 0x17844554033816a 0x2842e940b59196)))) (q (q (q (w 0x239416781748177 0x22ba08ac15f02ba 0x7b444141458ace 0xecc12d417582fa) (w 0xb5c1b441fb83f6 0x1124226844f05a2 0x96e14f896084ab 0xb4602987050fa9)) (q (w 0xb5e3de823d0c89 0x9cc14185371155 0xaac1ac8363007a 0xba6292899e8507) (w 0x12041c880db08d1 0x14a447d83ab09aa 0x1f4c0a685850b0e 0xbbe3f585430aa6))) (q (q (w 0x2014343845b105d 0x4cc23287130de6 0x5f417780dd0252 0x17cc33686b504a6) (w 0x177c41f88a710a6 0x84c52086230c56 0x5f627b87eb0aa6 0xbbe3fd88f50fd5)) (q (w 0x2e406e804706c5 0x904417845b0e26 0x18ac2ef85f30d6a 0x1fec3f58213084a) (w 0xe44f742f58266 0x1f5419d835b064b 0x20b417a80a704d2 0x1fec3f58a470706))))) (q (q (q (q (w 0x237a17ac3db0136 0x37440985ed107e 0xdc430a8039038e 0xcae02380b90e96) (w 0xcac05389970b89 0xb5405c8047004a 0x20bc389839706b6 0x804481872b04e2)) (q (w 0x1d2c04d83db05ea 0x4cc20787fb0fd6 0xbbe37982ef05eb 0xcae20783830e55) (w 0xcd621188450481 0xd7c199832b14a9 0xcf60bc891e8657 0x24a19fc3c9103d))) (q (q (w 0x24e2a1889f1086 0xd0e50380a506d9 0xa942ac823d0d35 0xc2c3d94345813e) (w 0xd1e2fd89de8617 0xd4e2bb84510b59 0xd7610982971449 0xa6414b83e30ff9)) (q (w 0xf0c101856e86c3 0x1ef42bc87f90da2 0x5c4117889f0c8a 0x1212101c76102b6) (w 0x152c19781950332 0x177c3ff8a5d045e 0x1ad44c8851105fe 0x28ac3fc86450cea)))) (q (q (q (w 0x163c3fe82d7047a 0x232c23c846b096e 0x107c19180170fe6 0xac101419586c2) (w 0x1d8400b809b032a 0xc8c02b83610ab6 0x140138a028407 0x5c101822b15aa)) (q (w 0xcdc52e42038646 0x441c983b70457 0x11c434a858f0716 0x14dc1e5816f0ab6) (w 0xaac4558ad507ca 0x254c45d43658646 0x107c2c787fd02ce 0x14dc2ad84b707ba))) (q (q (w 0x74c3c988cb08f2 0x1bac0988561036e 0xc8c17b83650156 0xd9609f87f082cf) (w 0x232c29b83dd032a 0x19820cac3230ab6 0x1ad43b085df10fa 0x1ea41b08a2b032a)) (q (w 0x107c2c787fd0066 0x156c2b084b707ba 0xc8c46584790a6e 0xa141c18394832b) (w 0x6b4501836306be 0x80a1b0c561002e 0x1ea4101c36106ca 0x65419185610066))))))) (q (q (q (q (q (q (w 0xfa423843618136 0x6b429b836306be 0xd8402b863d07ba 0xc8c2b0809b032a) (w 0x2b5410183e480af 0x158401987a900ae 0x59c3b040578646 0xcc3d4805700d6)) (q (w 0x2abc1b140338ac2 0xaa433c82e880af 0x239c26981678c6a 0xb1c1544195858e) (w 0x59c469420382f2 0x4e416b416782f2 0xd861c184388273 0x4e621182a50271))) (q (q (w 0x57c29684d70111 0x226117823302ba 0x8f21b2c1eb0a0d 0x1f421b3c2a50846) (w 0x12fc12143698772 0x1fea121c4391516 0xcc3fd439187f6 0x20344c68794872b)) (q (w 0x150c152812f0f56 0x1b4c1d2899110fa 0xfec404880b0dda 0xfe407f83c3072a) (w 0x22ac012805f0502 0x90c1e5840f0856 0xd641c183c3076e 0x4be20f832306be)))) (q (q (q (w 0xc8c52386c90485 0x8340b843118622 0x29b410782090056 0x9403e88aa8413) (w 0x203203ec32300b6 0x146426885a9137a 0x5c2106c43b041e 0x214c10681cb0356)) (q (w 0xe2c0ad8acf0c46 0x24bc207843914da 0x23d41ab807d0502 0x151c37683111016) (w 0x3fc09783391002 0x23449741ab880a 0x9740d841cb91ea 0x10454487950366))) (q (q (w 0xd4c406856701d2 0x12dc28a850d0a22 0xdd40158479125e 0xd8c1b0840f0396) (w 0x1bb440085470356 0x23d419c83111016 0xc8c552840501fe 0x25f43ce40e9825e)) (q (w 0x159c19a8041088e 0x2024379882f0266 0x14442ad8353105a 0xea449784b70a1a) (w 0xac02b836308f2 0xae47a8323004a 0x23d4015828107e9 0x56c33b402b8792))))) (q (q (q (q (w 0x16fc104404194da 0x53c08580dc8357 0x17f43da85f301f2 0x2b3c43681ab0c56) (w 0x52c4c8845b0e26 0x26c20f81330082 0x10e4536815b11ea 0x103c1b08363008e)) (q (w 0x10615283230622 0x1584255818502e1 0x20220c2ca6d1322 0x61441686f30082) (w 0xd845368363004e 0xc44015840f0872 0x3a409783230672 0x3a454787fa8057))) (q (q (w 0x170428b40418056 0xd5c1ce8add097e 0x10400b8a030696 0xae191812f0056) (w 0xe0429b869f0871 0xac03b82851156 0x2a54057402b8646 0xf741f28537079a)) (q (w 0x42015c3230056 0xc6434f80551492 0x12f429b83cb04ce 0xc8c55283dd0d42) (w 0xedc35840418056 0xf340ab82670632 0x1aba074c323154a 0x11da097c011076e)))) (q (q (q (w 0x144402f81ad0ac6 0xd6446584710786 0xc5c18d86ad06be 0x2a9407488ab014a) (w 0x104219842d025e 0x15a02fc3230056 0x104216805f00fa 0xdc2015c3230056)) (q (w 0x14dc0ab812f04f2 0x2ac44288ab073e 0xc8c01582ab154a 0xc6412183dc8083) (w 0xaac552836d06e2 0x10602083230056 0x15e09783bd1555 0x17e13c8537048d))) (q (q (w 0x17c19180570081 0x2a3c1ca40418056 0x17c1ba8a3101fe 0xf7420782ab154a) (w 0x1041e583230056 0x14440e9847880af 0x2aac02b855b0ac2 0xaac552805f06ea)) (q (w 0xac02083cb1156 0x1c941af402b8646 0xf2c0ab40418676 0x10c3554057879a) (w 0x1ed409f880880bf 0x3a655587d480fb 0xda207fc0a514b1 0xb441ad412f80a6)))))) (q (q (q (q (q (w 0x1cc49580eb0736 0x129c02b40738772 0x1cc17583dd005e 0x209c1918aa501fe) (w 0x1b5c03e81210056 0x1bcc0948713027a 0xe4202bc8090266 0x20ba039c80911ea)) (q (w 0x25dc19f879d012a 0xb041fd88130ff6 0x18543ea8193066e 0x1cc1eb80ab0152) (w 0x10d4404882d01fe 0x3a203ec02b104e 0x1f434583230152 0x1c4c191807d07ca))) (q (q (w 0x1f54020839080fb 0x202407f80730152 0x106191807d072e 0x45c13380fd07b9) (w 0x2a40558323072e 0x2a411587d480fb 0x1d401c807d014a 0x2a430a87d50326)) (q (w 0x29ba020c041014a 0x1041f288ab086a 0x106015832306d6 0xac02082eb13e1) (w 0x238c14788ca80eb 0x15401e802b0646 0xbac34580a90faa 0x1d4055802b0082)))) (q (q (q (w 0x1f4142805880fb 0x2a43ea80ab0646 0x104175868b00ea 0x10417584890056) (w 0xe42020c02b0646 0x1cc081807594aa 0x5b2020c0411012 0x28541c5892f1436)) (q (w 0x1ce1e48a550056 0xf241a682f507e9 0x19fc3ce407d8ff6 0x1cc0d2807d035a) (w 0x1bcc3b58615011a 0x23d40128a550082 0x992039c3fb0ff6 0x674417817305c6))) (q (q (w 0x183c35d815b100a 0x4e41b384790f6a 0x2a34395882d0716 0x184450d843b081e) (w 0x1f4409879d093a 0xaac046809110ea 0x11c01588270646 0xf2452a80410de6)) (q (w 0x1fec47a80250136 0x1e72039c07307f6 0x9fc4bb872505de 0x29541e4802500e6) (w 0xd341fd87fb11ea 0x10640480410056 0xfca039c119047d 0x29c13f407d85de))))) (q (q (q (q (w 0x24601588f504d2 0x29e409846d0225 0x25dc055807d0f39 0x23d41e480910676) (w 0xd344048a8f0ff6 0x1ca203ec80900ea 0x121c2ef817b02ee 0x8f42c286750d6a)) (q (w 0xa942a184d30ace 0x177c1fe89ac81d3 0x1243ce808905c6 0x24bc05880dd02fa) (w 0x150c40e87d3069a 0x13e44264089893a 0x192075c5870b0a 0x177c56782a102be))) (q (q (w 0x1e3c2f480eb0d6a 0x11a41bc871301c6 0x10ec100845b00f2 0x3e433a85430112) (w 0x1ed449185dd01f6 0x17bc1fd87fb0272 0x207404f83670cd6 0x1963b5849d0fa6)) (q (w 0x1e61ad808506c1 0xcbc19c80651025 0x107c1fd87fb00f2 0x19641680c501ea) (w 0x8a418289170199 0x5940b5820b04d6 0x43c140808d0b96 0xd8449783c70826)))) (q (q (q (w 0xce41b1832b0706 0xac19188f50676 0x1e456e807d0082 0xc8c03283fb0ff6) (w 0x10402b802b104e 0x15e07a880900fa 0x1bcc175833f0721 0x2024015805700cb)) (q (w 0x15c152806480af 0x1f441688090056 0x196199835e80af 0x10419183fb0ff6) (w 0x1e601582eb1012 0x10ec223897d125d 0x29c1fd88050ff6 0x177c4298a410f3a))) (q (q (w 0xa9412086b50d52 0x20bc03c86f3013e 0xac413832300ae 0x1d4416880900fa) (w 0x19454640579012 0x15c020832314aa 0x6d2020c8090722 0x1394548406588ae)) (q (w 0x150452240758376 0x30454881c080f3 0x2aec1fb8459018e 0x2a4456040898792) (w 0x29e1e4845308b2 0x22405381a90ec5 0x29e3a886e68113 0x8e412b867d0db9))))))))) (q (q (q (q (q (q (q (q (w 0x1d443b581490eb2 0xec43608a70818b 0x2254053841f0ed2 0x1d940968447018a) (w 0x1dac0a48759002e 0x1d7c04486fd0ea2 0x3360fe81da814f 0x1dbc03a85b5023e)) (q (w 0xf2400b8763014e 0x1daa03ac7510ed6 0x22aa053c7510d1e 0x1d8c053876f018a) (w 0x22437e83c900ea 0xc8c0978a9080eb 0x134c220855514aa 0x29c3b487630ede))) (q (q (w 0x1d6400b87650e5a 0x1d404486fd0292 0x1d8c23787510ed6 0x1d4047876280eb) (w 0x1d8c3a687510ed6 0x1e003879880eb 0x7ea044c00505e2 0x4fc49b408f89a6)) (q (w 0x29e3d988071052 0x229c42982e90c4d 0x246c2c240c589a6 0x3ee062860c81d7) (w 0x3f63f8802b07a5 0x1fc420180330fbd 0x40e16a88fc8067 0x1ce3ca818700e5)))) (q (q (q (w 0xfc432a8ae706b5 0x29940628682821f 0x44e26982c702f2 0x277208bc02b0fc1) (w 0x134c24e8805056a 0x210c0758a40825b 0x161a075c543113e 0x45a099c2a50846)) (q (w 0x114c0b04117880e 0xb4138413988b2 0x4f619d83c9148e 0x52609f81270e19) (w 0x4fc53f41578192 0x5b609f86d282cb 0x582034c06900dd 0xe341388139074e))) (q (q (w 0x1c22037c42f0e72 0x1f242ca417b8806 0x101408b417d88c2 0x114422b8058822f) (w 0x199c20186ac830b 0x2ba0c3c315154a 0x2be1f083dd086a 0x61c13f831b10e1)) (q (w 0x5c535419d8d02 0x6a622c8a32834b 0x81209dc13b02d9 0x5c189416d802e) (w 0x6b62a4884e8357 0xd920d9c02b0725 0x49c4ff41bb893a 0x70655281e2824f))))) (q (q (q (q (w 0xb20e5c54f0ac9 0x1524118402d8796 0x24e14c809283c7 0x3b20fdc29310d5) (w 0x152c16f40ed88aa 0x8162a582ec8403 0x222a104c545068d 0x150c15b420b85d2)) (q (w 0x83e1378074841b 0x1d2114c27700e9 0x7fc03a422b84d6 0x17602e807483ff) (w 0x1d202ac05500e9 0x16c03a416b82d6 0x1ae035807480b7 0x63a03ac1b100e9))) (q (q (w 0x64c0b8418f8326 0x1860c9806082e3 0x117a0c9c193043d 0x1274074410f821e) (w 0x6c6015866681d3 0x87e2ad851106b1 0x11c423a81cd02e1 0x9fc20381b082e3)) (q (w 0xdc41ba8ac88363 0x11c410f866706da 0x9fc18b87d50636 0x26320d8c1b1030e) (w 0x19bc352813f0532 0x158434885c7041e 0x6742a189910ab6 0x61c35689f7083e)))) (q (q (q (w 0xc6c0c3817104fe 0x6c40a98474833b 0x5a20a9c31b030e 0x22e450041698756) (w 0x13041948478830f 0xb540cb82548363 0x134c24b880506f6 0x1a64429869b1086)) (q (w 0x7362b385450ab2 0x10ec294850307f1 0x6b4104859d0162 0x229c351863905aa) (w 0x15042ac869910a6 0x54a0d6c4d30a8a 0x13b41cc83d1135e 0x75619c81d508da))) (q (q (w 0x2002104c3c90a39 0x7543ca870d035a 0xcfc4fc81a9101a 0x295407f82eb02a6) (w 0x101c3f0820909ee 0x3fe20284010fe2 0x126440083230d65 0x101c3f084f701fe)) (q (w 0x58207fc57f080a 0xaac35641ad810a 0x10cc1a1420984d2 0x16242be8161110a) (w 0x281a10fc33f0e72 0x89c3f842319506 0x89e20387e10802 0x8c4042842d01dd)))))) (q (q (q (q (q (w 0x89c0b040ef867e 0x1fc43f0833f01de 0x89e39c8401080e 0x269a11cc991100d) (w 0xaec076816104e2 0x26a441f8321109e 0x15f4060805d0c46 0x3640a4813b1482)) (q (w 0xa6405887390242 0x202c11487ab00d6 0x83c3ca85530d1e 0x202400b88010ac2) (w 0x87c38640ed844e 0x3b451282c5043f 0x1eac14c80b10b76 0x154c347880b0452))) (q (q (w 0x1e5410980171002 0x20242b0806b041e 0x89c404855b044e 0x92c0c9856081db) (w 0x200424e8330847f 0x264440381f7002e 0x3b411388090162 0x11ac48289748483)) (q (w 0xc9c0b7827908f2 0x15f422d80c11352 0x90415d82c50e1a 0x2644403849d03ee) (w 0x154c39c82f7047e 0x202400b880102f2 0x1eaa0b7c0ed044e 0x20240b7824191b2)))) (q (q (q (w 0x1884106416f844e 0x1914193889f1086 0x15840db82990f7a 0x16d42dd880b100e) (w 0x2ae43d581570ab6 0x1e5406180cb02a6 0x89c40480ed02de 0x52405c82b881db)) (q (w 0x156c404416f8e1a 0x11fc0884243844e 0x116c0cf847d08f6 0x36c17c81490576) (w 0x19d434287bd0a0a 0x127404986450c1e 0x11c2049c29903ee 0x182c29b8153064e))) (q (q (w 0x4462be845b07ea 0x4440a4814d05ad 0xa643108093096e 0x200412185b51016) (w 0x23640c987ab002e 0x89c40480ed0ac2 0x24e11388090472 0xae2088c5390239)) (q (w 0x35c06d86090316 0x6240cf801f02c6 0x4760fb849d02f2 0x183441f89cb043d) (w 0x58e00b880102f2 0x1c3422d81430221 0x1b4c15c82bb058a 0x67c02680d701b6))))) (q (q (q (q (w 0x6dc3ca817902c6 0x7dc00b8801093a 0x1eac0498991100e 0x2024076856111b2) (w 0x115c1fc404d844e 0x1a9c39c827102c2 0x1b4c32281be8127 0x52405c802281b7)) (q (w 0xf241fa845b0e1a 0x20042a9868f1016 0x1ac3ca8809002e 0x23643d5804d041e) (w 0x89c40480ed0ac2 0x3b611489d4809b 0x4460b084331581 0xf2400b811f02a2))) (q (q (w 0xf2422b81108287 0x58e05480e48223 0x1812011c1490045 0x1840bc8183010e) (w 0x8a415d83030602 0x1eac2de89d50b62 0x4643ca85530046 0x1c344c8832d100e)) (q (w 0xfc05887e11002 0x28c456281ab073a 0x169c00b8abb0792 0x30419689a88047) (w 0x28c40b185a70046 0x5c08f87390222 0x26ca011c1430792 0x44624d804f03ee)))) (q (q (q (w 0x4440c1c06b0ac1 0x3043868149058a 0x2644196880702a6 0x169c0a187e11002) (w 0x58441e83410156 0x47c01180310866 0x4461e48809002e 0x62606189650489)) (q (w 0x1eac0dfc1bd13a9 0x6243ca8111043f 0x169c0b0883d0682 0x8c01880ab0866) (w 0x50c1e48017023e 0x1a3c40540239012 0x202402680230223 0x4bc06d404d844e))) (q (q (w 0xf7420f82eb047a 0x1eac14c88990a6e 0x156c19185bd1556 0x2ac05480a502a6) (w 0x20244c888070136 0x22140d940db8afe 0x1f84088857f01b6 0x202402687f107fe)) (q (w 0x7f4531404d844e 0x202c3d585b910c6 0xf2414582a5052e 0x3361e480cc81b7) (w 0x49609281d101f1 0x2472097c1e900e9 0x21d20a1c46d02d6 0x200447a81430502))))))) (q (q (q (q (q (q (w 0x81a0a1c3c90932 0xd417941898672 0x64241848509aa 0x2c408c817301ba) (w 0x14b410b82611136 0x177c45382330422 0x156435186990bea 0x48c0c488010a8e)) (q (w 0x8ac0d082e30e1a 0x15040a1825f0f2a 0x1ce43e1809f01b6 0x3b440483e70dda) (w 0xd6a01ac4f70fc2 0x291c18e83dd06c2 0xcfc1e4808502c2 0x48c19d80908247))) (q (q (w 0x48c01a87aa8247 0x78c38640358fc2 0x202c3ca82bb05ce 0xcec01689d10b5e) (w 0x58404284510aee 0xd44038a0d05ba 0x202437687390246 0x1f8419f87ab01da)) (q (w 0xd60158806805b 0x5ce40484070fc2 0xd540d6418981da 0x225a0d6c33f063a) (w 0x1e5411582e30232 0x27c06d814304be 0x62427b81ad0412 0xb402d805502a6)))) (q (q (q (w 0x3b440484070fc2 0xb63d5804d0dda 0x151c0c4c14d0689 0x21d452388011016) (w 0x150425183c90126 0x46401288aa8367 0x128c12f87950366 0x13dc06d809f0792)) (q (w 0x1eac46c8809006a 0x74619d832481b7 0x6b406d81e38412 0x20240d9803481b7) (w 0x6220d9c7ab11b2 0x200424f85470a82 0x1eac46c88090672 0x6cc1f8813d1016))) (q (q (w 0xe0c52a41898e72 0x624042816112f2 0x1bb419f80db0246 0x2241408386810b) (w 0x2aec41e845b02c2 0x5c08f83c913de 0xe1c03b83488113 0x2b7414e40db86d6)) (q (w 0x36c0b0845703fa 0x47c55c81bd0112 0x202400b85bd13aa 0xb404287e1080e) (w 0xf2402687390f56 0xa7438c8adc805b 0x584042c457073a 0x47c1e4873901b6))))) (q (q (q (q (w 0x1ef411c4189802e 0x2c406e85f30c96 0x27c14b818913de 0x1f8402786ed0262) (w 0x1e5416288de8367 0x1ab42f689f9107e 0x26c056808d01ba 0x116c0b0870d070e)) (q (w 0x27bc55d883d0162 0x6f600b88010792 0x5e405c89971395 0x6dc10e862483fb) (w 0x1c3404d81fd0f2a 0x34002845b070e 0x1ce41a481ab02c2 0x13c0de88010792))) (q (q (w 0x21400b811f0fc2 0x1ce402781b3037a 0x47c3f086ed0262 0x83c2b04085802e) (w 0x60c0c480890367 0x1f842038809010a 0x61a042c02d009a 0x83c2a187950426)) (q (w 0x158432888071016 0x155c20489910d1e 0xd3409883e71006 0xb414b809f010a) (w 0x201a044c04d0dda 0x21402681170286 0x1e20c4c0891012 0xd1429385251162)))) (q (q (q (w 0x2140c48a55083e 0x1bb40168297013e 0x2244048541009a 0x22544fe828080f3) (w 0x202c5238a630126 0xcfc1e4804d00f2 0x6b41044079810a 0x13403c812300aa)) (q (w 0x6b40f14079810a 0x9414040898246 0x201c16b880a8127 0x2954015841f14c6) (w 0x1e4044809f052e 0xb40988085067e 0x832016c04d0dda 0x1ef4322889f1086))) (q (q (w 0xc8c46c87ab0262 0xa9404f8991100e 0x3dc21080e680f3 0x400f801b046e) (w 0x37409a817f00a2 0x17cc2ee864504a6 0x227c2f185f9107e 0xaf40c386230c56)) (q (w 0x22a405e821303ba 0x83c0988795153a 0x1e446c85610f56 0x154440182a50a86) (w 0x264440380171002 0x1fc4088809f0fc2 0x47425d89e28003 0xb8414187950752)))))) (q (q (q (q (q (w 0x192446b86890646 0x4c414f87bd0c8e 0x1a3c40588030e72 0x127402686ed0002) (w 0xffc3f08991100e 0x100440480171002 0x1eac0c1802d0fe2 0xffc4048001037e)) (q (w 0x1bb401687f10802 0xcbc0964001809a 0x28d4063843b07ee 0x2b445e401b8792) (w 0xb628d87aa803f 0x10ec09c81030e19 0x14606086ac809b 0x5ca03cc87907f2))) (q (q (w 0x29a44a64085805a 0x1a8c34c863910a6 0x93c3e6408985aa 0x2e404485590a3e) (w 0x1054550408985aa 0xccc13981470132 0x21e403c86ad0412 0x257a04cc2690e72)) (q (w 0x4e4523880b0a7e 0x22438680990876 0x1f8420087f10a96 0x440684d3080e) (w 0x13dc03980898932 0x1fc43f08269010a 0xb44048401080e 0x43a016c7ab0e72)))) (q (q (q (w 0x1c401c87c91566 0xf24000820907ba 0xc8c4c28339038e 0x1fc401a807189ee) (w 0x202420387e10802 0xb60168801002e 0x1a1c2ef88230dd9 0x1564026870d0d46)) (q (w 0xf9c3e18499039a 0x13640385450a82 0x261421d81390301 0x752026c04d1002) (w 0x1ce00081c70186 0x73438680c91231 0x1e5403988010932 0x440687c3009a))) (q (q (w 0x15041b7880707ce 0x134554880a809b 0x1ce1148560809b 0x2aec376832f01d1) (w 0x188420f840f05d6 0x152c300807314aa 0x13440480171002 0x203440187c306e6)) (q (w 0x201c01687ab0002 0xb3c30b40858056 0x84c30181670546 0x2954136841f0f2a) (w 0x134c32e849d0ac2 0x155c400840900e6 0xf9c1a68803002e 0x266000880d0ace))))) (q (q (q (q (w 0x39e07f833305d5 0x1bb41a284a30285 0x201c2a1841f01ce 0x2954000880d0a8a) (w 0x39c04c880881cf 0x24c1ad4099900e 0x295447a8323086a 0xf2450d83f3072e)) (q (w 0x24e523816104e2 0xac04280991016 0x21601687ab0e72 0x94c31a82b306ed) (w 0x1e5410980bd02f2 0x134c2a6856104da 0x41c24e8001101a 0x202400b8801069a))) (q (q (w 0x100440480730802 0xb43d580850fe2 0x30404a870c80e7 0xcb408c81530f2a) (w 0xdcc21c816307c2 0x28d414e892f06d6 0x440687390356 0x20041ff87f10792)) (q (w 0x1f842038809002e 0x73a042c57f100e 0x1bb404cc1390652 0x84c04a84250e1a) (w 0x1e5204ac0171002 0x1b0c2ef8095159a 0x159c042843b034e 0xe944038001101a)))) (q (q (q (w 0x5c40083ff0fe2 0x18043f084071012 0x101c40487ab005a 0x24f2016c0730fc2) (w 0x1ce39c816104e2 0x214c4ef894700cd 0xd44306819e810b 0xb1c0bc8113018a)) (q (w 0x27e40a9409583ee 0x2b4c11040c58c4a 0x158440440e9815a 0x4e207bc7e1080e) (w 0x5940fe870d0362 0x74c05680e50156 0x1fc401687390136 0x13c00b880107fe))) (q (q (w 0x2b6203880900d6 0x1bb40b2829f0679 0x3fe0168001101a 0x742ea86090385) (w 0x5bc0fe821903de 0x184c401870d0292 0x760bc824d0c6a 0x304081c1a902a5)) (q (w 0x18d43098429003a 0x58450d80b1049a 0x80c26d80ff073e 0xcb4396880b0ace) (w 0x440682c70a96 0x5e4250804f005a 0xe1c2d380171002 0x1fc444a841f0792)))))))) (q (q (q (q (q (w 0x2b4203880907fe 0xb843ca80f700d6 0x763f084071012 0x203401680950305) (w 0x74403849b0002 0x101c40480171002 0x5b406240958fc2 0x8740db80e90232)) (q (w 0x1fc400e80950f2a 0x1f8420383ff1012 0x7dc15c401d8e72 0x201c1638183012b) (w 0x440680171002 0xb843ca80bd005a 0x9242e48562815b 0xba410140f780d6))) (q (q (w 0x59407b849d02f2 0x201c26981cb015a 0x200417b8001101a 0x1e5405e802d002e) (w 0x743f8802b05c2 0x156c01585c8815b 0x400e82f701ef 0x107403540ff805a)) (q (w 0x1cb440382c70ac2 0x1e5400b880101fe 0xb4000880d05c2 0x41e16e807281ff) (w 0x201c0fb849d0115 0x2e43868919020e 0x3fc05880d701aa 0x20040168001101a)))) (q (q (q (w 0x60c1708795002e 0xd2056c01d015a 0x2b4404801d0112 0xf244bb80908113) (w 0x15cc09b817c81af 0xa2c03983b70856 0x201c38681d71312 0x1c421d81390162)) (q (w 0x2244008955038e 0xf24000880d148e 0x10043f880d70f2a 0x59400e80ad1012) (w 0x5344634071805a 0x1c4405853f053e 0x1e5416386ed02ca 0x202420087f101ae))) (q (q (w 0x4406801d015a 0x2ac47a4071805a 0x202420087f100e2 0x23e2038c01d015a) (w 0x34c429892f0446 0xbec51286430162 0x440682c70a9e 0x1ce0388213005a)) (q (w 0x5d451c86510811 0xa64405872d100e 0xf9c1a6880300e6 0x84c0168001101a) (w 0x202400b880100e2 0x6440f0806e8113 0x13bc03740ad8496 0x56c056807503fe))))) (q (q (q (q (w 0x147c21d823510f2 0x1cb4403862713be 0x227c36181dd1016 0x8fc42786310c72) (w 0x3640a4813b02ca 0x5c400808901aa 0xb1c2a782f71012 0x84c0168001101a)) (q (w 0x4e403c406f80e2 0x10bc523818d04e2 0x5240b284cd1016 0x4406873901aa) (w 0x1e60378071005a 0xd74376843514a9 0x4f41fc80b10113 0x2034163854f0e72))) (q (q (w 0x1e4038802d0002 0x1c3405c8088815b 0x153c52380ad0272 0xb4000880d058e) (w 0x39a03cc07900e2 0x1e44058089822e 0x1c2037c07100de 0x407b40798112)) (q (w 0x1e4404802d05ee 0x50438640799016 0x2b6064870c8113 0x46409c89190595) (w 0x181a07fc31f064e 0x80415d870d0876 0x229c4298067119e 0x299434686830c9a)))) (q (q (w 0xd7c1b1832f0752 0xb40fb806f0f2a 0x2034269854b093a 0x21432141078002) (w 0x46438682cd119e 0x1274083832701fe 0x5c0d9880103ee 0xb4000880d0e72)) (w 0xac403806f0f2a 0xdf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089056),(1,38388006967746290789048373),(3,100066162565253),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,2040039),(13,4361111770523534340076616561385513),(14,13422559284),(15,14429495348),(17,77076954001190550521184352),(21,1974473),(22,786496),(23,990902429477290097),(24,120960373202996),(25,16711860310),(26,13489799264),(27,59489565169092874325779411905010057288),(31,126457260597391),(32,16644644984),(34,16913072252),(38,72543629819166464190185525),(40,7932816107057980670048),(42,110510113611816),(43,138555109744760),(44,131956026753228),(45,110510113595432),(46,110510650499112),(47,896320791733747847),(48,900795251014271017),(50,1148540515157467333),(51,124826276857169123924820030),(52,515045019694647706352442474631),(53,136901613223976),(54,118210654445701),(55,1121514518205235296),(56,9127591988),(57,7932712494025014698016),(58,792724804889280552),(59,85771907293237),(60,1135025317087346784),(61,16980582593),(62,136352931708980),(64,38388006967746290789089311),(68,3204935189209333380633991508828180),(69,2576123542324171682469133957726216),(71,2576145825548512402421472335216657),(72,118210989965364),(73,76472601839425864340340789),(74,279805581116707001826910928918),(75,1966243),(76,1004420925075202144),(81,968361341596360756),(83,96723363809152954792321072),(85,10537312308),(86,968374535332823070),(87,9334998364980719419445),(89,1787965338030366724),(90,93095626984514193621164082),(91,14352044306644888551455),(93,11363716796102272688133),(95,440756830273768545390720196671),(98,64986552030362042471956612),(102,9445881522748598730967),(103,314474553264073912597447180310),(107,118210990366772),(109,69520983183700023686955061),(114,999917325649092740),(115,72543482182121698288730165),(116,1121514516997251124),(117,126038264890353077132386357),(118,140204444229672),(119,9408825884121255657629),(120,14698127381),(121,515036254871729991605453324304),(123,1144052860528959680),(125,89767428088344877858275366),(126,16174989398),(128,62870636581021727692275848),(129,968387730009636996),(132,16644751560),(138,51510160994871042077953842285075808293),(140,1080982120351064196),(141,1207024624592855044),(143,1148544363515273416),(146,25942836127355921462632722268036149248402267545620),(147,1441187618577842207),(151,747687707224186920),(153,14020088505352818434077),(156,1004420928095117408),(157,9664208929),(160,314471832295536066892524675092),(162,4686035998005518549021),(164,10603733025),(165,17047003262),(166,14430052445),(167,37782510824075525559132180),(168,140202162643094),(169,9798992004),(170,314471831225602389870454767636),(171,968374535332569121),(172,314470925933343350887830331423),(176,119860593524832),(177,999917325649158293),(178,10469515297),(179,314470019275912664308439752745),(180,106389641527147772424486943),(181,11074052136),(182,1121514518138241171),(184,1017921276784058409),(189,109961766772766),(193,16710533160),(194,1148549861341847756),(197,14352044306644888641580),(199,1035923583015108649),(201,864792845494951977),(202,314470925970277376929588224038),(203,7181353014),(206,9187446902900583858229),(208,140202162446495),(209,139104328851662),(210,1157562001888428096),(213,1121518367436030152),(215,4685968444011242233887),(217,16711606312),(218,14631420101),(219,136901614297140),(221,13577312601638340780073),(223,140204444229684),(224,1139530566922272969),(226,14020088509750529368109),(228,4575283464424686731308),(232,118210989990023),(233,101715899752500),(237,1139542661751562446),(238,11363757335096324431892),(242,38387453448309597328900127),(243,122609976516767),(250,257511175503508768520681955336),(253,792359307813599686294067552288),(258,314470925933361357588751745032),(261,945894393560854487196821544998),(263,136901614297128),(269,131954818023521),(270,12282388532),(271,1148554800620109876),(276,136902151184424),(279,1387141674136010772),(280,113263187828869),(285,139102315061300),(286,15385147558008749203476),(288,140204443435072),(300,47757255843221316504657968),(301,309519165960660268822827368477),(303,4464580473187998277652),(305,923345687764066357),(312,8043748802220925706402),(314,139104932601908),(318,9408979025201693687970),(319,131951194325124),(320,702644564997996597),(321,8855374014617151094836),(322,120409677684789),(323,14765154356),(324,292173496529775496914872295446),(333,11806208965891655467037),(334,122060556394658),(336,11363433064927097757716),(337,37783433282871452972195881),(339,14020088508101261893661),(340,314473646274736963220564008998),(342,103366442246196),(343,532377692803725957057456037941),(344,11806479192864413949969),(351,1567320846489067548),(363,2535581002713029497046704324870164),(364,118479379190005248588890142),(365,311992928758686608703401328670),(368,16711606324),(370,3416349),(373,131956228079773),(387,131951932645510),(388,14429184023),(389,131948912115776),(390,1491011),(391,139102315380893),(414,2576175535806817837663254319800352),(415,140202162643145),(420,1035941177416278150),(430,292173496603562474858977927190),(435,15385147560757058314260),(443,93998668456996079970009126),(446,9887819639268466335748),(447,14430118095),(466,16712081601),(477,1144052860529279168),(489,117661166739542),(518,138551887888481),(525,138003609215111),(530,1387177408264028189),(531,15385147558008749203492),(535,1139531116677685405),(539,124258304163973),(563,37783212016539602115731488),(581,118210789040275),(594,1080990367828746281),(598,69521167673658756234920070),(606,14765236371),(610,11806488226453558583313),(613,109964048474176),(615,1135039063399170220),(620,8194407950801318875095517702299680),(622,8855437076008326013128),(627,1391629878520086536),(632,1080995317645164718),(639,9335052418625903861922),(653,16711688244),(657,35365138975855109248172054),(686,136905372475575),(694,4686035998006323879967),(700,1441187618913329169),(702,1148536115969646727),(713,1153060609606656157),(721,38387453479834795660148768),(723,14430011540),(731,4686035998005652791327),(744,1787965337157812228),(750,3514653),(751,3547445),(760,3449113),(761,3514649),(767,262470492037476332793191841836),(768,136897519943744),(769,4686022490505305563183),(779,1769972931565568044),(781,1783483730447679532),(782,122408425186410819356295234),(783,1819512527466643500),(784,14430052373),(790,2150190453584585897409895756611588),(791,495223772970062885818844241973),(796,3547447),(797,1711436585663029340),(806,3547457),(807,3318087),(809,118211594215559),(810,139652943683742),(812,11806479210458210877493),(813,3318109),(818,7084252354570109820981),(819,900800198816596040),(822,3514721),(824,1040449725516660871),(827,4686035998005518434333),(828,3481959),(829,122060220391571),(831,968375087236694163),(836,3481969),(839,17114833145),(854,80273342496864),(859,36572293687334791498874900),(868,16980336836),(877,1134992872366907445),(899,703187724824897537175839735820),(912,38385793119740276307787798),(918,16980582641),(919,1787965339640979460),(921,3456759802610970293228846919682433648594952196),(927,1441221704109490207),(935,7379517371482253041727),(937,139654150996065),(990,11806425149670160670752),(1005,93696104915636158239940630),(1055,3383607),(1056,76775017788799556296884374),(1057,3416445),(1065,3383679),(1070,1148557009912430812),(1075,14056927926662725967904),(1076,1157565308677881920),(1088,2629943),(1092,139102315454665),(1096,7933005284632488460420),(1098,14765711508),(1100,1135039062661013700),(1103,3416373),(1105,112713432014995),(1107,3383655),(1109,14094508180),(1110,3121461),(1111,4612235510911798231069),(1112,11400650854583918886972),(1113,309521886338902304169849552916),(1118,14429618309),(1121,8191322731717166416004),(1123,314474553190408538990710325280),(1134,11363716799950899028004),(1143,14020097521899197399100),(1146,14430052500),(1147,309519165997544756919495245870),(1149,37783470270965980770877486),(1160,4686035998005652668447),(1161,105563586043937),(1164,120410952949910),(1168,636378258400646363513207726112),(1169,15790975927630359339028),(1175,14899929238),(1180,13422559319),(1186,9298059818841827450941),(1188,279808000370424893023302664236),(1191,968389382095757447),(1192,14020088509750529458235),(1197,8228216236355917185054),(1198,9298163434072474353694),(1206,1135026966958932116),(1208,314474553190408538990575878175),(1211,968389382095954055),(1215,139104932602039),(1222,314474553190408538990576066592),(1223,8228216240753963761694),(1224,17114800369),(1230,309520675531379683284700364822),(1234,968389382498754719),(1247,14610330271413866733609),(1249,16644636769),(1250,11437512786193771020319),(1251,11437445232199360462895),(1252,32702415028987521927355516847590045967915260461060),(1255,1076486768202145926),(1258,140204444229816),(1259,139104932602040),(1260,111225344855152483302244369),(1261,8486470663288422318214),(1271,14430027926),(1275,14765711556),(1276,118210789040263),(1278,14765670533),(1281,8486466154740724072582),(1284,124826276857168573564903465),(1293,118211594543254),(1295,139102650605716),(1298,292173496603584993957834391574),(1301,14020088505352482988085),(1306,14899929223),(1312,11363757332347545362452),(1315,139102650998985),(1322,14765711561),(1326,13960290502),(1327,11437553318590417379350),(1330,111225344864159681416273961),(1331,15348222528170928521238),(1342,139651399532641),(1353,16979828883),(1363,11437553330685716389941),(1365,114362699776135),(1372,140204444229815),(1373,14899929286),(1376,120960910508238),(1377,120960910549198),(1379,38387564200849226951163935),(1381,1144051207502807094),(1382,16711688375),(1385,14429757573),(1386,13490225300),(1387,1144035266060599393),(1390,138553297854620),(1397,108206203155103788065808425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bc404804d0125 0x1c439c80790056 0x2bc29b8170809b 0x1724501800d000a) (w 0x6cc015855b0646 0x1c401682f70002 0x1fc42008809002e 0xefc0b04005809a)) (q (w 0xa1426283370da6 0x201c501835f06c6 0x202400b802b0646 0x2a9c41f86430802) (w 0x440680050f2a 0x1c402687f1005a 0x18c406a8a5e800b 0x159c14c80eb00e6))) (q (q (w 0x4406872d1016 0x1fc41e4802d00e2 0x1f84203880907fe 0xf04034404d800a) (w 0x55c256892f0272 0x4840a4813b02ca 0x101c4048017005a 0x1f841ff87f10792)) (q (w 0x1a60268795000a 0x20c08081051129 0x107c4b8406f810e 0x3244fe80798e1a) (w 0x203424589ef02a6 0xffc3f883c90002 0x1343ca80050fc2 0x150c016829900d2)))) (q (q (q (w 0x32403c408380e2 0xd241cd8a1b053a 0x440687390106 0xf242038809002e) (w 0x143f083ff0fe2 0xa64034804d0f2a 0x1a60388543005a 0x36c04f81390111)) (q (w 0xb4000880d0dda 0x1fc41e4801700e2 0x1f84203880907fe 0x50203cc43b000a) (w 0x2034386846101e2 0x10ec038802d0002 0x286c03c80990107 0x1a40658a3513f2))) (q (q (w 0xb403882990a86 0x1f841ff87f10792 0x1360268795000a 0x287c54980a902a5) (w 0x134396880a80d3 0x143f084071012 0x2161e489da809b 0x19c2f8834f01b9)) (q (w 0xb3439f86430c8e 0x1cc3ca80c90e1a 0x1bb40b2809f052e 0xffc3f88071101a) (w 0x201c24d802d0002 0x202400b8801009a 0x2c400287e1080e 0x204056879480cf))))) (q (q (q (q (w 0x1a440582990006 0x4406808500ce 0xffc3f8802d00e2 0x101c40480171002) (w 0x13440380050fc2 0x10c15787948007 0x1fc41e480710196 0x201c269802d07fe)) (q (w 0x2004000880d009a 0x1f842038809002e 0x3ca021c003000a 0x168c1e2808f03d2) (w 0x1c340a48655059a 0x201c269849b005a 0x2004000880d009a 0xf2450d8a350876))) (q (q (w 0x1fc402189ef007e 0x101c404801707fe 0xc03b80050fc2 0x24640ed406780e2) (w 0x1340d1889500ce 0x1fc402183c91436 0x19e00287e107fe 0x20c17589191585)) (q (w 0x202c14c854300f2 0x10c4f78a1b00ce 0xf240268003146a 0x143f083ff0fe2) (w 0x27ba001c02d00e2 0xf242568005807a 0x31c0284043802e 0x27f409c831d0086)))) (q (q (q (w 0xc39c829d13ee 0xbdc1dd40438792 0x13600084f7005a 0x743ca82c706b9) (w 0x286c05880c902ca 0x10d40d186ed134a 0xf2401684f7009a 0x203400b88010a96)) (q (w 0x1b2021c0430002 0xac0b640298052 0xc01486ad011a 0xe4002404d8b4e) (w 0x27bc1aa804c800b 0x10c40380c102da 0xc01480050d5a 0x39404688408087))) (q (q (w 0x1361e485a713ee 0x1460b6835513dd 0x267437680691015 0x5c400854b06ba) (w 0x2c4406870d059a 0x30c3ca802d0292 0x4021804d00a2 0xa400286ad0e72)) (q (w 0x24400e40438006 0x10e00180050086 0xb1c0aa80d31449 0xc3c376404d8426) (w 0xb414c82971016 0x97c0cc805c80a3 0x36409d86b70e42 0xc8c028804d01aa)))))) (q (q (q (q (q (w 0xf2400180910a82 0xb1c02188090a8a 0x1360168001101a 0x202c08c8a1b0345) (w 0xac52a80e70052 0x1e5406b83c90006 0xa60218809009a 0x202401484070fc1)) (q (w 0x4ec0fa40298086 0x14c0bc849f0da6 0xb1c20387e100aa 0xf440089f90f2a) (w 0x202401480390ce2 0x440683c90086 0xa60018047005a 0x19fc13081df031d))) (q (q (w 0x67a01cc2250186 0x10e0fb849d01f6 0x11ac24083eb01b9 0xc8c0b888a70be2) (w 0x27c17f86430c8e 0x11c3768165052e 0xffc3f0854d0006 0x2034269802d03ee)) (q (w 0x5c400849d0002 0xa43f884011012 0x29941d48a5c809b 0xb42bc86490d12) (w 0x203426983ff0fc2 0x5c400849d0002 0xa43f884011012 0x5dc1d781c880a3)))) (q (q (q (w 0x1a24105850514ca 0x190c32488a710a6 0x19e24e84d303ee 0x2fc29d8323015d) (w 0xa54146806705fa 0x4ec0f2870d00a2 0xf401d80530da6 0xc0268a9302a6)) (q (w 0x201c269802d03ee 0xffc3f0880b0e5a 0x5c4008001101a 0xa43f884011012) (w 0x9c0128ad48077 0xffc3f080030076 0xd2012c0290fe2 0x1e5416381790086))) (q (q (w 0x4406802505c2 0x1f840168003008e 0x202400b880107fe 0x9601487f10802) (w 0x1f84012857f01ed 0x420083ff1012 0xa43f8802d05ee 0xc02e8938804b)) (q (w 0x9e01280290fe2 0x2f440480cf0305 0x1534016813b0802 0x440680290fe2) (w 0x158a01ac027004a 0x1ac15682870b22 0x1ab454986ed06ba 0x2f43f0805500b6))))) (q (q (q (q (w 0x1004404813b07fe 0xb416380351016 0xa43f8854d0006 0x9c0128001101a) (w 0x10040d988088007 0x1e5401280290fe2 0x185c16c40038006 0x12740bc8194804b)) (q (w 0xa60dc84f0804f 0x54008800b02a5 0x106c4e783f28017 0x462d785b10a66) (w 0x256a00ac2e708b6 0xa444a840358252 0x291c0c284fe8077 0x54a01ec0970792))) (q (q (w 0x3c0a940438182 0x9c2004c0130012 0x8c407788911146 0xd2007c009067e) (w 0x5a40924013827e 0x248c164866b0bba 0x108c14c814f047a 0x11e14c8664806b)) (q (w 0x612026c42f00b1 0x9f42da85710b26 0x1e7434787a080a3 0x146004805080a7) (w 0x1cb402cc0411385 0x19e52a821a80bb 0x1ae1c4885d14f9 0x27dc035818514f9)))) (q (q (q (w 0x49a035c009053a 0x154c0f489c51102 0x52c03a87170426 0x6cc4a78053102e) (w 0x194c00b806b007a 0x13201ec0050792 0x6bc15787090736 0x100c3f1879109a6)) (q (w 0x5c1948561041e 0x19c01e8a550792 0x17414e89f700d2 0xf6004841f00b2) (w 0xa0403b8a550109 0x5c1e4889513fa 0x107c01e8059009b 0x14e05c8288807b))) (q (q (w 0xf402bc0571385 0x5c08f806480bb 0x27dc14e806594fa 0x15b40bd406b8012) (w 0x27dc14e81e700d6 0x6142e4406b8012 0x1ac036c55b063a 0xbdc20f829d13ee)) (q (w 0x27dc036840d0012 0x2417b841f053a 0x7cc010873280e3 0x271c46e81dd057a) (w 0x18e42ef865905fe 0x84c2a182990c9a 0x84c2a980528043 0xf4038805c80a7))))))) (q (q (q (q (q (q (w 0x194c09782fe80e3 0x227c0ce8645000a 0x1e840ee80a5027e 0x26c10786f70296) (w 0x22544fe85611322 0x1c420f82990792 0x1c02002c42300ba 0x26c09f815503ce)) (q (w 0x27dc44a8561041e 0x15b42a18299053a 0x17420f80050012 0x2944a7819c800b) (w 0x1761e486e10e02 0xf4002814d0819 0x1ac2bf8056800b 0xf620f8a55083e))) (q (q (w 0x1f8a02bc9910309 0x295402c80170806 0x29543f6406b883e 0x14456b40718806) (w 0x2b1c0f3817a80e7 0x25dc02e407583ee 0x7dc0138ac700ea 0x27f418380670792)) (q (w 0xf2414e89f7112a 0x107c038807301ea 0x107c02640278012 0xf4002802700bb) (w 0x1032002c06b00b2 0x164002872d0056 0x134c12c4005807a 0x10ec40381e703ee)))) (q (q (q (w 0xa744fb8051101a 0x9e00480171002 0x83c26c80530f29 0x1c344068803100e) (w 0x10ec0f385610292 0x200414e89f700a2 0x1cb40138009002e 0x107c2bf82bf0cb6)) (q (w 0x1c32013c0f5000a 0x150c14c814103ce 0x2644406403d8876 0x2954011880c80a3) (w 0x26c4fb829d007a 0x9c4058009112a 0xe2011c005083e 0x10da006c017001a))) (q (q (w 0x8c02e402782d6 0x8c00288088047 0x8e26587aa800b 0x12f40ce855d12ee) (w 0xf2420f89fd009a 0x16dc0f387028073 0xe943d587b70f16 0x1420f89f70072)) (q (w 0x2420f829d0e5a 0x107c52a84ca8073 0xf6002807b0f56 0x1e4202ec5990775) (w 0x100c033c7ed0c5e 0x2b3420f8a5503ce 0x2420f89f7053a 0xb401c803d00ba))))) (q (q (q (q (w 0x29540324039800a 0xf600489f7053a 0x140168039083e 0xb602c8808800b) (w 0x2414e4005800a 0x16622381588073 0x1762a188b11481 0x196219842d0015)) (q (w 0x1ae14c85431319 0xa9404f84e71481 0x1ce004827080e3 0x39203ac0091185) (w 0x2414140778012 0x1ee004816280f3 0x2b02004c0090189 0xf2450d89190346))) (q (q (w 0x11a421f88f68103 0xed44ec81690376 0x20e24e812b03f2 0x1a603480c70101) (w 0x2c405c895b125d 0x19ec45e8074810f 0x4c381807b146a 0x332009c1291226)) (q (w 0x5203ac11f0b6a 0x10cc06d40158b7a 0x6d4005807b93ee 0x47c1e489ef02a2) (w 0xc040374089802e 0x4401f806115ba 0x2aec51a81ab09ba 0x27542de80170072)))) (q (q (q (w 0x5600b80148023 0x1ba201cc22913ad 0x20403480b106ba 0x1e440d782c70e12) (w 0xe43d3813f0366 0x5c3f1854b09a6 0xe6201802d0fd2 0x15842ad82290b91)) (q (w 0xb43f78039007f 0xe3c47d40398806 0xb0c51585850356 0x14c51286b5131e) (w 0x1e4410985530042 0x1584044820f0162 0x5c3f187e50f76 0xa6409f85430b32))) (q (q (w 0x1fb43f480ed0f4e 0xb400280390d1e 0x2bac55d40218806 0x68c31a84590cf2) (w 0x1a4058804d0fb6 0x12940d787090102 0x1f8c2a584d30042 0x100c3f4802d002e)) (q (w 0x1c2406480808073 0x25fc3d381f7158e 0x5c3f180390f22 0xb420180210fd2) (w 0xe403a87ee8073 0xe6201802d002e 0xc1c06088bd0ccd 0x51400d86e9010a)))))) (q (q (q (q (q (w 0x1f8c125821300ce 0x1363f687e9002e 0x1fbc0268acd0f21 0xa6443388ee809b) (w 0x1e9a030c543027e 0x1fa43f78061009a 0x15c008404d8fda 0x1ba404184330d9e)) (q (w 0x1a2433684250076 0x18d431b889f1086 0x84c2a987db0c62 0x543c88709000e) (w 0x5c3f187bb1572 0xf43f685430fd2 0x13404480b10b32 0x14941298790800f))) (q (q (w 0x161411681190c5a 0x210c21388bd0076 0x26c04e80a1107e 0x1ef416b86430c8a) (w 0x1e9c09f829908ce 0x1eec04480b1000e 0x1fa400b87e30fca 0xe402687ed0a86)) (q (w 0xb400284030042 0x34453340078006 0x1ac163805d01d6 0xa6410985670a9e) (w 0x5600b80748023 0x2aea010c1b30f15 0x68c0e08073072e 0x22241918a550d92)))) (q (q (q (w 0xfc00380398792 0x5a4012403b805a 0x4cc15381d911ee 0x19ac35a825104a6) (w 0x177c2b4856b0c62 0x1b8c21288af06ce 0x2954009809b05d6 0x92c186821311ea)) (q (w 0x1eb42a980870f5e 0x22b40994025802e 0x1b41ee403f884a 0x3e00782eb1576) (w 0x3b43d580250f6d 0x1a3c2cc8005067e 0x9601680070076 0xe142d98029099d))) (q (q (w 0x11e41b185310576 0x2b4c02d802706ba 0x257449780770162 0x205437a855300a6) (w 0xc8c47a8599002e 0xcfc52a82eb0db6 0x5ac03b40278d1e 0x12dc23484790876)) (q (w 0x1ad417f8a2b0a02 0x8f42ef86450cd6 0xbac36d802703ba 0x23d41918a550136) (w 0x9e09f833f0d1e 0xcfc076868f001d 0x9c000400f8792 0x1c01d8005004a))))) (q (q (q (q (w 0x3b40104025805a 0x1a3c0d9879e8043 0x4341d68468804f 0x7b413d82db006a) (w 0x19ac2ee82ff01f2 0x53c1b389230c8a 0x3c18686e1013e 0xf9c0cb85990366)) (q (w 0x150c09f84670532 0x940108001004e 0xb4003803b000a 0x179403f811a8003) (w 0x9fc0c580710032 0x19ec38381c50162 0x177405386b5125e 0x19142ef845b0afa))) (q (q (w 0x109401f87111246 0x14c04f814f06ce 0x3c3cd86f10426 0x4fc2a182990366) (w 0x204440c88071052 0x1a3c07680010f66 0x1c00b80050076 0x170c0c94001805a)) (q (w 0x3e12585610ab6 0x19e4221846b006d 0x148c31a8377016a 0x153c109834d0fb6) (w 0x6624e817909a6 0x12c05d85210409 0x193c00c872f02be 0x84c150861f0c36)))) (q (q (q (w 0xb3c0bc824b061a 0x1274269816705a6 0x282418487da8033 0x1bd2010c54f107e) (w 0xf9c47a8019060e 0x1c541e4894f1042 0x2054010862300b2 0xbac37a4019802e)) (q (w 0x6404d809f112a 0x16438a83c9134a 0x3c4188017102a 0x1c016834d0616) (w 0x3e01686010002 0x26944a782eb005d 0x5142db86ef0e1e 0x661e48213102e))) (q (q (w 0x12e408a861d06ed 0x18ec2c082350c3e 0x180c3548623059e 0x159c01081670546) (w 0x92c186821309a6 0x154c24e81790a86 0xc1c1bf8aaa8043 0xfc37b802585d6)) (q (w 0x23d41918479096e 0x64010814b007a 0xd341858213002e 0x1c01680050c42) (w 0x3e001800f0002 0x5c3d68acd0f2d 0x1edc136879e8033 0x23d2010c5610072)))))))) (q (q (q (q (q (q (w 0x9652a8323004a 0x5740af86751391 0xd9c2968215042e 0x9437081450cee) (w 0x172404d826d061a 0x65c2b0855b11ea 0x134c2a5857f07ce 0xd341858019093a)) (q (w 0x6456587b88033 0x9b43d540198042 0x3c00c87950ac2 0x3e0008007005a) (w 0xbdc2ad80390b91 0x3e007802d000e 0x1744059804901b9 0x7c44df85ff00c6))) (q (q (w 0xeb44a4401983d6 0x11e425b85090a0a 0x8624e815b02ba 0x14ac0bb88f7007d) (w 0x6401088b30336 0x3e407080e301be 0x1a142ee81690e0e 0x248c2f7860f0cd6)) (q (w 0x1b8c023870306ce 0xc8c01281a10136 0x1ebc3d1801311ea 0x150c2b085bd0326) (w 0x156c0d2849d10d2 0x9041a6830b0b32 0x38407180208027 0x227c34480f9045e)))) (q (q (q (w 0x7dc322864905ca 0x1f5c37a871503f6 0x1b6c00b88151052 0x1794025837c8033) (w 0x43405b80dd08d2 0x3e414d82b10216 0x19b4322814f0e0e 0x1bc438885f30bba)) (q (w 0x6416b8923047a 0x940d0809b0db6 0x16d42cc88f50646 0x64c09f855b1242) (w 0xc00982f70ac2 0x1c0028001001e 0xb41d28001805a 0x1c3d584cb000f))) (q (q (w 0x1fb40088790800f 0x443ca400f8fde 0x3c201880d1016 0xf242b0872d041e) (w 0x17c131800a801f 0x21448c8a1b03ce 0x32415d892f13de 0x150c14c8709118e)) (q (w 0x100c3f787ed0ada 0x1cb41e48017027e 0xbdc00785610326 0x4e40f3807a8017) (w 0x1c34064892f13de 0x161435a864d0e7e 0x202c2b385430532 0x1cb40c9800b101a))))) (q (q (q (q (w 0xbdc00b83c90ac2 0x40168005001e 0xb40008991000e 0x140158000800b) (w 0x1602081090003 0xca003c3fb07a5 0xc1fd80050002 0x161fd80028003)) (q (w 0x4005c4050005 0xcec02a835e8003 0x3e00083230122 0xd7a008c0010305) (w 0xc8c048833b03a2 0x6602280138002 0x6dc074800d0011 0x3c4e14009843a))) (q (q (w 0x2c00888090022 0x1cb40098014801b 0x56005802c801f 0x1e4405882c70129) (w 0x2b1c38482e10102 0x1e9c3f487e303ee 0x3c00980170fde 0x244c20180010e5a)) (q (w 0x8600083c90476 0x7dc04580090f29 0x5944008807009e 0x843f0880d0f56) (w 0x8ec396800f094a 0xf2400a80170026 0x26000800d0032 0x6400482750029)))) (q (q (q (w 0x1f408440098002 0x2e00080090016 0x2c00480050065 0x2e20188008013) (w 0x1d4a006c001003d 0x10c256400f9322 0x40c03240198036 0x41e480310146)) (q (w 0x1ba4211833c8037 0x2444384801b128a 0x4fc3c887e302f2 0x5c2bf80030806) (w 0x5400680110026 0x3c02840038012 0x252007c003002a 0x7e3a787090172))) (q (q (w 0x116c00d807712d9 0x1fa408f813f003e 0x5c2bf87ef0fc2 0x100c00e401b8792) (w 0x1f8a00dc0010036 0x100c3ca401d8016 0x7400d801f8f22 0x34001800f002e)) (q (w 0x5400480130022 0x3e00880148007 0x1bac23c84b704b5 0xf7405581d3083e) (w 0x1e444c85371156 0x242bf83230ac2 0x1c00087f9002a 0x3c07e87f1027e)))))) (q (q (q (w 0xe9401140038006 0x1e00180150056 0x1fbc48880190e11 0xc2c0df81790fc2) (w 0xf2400b87a70fc6 0x3420180118002 0x6e00480150026 0xaa416a80190e19)) (q (w 0x5e400d880709a6 0x4c252800d0792 0x242b38015002e 0x3400880170016) (w 0x2600480150026 0x6c000821f1019 0xc00780070012 0x1e009801f002a))) (w 0x1ea4000851b0029 0xb840028003000e 0x1002a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h106 h112 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543418 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4134 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1216,(R u44 (R u12 Z2233 12) 44),Z3458⟩,⟨Z401,(R u85 Z1487 85),Z2615,Z3823⟩,⟨Z708,Z1637,Z2875,Z3965⟩,⟨Z969,(R u101 Z1932 101),(R Z3179 u64 64),Z4044⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1271 121),Z2339,Z3525⟩,⟨(R u12 Z473 12),Z1517,Z2657,Z3862⟩,⟨Z777,Z1751,(R u57 Z2916 57),Z3985⟩,⟨(R Z1015 u28 28),(R u101 Z1998 101),(R Z3235 u64 64),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R Z1336 u122 122),Z2388,Z3613⟩,⟨Z551,Z1557,(R u114 Z2791 114),Z3885⟩,⟨Z797,Z1809,(R u57 Z2950 57),Z4007⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,Z3301,Z4084⟩⟩,⟨⟨(R Z191 u76 76),(R Z1390 u123 123),(R Z2432 u112 112),Z3742⟩,⟨Z621,Z1584,Z2838,Z3945⟩,⟨(R Z906 u50 50),(R (R Z1869 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4024⟩,⟨(R u85 Z1168 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3341,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4138 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1223,(R u44 (R Z2244 u42 42) 44),Z3488⟩,⟨Z405,Z1496,Z2620,Z3829⟩,⟨Z723,Z1650,(R Z2885 u64 64),Z3969⟩,⟨Z981,(R u101 Z1937 101),(R Z3184 u64 64),Z4049⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1282,(R Z2355 u42 42),Z3568⟩,⟨(R u106 Z503 106),Z1521,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨(R u12 Z784 12),(R u114 (R u106 Z1755 106) 114),(R u57 Z2923 57),Z3990⟩,⟨Z1023,Z2011,Z3245,Z4069⟩⟩,⟨⟨(R u12 Z149 12),(R Z1340 u122 122),Z2398,Z3617⟩,⟨Z557,Z1561,(R u114 Z2796 114),Z3900⟩,⟨Z830,Z1814,(R u57 Z3003 57),Z4011⟩,⟨(R u21 Z1086 21),(R u121 (R u106 Z2093 106) 121),(R Z3314 u112 112),Z4090⟩⟩,⟨⟨Z288,Z1424,(R Z2459 u64 64),Z3758⟩,⟨Z645,Z1591,Z2850,Z3949⟩,⟨(R u114 Z924 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z4030⟩,⟨Z1182,(R u44 Z2175 44),Z3380,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,(R u101 Z2307 101),Z3510⟩,⟨(R u65 Z440 65),Z1507,(R (R Z2642 u116 116) u123 123),Z3835⟩,⟨Z749,(R u37 (R u1 Z1677 1) 37),Z2899,Z3977⟩,⟨Z988,(R u37 Z1969 37),Z3200,Z4053⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R Z1310 u28 28),(R u106 Z2372 106),Z3574⟩,⟨Z512,Z1539,(R u101 (R u85 Z2742 85) 101),Z3877⟩,⟨(R u12 Z789 12),Z1787,(R u121 Z2939 121),Z3994⟩,⟨(R Z1038 u116 116),Z2028,(R Z3262 u123 123),Z4074⟩⟩,⟨⟨Z164,(R Z1364 u28 28),Z2420,Z3649⟩,⟨(R u12 Z566 12),Z1569,Z2806,Z3908⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z1836 44),(R u57 Z3013 57),Z4015⟩,⟨Z1128,(R u121 Z2106 121),Z3321,Z4096⟩⟩,⟨⟨Z334,Z1431,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3764⟩,⟨Z656,Z1597,Z2855,Z3957⟩,⟨Z930,(R u101 Z1894 101),(R u121 Z3132 121),Z4034⟩,⟨Z1195,Z2214,Z3434,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4154,Z35,Z35⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3519⟩,⟨Z455,Z1513,Z2652,Z3858⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),(R Z2908 u116 116),Z3981⟩,⟨Z1002,(R u101 Z1987 101),Z3211,Z4059⟩⟩,⟨⟨(R u65 Z116 65),(R Z1314 u28 28),(R Z2379 u112 112),Z3579⟩,⟨(R u12 Z518 12),Z1552,Z2767,Z3881⟩,⟨Z793,Z1799,(R u121 Z2943 121),(R Z4000 u112 112)⟩,⟨(R u85 Z1060 85),Z2044,Z3294,Z4078⟩⟩,⟨⟨Z180,Z1370,Z2426,Z3668⟩,⟨(R u44 (R u12 Z578 12) 44),Z1577,Z2815,Z3941⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1865 u108 108) u116 116),(R (R Z3074 u28 28) u64 64),Z4019⟩,⟨(R u21 Z1140 21),(R u106 Z2152 106),Z3328,Z4100⟩⟩,⟨⟨Z353,(R Z1441 u76 76),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3789⟩,⟨Z694,(R (R Z1628 u28 28) u64 64),Z2862,Z3961⟩,⟨Z945,Z1905,(R u121 Z3144 121),Z4038⟩,⟨Z1201,(R (R Z2221 u108 108) u123 123),Z3447,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4135 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1219,(R u44 (R u12 Z2241 12) 44),Z3460⟩,⟨Z402,(R u85 Z1488 85),Z2616,Z3826⟩,⟨Z710,Z1638,(R Z2880 u64 64),Z3966⟩,⟨Z971,(R u101 Z1933 101),(R Z3180 u64 64),Z4046⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1274 121),Z2345,Z3563⟩,⟨Z491,Z1518,Z2665,Z3864⟩,⟨(R u12 Z778 12),(R u114 (R u106 Z1752 106) 114),(R u57 Z2918 57),Z3986⟩,⟨Z1017,(R u101 Z1999 101),(R Z3236 u64 64),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R Z1337 u122 122),Z2390,Z3614⟩,⟨Z554,Z1558,(R u114 Z2792 114),Z3886⟩,⟨Z805,Z1810,(R u57 Z2953 57),Z4008⟩,⟨(R u21 Z1077 21),Z2056,Z3303,(R Z4085 u112 112)⟩⟩,⟨⟨Z265,(R Z1391 u123 123),(R Z2433 u112 112),Z3747⟩,⟨Z622,Z1586,Z2839,Z3946⟩,⟨(R Z908 u50 50),(R (R Z1870 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122),(R Z4025 u112 112)⟩,⟨(R u85 Z1169 85),(R (R u106 Z2168 106) u122 122),Z3357,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4139 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1225,Z2276,Z3495⟩,⟨(R u1 Z408 1),Z1500,Z2636,Z3830⟩,⟨Z736,Z1651,Z2887,Z3971⟩,⟨Z982,(R u101 Z1939 101),Z3186,Z4050⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,(R u106 Z2361 106),Z3569⟩,⟨(R u106 Z504 106),Z1527,(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨Z786,(R u114 Z1757 114),(R u57 Z2925 57),Z3991⟩,⟨Z1027,Z2019,Z3252,(R Z4070 u112 112)⟩⟩,⟨⟨(R u12 Z155 12),Z1341,Z2401,Z3618⟩,⟨Z558,Z1562,(R u114 Z2797 114),Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R u57 Z3010 57),Z4012⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),(R Z3316 u112 112),Z4092⟩⟩,⟨⟨Z289,Z1425,Z2488,Z3759⟩,⟨Z647,Z1592,Z2851,Z3951⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),(R u57 Z3112 57),Z4031⟩,⟨Z1189,(R u44 Z2179 44),Z3388,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3512⟩,⟨(R u65 Z441 65),Z1510,(R (R Z2644 u116 116) u123 123),Z3839⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),Z2900,Z3978⟩,⟨Z989,(R u37 Z1974 37),(R Z3205 u122 122),Z4055⟩⟩,⟨⟨(R u1 Z89 1),(R Z1311 u28 28),(R u106 Z2373 106),Z3575⟩,⟨(R u12 Z513 12),Z1545,(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨(R u12 Z790 12),Z1796,(R u121 Z2940 121),Z3997⟩,⟨(R Z1041 u116 116),Z2030,(R Z3263 u123 123),Z4075⟩⟩,⟨⟨Z174,(R Z1365 u28 28),Z2421,Z3651⟩,⟨(R u44 (R u12 Z569 12) 44),Z1571,Z2811,(R Z3909 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,(R u57 Z3014 57),Z4016⟩,⟨(R u21 Z1131 21),(R u121 Z2109 121),Z3322,Z4097⟩⟩,⟨⟨Z335,Z1433,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3784⟩,⟨Z660,Z1601,Z2856,Z3958⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z3137 121),Z4035⟩,⟨Z1197,(R (R Z2217 u108 108) u123 123),Z3437,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4155,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3521⟩,⟨Z459,Z1514,Z2653,Z3859⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),(R Z2911 u116 116),Z3982⟩,⟨(R Z1011 u28 28),(R u101 Z1995 101),(R Z3232 u64 64),Z4061⟩⟩,⟨⟨(R u65 Z117 65),Z1316,Z2382,Z3598⟩,⟨(R u12 Z520 12),Z1553,Z2768,Z3882⟩,⟨(R u12 Z794 12),Z1800,(R u121 Z2944 121),Z4003⟩,⟨(R u85 Z1062 85),Z2047,Z3295,Z4079⟩⟩,⟨⟨Z183,Z1372,Z2427,Z3670⟩,⟨(R u44 (R u12 Z583 12) 44),Z1579,Z2824,Z3942⟩,⟨Z883,(R Z1866 u108 108),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4020⟩,⟨(R u21 Z1145 21),(R u106 Z2161 106),Z3331,Z4101⟩⟩,⟨⟨Z359,(R u21 Z1461 21),Z2607,Z3792⟩,⟨Z697,(R (R Z1629 u28 28) u64 64),Z2863,Z3962⟩,⟨Z946,(R u37 Z1907 37),(R u121 Z3150 121),Z4040⟩,⟨Z1202,(R u44 (R u12 Z2230 12) 44),Z3452,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1220,(R u44 (R u12 Z2242 12) 44),Z3465⟩,⟨Z403,(R u85 Z1490 85),Z2618,Z3827⟩,⟨Z712,Z1639,(R Z2881 u64 64),Z3967⟩,⟨Z972,(R u101 Z1934 101),(R Z3181 u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1277 121),(R Z2351 u42 42),Z3564⟩,⟨(R u106 Z492 106),Z1519,Z2666,Z3866⟩,⟨Z780,(R u106 Z1753 106),(R u57 Z2919 57),Z3987⟩,⟨Z1018,(R u101 Z2000 101),Z3239,Z4066⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u122 122),Z2391,Z3615⟩,⟨Z555,Z1559,Z2793,Z3898⟩,⟨Z806,Z1811,(R u57 Z3000 57),Z4009⟩,⟨(R u21 Z1078 21),(R Z2058 u112 112),Z3305,(R Z4086 u112 112)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1393 u123 123),(R u44 Z2442 44),Z3752⟩,⟨(R Z643 u5 5),Z1587,Z2840,Z3947⟩,⟨Z921,(R u37 Z1875 37),Z3105,Z4027⟩,⟨(R u85 Z1170 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3372,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4140 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1226,(R u37 Z2285 37),Z3508⟩,⟨(R u65 Z434 65),Z1501,Z2639,Z3832⟩,⟨Z740,Z1659,Z2888,(R Z3972 u112 112)⟩,⟨Z983,Z1957,Z3187,Z4051⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4165,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1296,(R u106 Z2362 106),Z3570⟩,⟨(R u106 Z505 106),Z1533,(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨Z787,(R u114 (R u106 Z1758 106) 114),(R u57 Z2927 57),Z3992⟩,⟨Z1029,Z2025,(R Z3258 u123 123),Z4072⟩⟩,⟨⟨(R u12 Z158 12),(R Z1362 u28 28),Z2402,Z3619⟩,⟨(R Z559 u76 76),Z1563,(R u114 Z2798 114),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),Z1818,(R u57 Z3011 57),Z4013⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3317,Z4093⟩⟩,⟨⟨(R Z323 u5 5),Z1427,(R u121 (R u114 Z2516 114) 121),Z3762⟩,⟨Z648,Z1595,Z2853,(R Z3952 u112 112)⟩,⟨(R u114 Z927 114),(R u101 Z1890 101),(R u57 Z3117 57),Z4032⟩,⟨Z1191,Z2207,Z3432,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3515⟩,⟨(R u65 Z446 65),Z1511,(R (R Z2645 u116 116) u123 123),Z3841⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),Z2901,Z3979⟩,⟨Z990,(R u101 Z1985 101),(R Z3207 u122 122),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1312 u28 28),(R u106 Z2374 106),Z3577⟩,⟨(R u12 Z515 12),Z1549,(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨Z791,Z1797,(R u121 Z2941 121),Z3998⟩,⟨(R u21 Z1044 21),Z2031,Z3291,Z4076⟩⟩,⟨⟨Z177,(R Z1366 u28 28),Z2424,Z3661⟩,⟨(R u44 (R u12 Z572 12) 44),Z1572,Z2812,Z3912⟩,⟨(R u85 (R u65 Z868 65) 85),Z1848,(R u57 Z3015 57),Z4017⟩,⟨(R u21 Z1132 21),(R u106 Z2148 106),Z3325,Z4098⟩⟩,⟨⟨Z344,Z1435,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3786⟩,⟨Z671,Z1603,Z2858,Z3959⟩,⟨Z941,(R u101 Z1898 101),(R u121 Z3138 121),Z4036⟩,⟨Z1199,(R (R Z2219 u108 108) u123 123),Z3439,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1265 121),Z2325,Z3522⟩,⟨(R u12 Z462 12),Z1515,Z2654,Z3860⟩,⟨Z775,(R u106 Z1749 106),(R u57 Z2914 57),Z3983⟩,⟨(R Z1013 u28 28),(R u101 Z1996 101),(R Z3233 u64 64),Z4062⟩⟩,⟨⟨(R u65 Z118 65),Z1317,Z2385,Z3608⟩,⟨(R u12 Z522 12),Z1554,(R Z2778 u50 50),Z3883⟩,⟨(R u12 Z795 12),Z1801,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩,⟨(R u85 Z1066 85),Z2049,Z3297,Z4080⟩⟩,⟨⟨Z186,Z1375,(R Z2429 u112 112),Z3726⟩,⟨(R (R u12 Z586 12) u28 28),Z1580,Z2829,Z3943⟩,⟨Z894,(R Z1867 u116 116),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4021⟩,⟨(R u85 Z1156 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3337,Z4102⟩⟩,⟨⟨Z363,(R u85 Z1475 85),Z2612,Z3817⟩,⟨Z704,(R (R Z1631 u28 28) u64 64),Z2869,Z3963⟩,⟨Z954,(R u37 Z1909 37),Z3155,(R Z4041 u112 112)⟩,⟨Z1213,(R u44 Z2231 44),Z3454,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4137 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1222,(R u44 (R u12 Z2243 12) 44),Z3467⟩,⟨Z404,(R u85 Z1493 85),Z2619,Z3828⟩,⟨Z720,Z1645,(R Z2884 u64 64),Z3968⟩,⟨Z980,(R u101 Z1936 101),(R Z3182 u64 64),Z4048⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1280 121),(R Z2352 u42 42),Z3566⟩,⟨(R u106 Z495 106),Z1520,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨(R u12 Z783 12),(R u114 Z1754 114),(R u57 Z2922 57),Z3988⟩,⟨Z1020,Z2009,Z3240,Z4067⟩⟩,⟨⟨Z141,(R Z1339 u122 122),Z2392,Z3616⟩,⟨Z556,Z1560,Z2795,Z3899⟩,⟨(R (R Z829 u76 76) u112 112),Z1813,(R u57 Z3001 57),Z4010⟩,⟨(R u21 Z1080 21),(R Z2061 u112 112),Z3308,Z4089⟩⟩,⟨⟨Z284,Z1421,(R u44 Z2448 44),Z3756⟩,⟨(R Z644 u5 5),Z1589,Z2849,Z3948⟩,⟨(R u114 Z922 114),(R u37 Z1879 37),(R u57 Z3106 57),Z4028⟩,⟨(R u85 Z1171 85),Z2170,Z3378,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,(R u101 Z2304 101),Z3509⟩,⟨(R u65 Z437 65),Z1504,(R (R Z2641 u116 116) u123 123),Z3833⟩,⟨Z747,(R u37 (R u1 Z1672 1) 37),Z2893,Z3974⟩,⟨Z985,Z1958,Z3198,Z4052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4166,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1309 u28 28),Z2365,Z3572⟩,⟨(R Z506 u76 76),Z1537,(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨(R u12 Z788 12),Z1765,(R u57 Z2929 57),Z3993⟩,⟨(R Z1037 u116 116),Z2027,(R Z3260 u123 123),Z4073⟩⟩,⟨⟨(R u12 Z161 12),(R Z1363 u28 28),Z2404,Z3620⟩,⟨(R Z562 u76 76),Z1566,Z2803,Z3906⟩,⟨(R u21 (R u1 Z847 1) 21),(R u44 Z1827 44),(R u57 Z3012 57),Z4014⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3318,Z4095⟩⟩,⟨⟨Z331,Z1429,(R u114 Z2586 114),Z3763⟩,⟨Z651,Z1596,Z2854,Z3954⟩,⟨(R u114 Z929 114),(R u101 Z1891 101),(R u57 Z3118 57),Z4033⟩,⟨Z1193,Z2211,Z3433,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3517⟩,⟨(R u65 Z447 65),Z1512,(R Z2646 u123 123),Z3854⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R Z2906 u116 116),Z3980⟩,⟨Z996,(R u101 Z1986 101),(R Z3209 u122 122),Z4058⟩⟩,⟨⟨(R u1 Z104 1),Z1313,Z2375,Z3578⟩,⟨(R u12 Z517 12),Z1550,Z2753,Z3880⟩,⟨Z792,Z1798,(R u121 Z2942 121),(R Z3999 u112 112)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2043,Z3292,Z4077⟩⟩,⟨⟨Z179,Z1369,Z2425,Z3663⟩,⟨(R u44 (R u12 Z574 12) 44),Z1573,Z2813,Z3915⟩,⟨(R u85 (R u65 Z873 65) 85),Z1851,Z3052,Z4018⟩,⟨(R u21 Z1133 21),(R u106 Z2150 106),Z3327,Z4099⟩⟩,⟨⟨(R Z349 u69 69),Z1438,(R (R u114 Z2592 114) u122 122),Z3787⟩,⟨Z692,Z1606,Z2859,Z3960⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z4037⟩,⟨Z1200,(R (R Z2220 u108 108) u123 123),Z3446,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),Z2329,Z3524⟩,⟨(R u12 Z471 12),Z1516,Z2656,Z3861⟩,⟨Z776,(R u114 Z1750 114),(R u57 Z2915 57),Z3984⟩,⟨(R Z1014 u28 28),(R u101 Z1997 101),(R Z3234 u64 64),Z4063⟩⟩,⟨⟨(R u65 Z127 65),Z1328,Z2386,Z3610⟩,⟨Z550,Z1556,(R u114 Z2790 114),Z3884⟩,⟨(R u12 Z796 12),Z1808,(R u57 Z2947 57),Z4006⟩,⟨(R u85 Z1069 85),Z2050,Z3299,Z4083⟩⟩,⟨⟨(R Z188 u76 76),(R Z1389 u123 123),(R Z2431 u112 112),Z3730⟩,⟨Z619,Z1582,Z2837,Z3944⟩,⟨Z897,(R (R Z1868 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4022⟩,⟨(R u85 Z1166 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3339,Z4104⟩⟩,⟨⟨Z365,(R u85 Z1482 85),Z2613,Z3820⟩,⟨Z706,(R (R Z1632 u28 28) u64 64),Z2872,Z3964⟩,⟨Z956,(R u37 Z1915 37),Z3158,Z4043⟩,⟨Z1214,(R u44 (R u12 Z2232 12) 44),Z3456,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
