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
private def s2544160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211583) (lf 57349) (lf 57349)) (node (lf 56627600613383) (lf 15772418144) (lf 56627600613383) (lf 56627600613383)) (lf 106115691421873) (lf 1153045214430625952)) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 936859236700815496) (lf 69826572574767)) (node (node (lf 118208171532435) (lf 10604077086) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447573) (lf 123709085556881) (lf 8389615707)) (node (node (lf 8191075032088930599054) (lf 139650057355316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 95509714830349899919622172) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 16913358972) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 131407143297191)) (node (node (lf 113810124955783) (lf 85771570872336) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 7315628109) (lf 62129856716849)) (node (node (lf 270345) (lf 1597603) (lf 270345) (lf 270345)) (lf 105015642841239) (lf 14765670596) (lf 114852565098911132447113276)) (node (node (lf 4362346525) (lf 109964048269376) (lf 4362346525) (lf 4362346525)) (lf 139100905906333) (lf 1826911) (lf 3375385))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532077) (lf 13758963909) (lf 1646761)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 7449747535) (lf 1007715)) (node (node (lf 981886983952621714) (lf 16912449571) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 8120967255) (lf 140204578824415)) (node (node (lf 123705863938193) (lf 15435874371) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672799) (lf 123710025162959) (lf 3227941))) (node (node (node (lf 4899020805) (lf 3375473) (lf 4899020805) (lf 4899020805)) (lf 11879686285) (lf 127007083520135) (lf 68727060930605)) (node (node (lf 10537312403) (lf 131951865233436) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 62127843434569) (lf 8523817079)) (node (node (lf 8117288054694580748428) (lf 136350717116456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 16846135515) (lf 141304224751857)) (node (node (lf 10773096719422698307588) (lf 13422649416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015642808479) (lf 9371950412022486253726) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 1613989)) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 1679555) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 138549069316126) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 8855446076609906966728) (lf 17114833147)) (node (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 103916399665309) (lf 139103053766813) (lf 3416479))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508168) (lf 138554572243056) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 9445602264933327044768) (lf 1892553)) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 32437673631771) (lf 14362632278) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 14765555860) (lf 1153060609606910140)) (node (node (lf 53330676293661) (lf 12885778496) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 69825498701903) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 1679557) (lf 16711753897)) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 7449731087) (lf 811059)) (node (node (lf 85837127663781805736230924) (lf 98967321215016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116998273120764072) (lf 991319) (lf 1153061708313116862)) (node (node (lf 1335331) (lf 1925315) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 123710025097375) (lf 3375401))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 8486430125394151096454) (lf 16175177933)) (node (node (lf 12147990677) (lf 10603487262) (lf 12147990677) (lf 12147990677)) (lf 12148170899) (lf 53331750363153) (lf 8523800679)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 14967070875) (lf 141304224686273)) (node (node (lf 99517145063557) (lf 138551887888456) (lf 99517145063557) (lf 99517145063557)) (lf 7084410014100092207262) (lf 12986944728738600452128) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 136354877866086) (lf 127005338427527) (lf 127005338427527)) (lf 106115557171377) (lf 61029808136231)) (node (node (lf 17043571204103) (lf 3539325) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 1794255) (lf 140203773452463)) (node (node (lf 963870386419851410) (lf 12080021539) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 1761491) (lf 17114816699)) (node (node (lf 35736342749213) (lf 12214689846) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 139103322218701) (lf 3490055))) (node (node (node (lf 11074183301) (lf 3473751) (lf 11074183301) (lf 11074183301)) (node (lf 11879653543) (lf 139654889193596) (lf 11879653543) (lf 11879653543)) (lf 581699) (lf 16175128745)) (node (node (lf 6493974569610265067656) (lf 13087408144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 13758931085) (lf 16174948529)) (node (node (lf 87421711769747) (lf 15436374118) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 103367511432038389123694614) (lf 2089087)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211743) (lf 69825364451359) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 56630151028807) (lf 909419)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 8855301943827497320616) (lf 14027448463) (lf 2056403)) (node (node (lf 121508719730843) (lf 13087604776) (lf 121508719730843) (lf 121508719730843)) (lf 94905178124558541550665754) (lf 991305) (lf 141304359002337)) (node (node (lf 811043) (lf 16644595832) (lf 811043) (lf 811043)) (lf 106115691372703) (lf 140202699612319) (lf 3506473))) (node (node (node (lf 756683911430455428) (lf 3506547) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 4899528713) (lf 16980484269)) (node (node (lf 3691175955) (lf 100066161770526) (lf 3691175955) (lf 3691175955)) (lf 1482805) (lf 123709085573321) (lf 7986798647)) (node (node (lf 86441664369572614550798358) (lf 117659824472116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 1810525) (lf 141303956119745)) (node (node (lf 11611185285) (lf 14362173526) (lf 11611185285) (lf 11611185285)) (lf 1581121) (lf 141302345490593) (lf 3359031)))) (node (node (node (node (lf 873787397950718084) (lf 3293511) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 16108052592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728417) (lf 13208400242012120989734)) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 188437) (lf 12885426211) (lf 188437) (lf 188437)) (lf 11437512780695877238806) (lf 14430134419) (lf 14020088513050675347548)) (node (node (lf 35736342749201) (lf 138550679928886) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472861) (lf 14832738461) (lf 3522833))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 1630403) (lf 1974473)) (node (node (lf 7674638256168252850312) (lf 126453501706256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 8707854109071898083468) (lf 958563)) (node (node (lf 837756402579759250) (lf 16107044899) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 118211594469526) (lf 14093884496544902398014)) (node (node (lf 106113677910161) (lf 14362001475) (lf 106113677910161) (lf 106113677910161)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3359007))) (node (node (node (lf 2751537159) (lf 3342701) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 118211393167559) (lf 1925347)) (node (node (lf 1946329093) (lf 117658213859356) (lf 1946329093) (lf 1946329093)) (lf 1466419) (lf 16040845519) (lf 137454121795762)) (node (node (lf 121506840682637) (lf 126455112319016) (lf 121506840682637) (lf 121506840682637)) (lf 12819325083) (lf 6241869851) (lf 141304358969537)) (node (node (lf 1859747) (lf 17047249022) (lf 1859747) (lf 1859747)) (lf 140200686117023) (lf 140202699514015) (lf 3244331))) (node (node (node (lf 900812294115631236) (lf 3408249) (lf 900812294115631236) (lf 900812294115631236)) (lf 7449485359) (lf 110514274869385) (lf 69826572574823)) (node (node (lf 5838921751) (lf 109961766567966) (lf 5838921751) (lf 5838921751)) (lf 11363716799950764785684) (lf 132505178595473) (lf 17249018041)) (node (node (lf 122606218076311) (lf 15772057652) (lf 122606218076311) (lf 122606218076311)) (lf 33538661785629) (lf 68725987057693) (lf 9482770504547611443392)) (node (node (lf 30239724216359) (lf 138552827412566) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779502624) (lf 1013431976714698912) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421857) (lf 1892579)) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 745551) (lf 69826438291535)) (node (node (lf 118209782145171) (lf 15771877406) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 132506252353737) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 105565330604086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 123709890977949) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 17046683755) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545776) (lf 1071983720075411622)) (node (node (lf 113811198828687) (lf 86871082516496) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 7315496973) (lf 62129722499121)) (node (node (lf 1261025489326342152) (lf 13422362659) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 105015642742935) (lf 14765670548) (lf 14020088509751603462204)) (node (node (lf 6509830173) (lf 117660629778496) (lf 6509830173) (lf 6509830173)) (lf 7084401006900703232156) (lf 69825498701915) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 13758963909) (lf 16712081609)) (node (node (lf 10403094675) (lf 139647641436176) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 6375989319) (lf 1007699)) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (lf 864792845495992488) (lf 794711) (lf 1153061709118554334)) (node (node (lf 123708011454621) (lf 15436636262) (lf 123708011454621) (lf 123708011454621)) (lf 69823216607263) (lf 140202833862871) (lf 3309861))) (node (node (node (lf 2751602697) (lf 3408241) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 127008023109831) (lf 13429734148749316948012)) (node (node (lf 12147925139) (lf 136349911810076) (lf 12147925139) (lf 12147925139)) (lf 3691405331) (lf 62128917192783) (lf 8121147495)) (node (node (lf 8117414157133615939732) (lf 138549740404776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 14832853147) (lf 141304224751841)) (node (node (lf 10773132750418740527108) (lf 15772221512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 140200551833775) (lf 1843297) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 15435915366) (lf 100616656707719) (lf 100616656707719)) (lf 106115691323553) (lf 15906414757)) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 1794253) (lf 140203907735759)) (node (node (lf 118209782145159) (lf 139648580960286) (lf 118209782145159) (lf 118209782145159)) (lf 828761849185206420) (lf 8855378520966094717072) (lf 16980599003)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 15101305037) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732491784) (lf 139654083887216) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 9445602263833815416992) (lf 1892521)) (node (node (lf 44533509398543) (lf 98965710602256) (lf 44533509398543) (lf 44533509398543)) (lf 62125695672361) (lf 14027432077) (lf 1657386792527724592)) (node (node (lf 50029859676187) (lf 15033172003) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552431766) (lf 1761367) (lf 1153060609606779068)) (node (node (lf 4362346513) (lf 15772155968) (lf 4362346513) (lf 4362346513)) (lf 35738356244511) (lf 53332689936415) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3359079) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 13758931077) (lf 1117024664419893416)) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 14027448519) (lf 679987)) (node (node (lf 88521223397525) (lf 100066832859176) (lf 88521223397525) (lf 88521223397525)) (lf 4228358203) (lf 8120967241) (lf 1148555359906676926)) (node (node (lf 303139) (lf 16107044931) (lf 303139) (lf 303139)) (lf 106115691405471) (lf 140202833862815) (lf 3408169))) (node (node (node (lf 110512261111943) (lf 3539313) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 8486466154191170060422) (lf 16175177901)) (node (node (lf 12147925125) (lf 10940039198) (lf 12147925125) (lf 12147925125)) (lf 12550856883) (lf 62127843385361) (lf 8523800663)) (node (node (lf 34636696870935) (lf 12080144436) (lf 34636696870935) (lf 34636696870935)) (lf 68723570860085) (lf 14698569883) (lf 141304224555201)) (node (node (lf 12148088997) (lf 139651399532616) (lf 12148088997) (lf 12148088997)) (lf 9371810785588751548590) (lf 141302345490653) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 138553901154406) (lf 127005875298439) (lf 127005875298439)) (lf 106115557171361) (lf 13208400242012121219142)) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 1925327) (lf 140203773255855)) (node (node (lf 963870385950048390) (lf 12080930868) (lf 963870385950048390) (lf 963870385950048390)) (lf 11437260579116744491030) (lf 1794259) (lf 9372081034554964132026)) (node (node (lf 2214846481) (lf 15772074038) (lf 2214846481) (lf 2214846481)) (lf 139101174472885) (lf 123709890863261) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (lf 11879653541) (lf 680003) (lf 16711999689)) (node (node (lf 7674566190327676371080) (lf 109960827043856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 102815008792731) (lf 1925155) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 122609976533143) (lf 69826438225983)) (node (node (lf 88521357631633) (lf 139650862661696) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956087) (lf 69825364418639) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 56630687899719) (lf 1007723)) (node (node (lf 1946329107) (lf 10469531676) (lf 1946329107) (lf 1946329107)) (lf 8855234388183685070992) (lf 14966972615) (lf 2056371)) (node (node (lf 88521223348365) (lf 109962437656616) (lf 88521223348365) (lf 88521223348365)) (lf 12819341499) (lf 1549304248956272712) (lf 141304359002305)) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (lf 140200686117047) (lf 140202699579599) (lf 3522857))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288719399) (lf 5436416009) (lf 15906480301)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (lf 29140480991253) (lf 114912858284177) (lf 7986667575)) (node (node (lf 86441664369572614550765582) (lf 123157382692916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311925) (lf 68725987057755) (lf 141303419248833)) (node (node (lf 12148056197) (lf 15772336214) (lf 12148056197) (lf 12148056197)) (lf 35738356260897) (lf 123709890896033) (lf 3408183)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 16643981419) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197695665) (lf 108203214782563297027211302)) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 1679437) (lf 1974385)) (node (node (lf 2214780937) (lf 12886237248) (lf 2214780937) (lf 2214780937)) (lf 11437512784544503480342) (lf 14698569875) (lf 14020088513050675347516)) (node (node (lf 53328528793617) (lf 139650191573046) (lf 53328528793617) (lf 53328528793617)) (lf 103915996946589) (lf 16980353181) (lf 3358995))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 1728707) (lf 1974441)) (node (node (lf 7674638256168252833928) (lf 15771762704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 1695823) (lf 958515)) (node (node (lf 981871590655615122) (lf 16107462768) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 122060220711062) (lf 14093884496544365527102)) (node (node (lf 123705863954577) (lf 14362894422) (lf 123705863954577) (lf 123705863954577)) (lf 69823216705591) (lf 123710025195735) (lf 3490079))) (node (node (node (lf 4899020807) (lf 3211631) (lf 4899020807) (lf 4899020807)) (lf 7315234829) (lf 113812943986823) (lf 2056427)) (node (node (lf 3557007381) (lf 123155772080156) (lf 3557007381) (lf 3557007381)) (lf 3691421747) (lf 16040714383) (lf 8389599349)) (node (node (lf 103914386137229) (lf 11275165736) (lf 103914386137229) (lf 103914386137229)) (lf 16845889723) (lf 8255135771) (lf 141304358904033)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 9371954918371161194654) (lf 3260715))) (node (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 14027399367) (lf 62129856897103)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 11363716796102272647188) (lf 123709085556937) (lf 17181909176)) (node (node (lf 105014032031887) (lf 131953475846196) (lf 105014032031887) (lf 105014032031887)) (lf 68723570810925) (lf 68725718491165) (lf 3162371)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047604256) (lf 1153045214564941984) (lf 3522871))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137479) (lf 136354475212896) (lf 56628540137479) (lf 56628540137479)) (lf 141300197744829) (lf 1941701)) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 7449468943) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 100615985488007) (lf 131951999451166) (lf 100615985488007) (lf 100615985488007)) (lf 103915996881045) (lf 123709085524113) (lf 8523833435)) (node (node (lf 8191210140627843104910) (lf 12214362166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557187741) (lf 16980353243) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508196) (lf 17047576702) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 9445602264933595545760) (lf 1974503)) (node (node (lf 927837190414786694) (lf 9663963152) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 14094467220) (lf 139105067180253)) (node (node (lf 35736342732817) (lf 123158187999296) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401632412) (lf 53332690034719) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 1646789) (lf 16712081577)) (node (node (lf 10403111059) (lf 86871887822876) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 7449731143) (lf 1007667)) (node (node (lf 33537319477275) (lf 17046683683) (lf 33537319477275) (lf 33537319477275)) (lf 1116994424628740264) (lf 8120885321) (lf 1153061709118554302)) (node (node (lf 123708011454609) (lf 1925187) (lf 123708011454609) (lf 123708011454609)) (lf 96111964126363120197550110) (lf 123710025162911) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (lf 12684992677) (lf 118211393151111) (lf 13429788191944845393964)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 62128917192781) (lf 8121147479)) (node (node (lf 8117414157133615939724) (lf 139649252048936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026805) (lf 14967070931) (lf 141304224751809)) (node (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 6510338129) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 15772467302) (lf 100617059360903) (lf 100617059360903)) (lf 141300197744817) (lf 129757540286628)) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 1925325) (lf 140203907735727)) (node (node (lf 819742003734659206) (lf 11274616867) (lf 819742003734659206) (lf 819742003734659206)) (lf 846776247694688404) (lf 8855446076609906966672) (lf 16980598971)) (node (node (lf 2214846493) (lf 123157516910646) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 16980386013) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 138555109113976) (lf 11342766245) (lf 11342766245)) (lf 1597507) (lf 16712081639)) (node (node (lf 82209907429036952849072136) (lf 105562780467216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 14832738501) (lf 16175177937)) (node (node (lf 10404369013426366930962) (lf 15033720928) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 855784546461073558) (lf 6376054855) (lf 1139548160517701820)) (node (node (lf 6509830161) (lf 131954281152576) (lf 6509830161) (lf 6509830161)) (lf 69823350956091) (lf 69825498701855) (lf 3277083))) (node (node (node (lf 13355835527) (lf 3408231) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 1613957) (lf 1925227)) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 14966989007) (lf 111830139851395718072385586)) (node (node (lf 121506840682651) (lf 105564391079976) (lf 121506840682651) (lf 121506840682651)) (lf 4228341787) (lf 794697) (lf 141304359002361)) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (lf 140200686117051) (lf 140202699612375) (lf 3424553))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 810733704834072708) (lf 92369580261406) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282388627) (lf 62128917192721) (lf 8523800631)) (node (node (lf 52228882915351) (lf 13087703092) (lf 52228882915351) (lf 52228882915351)) (lf 68723570860061) (lf 16846119067) (lf 141303956250849)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (lf 9371810785588751483038) (lf 141302345490641) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 139653412798566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557105825) (lf 13208400242012121219110)) (node (node (lf 9961593105863934074886) (lf 3383707) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452263) (lf 1794243) (lf 9372026984762366017710)) (node (node (lf 963870386419851398) (lf 12214255651) (lf 963870386419851398) (lf 963870386419851398)) (lf 11437512784544503578662) (lf 1728659) (lf 2072701)) (node (node (lf 4362346527) (lf 131953610063926) (lf 4362346527) (lf 4362346527)) (lf 106115557073053) (lf 139103322218653) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (lf 12416589993) (lf 811075) (lf 15503794345)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446929) (lf 14832738445) (lf 974965)) (node (node (lf 120407194837147) (lf 1335403) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 122060220809414) (lf 14093884496544902529118)) (node (node (lf 106113677910173) (lf 13422362691) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 69825364418591) (lf 3490077))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 56629748359175) (lf 1941739)) (node (node (lf 3556941843) (lf 13087506460) (lf 3556941843) (lf 3556941843)) (lf 8855301943827497287824) (lf 16040714439) (lf 1859795)) (node (node (lf 103914654638229) (lf 117659019165736) (lf 103914654638229) (lf 103914654638229)) (lf 12685107355) (lf 1794139) (lf 141304358969585)) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 122609976598687) (lf 3162411))) (node (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (lf 4228259887) (lf 12101424440460528091144) (lf 9298240007368015970476)) (node (node (lf 5838725143) (lf 10603749406) (lf 5838725143) (lf 5838725143)) (lf 11363464594523139899412) (lf 132506252353743) (lf 2039929)) (node (node (lf 105014166282391) (lf 126455917625396) (lf 105014166282391) (lf 105014166282391)) (lf 68723839311917) (lf 68725718605853) (lf 9482770506747171700928)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702576) (lf 141302345474209) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 16644923512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197695649) (lf 16040911047)) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (lf 8781505959783715618958) (lf 6241787981) (lf 62129856946257)) (node (node (lf 188425) (lf 1597475) (lf 188425) (lf 188425)) (lf 105015777091735) (lf 14832787605) (lf 14020088513050675216444)) (node (node (lf 53330676293663) (lf 12885450816) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 139103053652125) (lf 3391763))) (node (node (node (lf 4764917767) (lf 3244383) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 1859779) (lf 2040009)) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 5436465223) (lf 1007735)) (node (node (lf 981886983952629915) (lf 16643981347) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184565) (lf 999917328870719638) (lf 14093884494345342271550)) (node (node (lf 123708011454623) (lf 15033172035) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 140202833862875) (lf 3522847))) (node (node (node (lf 1140924421) (lf 3285391) (lf 1140924421) (lf 1140924421)) (lf 11879686309) (lf 127008023060679) (lf 1941613)) (node (node (lf 3556941829) (lf 126454307012636) (lf 3556941829) (lf 3556941829)) (lf 3959857203) (lf 8781650092566125265038) (lf 8121131061)) (node (node (lf 121506572181645) (lf 15771959336) (lf 121506572181645) (lf 121506572181645)) (lf 12550824091) (lf 14967087323) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 123158724870216) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866551) (lf 9371954918371161129118) (lf 3309867))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 13490512009) (lf 62129856897071)) (node (node (lf 84023517546408279781031942) (lf 123155906297886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363716799950764670996) (lf 114912724066449) (lf 2056315)) (node (node (lf 105014031999119) (lf 136351522422836) (lf 105014031999119) (lf 105014031999119)) (lf 68723570810909) (lf 12839366271999406604316) (lf 3187075)) (node (node (lf 30239321546759) (lf 126458870415456) (lf 30239321546759) (lf 30239321546759)) (lf 1441187618913386528) (lf 9445746397716005126304) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 138553498501216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 1941669)) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122137102) (lf 1695949) (lf 110620845065368920025317422)) (node (node (lf 118208171532423) (lf 136350046027806) (lf 118208171532423) (lf 118208171532423)) (lf 846777897163571364) (lf 132506252353681) (lf 8523833403)) (node (node (lf 8191210140627843072142) (lf 13087719478) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472891) (lf 14832853149) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 1333088032240467976) (lf 136355548954736) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 9445602264933595480224) (lf 2040039)) (node (node (lf 927837191354310790) (lf 10939924496) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 14832771277) (lf 1657386792662171696)) (node (node (lf 17044376608787) (lf 14362001443) (lf 17044376608787) (lf 17044376608787)) (lf 855785096552530070) (lf 120960373522580) (lf 1153060609606910172)) (node (node (lf 53328528777233) (lf 126456722931776) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 69825498701911) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 13490495621) (lf 16174882985)) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 7449862223) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 17046986878) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120780456) (lf 712777) (lf 1153061709118423230)) (node (node (lf 864779649745649808) (lf 1597547) (lf 864779649745649808) (lf 864779649745649808)) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3227943))) (node (node (node (lf 4899282953) (lf 3457393) (lf 4899282953) (lf 4899282953)) (lf 11611185293) (lf 127008023044231) (lf 16980517101)) (node (node (lf 10537312389) (lf 139648446742556) (lf 10537312389) (lf 10537312389)) (lf 12550840499) (lf 62128917192777) (lf 8121147447)) (node (node (lf 8117414157133615890572) (lf 100067638165556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311931) (lf 16846151899) (lf 141304224686305)) (node (node (lf 11611218085) (lf 136352864600136) (lf 11611218085) (lf 11611218085)) (lf 140200551768223) (lf 6510338081) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 1892455)) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 1695939) (lf 140203773452495)) (node (node (lf 963857191810515078) (lf 11275624488) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163456660) (lf 1728595) (lf 17114816731)) (node (node (lf 18144022470673) (lf 126456051843126) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138605) (lf 15101304989) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 139654620758136) (lf 97318121824393) (lf 97318121824393)) (lf 565315) (lf 16175128777)) (node (node (lf 114910844559501) (lf 9664225296) (lf 114910844559501) (lf 114910844559501)) (lf 35737416572945) (lf 15906480325) (lf 17248952497)) (node (node (lf 10404369013426501148690) (lf 15435874339) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719541) (lf 6376054807) (lf 1153060608667254972)) (node (node (lf 6510092321) (lf 136352327729216) (lf 6510092321) (lf 6510092321)) (lf 35738356211759) (lf 69825364451415) (lf 3293467))) (node (node (node (lf 11208417415) (lf 3424615) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 1630279) (lf 893035)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 16040730831) (lf 2056419)) (node (node (lf 103914386186381) (lf 11274838056) (lf 103914386186381) (lf 103914386186381)) (lf 8254873627) (lf 991329) (lf 141304359002353)) (node (node (lf 417827) (lf 16643981379) (lf 417827) (lf 417827)) (lf 106115691372719) (lf 122610245099679) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3391859) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 1646665) (lf 16980484301)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 101553310987325458780586000) (lf 7986798679)) (node (node (lf 52231030431771) (lf 109963242962996) (lf 52231030431771) (lf 52231030431771)) (lf 35738221977645) (lf 9224371956933029675162) (lf 141303956250817)) (node (node (lf 12148121765) (lf 126458199326806) (lf 12148121765) (lf 12148121765)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 16107044971) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 141300197728433) (lf 13208400238163494748198)) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (lf 12819226767) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 2214780949) (lf 12215148598) (lf 2214780949) (lf 2214780949)) (lf 11437512784544503578646) (lf 14698602707) (lf 68726792364093)) (node (node (lf 6509830175) (lf 136351656640566) (lf 6509830175) (lf 6509830175)) (lf 139101174472877) (lf 16980353229) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3293529) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416524425) (lf 1614019) (lf 2040049)) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494582086001678942224) (lf 15906480269) (lf 1007733)) (node (node (lf 120407060603027) (lf 1925283) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 122060220809366) (lf 14093884496544902529086)) (node (node (lf 123705863954589) (lf 13423370312) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956079) (lf 69825364353055) (lf 3522845))) (node (node (node (lf 1140924423) (lf 3309933) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 98530627489893313900199942) (lf 1958123)) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827363070096) (lf 13893165199) (lf 1728691)) (node (node (lf 121506840682645) (lf 123156577386536) (lf 121506840682645) (lf 121506840682645)) (lf 16845873339) (lf 6376104027) (lf 141304358969569)) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (lf 140200686117039) (lf 140202699579551) (lf 3195179))) (node (node (node (lf 900812294115631238) (lf 3375481) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719375) (lf 13490512069) (lf 1957999)) (node (node (lf 3691175943) (lf 13087522846) (lf 3691175943) (lf 3691175943)) (lf 11363716799950764785700) (lf 123709085573265) (lf 206716307161204)) (node (node (lf 122606352326807) (lf 12080472116) (lf 122606352326807) (lf 122606352326807)) (lf 68723839311901) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 1441187619047702560) (lf 1153045214564942032) (lf 3473719)))) (node (node (node (node (lf 2483134469) (lf 3539273) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 16912449643) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 15503777959)) (node (node (lf 96217938911367) (lf 3539327) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 7315529805) (lf 62129856946225)) (node (node (lf 270357) (lf 1335363) (lf 270357) (lf 270357)) (lf 101717107859607) (lf 14832672917) (lf 14020088513050138345532)) (node (node (lf 2214830097) (lf 13087801408) (lf 2214830097) (lf 2214830097)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3293463))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 1613893) (lf 2039977)) (node (node (lf 82814444134824463330082835) (lf 136349106503696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849681) (lf 6376005711) (lf 974899)) (node (node (lf 981886983818403986) (lf 16644333688) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 6510272585) (lf 141304358985967)) (node (node (lf 106113677893777) (lf 15033983072) (lf 106113677893777) (lf 106113677893777)) (lf 69823216672815) (lf 123710025195679) (lf 3178789))) (node (node (node (lf 2751537157) (lf 3342703) (lf 2751537157) (lf 2751537157)) (lf 12685025453) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 99516339626131) (lf 15771861020) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 1712209) (lf 8389566517)) (node (node (lf 6936696433977169445004) (lf 131952670539816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845856923) (lf 14832853203) (lf 141304358772929)) (node (node (lf 29139809902597) (lf 126457259802696) (lf 29139809902597) (lf 29139809902597)) (lf 140200551866527) (lf 9371954918370892693662) (lf 3326251))) (node (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 14027399305) (lf 69826572574799)) (node (node (lf 100615985488019) (lf 126454441230366) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 132506252353741) (lf 8523849851)) (node (node (lf 7010483411371519295630) (lf 138550545711156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570745373) (lf 15101305051) (lf 3227907)) (node (node (lf 56628540153895) (lf 15033262176) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421881) (lf 1153045214564843680) (lf 3277117))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28ce0c883b107ed 0x3940f6839b061d 0x28de1728326946b 0x28e607281e9061d) (w 0xf0451dc6ff0e71 0xf5c1264a3d8dda 0x1d7c30043cd879a 0x29062e98534947f)) (q (w 0x290e30b86c90631 0x28f2522c8950fe1 0x222c4444a478b5a 0xefc0fc83149493) (w 0x1efc3ec81e10476 0x1dec3bf877d0f02 0x1cda525c6ed000a 0x1b443a14a4d8cf2))) (q (q (w 0x1c2c3338726949f 0x52c061813894a3 0x59c1aa814094a7 0x1b1418b4a5582c2) (w 0x126252cc73914af 0x148a52dc5c90b7e 0x297e3938a5d8da2 0x3ec530c2db062d)) (q (w 0x2996384872694c7 0x14ea533c8951125 0x1492534c5c108b2 0x29b60758a6b888e) (w 0x1a9438c8a4910c5 0x29c606d82f894df 0x2692539c74d14c9 0x26c253ac7650ec6)))) (q (q (q (w 0x29d653a8a070ee2 0x281c4d881bd1211 0xf2c1ea824c94ef 0xf5644587b08797) (w 0x1ec6449889510ed 0x29e638487530e55 0x281448381bd135d 0x1fa443e87b294f7)) (q (w 0x29f644588088f67 0x1caa411c8851045 0x21b43664a7f8e12 0x1d7c2fd486d8f1e) (w 0x1fa2540c1bd0b96 0x29143f247e990fa 0x2a1634487449507 0x26ba543c3e5064d))) (q (q (w 0x2112544c94d0c7e 0x29f43f34845908e 0x227442285e89517 0x156c1a7812e951b) (w 0xd3e22e8538825f 0x14822adc5c50a6d 0x1c243944a8f8882 0x2a4e22f853a9523)) (q (w 0xecc39c4a958bae 0x2a662e18a92952f 0x29fa54dc895100d 0x29144034a7f8ea2) (w 0x2a7e160824c953b 0x9f6140827d0629 0xf1a140c4410a51 0x2a8636282dd0e6a))))) (q (q (q (q (w 0xbd617e86bb05e9 0x1cba17ec89510c1 0x1e143cf4aa38cce 0x1e2e3c587b48f0b) (w 0x12143ee883f104d 0x117c00c479f8476 0x2a960f2830e8f6b 0x1f7a553c3930e55)) (q (w 0x21e23c3c23b0f0e 0x148a3efc7e71116 0xe7c3954aa98a22 0x2ab63758a2e9557) (w 0x148a557c70d0499 0x9741264ab18b36 0x2ad644587e69567 0x274649f89d10031))) (q (q (w 0xc2255bc45f0a71 0xf741264ab9873e 0x2a6e54d889287bb 0x10e43da4abb87f6) (w 0x2af636b85388f6b 0x202c55fc87d10f5 0xfec561c6f71583 0x2b1e2dd8a92958b)) (q (w 0x212a564c5cb030d 0x1c1439c4acb912a 0x2b3e36b8328959b 0x17da568c70b0add) (w 0x1f7411d4ad38b22 0x2b562c68a7e8fbb 0x2aaa17ec2fd1125 0x4dc2b748938b2a)))) (q (q (q (w 0x2a6c52641378a36 0x23dc00c451b8dd2 0x15e40a448f791d6 0x75c19489169557) (w 0xb9455c4ad783aa 0x85412282ee9573 0x2b660ea8341067a 0x223256dca9d07ed)) (q (w 0x1c7417c87e98fd2 0x1b7c06d857906fa 0x223643e888c95bb 0xbd456fc7e90e39) (w 0x2b8e2bc871c95c3 0x17a2572c4450a49 0x113429241a7834e 0x2ba6224852095cf))) (q (q (w 0xc52575c3b30629 0x2bb637683b315b6 0xfdc53eca7d1111 0x1f9c44587ca95df) (w 0x1f3443e880a95e3 0x14c43c6883495e7 0x1e344484af58ff6 0x30400c4af78e3a)) (q (w 0x148429185370066 0x2be628885610ace 0xfea417c87d105d 0x2bf60ce8afb8772) (w 0x1d0a40ec87d1039 0x21f43fa4aff8e12 0x1ce418a87f59132 0x1f6443a877e9603)))))) (q (q (q (q (q (w 0xe741264b03800a 0x1f3643e87cc960b 0x15c4293486590ca 0xe2e1c58b04960f) (w 0x222438e4b058612 0x1fc418c4b098f12 0xb6c17b478f8f1e 0x2c36172830a9617)) (q (w 0x2c3e09a85890add 0xc52588c6ed15d5 0x21c0594b1385b6 0x2c5e3768b12962b) (w 0xe361c683a10499 0x61c0c0835907d5 0x2c6617480ce8743 0xc241ed82650499))) (q (q (w 0x2c6e1728a370616 0x1c62419c8471065 0xecc58b4b1d8dfe 0x2c7e38586d8962f) (w 0x2c02590c6ff0e39 0x1bfc37685ad0782 0x2c96577871c9647 0xbe4545ca8b07ed)) (q (w 0x298e3798a62964f 0x1c6a594c7110499 0x1b7c1fe8b2b94fa 0x198438d4b2d86e6) (w 0x2cc634f871a965f 0x123d5c78d0f55 0x108a3bfc7810efe 0x60a3c0c2910512)))) (q (q (q (w 0x21543314b338266 0x2cd624288210efa 0x1f4a59bc2e5060d 0x1e343fd47d38f1a) (w 0x1fba59cc3150ff7 0x2c0c11d47ef8f1a 0x2cee0f78b369607 0x8ea59ec3331619)) (q (w 0x1b2418a47d98fb2 0x20964128484967f 0x9325a0c3830499 0x1c8a5a1c39b0712) (w 0x21a44334b4594fa 0x174409a856e90cf 0xcdc56c4b478e1e 0x1e344354ad98db2))) (q (q (w 0xc223c6c8110d56 0x9941844b498062 0x32e06582ee9697 0x2d3627384ed1165) (w 0x28da5a7c333166d 0x3cc18d4b518666 0x68c4684b538dda 0x1b1439c4b55835e)) (q (w 0x12575caeb16af 0x2d4a3bdc77d0ef6 0x21a43e7477d8782 0x2ca632d8b288f9f) (w 0x1e925a9c1350931 0x1c243a247a590fa 0xc6c35f831296b3 0x268c19b898a8627))))) (q (q (q (q (w 0x2d6e16d83188637 0x2d7606885710a45 0x75410a82e51609 0x2bde57b8810960b) (w 0x2bb41d986bb1649 0x4c40b14b258dfe 0xbe4362871c96bf 0x1e243f3888916c3)) (q (w 0x1f9e07a88f88f13 0x14a2444c2c7016d 0x11142904b63889a 0xbe4068852696cb) (w 0x38409880ce96cf 0x223c3f68b6096d3 0x12ac284488f8dbe 0x1f225b0c0b90162))) (q (q (w 0x1fc63f88b6b912a 0x6025b6c13502c5 0x2a2c17b4b6f8186 0x2dc628885369517) (w 0x2dce1af835d0db1 0x1c6a591c2db1645 0x20ea5bac66106f6 0x292411c4851046)) (q (w 0xabc1fe40a58526 0x23461be88d09077 0xe925a0c38f1681 0x7cc1854b7784ca) (w 0x1cd417e86a696f3 0x2df654182f896f7 0x2dfe1fd8a9d0625 0x61c0c184d716a5)))) (q (q (q (w 0x17e252dc43914b6 0x17145b84b538b8a 0x2e0e2c788e69703 0x14925c2c54713b9) (w 0x6841fe4b878a22 0xee439c4b8986ee 0x19c1144b8b8b6a 0x2d0459d824c971b)) (q (w 0x109415d8b40971f 0x28c0c24b918852 0x2e5633c87349727 0x2e5e094812b0f3d) (w 0x93217ec2fd0d51 0xbf439a4b9983de 0x2e7643e88989737 0xb425cfc7710df5))) (q (q (w 0x2e8614583ed0482 0x2e8e0048007021d 0x9325d2c08502cd 0x170429a4ba78d22) (w 0xb945a48b4e9753 0x145c2dd85349693 0x2eb628c85389757 0x40c4e84baf8206)) (q (w 0xf4c2e187469763 0x2ed637f8a2e9767 0x2ede03380631165 0xe161c283950499) (w 0x25ea1cac5cb0e8d 0xf3c5c74bb98c6e 0x2e625c7c3250792 0x14c1944b998792))))))) (q (q (q (q (q (q (w 0xa4410c4bbb80a2 0x2ef636b8acf064e 0xeec1df85af0f3d 0x1cd425f849f0cc2) (w 0x226435486a70e6e 0x213c44a887d10c2 0x1bfc0ff86191096 0x184a5dfc6790dd2)) (q (w 0x13ec3004bc18d82 0x25ba5e2c5911787 0x2e744274bc78c7a 0x2f262d085fe973b) (w 0x18325cdc6ff1735 0x21a44284bcb860a 0x2f3631b8a2890a3 0x17fa5e7c16f028d))) (q (q (w 0x17142ff4bd189ea 0x13d42e085fe97a7 0x16ec2c185fa97ab 0x212e5b5884a97af) (w 0x49c04880931605 0x63c0b881730252 0x4a630485248127 0xc2c184835316ed)) (q (w 0xf2c1448428831f 0xf2a5b5c38f1682 0x2dde212842b0586 0xf2c15d80990539) (w 0x2ddc1c78b4116d6 0x21ee446887a871f 0xf24126488d8e3a 0xd86099836096d7)))) (q (q (q (w 0x2eca5ecc3d30649 0x4cc0b14bb38ebe 0x2f7632e860c97b7 0xa44191804f0429) (w 0x2f7e33387288647 0x2aca5f0c7291441 0x12a43004ab38516 0x2f962e1853a97c7)) (q (w 0x2e25f3c2130651 0x2640c34be98a0a 0x2fb604b80b897d7 0xfb25f7c6eb1715) (w 0xf8c1ee4bf186a6 0x2fce12283a487bb 0xf8c3a282950649 0xa441944bf58e12))) (q (q (w 0x1cf25fbc2e5146e 0xfe633c83f91536 0x2fc651b8bf717e1 0xc2a334c6690d65) (w 0x170c29b4b4b9696 0x16d41dc83f897f3 0x7dc1d3832a87f3 0x2ff633c86a697f7)) (q (w 0x22f25e5cbcb0e59 0x20425ffc2b1055e 0xf7451b48119026 0x97612e82d09803) (w 0xc245fb8b1b17e1 0xf4c51b4bf185ca 0xb945fa838a9807 0x3016594874497eb))))) (q (q (q (q (w 0x301e46082b31451 0x3026022804b0161 0x22ca605c54713cd 0x442606c9e50566) (w 0xc92088c115001e 0x21f44274115809e 0x21f62c68522909f 0x932607c28f1651)) (q (w 0x26b2608c397070e 0x1ef2609c8ad0566 0x181439347bd9026 0x305e37f8736982b) (w 0x2e2a556c6e51559 0xddc4674b8b8dfe 0x1a345944c199332 0x237260dc7490e8e))) (q (q (w 0x235a60eca1306ee 0x1d1a60fc9e906ee 0x1b1437e8317074e 0x308e40883fa9843) (w 0x2aee5c583b91575 0x1c9c612c6cf0c19 0x9341ef8746984f 0x16d451d4c299652)) (q (w 0x29602580a48b6b 0x86a191c1d50645 0x75410b421b83aa 0xbbe0eb82ee842f) (w 0x11b2389c65b0e25 0x195c34b446d8872 0x1a5632b86948d2f 0x852234c43908d1)))) (q (q (q (w 0x75410e421583aa 0x8660ea8218843b 0x1a62235c43908d5 0x195433a46998cae) (w 0x7d60e981f48ceb 0x300a065c35d0195 0x74c559435d865e 0x199632786649567)) (q (w 0x81a331c64f0cc5 0x10c422b4207839a 0x1a1e328868688af 0x78a0f0c1cb03c1) (w 0x41c54a41e38396 0x2d261998b48952b 0x1ce2601c6e91499 0x1bb454b4c2b8dc2))) (q (q (w 0x2e2e3758b8a952f 0x296a2dac6eb0b69 0x6e45bb4a5b836e 0x2c063768b0096ef) (w 0xfe257cc49515f1 0x1bac55d43f98dde 0xe3e0dc838e9577 0x2c6a610c6bd1841)) (q (w 0xb6c5504b1b97ee 0x292e0e58a4a9543 0x102002c7830009 0x1e6c05f40418f22) (w 0x2fe3ce80be8f07 0x8ea3c8c7d50475 0x1f6c11d479b8fae 0xa1e3f082868477)))))) (q (q (q (q (q (w 0x12121a8c7fd06a1 0x209c242479d9042 0x121641484848fab 0x1b323ebc86f0d99) (w 0x21c436647db90e6 0x1ee644a87b88d9b 0x2fa3c1c8950f05 0x222c1a840bf9116)) (q (w 0x1f5e44587d686a3 0x1ea2143c869050d 0x211c3dd47a9908e 0x10642380408f77) (w 0x1e623dbc8130f6d 0x220c3c847999026 0x1e76441879c8f23 0x1f023cdc8850f35))) (q (q (w 0x21d43e347c190ea 0x1f8643a88168f8f 0x1e4a11dc85d0475 0x20fc3cb4793907e) (w 0x1ebe41f87ae8f2f 0x20aa3fec83f1031 0x20fc41b4813907e 0x1641f8004902f)) (q (w 0x1e523eac83f0fa9 0x272400c4795900a 0x123e2478018900b 0x6221dc43b0031) (w 0x247400c4437886e 0x20864e380189033 0x62216c42d0031 0x10f400c44398872)))) (q (q (q (w 0x12262448018887b 0x6224ac4950031 0x26dc00c482792a2 0x20ae4cf80189053) (w 0x6241bc9d50031 0x273400c483f93b2 0x21764dd8018908f 0x62434c9870031)) (q (w 0x26fc00c486f9386 0x21ce4b6801890e3 0x6243ac8b10031 0x5c24c401991aa) (w 0x220e4908498802f 0x1262006c00d0931 0x24dc44140138026 0x201649b88048933))) (q (q (w 0x2062065c1d70195 0x24d441048198392 0x10b648f842c9043 0x209a21ec1d90879) (w 0x24944144827921e 0x20ae48d882a9053 0x20fa41bc943106d 0x24ec423483f928e)) (q (w 0x2176494885c908f 0x21ba434c91710d1 0x24b4438486f9262 0x21ce489887290e3) (w 0x6243ac8a710e9 0x1afc55040199192 0x1b545ee87229107 0x221629485250ae2))))) (q (q (q (q (w 0x2b12445cac307f9 0xb7458148958772 0xbe40ef88a785be 0x5c4e848b185ea) (w 0x235650e800d0026 0x245e2de85c70025 0xbe248dc26b0e55 0x1f7e16d86f70fbe)) (q (w 0x222a48ecac107ed 0x247437b492186e2 0x25d24a8c3b9123b 0x2b124b6c97b0cf2) (w 0x7a41854987856a 0xdcc1bb88cc933f 0x26ee27a85f6936f 0xec44c449bf8b8e))) (q (q (w 0x49c3c149c391f2 0x2194355412785be 0x1e0e03184ed0456 0x1d1c3a4825f181d) (w 0x175c1ec8429084a 0x1e0e1598782938f 0x109415d82c316d5 0xf3c21449c98856)) (q (w 0x272460882bb139b 0x275607785389393 0x2aba4ecc031060d 0x98e397872b04c6) (w 0x2a860fd82011605 0x932557c7090e8d 0x1dfa560c2c30576 0x168c5664ac381e2)))) (q (q (q (w 0x138c2728484958b 0xb9e1738360959b 0x8921b0c2b107f9 0x2c3a581c1cd0396) (w 0x2c3e38585cf0a2e 0x33a5b5c7ab10d5 0xba4067c5190202 0x1992607c0df0262)) (q (w 0xc5a3eac7d510ae 0xc9a171c0f105c6 0xcbc084885787a2 0x175c5574c2d85ca) (w 0x30c61978b36985f 0x232619c5cd11a9 0x168439c4c358962 0x7fc30b4c378dfa))) (q (q (w 0xf042d6873c9873 0x38c075842c9877 0x30fe22d8480987b 0x166c620c0e90a45) (w 0x3116259872a9887 0x2a3a623c4591481 0x3ac2914c498b2e 0x17542e788d49897)) (q (w 0x4c00b882a989b 0x4c41f4c4f801a 0x2ea628ca25001a 0x2fb2629c08100da) (w 0x19e43094bed80d2 0x315e197832698ab 0x2c1a561c0f71585 0x3cc18b4b0781a2)))))))) (q (q (q (q (q (q (q (w 0x316e0838a9298b3 0x21043fd8a6714b1 0x41c55b4a599092 0x317e381871c98bb) (w 0x2fb44e8436d86da 0x41c4e84bed98a6 0x42c5d84c538202 0x9d413c87369763)) (q (w 0xc34172834698c3 0x42429c4c63861e 0x319e232801298cb 0xc22634c45d0a69) (w 0x2bfa635c2e5065e 0x72c1134c6d8e9e 0xd9c62f4c6f839a 0xf601e861698e3))) (q (q (w 0xf2635c39318d5 0x19c113403d8076 0xcbc1c98b3698e7 0xc34369872a98eb) (w 0x9d413b817298ef 0x31e6288852684ef 0x310263dc3ad07ed 0xb9462b4c7d8a22)) (q (w 0x31fe01a843698af 0x32061b383ab07ed 0x8a2641c511069d 0x31fa3d3c7a70f9e) (w 0x168429d4c7f83a6 0x313e4d58c4e990b 0x3216077844f1909 0xc62643c7070e6d)))) (q (q (q (w 0x12b42cf4c8981e6 0x13e405b4c8b8a4a 0x5c21c44f98136 0x217e42f8686991b) (w 0x21721b3c36718f5 0x27cc00b800d0026 0x2fb60d98bec98f7 0x8a21e3c803078d)) (q (w 0x1d2a647c3fb15e6 0x2ec429b4c918d9e 0x117c08585389763 0x325622084809927) (w 0x1cea64bc81107ed 0x2a6c39dc73d0d7a 0x424483473d87f6 0x326e5ce873a9933))) (q (q (w 0x32766298c4d0a75 0x299c18b86c5152d 0x212c1144c9f948a 0xaf41e68c049943) (w 0x1d22602c75d058a 0x299c39c4ca387b2 0x329e0ff8226994b 0x14ea634c51118d1)) (q (w 0x1fd45234ca9889e 0x2c82655c77d148f 0x32b61d98aef95de 0x432657c70d0e51) (w 0x214a658c53500a2 0x2cac1fb4cb38ff6 0x16a42d188249657 0x289400b8c50996b))))) (q (q (q (q (w 0x32de376873698a3 0x1bb45228a6715d5 0x32e622789d495d7 0x48a65dca671475) (w 0x32fe3fc8cbd8f52 0x1492660c74d1521 0x132c2844cc398fe 0x5f40ba80b2998b)) (q (w 0x331e3d2812282fb 0xe3c5c882991681 0x9321c7c1b916ee 0x1cd215ec2c5057a) (w 0x3ac00c42c5996a 0x117c6464b7781d2 0x1bc461c4b9188b2 0x32d615f80b6991b))) (q (q (w 0x286400b8013108d 0x201c52283169993 0x327e3768c9e9997 0x2962666c0e30871) (w 0x14445364a598dda 0x19845a283fc94db 0x175429a4b4586ea 0x38c5bb4ccf88b2)) (q (w 0x75c58f849896ef 0x327a668c43d0872 0x201c1fd4c9f8766 0x33560ff8b7e99a7) (w 0x323a66bc0e30a49 0x27641844cd983fe 0x11dc66b843893b3 0x11de536851108be)))) (q (q (q (w 0x330266dc2990d2d 0x10c2404c45988a 0x32c6658853699bb 0xfea66fc3b116fd) (w 0x14ea28dc6ff0a36 0x10ea670c45f0216 0x1bfc39a4ce38a32 0x19b42cb8a6499cb)) (q (w 0xafc04c80b68cdb 0x3a45a1830899cf 0x33ae1dc873c99d3 0x3cc47d4ced8b5a) (w 0x144423b853499df 0x33ce2a689e699e3 0xec418b4cf58a9e 0xfc22b4cf781e6))) (q (q (w 0xebc101831499f3 0x81418c4cfb8de2 0x1f743ec80051586 0x130425e861299fb) (w 0x2e401180b6897b 0x33fe10483248047 0xc4a680c5cd0a69 0x33f2681c0f30762)) (q (w 0xdcc38d4cfd8de2 0x341e26a84689a0b 0x3421c4d098c3a 0x14942c5857f0182) (w 0x502685c0510a42 0x18dc4af4d0d818a 0x172427885fe9a1f 0x344e3eb88969a23)))))) (q (q (q (q (q (w 0x1ba433c86ff16f5 0x34563b186fa96f7 0x23268bc7570df5 0x98401584b502ba) (w 0x11b268cc0b30172 0x16846154d1b89a6 0x199c3b387269a3b 0x34862c685289a3f)) (q (w 0x1d0a602c6891809 0x11c2344d239a12 0x349e3ac86fa9a4b 0x2d62694c6050a41) (w 0x1d9437d4d2b8ea6 0x34be27686aa9a5b 0x14e429b84d308d1 0x184a699c5191a63))) (q (q (w 0x1cea228c67b08a2 0xee42d68d358cf2 0x34e62d08c5a9a6f 0x149a69dc6b70e71) (w 0x1b5c3968d3d8c16 0x2c269fc3090da6 0x2de26a0c0990512 0x144429c4d4381d6)) (q (w 0x351e22285289a8b 0x352607580e3104d 0x456172811516a1 0x23b26a5c04f0431) (w 0x166c53c4d4d8bae 0x1ba45ca4d4f8732 0x35462888520972b 0x8626a9c0e516f1)))) (q (q (q (w 0x16343974d558512 0x27260e289c89aaf 0x351259dc39b1675 0x14446614d598216) (w 0x33745344cc38206 0x147c2c5801309e2 0xc5266ec45f0afe 0x21da6adc1cd039e)) (q (w 0x180c36c4d5d948a 0x358622385209abf 0x148a6b1c7710bf5 0xfea6b2c5210066) (w 0x30c2164d678762 0x158c2b58d650a46 0x35ae2a189bc9ad3 0x221c1fa8b310e6d))) (q (q (w 0x1f5c4368809112e 0x10d421982db06e6 0x17da598c3b30dfe 0xcc0764d6d8a06) (w 0x14a26b7c5210186 0x148a6b8c0e7088e 0x3cc47a4d7381ce 0x275c3a38c2107b2)) (q (w 0x153c4de4c218dfe 0x35de5b289b49aeb 0x1d9c6bcc5070bf9 0x26d42238d0a9af7) (w 0x247c2a885370a6a 0x28c0c34d7d938a 0x1a2634487429aff 0x29526c0c51115c9))))) (q (q (q (q (w 0x13c42fc4d838116 0x171c3a44d858b82 0x10b26c4c68b1b0f 0x13d46c5c017001a) (w 0x363e26881869b1b 0xe461aa8391027d 0x1cba6c8cae51369 0x10c461c4d938732)) (q (w 0xe643954c39886a 0x363627f8d8c9b2b 0x35fa6c8c5511b21 0x29b44dc4d7f8b92) (w 0x365e2a88549136a 0x15246c885111371 0x366e2e587489b33 0x36640618d970859))) (q (q (w 0x1c241cb87289b2f 0x165c3954d9d8ce2 0x4f409d801706aa 0xf3455785d70ba6) (w 0x1d4c3848d9d1a9e 0x36626a7c9c5123e 0xd546cfc13f0186 0x1c346cf4da18e56)) (q (w 0x36842c68d749b3f 0x1dac6ba4d9f9b3e 0x39c2164d9f9b3e 0x368e6cc8da18186) (w 0x311c6be4d9f9b3e 0x26d406180ed0b86 0x153c2a88d91137a 0x1f9443686ff13ae)))) (q (q (q (w 0x234c06d837d05f2 0x14446cf89d31b46 0xb6c36e85491372 0x10d42198d9712d6) (w 0x21b64c286e71ad2 0x51c2b88d6f1b21 0xbe428887ed0f16 0x49417882db01b6)) (q (w 0x68436d85491372 0x36626b7c8d306ee 0x368c6b7896b187a 0x274c4c2886d133a) (w 0x35be2a489b890db 0x3342a7887d1379 0x35826bec86d0186 0x26d44dc85110b1a))) (q (q (w 0x10b443685510a92 0x4ea436cd751afa 0x3124073800d199e 0x26e422385110a4a) (w 0x27142a68543136a 0x11346904d61885a 0x1cac1aa813f1b42 0x1d8c2c68d650da2)) (q (w 0x35844de4d7d885a 0x19bc3964d619afa 0x364631e89b49afb 0xe52660c6711981) (w 0x365e3b1870907ce 0x21b44e78d691ac1 0x224e3b188929ac3 0x26d26cfc4f70bfd))))))) (q (q (q (q (q (q (w 0x150c4dc4da38a9a 0x26d422c85389b4b 0x369e2a1854d1372 0x36a629b84d30a71) (w 0x367a6bec5971af9 0x1ecc0a34dab8b92 0x19bc39747b385f2 0x5c2cb8aa89b5b)) (q (w 0x36c616d8c589b5f 0x253a6d9c59b1551 0x1d345574db58c7e 0x14e42698dae9b6f) (w 0x33406189c50a6e 0x21f46b54daf818a 0x3340618daf1372 0x1eca6b0cd691ac2))) (q (q (w 0xb6c36f837d01b6 0x35ae25685248f67 0x36be2888c8b1551 0x148a6b5cd6b0a45) (w 0x36bc6d24c8b9916 0x68c3d9896b187a 0x274c46989bd0af2 0x36845734daf824a)) (q (w 0x35a46b08daf085a 0x14446d2442d930a 0x2702216c9bd085a 0x174c29b4da58c4e) (w 0x3340628da69b73 0x10b40668d6b002e 0x26144e28daf1b42 0x3364de8d611ad2)))) (q (q (q (w 0xfda216c6f11871 0xabc1fd4d699996 0x369e33b86129b43 0x1d1a6c6c9c51b19) (w 0x2a5a1afc35f06b2 0x1bcc57a4daf8dfe 0x26e41d880fb14c6 0x10c42e585c311ea)) (q (w 0x36ba531c5a10866 0x275c37686ff1a26 0x10d421985a114c6 0x184a531c6df05b6) (w 0x10c433c8c03173a 0x344e6d28af5886a 0x27026ddc9d30dfe 0x151c4dc4dbd8c5a))) (q (q (w 0x37063b686fa9b7f 0xddc59281ff1b79 0xcfc19e894f133a 0x15c446987b312d6) (w 0x17fc2fb818b029a 0x36ea0a6c76d024a 0x1bec3b8899d0766 0x30e46d247b38dda)) (q (w 0xb6c36f87d7109a 0xd0419e894f12d6 0x274c37f84350866 0xecc6894dbb8dda) (w 0x1ecc6dd899d1b7b 0x1bfc06686371396 0x273c6b086ed13a6 0x14c23d9c98510da))))) (q (q (q (q (w 0x17144dc8dc381f2 0xac41fd819511ea 0xcfc408882f129e 0x36bc4b5889f1132) (w 0x36ec4ce83b314c6 0x274c37684330862 0x10c46e1482f8b42 0xf046d84a638866)) (q (w 0x26e42e288f51b87 0x1f6c41987fb14c6 0x10cc16d86df0d9a 0x168437f86ed086a) (w 0x1f6e2c585288d9b 0x3082419c5471b21 0x21343fd87d70dfa 0x253c1a18c3910a6))) (q (q (w 0x10cc378863f1a2e 0x20cc4dc85c3086a 0x25ac16d89d30dbe 0x2aa2419c9850eae) (w 0x20cc4e04a638b1e 0x1ecc4eb8d610c4e 0x308643689cf019a 0x30e40ff80671941)) (q (w 0x27044da82b10de2 0x18f44ce894f1396 0xcf419f86370c4e 0x275c3ab8c210df6) (w 0x21b44e780cd0f66 0x7fc65040cd930a 0x272c4e082b11872 0x17fa3d9c6370c4e)))) (q (q (q (w 0x19c3d9486d8376 0x14d428b81409843 0x2a56007845f152a 0x145c3a383d90281) (w 0x32c2650c35f0da2 0x26746508bf9020e 0xd7c54a89b51842 0x3c4c287570b86)) (q (w 0x14429b435f819a 0x13d40094a958a6a 0x5364e2814d09fe 0x1bfc47a83c11a25) (w 0x119c4e04c2193a6 0x267429d83b315ea 0x272c6108dbb020e 0x2a5428b86fb029a))) (q (q (w 0x1bea0a6c9d30dfe 0x53431b89cb105e 0x26746de89ca829b 0x1bfc0a687710eda) (w 0x274c066835f13ae 0x18f46d1414d930a 0x36d40a6835f937a 0x17143be88f4829b)) (q (w 0x15346a789bd13ae 0x214c3d987fb133a 0x253c61c81ff00ce 0x15a44c289c10c7e) (w 0x144431e89b5152a 0x53631380cd029a 0x1ece08384650a75 0x16542c8813b0026)))))) (q (q (q (q (q (w 0x144454a482f801e 0x5c43dd87f89843 0x32860798cf70762 0x14e2658c1070a79) (w 0x1bc46d24cf7809e 0x2cc20a6c985029a 0x6dc2fd4b318dbe 0x297c3028d209a27)) (q (w 0x1d0c66d874694bf 0x358619e86fa9a9f 0x1b1442987fb1621 0x10c433c8af50c36) (w 0x186e1d981ff086a 0x36426d1c58d16c9 0xbe20a6c14d1b7e 0xbe26c8c2db0dbe))) (q (q (w 0x23c0c34dbb86e2 0x31262888c48811f 0x36f6386856d027d 0x37162b585630a45) (w 0x371e0a6854f139d 0x273a6e4c1bd0bf5 0x319a6e5c14d0a92 0x41c2fe853d0952)) (q (w 0x1c342b681410b8a 0x1cbc395800f0da2 0x27142ca81c30732 0x171409d4c678ed6) (w 0x1dac6e445698ad2 0x4e41aa872a9b93 0x15a46de876b1b92 0x158c4174139801e)))) (q (q (q (w 0x271463385690272 0x30844dc4139801e 0x319e3688a94905f 0x20be0668dcb105d) (w 0x1eec362889d152d 0x6541d881711942 0x170c47a89d701e6 0x267441785a10b8a)) (q (w 0x1b9c06681250272 0x26f44c2814d139e 0x4966e589b91b8e 0x1bda09ccbe30e5d) (w 0x1b9c1d98c030d6e 0x20be0688ae48f77 0x35da44ec1a107ed 0x273c2b585630aa2))) (q (q (w 0xdcc56d8db097c7 0x6542c78c7d12d6 0x2b6e47a813b0762 0x2b6c650c5c518b5) (w 0x1b9c0078551136a 0x351a56dc5491372 0x2b6c4e94d778b1e 0x26f40928be3139e)) (q (w 0x2614066814d1b8e 0x2f8e16d82f895b7 0x28fc2fd84fb122d 0x158c5b24dbd8ebe) (w 0x44409d85111b93 0x35ba6e5c0cd001e 0x273c6e5817918b6 0x35ba0bcc0cd029a))))) (q (q (q (q (w 0x15a462d4ac7958e 0x2b1c09d85491372 0x371c4de800f02f2 0x4ee066814d139e) (w 0x25aa0bccca11add 0x4c366859318fa 0x2a64534853b13ae 0x2b1c2a489b908be)) (q (w 0x13ec2fc4569938a 0x4c4eb86cd1533 0x31f46c28dbd12d6 0x274c0e189c50b1e) (w 0x1b342b58dc88d9b 0x267409d85690222 0x26f409289d315b6 0x26140a689cf1b8e))) (q (q (w 0x371c4de8179019a 0x336066814d139e 0x334088c5511369 0xfda066c14d139e) (w 0x4ee1d88125832a 0x26e40a6c51116c9 0x5e62a88549136a 0x17da2b4c0131b19)) (q (w 0x1454291456b8b86 0x2b1e0098d8a8d9b 0x15a256dc667195d 0x2b1a2b4c4f5138a) (w 0x21dc37b4ac7938a 0x9b613686749943 0x1482657c51515c9 0x35bc66ec51119ba)))) (q (q (q (w 0x11146cc89c5187a 0x35be2e485f8987b 0x442568c5bb15a1 0x1dac5534111987a) (w 0x16ec2e08ac6987b 0x362e1d983f49b0b 0x36362de870f0add 0x1d226cccab505f1)) (q (w 0x10e26dec4cd099e 0x36c3ef4dc7952a 0x163c469837d0dba 0x234e373858d13a6) (w 0x5e26e4c5111751 0x2614088896b11a6 0x5e636887268223 0x234e25284a90a42))) (q (q (w 0xd0a598c6ed1661 0xdd45974dcb8c7e 0x164c0db85f8965f 0x373e2168da49b9b) (w 0x2b2c08889cf130a 0x374608889cf1b6a 0x374e16d83b3062d 0xcf44a7861b1339)) (q (w 0x21b26eac96b067e 0x22bc47a8dd78b96 0x8a43fd80631a06 0x7fc61c82b110a6) (w 0xcfc19e894f133a 0xe5447a4dd98de2 0xe9c4198c890e12 0x30e442987fb1626))))))))) (q (q (q (q (q (q (q (q (w 0x25ac16d86f103fe 0x37443e48d171bb2 0x36d44c28111139e 0x20ce08889cf13ae) (w 0x30e6088863f139d 0x3e40de8bd31371 0x2c4c18c83c111ea 0x253c30d81ff133a)) (q (w 0x214c3fd82db1872 0x10c441986790c26 0x375421a89850de2 0x26143788111139e) (w 0x13ac354461b9066 0x186c37d4833856a 0x273c6d28111139e 0x18dc4e5461b8222))) (q (q (w 0x186e08889cf0c36 0x272a6dac26b0ce9 0x274e4e986ff15ea 0x369257ac57f0add) (w 0x267437683b313a6 0x1d8c3b6877113ae 0x273c4c2861b0eae 0x2be42b7461b8222)) (q (w 0x247c2a389b90a2e 0x2a524e9c57f019a 0x274c6df8af98a2e 0x4444e7863d136a) (w 0x7dc31189c093a7 0x1f4c5658229085a 0x19423a881f1036 0x272c4da88af0566)))) (q (q (q (w 0x13c427b84cf0996 0x10c44e98ac70ad2 0x186c26f8985085e 0x206c5658dce885b) (w 0x22bc2b4c06508ea 0x2b1c27884f7136a 0x206e26f842f0862 0x10b436786d515e9)) (q (w 0x273c30d881b019a 0x2702066c9850222 0xc5c0ff82d91abe 0x14c441a87fb0626) (w 0x275c47a80fb0782 0x15942de85670b7e 0x13344dc8ac70de6 0x10c406685a11b0a))) (q (q (w 0x33630d89850866 0x3360668c39129d 0x253c21784310ad1 0x4444e789850c7e) (w 0x22bc27d89b509be 0x33630d80cd0a02 0xac435440fb86be 0xd7e1b982f68223)) (q (w 0x3ec4e780cd1ae9 0x3ee2cd8520819b 0xc62216c4690a69 0xe9c196442f81de) (w 0x159e28b85368867 0x1bea2b4c7671545 0x1634290461b8e9a 0x207e3a88a649037))))) (q (q (q (q (w 0x122c2ee48af8b1a 0x26162e1874291eb 0x10c621a843118a9 0xcb221ac26703e9) (w 0xdcc1fb49c187ca 0x2b1e036848093a7 0x338a173c3df05cd 0xf7e29d853708ce)) (q (w 0x2bd62c9808702c1 0x121254fc2b9153d 0x1e7a61cc4a10aae 0x81a62ac3bb077e) (w 0x9fe309861704fe 0xb9419980e90615 0x1ca43038b4e99c7 0xc5a303c70917ea))) (q (q (w 0x271a5fac6bb0d6a 0x2c624e3c75f037a 0x2dba58cc51501c6 0x145c5684b6f8182) (w 0xd6409f4ad18b02 0x13c427d801286b3 0x1b543688bca9abf 0x35d61ee8b589797)) (q (w 0x1c9c13583530499 0x346644d858e56 0x229c17c4cc99432 0x340628b8d00914f) (w 0x2b8e37f837d15c5 0x2a3a6d2c6730c19 0x136c34b4a8f8b16 0x212c5814dbf8536)))) (q (q (q (w 0x24e422982b10c2e 0x7343138637125e 0x73c1af4dcf83a2 0x18fc486435f8396) (w 0xd7e36f835e9ba3 0x2bce1fd8af31605 0xddc4634dd58562 0x1a1e42d86869bb3)) (q (w 0x1adc4038a6717dd 0x40c5bc881890b7 0xccc17289270216 0xc24060881897df) (w 0xc94104838b1692 0x24cc0e48b51022a 0x2bca6edc33305ca 0x18dc49c82b1032a))) (q (q (w 0x2464474863f121a 0x2bce1d383cf07c2 0x33b46eec679125d 0x224c49581950c4e) (w 0x25141ed88e906b6 0xf2448c82b107ba 0x7ac48681ef049a 0x24cc579838b060e)) (q (w 0x18dc49c82e50392 0x6446ea48938666 0x23a448c8893118e 0x93448683db0792) (w 0x18dc0f781eb1272 0xe9c579838b060e 0xccc17289330392 0x2bce07588189127)))))) (q (q (q (q (q (w 0x2d4408a8ddf8182 0x23a26f0c3331126 0x68407f8bef07f2 0x231c40c82b1125e) (w 0x2de41b18919041e 0xc246358b051572 0xc9408a89331bc2 0x24e46ed890d05ca)) (q (w 0xccc4498b510c6e 0x25143a68606841f 0xccc49981c9041e 0x4140728818841f) (w 0x6540d088e9118e 0x1d5c4a243f98182 0x150c533892b1716 0xfe437d83f7100e))) (q (q (w 0x250407488c706ee 0xe9c08288e9041e 0x42c4938333022a 0x181e31e892287f3) (w 0xfe606083f915e5 0x181a449c10b1985 0x224e44989270a8e 0x24ba55cc84b0c29)) (q (w 0x224c59e4b058c4e 0x224a1fcc3f91127 0x7245c7804f1bbe 0x246419982e51266) (w 0x356449343f987f2 0x2eec31e89230a8e 0x63c07180eb1032 0x24cc0e48b411686)))) (q (q (q (w 0xccc1728bf7041e 0xfda449c3f916a2 0x1f3c40680e91bb2 0x24e25c7c06718de) (w 0x2e3c49186431baa 0x20641338c08971f 0xf6c06f824d1566 0x6ac47488c7114a)) (q (w 0x7240c581950342 0x2e3c48642679266 0x54c05a422d845a 0x99c11641538172) (w 0xca41078941074e 0x224c1848b49060e 0x2d441998bf705ca 0x2e6448c420f87f2))) (q (q (w 0x2fdc0e48b51041e 0x224c183893307f2 0x1bea107c33305ca 0x114c30b422d8666) (w 0x99e0e881cd0dde 0x19e430a43f9960a 0x72c0e68c729127 0x2ebc6ac8818914b)) (q (w 0x1524493847714da 0x11de107893d0392 0x248a4cfc0eb133d 0x83c49e84770aa2) (w 0xddc0c8891c841f 0x2d260f58c7488ef 0x2dc25c7c5491279 0x14446d14b998b86))))) (q (q (q (q (w 0x15446c0892297df 0x31ce5228ca098d7 0x328649186431271 0x2062661c6d70615) (w 0x20660068013002e 0x249c49185a118d1 0x15242a8892f152e 0x1b9c37b87bb0d6e)) (q (w 0x1fec44f8a4510ee 0x25140e681cf1622 0x1d4449e89391232 0x24543b187670ed6) (w 0x5344914da3841e 0x16342a48551124e 0x375431e893c9bab 0xe2c6608c289bb3))) (q (q (w 0x23a44a285cb1b2e 0x7240e78d031622 0x375449e8da31266 0x19c11387c9148a) (w 0x72c0e68dd91246 0xc620e4c20f122a 0x358448c4cc181f2 0x375449e8da30392)) (q (w 0x7266ea893d1ba2 0x18f46cbc54d1245 0x37560e48da39256 0x356c47483a7185d) (w 0x30be0e781cd1912 0x24f40e4854f1255 0x153c49e41c99baa 0x326e64d86149bab)))) (q (q (q (w 0x2c12432c8650d51 0x376610789150de2 0x3bc4a2844f17c9 0x2b2c18c8b110c2e) (w 0x7440e781cd148a 0x19c1588ca09bb7 0x376c3e482271606 0x72c0e68627125e)) (q (w 0x24346ec820f122a 0x368c19e8919067e 0x32863fa8736867f 0x73437f8b110766) (w 0x25041078915039e 0x18cc4914ddb8392 0x1854354892f09ce 0x1f243e98acb10d6))) (q (q (w 0x18dc49c82b11606 0x37446ec81d1039a 0x1d2c36885369bbf 0xec407788e90bae) (w 0x29146ad8319074e 0x24341588b030f92 0x7346ef86770c7e 0x37641078915039e)) (q (w 0x356c31b89389ab7 0x356e19f8d171256 0xcfc37d86370eed 0x356c1f885e30392) (w 0x189c6ee89388393 0x72449586fb0eda 0x37646ad89451bb6 0xcfc69341c9867e))))))) (q (q (q (q (q (q (w 0x20626adc1c91232 0x376e49985cf0baa 0x19c33c8ab918dd 0x18fc313890d125e) (w 0x3764637c1d1039a 0x1dbc49c8d5b128a 0x72448c833f0df6 0x21441fc41c98c0e)) (q (w 0x3764660433f8fee 0x83c48a81cf039a 0x249c19f81c9124e 0x72631e89230392) (w 0x83e0e781cd1981 0xcfe0e881cd1125 0x2e3a3b7c9d50631 0x38c57949d58392))) (q (q (w 0x248c2228cdc95e7 0x24cc2a785511256 0x24f44ea892715e6 0x27544938c6b0392) (w 0x24420e4c1c9127a 0x20621afc1c906be 0x275649985990b0e 0x248a579c4450a4d)) (q (w 0xbec0688ae50a8e 0x72c0e787d70a1e 0x72448886df03a2 0x2ad41af41d1956a) (w 0x1bfc69389448faf 0x248c3e788a498d7 0x3e418c863d0fee 0x24346358337122a)))) (q (q (q (w 0x24640e781cd0c7e 0x7460e88b8f0fae 0x1f5e4a2833f125d 0x213431e83f91245) (w 0x7462a4893d03a2 0x231a1fccdcf1245 0xd8c1b8872b0b36 0x3306368852698d7)) (q (w 0x34b21fcc63d07f1 0xfe448c8cdd866e 0x7444a0863f121a 0x214c3fd820e83a3) (w 0x18f4497892304ce 0x7460e889150c4e 0x2442107c4451a41 0x3042133c1c918d6))) (q (q (w 0x133430043f98d1a 0x31ae1dc83f6921b 0x2c120e8c1d1171d 0x744372893d0dde) (w 0x2c16448871c83a3 0x148c463858f1b45 0x72448880d101b6 0x2e3e0e889270a22)) (q (w 0x1f244a28a45185d 0x18f449188a518de 0xbec35a86df1282 0x249c0e581cf171e) (w 0x244431b893903a2 0x333c6cb4c2f8392 0x344463852313aa 0x1bfc17d88e915ba))))) (q (q (q (q (w 0x24ac4a286df1646 0x1d943b887591282 0x73419b8915185e 0x249c28881cb039e) (w 0x7360e4891103a2 0x231e3b1854d1255 0x99c38486270fad 0x2e3c17d82f50d6a)) (q (w 0xd7c4a081cb039e 0x244458187c91596 0x18dc49c82b10392 0x4246ed8b7084cf) (w 0x31241fd83b911d2 0x25144958923035e 0x99c3a68763118e 0x249c58187cf101a))) (q (q (w 0x87c0e4834303a2 0x250431b89390562 0x7360e6891906be 0x2514452884b067d) (w 0x18f430d892f1246 0x1ad436f89410c4e 0x73c0e68b8f05f6 0x244431b89390396)) (q (w 0x229430341c98392 0x37440e487eb0f9e 0x72e49988188393 0x21f209cc5910271) (w 0x7246ea41cd8a22 0x99e2b8814c839f 0x72e2c5857f0395 0xcfe2e084590a69)))) (q (q (q (w 0x1544491814d0396 0x73c49581c9127a 0x7260e889270a22 0x4520e5c4b704d9) (w 0x1d4c6ce41158666 0x7463ad89be839f 0x234a136c5111b71 0x70457a435f894e)) (q (w 0x10c637484308b23 0x2942303c64f1871 0x35c093461b8b0a 0x1f5e3768c3a824f) (w 0x311240cc00f1a65 0x1b7c571484b8e12 0x1f7e37387de914b 0x2baa3eac64f0fa9))) (q (q (w 0x67467648c78766 0x23a63b589c891a7 0x2542488c6dd1241 0x1b8444a49158dc2) (w 0x24661568b44912b 0x1de03b800700f1 0x1e616a823d05ad 0xb562ed84910bbd)) (q (w 0x1f7a16bc74d1095 0x1bc45f45db8dba 0x1ac4e845df92c2 0x3045d647df92c2) (w 0x24863748c9a9097 0x1cbc63b86d11a79 0x3a41cf859b0e56 0x80402c82269247)))))) (q (q (q (q (q (w 0x24ae3a88afe924f 0x1cba497c75b1af1 0x14143004933895e 0x24f659f86149273) (w 0x28424a0c27904ea 0x184a4a2c6e50dde 0x70c300495188a6 0x26fe3b985030b1e)) (q (w 0x148c4e4c0eb1999 0x78e12781e293ab 0x294637286e71315 0x27da348c6910e95) (w 0x294652889970de6 0x2b8e3118657174d 0x13b44f18ac11165 0x13a44f24aeb89ce))) (q (q (w 0x24342fd44e989da 0x2bd63a68afe921b 0x14f2581c5950e59 0x164c2fe4b238b86) (w 0xf641ca4b3f89fe 0x2e3e1ba871c968b 0xfd25c9c3e71725 0xecc37682db1996)) (q (w 0x2ae05585e8974f 0x2eb602180470a75 0xf7a3d8c7b10ded 0x5400485c50202) (w 0xbf617e873a985f 0x1cd2563c447158d 0x60261cc7050b5e 0x16cc3cf4c3b8376)))) (q (q (q (w 0x322d7c1c90b5e 0x24a2d9c50109ee 0x7245cb40938392 0x2efe0e48bbe972f) (w 0x2a82458c1c91161 0x7243bd4aa18392 0x1dfe0e4877e8ef7 0x1f72002c1c90009)) (q (w 0x7243c347dd8392 0x1f660e487d88f0f 0x1e6a3c8c1c90f21 0x72411d479b8392) (w 0x1e7e0e4879e8477 0x33f2561c1c91585 0x72462a4c458392 0x7260e488a698ab))) (q (q (w 0x2564370862d12c1 0xee409248a78dd2 0x324c0608826824b 0x14445548c831aca) (w 0x17a42a6857112a6 0x31be2d6873b0d42 0x16cc00b8013104d 0x180409c890d0e16)) (q (w 0x1d8c2ca81c10e56 0xad44548c6f12ae 0x25844a588a712be 0x1b84376895512b2) (w 0xee44ae86eb0dd2 0x30dc2fd4139832a 0x1d8c2ca81c10e56 0x30de2a18954914f))))) (q (q (q (q (w 0xee469b895918de 0x229c4ab4c6f832a 0x22a409c83b918de 0x2fbc4a948a7856a) (w 0x153c2a8895512ae 0x252c45389610a92 0xdc446581391b62 0x4941b1837312c6)) (q (w 0x225c0ca880907f6 0x229e1dc87f31086 0x3594454c0e1104d 0x144443e859b1926) (w 0x15444aa895712a6 0x36c44a585490a9e 0x258c1b888cb0272 0xfec092836306e6))) (q (q (w 0x210c44b81951012 0x17da637c3b90fe6 0x1bf439c85a10d5a 0xee42ca872b0e5e) (w 0x166c39546ad8ec2 0x255c2d687390dfa 0x31bc4b087610d5a 0x232c09c88a712be)) (q (w 0xd8c1b9837112c6 0x210c44b812507f6 0x4e60ca83b91012 0x14442a6882f12a5) (w 0x34da356c54312aa 0x257c4ac87fb113e 0x1bb431b86331b62 0x3844138c931296)))) (q (q (q (w 0x232c2cd8ab11aca 0xee41b9837112c6 0x2584288854d12a6 0x1d862a189550a9e) (w 0x34ea417c6bf16ad 0x299c41782f90d6a 0x1ab43b08125100e 0x4e455a85ad0772)) (q (w 0x20bc0ce8b268273 0xee42d687390d6e 0x2ac428889f68d5b 0x153c51688e30a86) (w 0xee42d68a3b01b6 0x17723b0c6ad01a2 0x14e426988a78aba 0x77431f813896af))) (q (q (w 0x4b414287ad0476 0x36c08c817102e6 0x6742d683b901aa 0x18fc4aa41398ca2) (w 0x201c3dc81388f5b 0x2b1439d819d07ee 0xee42d687390e0e 0x67454587610d5a)) (q (w 0x16b439c86b7105e 0x115430b41398772 0x28443148cf48c2f 0x15346c089de8d5b) (w 0x2c9c068862713de 0x1bac37486e10d5a 0xee441781390d6a 0x227a09cc19d0b5a)))))))) (q (q (q (q (q (q (q (w 0xee409c86ad992e 0x143e14139833a 0x1f1c103470783c2 0x139c35442078fb2) (w 0x3400988708ec3 0x18523e1ca01002e 0x2b2c18c87c78d92 0xefc6508b129517)) (q (w 0x14da562c2030d0a 0x24ca637c5190206 0xfe469544ad895a 0x24ce253848087f3) (w 0x11046b58d65004a 0x325e369872698ef 0x326e37086e31429 0x332e3ce88390af9))) (q (q (w 0x11a429d4ccd8ab2 0x843834ced87be 0x1a92010c2f705f2 0x299c33f8735097e) (w 0x1c1e43f886710ee 0x33f611e82450745 0x1d2a699c331166d 0x12a42fc4d3787ba)) (q (w 0x2a745194d3b8966 0x356e1d883171a7b 0x14a46bcc0250901 0xcc44cf4d97888e) (w 0x36763e68898933f 0xb6c37980f9062d 0x195432d87289b47 0x278a6e7ca211b73)))) (q (q (q (w 0x3bc6418dd18a96 0x1bdc44087fb062e 0x375636e82db0dce 0x31a46ecc55113c5) (w 0x124c1e983d10bba 0x37544c94ddb892e 0xe9c2a08c7b1bb6 0x124c3e18627143a)) (q (w 0x237a2a0c497091a 0x163c524871d06fa 0x16d42fd88970ae2 0x289448185e10dfe) (w 0x125c24983d307a2 0x368a2dac9f3074e 0x264c37b88810ff6 0xe9c29586e50b6a))) (q (q (w 0x2fe41f745b58dba 0x91c1778c2f018e 0x320c6ec40c78496 0x144436c80c70642) (w 0x123432d85b518f6 0xbc432c84970926 0x189c50e840b0a82 0x10342008db91442)) (q (w 0xc2436b8128818f 0x15244f942ef861e 0x14c19185390643 0xfbe2308dd88647) (w 0xfbc31182310645 0xc8e32c86570dae 0x196c36c85110641 0x189c50e83230cb2))))) (q (q (q (q (w 0xbbc07180eb100a 0x31c4bc84070802 0xbbe2338cb0818f 0x278a191c7f10451) (w 0x7fc58943ef8a8a 0x7fc079831288c3 0x151637f8a4c8a83 0xb644ae8233060d)) (q (w 0x36c462c854112f2 0x1b8c2008407074e 0xf4c4c980c7141a 0x1b8c63983d91206) (w 0x8ce36d80c7141a 0x17fc2dac54f0f85 0x28ec50c85a10d62 0x103420583a70a8a))) (q (q (w 0x1b8c2468493092e 0x8cc51280c7141a 0x283437186db0f62 0x10042068dcf018e) (w 0x2e3431e89e2818f 0x31c37d8a1c8467 0x2872063c407081a 0xe4c39444018a96)) (q (w 0x1b6c36e8a2112f2 0x1bda526c6550cb6 0x3762446c6ff111a 0x31ce31b8a1d0c72) (w 0x7dc0ff83251325 0x373e222864a9963 0x28726eac60f0dea 0x76c3068dd50466)))) (q (q (q (w 0x257432c8655044a 0x376e03389e29bab 0x32c26eec44512ba 0x90c0fa8ddf85ca) (w 0x37864ae81ff1326 0xb6446f80db05f5 0x4246868cb102be 0x1bdc44087ef0642)) (q (w 0x7cc01689790dba 0x28743718de10062 0xcac24b824b0c7a 0x7dc4ae81ff1326) (w 0x88c6ee860d1bb6 0x88e4ae86590caa 0x169c481810918f5 0x1ba433c8b9b0b5a))) (q (q (w 0x28843e18a2515d6 0x192c3b287710eb2 0x12341258937053e 0x286430784970926) (w 0x8ac0ed860d088a 0x7fc4c9832b0446 0x195414f8dd503ee 0x257463980c70cb2)) (q (w 0x88e20f841b082e 0x1b6c510876b0b69 0x124c24686e30dee 0x18f45754321892e) (w 0x1f0c51286790d52 0xc8450e87710eb2 0x1f3c3e9887f10d6 0x92c49b829f0446)))))) (q (q (q (q (q (w 0x286424b8493091a 0x1444216422398e6 0x32a430c43219842 0x1cd426f8bc8882f) (w 0x373c306441b8d52 0x1d1220fc6590caa 0xb122d3c6570cb6 0x35c36284e50efe)) (q (w 0xbd417b86a90402 0x1fbc5338867044a 0x220443b887f0fa6 0x163400d87c30dee) (w 0xd8c46f897903ea 0x36e41cc83930e4e 0x124c246865b0486 0x271432a864d092e))) (q (q (w 0x76c52686e312ba 0x179435440d78cf2 0x21fc53388670e6a 0x1bfc33c86e310ee) (w 0x139626f85fe858b 0x21fc53388670835 0x29340e286f710ee 0x288437f8a1d1432)) (q (w 0x1f0c16286f68837 0x19e406b8a210836 0x293420f85a7144a 0x123414f8a1d0dc6) (w 0x183c06384970926 0x2864123824305a6 0x1e7a06bc22318e6 0x321439a42c58cc2)))) (q (q (q (w 0x2b2c53383190c32 0xb6c11987c9148a 0xcf44c9897903fe 0x19e437486fb066e) (w 0xc643f882328837 0x25e407c81ff05b6 0x1bec19b833d1326 0xa7c37f841b13e6)) (q (w 0x1ba406b822312ba 0x1c9a119cc731432 0x106e32d86550b1a 0x28846dc84110df5) (w 0x35e06b82230466 0x88c06b87451449 0x31e06386570cb6 0xc9a06bc1ff0451))) (q (q (w 0x264a111c3251a96 0xfba119c1ff1bbe 0x19044f144118c82 0x196c28886d88b4f) (w 0x31a2f2c2e50cb2 0x18fc50e8dd90c82 0x15442d340c7818e 0x153431989e28b4f)) (q (w 0x124c24687710f86 0x40c4024a4d892e 0x18d40278d97042a 0x31a431185eb0bda) (w 0x31ec5008c8308ba 0x15442a4854f13c6 0x91c32b8a4d143a 0x196424b8493091a))))) (q (q (q (q (w 0x40c56388048bd7 0x13c16982150a0a 0x117431186350c5e 0x278c63d8a011906) (w 0x90c2a885490a9e 0x124c24682470cae 0x287210ac659092e 0x283410ac2150c4e)) (q (w 0x18c11440c7818e 0x163458e8a20891b 0x1341d0462f8ae2 0x6cc09f43a180a2) (w 0x14402683a10312 0x92c1f58497001e 0x30c21c413f848e 0x65444a40c38066))) (q (q (w 0x299c41783148743 0xc5644088770ff6 0xdc45108b0311bd 0x206a1f5c97906e6) (w 0x14446b248958a22 0x2b3c29b4a4d8b1a 0x286416688ba95d7 0x1de42a28be09607)) (q (w 0x6c445d82cd1432 0x26ac32a865b1402 0x283437186f5018e 0x1e7a5e4c731042a) (w 0x127c12c84bd19f6 0x321c36286c10e0a 0x19e46018bfd0d52 0x1b8c14f89c50c9a)))) (q (q (q (w 0x2b2c5228215141a 0x31c4d583b314ce 0x321622f89c8897b 0x195e32b865b1309) (w 0x2a824c2c1090655 0xb42654c2dd05be 0x90c10f8cb18c6e 0x10062008247018e)) (q (w 0xb44200863913c5 0x31c1238243043e 0x1004320895c8803 0x18fc50e4d0d9ba2) (w 0x1006200895d1a1a 0xb42686c44d0c19 0x1d5c3578a1d0b4e 0x280406382470486))) (q (q (w 0x10444f94d4b8802 0x10045008d4b0cae 0x37461f283949b9f 0xb441f7c63907dd) (w 0x31c12382431b9e 0x28046a5865713e6 0x18fc65844018802 0x91c1218401143a)) (q (w 0x90c6584401818e 0x264a658c0c7048e 0xee41d98903130a 0x18fc6584d4b874e) (w 0x278c3238a189963 0xa7c39e854b0cf2 0x28941d98215141a 0x26ac6588a1d0802))))))) (q (q (q (q (q (q (w 0x171450081af018e 0x2dc406389ab0b42 0x4fc31c84688a97 0xc4420082150926) (w 0x31c12182d1059e 0x4fe2a5853b048e 0x1bdc35d86b71601 0x7fc09f85a1062a)) (q (w 0x2834374854b12ba 0x100451283b3042a 0x31c4d58cb1143a 0x35c09083fa827f) (w 0x1fdc52287cf100e 0x288206bc1ff0626 0x153c36d8a01149a 0x6ac58142cf8dee))) (q (q (w 0x219c6c583fb097a 0x220443b887f1022 0x201406b895d059e 0x4fc0778101020e) (w 0x85450686e9053e 0x28742008a250766 0x35e06389ab1962 0x25742d081ff0629)) (q (w 0x1abc35882cd0bfe 0x6645008a191176 0xfec57e84bd0316 0x21fc40888671b16) (w 0x1ba414f888110ee 0x28941d98215141a 0x26ac6588a1d0802 0x18ec4ae413f818e)))) (q (q (q (w 0x2c443dd81ff1432 0xfec4038a4514ce 0x144462188df0322 0x1b6c36e8a2112f2) (w 0xa7c09f86f70d76 0xecc10a8a0d0dd2 0x32c450e8401144a 0x240a09fc0c71356)) (q (w 0x8aa06bc13f01ae 0x6bc500413f80ce 0xb4435886af17a6 0xfec0c582470486) (w 0x204406389ab053e 0x65448142cd9102 0xa7c1fd82cd059f 0x31c44088111356))) (q (q (w 0xd8c1b98be0859b 0xd2218ac6550cb6 0x240c084832d05ca 0xb341d383b91a96) (w 0x289406389ab1962 0xb3606b89930802 0x196c17283eb1791 0x26ac6588a1d0caa)) (q (w 0xd8c2008a25018e 0xc9408483ec87d7 0xfec1fa83eb0652 0x299c16682351a96) (w 0x91c44088771022 0x31c4d5829f0496 0x35c4c98401144a 0x1b742f28978846b))))) (q (q (q (q (w 0x1ba411a86f6859b 0x10045128215141a 0x287406b8993059a 0x104416840d79962) (w 0x32c450e82470486 0xfbc06380d713e6 0x35c4f98cb1143a 0x85a06bc231018f)) (q (w 0x144406b82191926 0x15242a889f313c6 0x31e0638215048e 0x35e022822f0431) (w 0x86410b80531ab1 0x85e0298cf6842b 0x1e7a117c05308d1 0x32c450e42318cfa))) (q (q (w 0x1bfc38d40c7818e 0xb362a689e2846b 0xbe418b80bd0041 0x2cbc10282db08c2) (w 0x1bfc36f8373162e 0x292444f87ef0ff6 0x861d98545112e 0xc6205ec1db05e9)) (q (w 0xfae0ff86191972 0xfac4c983d11309 0x227c44c87fb109e 0x16842ee82d9172a) (w 0x144410a83210db2 0x125c24982470cb6 0x1bfc31f895d0cb2 0x19e429f89f30dd2)))) (q (q (q (w 0x1dc450086371432 0x278c37d8759144a 0x28843138a0d0c7a 0xacc5cd43ed9a5a) (w 0x100631b8a1887df 0xb32208c63f12b9 0x165439342cd8c7a 0x280224bc6550cb6)) (q (w 0x146a25ec2cd1a2e 0x28846a585c5059e 0x27cc68a82150642 0x18f450689e30a8e) (w 0xac424982470c4e 0x28041f689ab0802 0x2894208821f059a 0x151c4f142cf897a))) (q (q (w 0x195c4f983ed8c7a 0x1be451282cd1402 0xecc66c4411859e 0x11843fa8544897b) (w 0x1be420d453f8dda 0x32cc30c441b859e 0x3e422983190a97 0x27cc2e2832088a7)) (q (w 0x14fc1e0890308a6 0xb34500841b1442 0x28344f1867903fe 0x1bb416d86270c7a) (w 0xcdc4bc895d1326 0xb3c249833d0682 0x264a166c4010822 0xe8c0d08333097a)))))) (q (q (q (q (q (w 0x1534500849711be 0x18f450689e300ce 0x18fc4ae82b10c4e 0x1be412582431b72) (w 0x26ac2008411059e 0x1ba4010424b859a 0x15146ce8b8c8043 0x1ba415883b303fe)) (q (w 0x151454d83f48837 0x138430344538dd2 0x219c5ca8b210d52 0x20343c38a671492) (w 0xff433088071012 0x1bfc4e2864d165a 0xedc1d686df0cf2 0xccc4bc831508a6))) (q (q (w 0x18f44f1841b1326 0xac43138a0d0df2 0x92c510863f12ba 0x26ac20882cf0802) (w 0x1342344497859a 0x42429d818709c3 0x62c1f689f30b8a 0xe9c1dc8903092e)) (q (w 0xc542a68a0108a6 0x106c4c9833312f2 0x189c506863d13c6 0x288431f895d0562) (w 0x100416689ab0496 0x104416786f90926 0xb360ed860c8497 0x7d2167cac30fb1)))) (q (q (q (w 0x183429281f58062 0x196432a82430a22 0xc5616e82f68487 0x21521f6c58f16a5) (w 0x3fc5b444018f22 0x2862208c51505da 0xeb4643441b98e6 0x125e28285f88927)) (q (w 0x90c2a283031a95 0x2b94506841f042a 0x1a6c1238629088a 0x14441258a1d0dc2) (w 0x1b6c37b887714ce 0x8561258a1d0dc2 0xc0c1d382330449 0x107c121854503b6))) (q (q (w 0x18a42228ae5141a 0x22043e985110d36 0x1b6c37b887714ce 0x92c50e895d0dc2) (w 0x15244f98bef1442 0x106c500855113c6 0x1082119c24b143a 0x107c1218303060a)) (q (w 0x18a42228ae5074e 0x1a6c063869f0e6e 0x14441258a1d0dc2 0xacc45d81c50dfe) (w 0x2e5450640c792ba 0x17e430085a10bd6 0x71428280c70c5e 0x26ac11982b31176))))) (q (q (q (q (w 0x21dc5248a67042a 0x1b6c37b86ff10f2 0x278c4f98bef1442 0x257450085510a92) (w 0x92c50e841b0dc2 0x1f640fe877e818f 0x28742a780c683fb 0x33c412140c78496)) (q (w 0x278c4f984450b86 0x287449b85510a92 0x31e0638a250496 0x85638085570e31) (w 0xc4a063c0c71401 0xdac38d423383fe 0x153c06342438e06 0x28da063c24b143a))) (q (q (w 0x9443cf42478662 0x106e37f8b94860b 0x1b6c37087b11475 0x14fe3d8841a883f) (w 0x1a922f2c1af13a5 0x292432f8719093a 0x127643f886710f2 0x92c50e85a7018d)) (q (w 0xedc1d687dc818f 0x169e5e08c028497 0x18522f5c0e716c5 0x19e45ca86078d82) (w 0x9ec14186148c5f 0x2c4c11082f68c9b 0x20443fd87ef07ea 0x131c25f86a88443)))) (q (q (q (w 0x19560d58986897f 0x61c02582930431 0x195e0db89c107ca 0x233c47389c11189) (w 0x195e2e586568cb3 0x8aa32dc5cb125d 0x1bf439a46af80c6 0x70c47e46b18e5a)) (q (w 0xac41144735836a 0x89c0f18228900b 0xe0411d87fe83c7 0xf3c0ea824c8703) (w 0x31c19383290792 0x7741b782f48fff 0xb6c0ee8a4a90ab 0xaac15187d89177))) (q (q (w 0xc561b5831491bf 0x240e1d583b50fb1 0x309a49bc04b0431 0x199c5518363017a) (w 0x10d60168434817b 0x754192495d8c1a 0x1d444d2497983ae 0xde417a47538ea6)) (q (w 0xf4c3a3437983ba 0x261e0ff8618930b 0xf324c9c2570455 0x31c12643cd818e) (w 0xf2e06383ca849b 0xe324d5c0c71635 0x31c5a1438d818e 0x274e0638b40938b)))))))))) (q (q (w 0x296a1c2c0c70709 0x31c55949e3818e 0xf7606383dc93e7 0xe2a500c0c71821) (w 0x31c614438b818e 0x28660638bf0941b 0x3250ec0c71801 0x31c131400d818e)) (w 0x28860638ac084c7 0x5a009c0c70025 0x17818e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,314474553079777614694311190581),(17,7674638256168252850309),(30,13208400238163494363143),(32,129659876868988179732037639),(59,109962438246537),(60,1080969475564830864),(71,8191210140627843072015),(73,389300641935207681905832873525591345864708),(82,113260906021007),(85,871539107576435612249766371343),(94,762648444787387575371703951380),(95,126033542186047456325828627),(97,7342691439533838475398),(99,235),(101,100067639189659),(102,1491011),(103,7932901679850289528979),(107,1035925232752582793),(125,139102315380893),(136,13577312605486631624745),(138,1121500773102297223),(146,1441221704109490207),(147,124824616379946375282081811),(148,14094213268),(151,1270082716897075218),(155,9224371956933029240979),(156,4685909879624235917343),(157,1441187618913443871),(159,1333105625097642020),(166,14765711561),(169,62870636581021727692275848),(188,1153060608667254995),(190,62871189992352237745176712),(199,623979815286658158755778363540),(211,106389051217826614903808017),(228,419247152002633912475140212974032112369668),(229,138554573168781),(230,139103322169492),(231,140204712665261),(232,1148550411231920335),(240,1315075283132653572),(241,89471283784231328468238340),(250,810742502202318997),(254,17613609726801645310645872814238875652),(259,262460819745340580137078677510),(263,139103322054804),(266,14020088509751603486811),(267,118211594215559),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(272,71946858883413538964472055771764768809),(273,69520245219352135872135336),(278,140754199961781),(279,1035941177416278183),(280,18777597050402363529304283675741339692),(281,11437445230550092947478),(282,14020097521899197530172),(285,1806001728584532012),(289,14020088509751603191861),(291,855784546662424726),(293,14905541226988472623148),(294,102266259734690),(302,8855301943827497287845),(305,77380587498732848208527522),(307,14430052445),(310,140202162643094),(315,86441664311034065799340054),(318,11437512780695877312527),(319,7261830582517509964676751480389638),(320,120960038019220),(323,128452426897000134244352014),(350,8892384591956164354210),(354,20771479616327491572077834781940203566),(358,129757540286501),(359,262463237744594295481530769412),(362,1144037465621446814),(363,1148557009912176828),(369,1396180759832092691),(371,77078245219249011094184093),(375,8523395679382683246727),(378,1387141674136010772),(382,38387564232372776082063408),(386,2150158270771006118243477641109550),(393,1396149973036613654),(394,11363757363134139375652),(397,9187442420738211446838),(400,1035949974515990728),(401,1400645875143065608),(415,1013428127752904905),(423,1040449725517078678),(424,126035017979635242799349786),(428,981889732597473426),(430,1148524020133961878),(431,140754468610253),(432,11806425149670160670752),(435,11806488233050628382752),(438,14020088509750529450013),(444,11363433064927097757716),(448,307041168638452088749129302044),(450,869298643609600157),(453,1139514621721690274),(454,1139514621251829917),(455,633896029395834130855070261393),(456,8043649714781443809426),(458,9445881521098324426911),(464,4686017994053174820895),(483,120897230824728158263427102),(485,869299742987010207),(486,1148524020670759074),(490,3416349),(494,1148522920622260386),(495,8523395679379461947524),(501,59489240890729807182447129816744738857),(502,8302003221449130893469),(503,2576175540341064627149886133182481),(508,631425893486019157450286407842),(512,1643872141999194156),(520,100615985537171),(523,886432171444096445264750764070),(525,14093884498193834369118),(527,572025880273731646),(534,69521425950599287018160262),(535,11437661434118532382758),(536,1612358493171146819),(537,824256599484973119),(538,98967322140813),(539,887298196832829572),(540,896305396087570564),(541,950348591616016516),(542,124804368744580),(552,108203214796074095909396553),(553,314474553079777614144354091056),(555,12027664488512367419398),(560,93696104915640006664953897),(564,1035941177416278150),(565,1035945575462789254),(566,1035945575865442438),(571,309521584181342465947833983005),(578,15053020595190753755202),(580,923326993851793540),(582,1333091880732508177),(583,932334193106534532),(585,14093884494345342033979),(586,986377388634980484),(587,8302034753246343725201),(588,119860593524899),(590,113945870734200160901775437),(598,1153060606586691772),(606,314467902216666120478404116488),(607,1657386791655301168),(624,1035941177416278159),(626,1153045214564450385),(628,1080973868241920017),(636,72845418376549429549342860),(653,314474553079777614144353992736),(671,314474553374993101359086887006),(672,11437445230550092947487),(674,115457101809206640602046526),(677,11474406299083423137830),(685,1013428127752511638),(691,122060489285782),(692,1139543211977179324),(693,9445881507354093740240),(712,8301958157414907936913),(723,7748766872050815147557787460485182),(727,2576128491667288936085707345477676),(729,8634089656273022886021),(730,1008926177124515961),(749,544968543952085012),(751,9150490359409638965264),(754,11806479210458210877493),(757,14765236357),(771,13208422764408774385702),(779,108203214751035349178564615),(781,140754468872411),(791,945894393560890520941642891302),(806,13208400238163494690863),(810,36574359997423611533574161),(811,5172583969358076896419974768468118),(812,440756830163169145189180882972),(813,77077913344507011067535505),(817,1639371844329504812),(818,1639378441399271468),(820,9445818464105330745520),(822,1153061709319905485),(826,1135039063399170220),(835,14462751817976295047214),(836,9445881521099398504670),(840,9408965504507206680751),(842,1144046262788341934),(843,1080995317645164718),(844,1144046262788145326),(854,1724914395572043808),(855,1333091880732491793),(856,7748506937589557275769059312255070),(870,14765162643),(899,113945944521177555251593295),(905,1144052860663316666),(922,869283249305419806),(925,1720444884026638398),(926,38387453479834795660148768),(937,1157565308946088000),(944,13577312605487772540976),(951,767587811868264345314705948710),(957,1751936540138848260),(958,1396185707164516383),(959,1787965337157812228),(960,9445602263833815408807),(961,4169450602747180384273),(962,3318039),(963,1842030525603495980),(964,126035128903311657187844116),(965,3514653),(966,1445717610041311280),(967,15237542059880044871702),(968,1751958533056086060),(969,3318029),(970,3350797),(971,3318031),(972,3547409),(973,1769972931565568044),(974,14352044320389790793794),(975,262470492037476332793191841836),(978,3449113),(979,1265537886321950728),(980,3514649),(981,3547417),(982,136903559659560),(983,3318043),(984,210564597858420),(985,999917328669073543),(986,7933005284632488460420),(987,3547421),(988,3383583),(989,945899833727092297571810943031),(990,3547423),(992,3252517),(993,1008926177124515936),(995,13208400242012120834086),(998,3449129),(999,3481897),(1001,3547433),(1002,37480722203628425615786028),(1003,14093884489946423025695),(1004,1783483730447679532),(1005,123708817047700),(1006,1819512527466643500),(1007,74960817064825511073480744),(1008,3252551),(1011,900806792731754519),(1012,3121461),(1015,3547445),(1016,2548009),(1018,3137847),(1021,3547447),(1022,3318087),(1023,7121271975400583823510),(1026,10920981434130827100168),(1032,3547457),(1033,3318097),(1035,3318105),(1036,1035946125218201747),(1037,139103322128580),(1038,3449161),(1039,1148557009039925468),(1040,80273342496875),(1041,12950091770787864870978),(1042,14610298737421724516418),(1043,756685010740740136),(1044,900800198816596040),(1045,864771401797632064),(1047,1720444882952634419),(1049,13577312605486161862673),(1051,1134987379439861884),(1053,11806208974137992675345),(1055,1143994578694602878),(1058,3514721),(1059,1080944183911415920),(1061,118210788761747),(1063,3449191),(1064,3481959),(1066,11363487112520941248532),(1067,7121271975400583717014),(1069,11843381716801477419039),(1070,963850593599782998),(1071,15053047628335000698926),(1074,1337631219118637104),(1075,3481969),(1076,819735405523927094),(1078,9445746397715199418513),(1079,1035908187637710950),(1080,1008886589873487968),(1081,810728206269186100),(1082,657604719426961424),(1085,3121529),(1086,139103322128532),(1089,7748667831708851914846762539794462),(1090,114855184725738376880095292),(1092,72845455256526777146785932),(1093,36574359997397222918848544),(1094,38388007003783337568075836),(1095,15790975927630359339028),(1097,108203546859990918712016934),(1098,139103322169540),(1102,1441187619047702557),(1106,14020097521897922011165),(1107,9371954918371362455710),(1108,6198813155830516449320),(1111,140204713017569),(1112,419247152002633912475140212974033521770502),(1117,3456788386828252150479121295447848218536230916),(1123,15237582613718174720038),(1128,7084252354570109820981),(1129,4685968444011913281567),(1130,1117012568181407864),(1135,14610330271413866733609),(1140,626468390340754003970409906321),(1146,9371954918370355814558),(1147,711649014467035166),(1153,14610298723676822274079),(1158,1153045214430617760),(1160,36574359767707044047749149),(1162,38387859407283608938086431),(1163,9408893443614701092999),(1164,37783212016539602115731488),(1165,9445872513899875238061),(1166,36574359997397223053164576),(1168,38387453520385336395939878),(1169,140754468380829),(1171,1333122117302255623),(1173,1148557009174143198),(1175,77077913344508114605703313),(1177,8154384229017440518280),(1179,1035923583082487951),(1180,9445746396615218036881),(1182,886458764233279464572287639590),(1184,886458764233247912985744498726),(1186,136354877857879),(1192,108203214782563297027350601),(1198,8707881124070914588813),(1206,8855473082259450224692),(1212,104465954168995),(1218,9445881521098123124919),(1219,108203214782563295148040233),(1225,10920963410386737242120),(1231,824258249557876869),(1237,55617340025844523399823508),(1243,810733703222796349),(1245,9445818456959444811983),(1247,1085491218744877213),(1248,9408663734191356371094),(1249,7379517371482253041727),(1250,851279847053607069),(1251,77077323003645814291841183),(1252,896315842521899142),(1254,77378373727311667630825632),(1256,1116972980930379896),(1257,869298644079460514),(1258,8117513257767505510534),(1260,846777897163571333),(1265,68009604521225754697244822),(1273,105015844151461),(1280,1139516821281816738),(1286,77380661294708645384437919),(1292,628931575185540759222739976340),(1294,77075810226509984157679766),(1296,869296994543485073),(1305,11806208974138932191261),(1306,828761848849604741),(1307,855785096552554646),(1308,6936804533563372576901),(1309,14093884498194169839678),(1310,14093884498192558907423),(1311,9408852908468268966048),(1312,1148536116574019782),(1313,886458764233247921232484286486),(1314,3383607),(1315,11474446839726003904543),(1316,3416445),(1318,139103322169477),(1319,1153061708313116883),(1320,136353804632183),(1321,837758051981418645),(1322,544759509646406076895413289100),(1323,11437535333329435811862),(1324,13023973324872827199510),(1326,16846127252),(1327,1153060607929057428),(1328,11437512784544503603222),(1329,123709487816852),(1330,1153061709319864540),(1331,3383679),(1332,1013428127551529110),(1333,115462211010693),(1334,118210990350469),(1335,309521886338996907253506474064),(1336,11363716799950764785693),(1337,1148557009912430812),(1338,1157562001754161216),(1339,9297884160865784561694),(1340,1148557007965921468),(1341,9150310206077084893214),(1342,3121473),(1343,1148557008301686972),(1344,1148541614803132575),(1345,2548021),(1346,9445881521099398504638),(1347,9408668240540568117398),(1348,105561169854504),(1349,1022632168554671294810721402902),(1350,14130642861308592652320),(1351,123709152665801),(1352,1153061709319864508),(1353,999917328266346631),(1354,122060220809351),(1355,14093884496543291547703),(1356,8302034753246612496544),(1357,3137857),(1358,2629943),(1359,8633945523490613698722),(1360,2150190453584585897409895756611588),(1362,6936804533563641110676),(1363,9445872513898734166197),(1364,14765711508),(1365,703187724824897537175839735820),(1366,139654620700759),(1367,1153061709319749822),(1368,139102315061396),(1370,3416373),(1371,968389382095683719),(1372,10957897465019555921958),(1373,38388006850631808615448607),(1374,118210789007510),(1375,3449209),(1377,1787965339640979460),(1378,38387896309799845997486127),(1379,936859236700397701),(1380,77077322891037679987900558),(1381,3383655),(1382,123314603042287727034376258),(1383,950360688727212182),(1384,1139534415481462938),(1385,9445872500154973159629),(1386,140204712927420),(1387,101166009729078),(1388,5071218963364539035397663084396678),(1389,1153060609002537147),(1390,4612235510911798231069),(1391,11400650854583918886972),(1392,309521886338902304169849552916),(1393,631419243840446821342454792354),(1394,14094508180),(1395,14094073989),(1396,14765670605),(1397,8191322743814277611670),(1398,38385793119740276106379296),(1399,314474553190408538990710325280),(1400,2531625),(1401,120960373563540),(1402,1148557009912447198),(1403,11843372712352948125756),(1404,122060489285767),(1405,11806488200064138477599),(1407,1153061709319880926),(1410,15938549896716468584508),(1411,115461875015701),(1412,15385147574505182036028),(1413,11363716799950899028004),(1414,828762948898160788),(1415,1139531116677685405),(1416,11437553318590417354790),(1417,11437512784544503603238),(1418,62871706505693199774892168),(1419,11437553318590417379366),(1420,99516138307731),(1422,14020097521899197530204),(1423,1139534965237235890),(1424,14020097521899197399100),(1425,9408852905719624155286),(1426,314474552304843223513463832608),(1427,287221736446443471758726266900),(1428,1148555905367113890),(1429,309521886338974364513270726688),(1430,37783433354935644281241632),(1432,38388006967726499579748405),(1433,67102393593621030745907350),(1434,277331515939624790701357154348),(1435,846777897297813668),(1436,15975411826677053276198),(1437,828762948898234525),(1438,1121496924677243028),(1439,77380144799411770892746909),(1442,9445881521098324451487),(1443,9408830389920510238877),(1444,1139516820879220905),(1445,828761849185280148),(1446,900799097895395409),(1447,1121499673590669476),(1448,1121500773102297238),(1449,8302025743298779676831),(1450,105563586043937),(1451,628941248031114869486241693846),(1452,1153061709319880894),(1453,11437512780696078565398),(1454,14093623317),(1455,66497856775239681491239059),(1456,4868332964281059952614886513688712),(1458,14765670601),(1459,762637562868388334203147034674),(1461,3023129),(1462,66499000599473590939918484),(1463,8191075032088595030158),(1464,14899929238),(1465,124258908332187),(1466,114852565098911132782338093),(1467,99515802632220),(1468,828761849185075333),(1469,38388006967749042118574128),(1470,11474397264393022095380),(1471,19647332212727234408218646),(1472,123709487833238),(1473,1144038015242321948),(1474,123158724870231),(1475,14430011540),(1476,1441220604597764125),(1477,14093884498192089227295),(1478,1333105625097642022),(1479,114852565098911131373150253),(1480,579421832775745762476176982148),(1481,77077212287142677800280218),(1482,14093884496544566927454),(1483,2150128559605231334346751075393563),(1484,140202833797270),(1485,314474553264290115618882584624),(1486,3137895),(1487,136904298733752),(1488,76775644847480476873851038),(1489,117658348609669),(1490,66497856833787026402869393),(1491,38385793119740276307787798),(1492,1013428127752904902),(1493,123709756727494),(1494,122060220211335),(1495,118210789040275),(1496,74961592138865116760277112),(1497,9408965501208202059959),(1498,1144050653183565944),(1499,109960826789897),(1500,136901278171188),(1501,896317493198864519),(1502,569516195697485668369336287366),(1503,172884213875445638383925584918761343156265),(1504,13208422764408774385734),(1505,9445746396615486808224),(1506,9445872500153832251552),(1507,136901277843508),(1509,76473265944736015861588117),(1510,138555176222832),(1511,5760439563852157033776580529463316),(1512,9445818456959444705440),(1513,9445746393866908729503),(1514,9445818456958974943392),(1515,9445746396066401747101),(1516,9408708773487305965734),(1517,66497856896837421320347796),(1518,124257968619629),(1519,1153060609606951100),(1521,11363716799950899027988),(1522,1148541614467629206),(1523,8523224525002509566087),(1524,68009493737162027396350088),(1525,67102393539577835217404049),(1526,5030552625516973389041000359534712),(1527,139103322169545),(1529,9298023808193663434908),(1530,1396180210076278806),(1531,828762948898250902),(1532,1148541614467727510),(1533,828762946816958503),(1534,13577375657532561612848),(1535,1080943079768596521),(1537,14093884496544566927422),(1538,77077913385045457242562722),(1539,9298239956233342033961),(1540,6494006103054195196039),(1541,136352864600151),(1542,8855337954475728314409),(1543,968373436358566035),(1545,8855301925678172479529),(1546,1153060609606779077),(1547,14093884498194169970750),(1548,9297978754048064987190),(1549,77380661380303427791585442),(1550,9298194926832661831741),(1551,9298059818841827450941),(1552,14899929223),(1553,1950094376940470304),(1554,138004548583588),(1557,14093884496545103724606),(1558,968380035039142047),(1559,1040455223410417811),(1560,869298094457921700),(1561,77078171589914098054824056),(1562,887303695062114436),(1563,117659019255848),(1564,14093884494345342246999),(1565,68010268423848631332905102),(1566,9335178524913699397813),(1567,7674777890300112208007),(1568,120960373399709),(1569,139102315258013),(1570,421967749342159459622661963987299036446724),(1571,1148536116574019785),(1572,139102650998985),(1573,120960373399685),(1574,9150589481488032718968),(1575,981897982156210240),(1576,1144034165945630846),(1577,9150553421901131186296),(1578,2576128490155799620174094440783916),(1579,869299193969549462),(1580,11437512784544503578655),(1581,999917328266420359),(1582,968389382095757447),(1583,14020088509750529458235),(1584,14093884496544902029359),(1585,74960485212607560323203220),(1586,968389381894627487),(1587,138003609215111),(1588,127008492937417),(1589,11806488200064943783967),(1590,1148557009375576286),(1591,122060220588179),(1592,14020088509750529499195),(1594,1139516820879220900),(1595,945868635180155013),(1596,120960709066900),(1597,981902380337037398),(1598,120960708944029),(1599,108312969494662),(1600,11806479192865621934111),(1601,127008023060630),(1602,7933005284633763659925),(1603,14093884494345342009403),(1604,11437512780695877238815),(1605,9298167939327006572692),(1606,13208332681418425950249),(1607,19647332181198188725927944),(1608,1148548762098712766),(1609,968389382095954055),(1610,936861435925414024),(1611,1153060608667254963),(1612,9150553435095270621214),(1613,139653412757623),(1614,74961333834901890245099640),(1615,15237582613718174720022),(1616,11474446838078146199614),(1617,9445881514501053358239),(1618,15237582629114894598206),(1619,10920936392636995239944),(1620,2150190453584401461496005454520324),(1621,4686035998005652668447),(1622,314474553190408538990576066592),(1623,13490094227),(1626,72845455265533976401526924),(1627,14093884496544365264951),(1629,15237582630764162039870),(1630,1932061833804546056),(1631,1400637077774827528),(1632,138003474841748),(1633,950360688592978068),(1634,8855446076609772716231),(1635,1896033036785582088),(1636,1080983771162443888),(1637,262472305979671133941301526556),(1638,262472305979617089645590052891),(1639,968389382498754719),(1640,626461136084909589234153734276),(1641,1855518784765689888),(1642,255035295425001063863829135382),(1643,115461875736723),(1644,255035295425001063863829135368),(1645,1080995317645164735),(1646,139104932602039),(1647,19647073926779507122102294),(1648,999917328266616967),(1649,1121496924677243037),(1650,14093884498194169970782),(1651,72845455265533977341075596),(1652,70728949664524332602507421),(1653,38387453479834794720493599),(1654,549710364806472495737670254724),(1655,963857187447693335),(1656,999917328266600610),(1657,136352864600161),(1658,16644636769),(1660,12027664488512367419431),(1661,11437445232199360462895),(1662,864795044384989340),(1663,7010591510958326538409),(1664,140202431144134),(1665,1396151622304055327),(1666,114852565098911132446892085),(1667,1076486768202145926),(1668,131405062922374),(1669,579423948211471653439678988439),(1670,129757540024453),(1671,136900472864808),(1672,9445746389468392456351),(1673,9445746397716004724893),(1674,139104932864184),(1675,140204444491960),(1676,66800826099900788803485832),(1677,1035950524204638342),(1678,14094316844858177691710),(1679,1139548160853287132),(1680,139103322013844),(1681,77380661420835825109229702),(1682,1035941177416278153),(1683,140204444229816),(1684,15906603218),(1685,1148557009173881022),(1686,139104932602040),(1687,13577312604388260708369),(1688,8486470663288422318214),(1689,846777347407683748),(1690,14093884491596093440062),(1691,631424986680973997978596769954),(1692,968384431474663519),(1693,1067476821644779680),(1694,11474167580812160262173),(1695,76472675504795624666341524),(1696,52896666541324006669254792),(1697,101167217918085),(1698,14430027926),(1699,14765596820),(1700,815243901531111464),(1702,9408843898517549547550),(1703,77380661420845722727334094),(1704,14765711556),(1705,828761849185149061),(1706,1035925232349929606),(1707,1153060608667295932),(1708,118210789040263),(1709,292173496529775496914805170198),(1710,3088695),(1711,8634089656273023344775),(1712,140754200043701),(1713,9187491980684071280800),(1714,14765670533),(1715,11806208971389683367967),(1716,292173496603584993957834391574),(1717,14094540948),(1718,9445818456959444811977),(1719,8302025739450421870751),(1720,120959769223301),(1721,120960373203077),(1722,633902378470239620021729198242),(1723,123708548292756),(1724,7674750867053080649861),(1725,76473450434700800018350225),(1726,139104999809212),(1727,68009715161149554038136982),(1728,14430052500),(1729,4462669916623847844076646281920645),(1730,633901773896631326170330546338),(1731,9445881514501254799550),(1732,9445881516150522241214),(1733,11806488200064943972400),(1734,9408852908469007302810),(1735,67103094659984316997820566),(1736,11363757332347545362452),(1737,9445872506202152771741),(1738,9445872513898734166173),(1739,990906280721301637),(1740,15385107008019447037972),(1741,9445881514501254660255),(1743,9445746397715132317841),(1744,11806208975237504303121),(1745,1396163717401862197),(1746,1017926228882333860),(1747,13208945181965079560262),(1748,118211594543254),(1749,9445746389465640984721),(1750,1153060607593390268),(1751,14093884498192558989367),(1752,11437512784544503603231),(1753,139102650605716),(1754,1135039063399170237),(1755,1148557009912316094),(1757,93091568047714663261249556),(1758,1153061706366836926),(1759,131957436235919),(1760,136905372737720),(1761,11437553347727475515423),(1762,14698111124),(1763,67103316034428948330987652),(1764,123709488226502),(1765,1121501872748150964),(1766,8302034746649542385821),(1768,9445881521098324369567),(1769,93696437024588977114882070),(1771,9445881507353287975057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544160,get4 s2544160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a248bc0c7122d 0x31c1c74a25818e 0xaf606382bc871f 0x3012525c0c71a15) (w 0x31c5c84a5b818e 0x23a606388e89547 0x35d2559c0c71b09 0x31c54f4ac1818e)) (q (w 0x2bf60638d5e953f 0x34da2d9c0c70b65 0x31c1fc4b01818e 0xfe60068872818f) (w 0x1f72581c1050655 0x5c41b4b1b875e 0x13c457e800d165f 0x4c4374b4189f6))) (q (q (w 0x12025a1c00d002e 0x6f4462406f80de 0xfe239ac73511b6 0x1a9a1fcc0170026) (w 0x5c4134b6390ce 0xf2454f4b69801a 0x2732212c42b084a 0x10941c38a01153e)) (q (w 0x10963388a90870f 0xbda215c3730e45 0x4c59749cd8d8a 0xdbc3ee4a91801a) (w 0xddc4654b2f86ca 0x27364e6871c9723 0xc2a450c1ab1141 0x1a425e4c1d703a6)))) (q (q (q (w 0x2714552469187ce 0x23ca552c3e307ba 0x9325f0c1b70386 0x1d0a5f8c3e107b6) (w 0x4c00c4c0189aa 0x2da2602c00d002e 0xf241264b698026 0x304633e86a88793)) (q (w 0x2f6e1c68bdb0499 0x250a613c0c110e5 0x61a614c1d318ea 0xf3c1e44c73874e) (w 0x3fc08288708793 0x32ce34087369963 0x93265cc6c11805 0x24fa599cbf11666))) (q (q (w 0x33a60e98913167a 0x33de08280ff13a1 0x2862685c0ff0031 0x1ffe1728b4b0ffe) (w 0x63e184838b031d 0x235250ccdbf0309 0x140446a4d378b06 0x2ca41734d4b89ee)) (q (w 0x172446a42e7849a 0x35d633c8bc09abf 0x21aa6c2c6710499 0x6ac4594d9d9022) (w 0x373e3f983169b73 0xb126eac6c50e6d 0x164c00b42c58cbe 0x13043534dd98b06))))) (q (q (q (q (w 0x1a4c3a544c18d56 0x34de2c98d369bb7 0x37762de85c711a9 0x10e26efc13113a1) (w 0x10043314de19776 0x1a2c33586b28803 0x19ae27f86008cc7 0x36f446a870f1689)) (q (w 0x6f42fd85ff094e 0x263a5a2c3d90b96 0x344a6f1c6ef0de6 0xdbc0f04d138b96) (w 0x1cf26f2c2f905f6 0xea458d42a5854a 0x379e1dc8d349637 0x22ea12ac2550701))) (q (q (w 0x73c1e6438183be 0x1d1426c8aae839f 0xde445847458e12 0xcf419b89669163) (w 0x37a631b86969177 0xf9c1c584251419 0x1bbc4a8438b955e 0x254619e8d2c884b)) (q (w 0x18ba506cadb0579 0x1202557cacb14ce 0x4c4144adb80aa 0x20ba6f5c017001a) (w 0x2bb41fb882f9536 0x68446d4ded8766 0x37c634b8b589bdf 0x2ec059828d05a1)))) (q (q (q (w 0x2cbe0028b2e851b 0x1c9a6c2c70d1b09 0x2d8a6f9c66f0b3a 0x1fd469a4b638cf2) (w 0x127c3ea4df588c2 0x37de35f8d988fab 0x1cba6fcc1c10171 0xe361c6872b1b0a)) (q (w 0xe8a6c2c7451be1 0x1f540884df186a6 0x996132860c8fab 0x8c26fdc5950719) (w 0x184408842318cf6 0x13f404384b88c23 0x110e33784430b3a 0x2c9a17bc1dd05ed))) (q (q (w 0xbc61a482f905e 0x35e14480d6986b 0x2e4a4cfc2e5133d 0x1bac61c4b938bb2) (w 0x30e63708ce48dd7 0x196a58ec6db1639 0x6dc1f6465b8376 0x374e3768dd287db)) (q (w 0x1bda5f1c6dd17c5 0x1ba42a24dfd8db6 0x118637884608a8b 0x2dd24c3c6f1130d) (w 0x27141734b758dbe 0x341636f8d0485cf 0xe1a215c6df0855 0x2f244d54387866a)))))) (q (q (q (q (q (w 0x2b163768ac49357 0xb12552c3311549 0x1d7c5a242c58c9e 0x2abe3748aae968b) (w 0x2502118c6510461 0x1ba431749418406 0x63e5e4818e8c5f 0xfaa6fac6ed1be9)) (q (w 0x166c69f43eb8de2 0x34fe1cf80e9061e 0xe2a4a0c6f11281 0x1b2459c438b8b96) (w 0x19e469a8921113e 0x2ce619b8d149243 0x357a6ffc6d30659 0x9643534d5f8b7e))) (q (q (w 0x2fc45f58b3284b3 0x1e3e3c787a09667 0xfda5f5c1df05f5 0xf9c6ed482f905e) (w 0x13dc2fe4ddb8bb2 0x2b6e2278ada9c03 0x35ba701c5bf0bf5 0x5c47b4d6f89e2)) (q (w 0x5c006843c9c0b 0x144c46a4e078026 0x382e27b85f89c13 0x189c2a3862913cd) (w 0x16142cb8b689c1b 0x38428a8ab09c1f 0x364e2cd8d929c23 0x17ea709c0310a51)))) (q (q (q (w 0x29ec4838bc51abe 0x38564d78a050ed6 0x98e21382bb04c5 0x18040c98505117d) (w 0x28143b5858d1c2a 0x299215dc18b135e 0xca2213c7091236 0x61a48dc1d703aa)) (q (w 0x38562e48a658136 0xf1a706c5491c19 0x165c46a43c78476 0xa2c1264e178b0a) (w 0x49442d882e9c33 0x18d44f3485b8772 0x150c5024e1b8a8e 0x20be1dc882e9c3b))) (q (q (w 0x3b270fc2dd05f1 0x14a436885151b2a 0x11143b5858d16ca 0x388e07088729c43) (w 0x27425afc0e116bd 0x93c1fe4e2581c2 0x386a713c36f05ea 0x151c4b74e1b8a92)) (q (w 0x38ae2a488e29c53 0x35ea716c5491815 0xabc1154d7b8382 0x4c00b84369c5f) (w 0x38c622684490932 0x166c39586d11561 0x3bc5fd4ab18732 0xbc01480b29c67))))) (q (q (q (q (w 0xefc0fc8b12805f 0x38de15988b69c6b 0x38c271cc0970165 0x1e1c42f4e3b921a) (w 0x8ac57882f490bf 0x1614289852095e3 0x38fe0e787449c7b 0x108a00fc01f03c1)) (q (w 0x31a720c2cb0676 0xfa2063c397079a 0x149a1cbc23d0482 0x34009843b01da) (w 0x19bc7188499002e 0x36562cd8d9487d3 0x149a721c6d10a41 0x1a220fac60d03ea))) (q (q (w 0x165c3e14e458b7a 0xf5c6c34e478b0a 0x392e06d8be29c93 0x17da724c6931c91) (w 0x3040764e4d89e2 0x2d947268e089c9f 0x394627d85f69c13 0x1bea5becb7d1b45)) (q (w 0x1b4440d4da3866e 0x297e2c68a5e9ca7 0x30563858c151c79 0x355c39586051ca5) (w 0x5e440d4e538b1a 0x5e62c68e3107d2 0x4c1f4c4990875 0x38442f586d11be6)))) (q (q (q (w 0x163471881791036 0x39562e385fe82f3 0x38ba150c2a107f5 0xedc1504e2f80ca) (w 0x395e22087c28543 0xb4272cc2bf0499 0x390c3954e5b84be 0x2aba72ec4451c87)) (q (w 0xab458d4e5f83fe 0x183258dc3fd07ee 0x19e43754e618daa 0x3996006843a9cc7) (w 0x38f20fac26503e9 0x1b243264265888a 0x2d1e2898b468c9b 0x1b5c500840319fd))) (q (q (w 0x33fe0e084968807 0x10924e5c4311395 0x19e45658a671972 0x1abe15986ae884b) (w 0x343265cc4f30901 0x1e443f14d0d83e6 0xecc4a542b7856e 0x135434b47e392ca)) (q (w 0x37fc29e82950c42 0x18863a387490da2 0x2caa733c5c30a69 0x2de44104e6986e6) (w 0x2b9e2888ae69cd7 0x31a2736c3371a4d 0x15444ff89e10b86 0x189c50d4e6f8a9e))))))) (q (q (q (q (q (q (w 0x288c4f88a0b1cde 0x286c31e89e09cdf 0x39ce2a78e718a9a 0x1bda73ac22f0655) (w 0x111c525487b90f6 0x399c67084591042 0x15444f0851116e2 0x170c6378935088f)) (q (w 0xac43218a1699c3 0x287c26a8b2d08d2 0x24046db8749032a 0x14d454a8109063a) (w 0x170c329864f17f2 0x25dc19c895b0eae 0x144419b89a90666 0xce63078ce11436))) (q (q (w 0xce468b84471435 0x39cc4ff85c318de 0x288c4c889f1126a 0x5c41043399cde) (w 0x14d2223c013001a 0x34144d44ce18a22 0x168439d4db792ee 0x2bae1958aeb074e)) (q (w 0x3382737c5511435 0x132c6704e7388b2 0x1d8c2c685f71cef 0x27c473989e11cde) (w 0x154473989e09cdf 0xd8c5a789769ce7 0x8ac38d8d0503b6 0x21ac43187d31492)))) (q (q (q (w 0x256c03382b10d4e 0x18fc32886530c9e 0xcdc5cf4e79943e 0x18f473c89e09cf7) (w 0x2dc273cce731436 0xee44808e7d8212 0x1c644438a670e6e 0x13d43b685f70ae2)) (q (w 0x194c3278e79142e 0x39ec4d48a1f0ca2 0x3382480ce731436 0x24043748a0b08c6) (w 0xccc4e48e6a9203 0x25dc6708c2105ca 0x286c63789010dbe 0x24d47378a1f1ce6))) (q (q (w 0xce64c889f10672 0x3084525844d1041 0x24d42888b7119c2 0x24060e18d629043) (w 0x26444f88c6f1041 0x38c444a43398672 0x264671885209043 0xee47344a0b8a22)) (q (w 0x162c5054a17832a 0xce42e085bb088e 0x153c4ff433993e2 0xcdc42b44478672) (w 0x27fc2238e7090af 0x2b342f443398672 0x16ac2f444478f0e 0x7e60fc81fc8b57))))) (q (q (q (q (w 0x7f6503876d1451 0x382a50fc6d50a41 0x363c2fc4a4b8b92 0x128c03f4d8f8b92) (w 0x14e42ea84688947 0x2b0c18c4e698a6e 0xb6c06a80dd03f2 0x370e3768dc283f3)) (q (w 0x122c248861b0a15 0x6ec289858116ca 0x186e2c085f70bf6 0x268a735c3711229) (w 0xd545294e6f8a92 0x1c2c289887d0ade 0x17ec385872b0b02 0x1b621aac61b0b02))) (q (q (w 0x228a30dc1d703b2 0x22b2451c1ab032a 0x22b645188f30326 0xd52529c0530659) (w 0x39ce3b58e718b76 0x1dac1aa856516c9 0x16f44c245818b02 0x15446d189f6930b)) (q (w 0x39ce3b58e7313b6 0x1dac73ccda31c59 0x390a2c0c5811ce6 0x31d41c98d570c16) (w 0x365a305c58d0ed6 0x38842788e4389a6 0x121c2c6876b1c12 0x1dac30581791cf2)))) (q (q (q (w 0x182e2a48b390b02 0xc9254fca9f0845 0x108c50682d30f02 0xe4c3b581ef0792) (w 0xcbc4748c7505ca 0x21f2169c7151852 0x1e062888a4d01da 0x70c256890d0931)) (q (w 0x22543c0858d0732 0x23a63b580151252 0x5e2506c5c11c99 0x14445268bb10b82) (w 0x31bc6e34c2993ee 0x29340bc85c119c2 0x15444ed4c758a22 0x38262c68e4d1b8f))) (q (q (w 0x15444ed8d971c41 0x133459c8c290b1a 0x1dac2c08c7509a6 0x31d459c8c291c12) (w 0x7d2704c76b0b02 0x1c9c6ab86cf0da2 0x38247188c7b0cde 0xb4c474858d18ea)) (q (w 0xb4e30585810ed6 0xcd42018b651b8d 0xe1e3b5858d070e 0x19c438683c9153d) (w 0x31d41c38d570e56 0x1dac5a48c2911d2 0xb4c19a860b0b02 0x1cda169cb390b1a)))))) (q (q (q (q (q (w 0x2a8411443878c0e 0x132c00984688807 0x126421b88948b03 0x14042d98013002e) (w 0x19c62e08d9e8c17 0x432386c5c50219 0x1adc3914a9f800e 0x161c5a3471f8e3e)) (q (w 0x42c08184368e47 0x2d1e1be8e4a9673 0x2bbc1fb8a9d17e9 0x1c243bc4b498766) (w 0x2e2396c72f0e5a 0x162c2904c29838a 0x37ac704ce311b3f 0xbde1bd82f69c43))) (q (q (w 0x1b4437e8d1d0a6d 0x392e36b8d6a9a3b 0x39ce21c843b0a69 0x19963c388590cc9) (w 0x1adc42ccca5100d 0xdc409c4ca587ee 0x4e61b981389cf3 0x39fe38187010589)) (q (w 0x1a921fac37307e9 0xac422946a58462 0x3a0e060810e9d03 0xfe25bec2db16f9) (w 0x25c2742c5d30b9a 0x144430d4e878a92 0x14046e64e898e12 0x1b843d887369d17)))) (q (q (q (w 0x332a746c6db0dfe 0x208c2dc4ccb8942 0x5422c8cd09047 0x208a668c0110016) (w 0x164c54c4e8f8d06 0x81422a86189533 0x175424c4e918de2 0x11a429e4e938b9e)) (q (w 0x3a5e26584689d2b 0xc2a5e1c58b1785 0x74c00881d716ee 0x244c5bb830c9d33) (w 0x4346848ca29d37 0x543ac8b710a6a 0x1c4a651c5110022 0x924190861b0922))) (q (q (w 0xeec6434e9d8a22 0x1264259860c9d3f 0x14842b08713188e 0x150c42e85110c36) (w 0x74c008800b002a 0x27420ecc24903b2 0x7644924ea18a9e 0x153449284450a9a)) (q (w 0x234e33c88d283b3 0x20ac413886f0562 0x43466e86490c66 0x14e429a8e9311ee) (w 0x14447448cd1128e 0x542a1885d1892 0x153449280110016 0x2c00a8ea103b2))))) (q (q (q (q (w 0x33e430941d98022 0x16ec38949258c2a 0x144430d82491d3a 0x368c2e18ca28c37) (w 0x39c447449478ee2 0x1bec19e89470c36 0x1dc4313854710ba 0x18f441481d9125a)) (q (w 0x23a600a80110016 0x3a5c4a3c1bd17a5 0x328e29b8535021a 0x24a2668c3c11be9) (w 0x129c2fd4cf98a8e 0x12b40aa86009beb 0xdcc1bb8e9a9d13 0x74c00881d706c6))) (q (q (w 0x217453183a49d27 0x5411f8547061a 0x74c008800b03ae 0x2aa467c41d78492) (w 0x5431e88290b1e 0x76449680110016 0x2fe407781229d37 0x202c42e87a50a22)) (q (w 0x36c0d083fd0a8e 0x75c4398e9b0032 0x18fc41380670562 0x250c749863d1052) (w 0x2c00a88e91056 0x75e0ec892d0022 0x202c0ff87cd1719 0x68411683fd10d2)))) (q (q (q (w 0x2c00a801901da 0x77c65440198022 0x215417c82f5171a 0x20244058ab50f9a) (w 0x1b7c47b819507fa 0x3a42c788731a26 0x1d5c0eb80d10032 0x189c4378935123e)) (q (w 0x209c158863d1052 0x3a4c0ec892d0c7e 0x54474882b1286 0x33e200cc0110016) (w 0x18f441480190c36 0x5431381d9125a 0x243200cc0110016 0x297c0bc83a302aa))) (q (q (w 0x1d8c1998e53182a 0xc0472941d78b1a 0xd0a1d1c76314be 0x8fc1d1863f03ae) (w 0x6468a88e90492 0x20a200cc1d9125a 0x15fc2fd41d78aa2 0x2742124c5bb047f)) (q (w 0x5400580190a92 0xcfc24c43a38022 0x24b4547814d0afe 0x27440eb851103b2) (w 0x441d1885d0032 0xff200cc00b002a 0x31f20ecc2b50356 0x152449443a38b1e)))))))) (q (q (q (q (q (q (q (w 0x13541e987488933 0x1d7c2e184691946 0x23a62828b528c37 0x21ba48fc1091665) (w 0x2d4e0fb89358c46 0x3a3263ec5c31ce5 0x647394ca38cf2 0x17140ca88f699f3)) (q (w 0x6bc3e14cf999f2 0x1224247849519f2 0x6463e4cf98032 0xb6c1b98d6898fb) (w 0x3a6e2eb8e729d27 0x235474ec63d1bd5 0x31f43e1854f0a9a 0x6424a8489091e))) (q (q (w 0x3a8e313886e98fb 0x178c752c5dd1ce5 0x31f400c848f092a 0x19dc33c89349d4f) (w 0xc7c41382b10e7a 0x33e421e8d150c7e 0x31f441f88f70772 0x10ec29a85a10a72)) (q (w 0x3a8a49ac0190872 0x209a751c2b10a36 0x24d441b8ea30c7e 0x23dc1dc8ea70f86) (w 0x64244848f092a 0x319463e883f19f2 0x24d600c843b0872 0x231c69a867716a5)))) (q (q (q (w 0x6421c843d0e7a 0xecc1fd880714ce 0x3a8e2d08e7296a7 0x33e400c82b116a6) (w 0x24d44348c7d107e 0x14d42e287c296a7 0x33e629c810d0a9a 0x209c67c86491bd5)) (q (w 0x10e424a893516a6 0x6421d8489091e 0x14e438687c2926b 0x10e424a854f0a6a) (w 0x6421d8489091e 0x1f0a386c93513a2 0x1c325a9c8371036 0x1414037470d8622))) (q (q (w 0x20dc1dc841e80df 0x1684084889511ee 0x153c29a85390f86 0x24d44e8870d10d2) (w 0x123c21c8437092a 0x20fc00c843b0912 0x1b6c5a9470d98fa 0x274249ac6f70a9e)) (q (w 0x18a431388290aa2 0x33e619e8b9e96a7 0x14d453385a11871 0x24d440d8877106e) (w 0x10dc67c89d1126b 0x1c34627843b0872 0x642448495091e 0x2d4c43786e90cf2))))) (q (q (q (q (w 0x10e421b89349d4f 0x122424a848f0876 0x313a49ac6790032 0x1224247870d1ac2) (w 0x1f0c7508019092a 0x1254244848f1d4e 0x30b47524d618032 0x3a9c398870d189e)) (q (w 0x6424a8489091e 0x123c75385b4985b 0x3a9600c84950912 0xa7c43387611d39) (w 0x5dc5ca84211136 0x19e429a85390b42 0x1d943898383067a 0x1b6437e8ea511aa))) (q (q (w 0x313c21d8439087a 0x21bc1d387310e1a 0x123c75387c316a6 0x358400c84950912) (w 0x30b443483c111ee 0x18fc1f5882682ef 0x227c44c87fb109e 0x10e429a85a1172a)) (q (w 0x21bc33c80190876 0x1d9441b86ff16a6 0x1224247870d189e 0x21a46b08019092a) (w 0x3a840bb82d9185a 0x12242478ea70f86 0x24d20bbc019092a 0x16d45a9886f0dd2)))) (q (q (q (w 0x1224247849507d7 0x18fc46a45b58032 0x122424a848f0b6a 0x227c31747618032) (w 0x24d63fb87fb10a2 0x24d23b7c2db0edd 0x7fc3b78e730b42 0x10e44348761104e)) (q (w 0x2d4c43786e90876 0x5de00c817710e6 0x10e47398c650bb9 0x313c19b8b9f0876) (w 0x1254244848f0e1a 0x5dc3b0c7310032 0x122424785b511aa 0x34b20bbc019092a))) (q (q (w 0x20dc37e862315b2 0x28ec39c886f0cee 0x10e421e8d350e76 0x209a21ec0190876) (w 0x189c31f886f0466 0x3bc21e889f0ff6 0x313c21d84390a72 0x21a437681770e1a)) (q (w 0x1254244848f0ec2 0x5de00c8ea30032 0x12240bb83eb13a1 0x5de00c8495091e) (w 0x5de0bb8c7d107d 0x2352119c08502bd 0x163c29043eb8c7a 0x5dc2a48c7a887b)))))) (q (q (q (q (q (w 0x6424a848f0912 0x123c24a8deb07d6 0x31ea1f5c0190912 0x122424781770a8e) (w 0xfae1f58019092a 0x2a52244c5c11529 0x65455d44958b76 0x1b642b680168b6b)) (q (w 0x2dca386c60308c6 0xe923b0cb190a2a 0xf5e1a9823d07ae 0x30e23b7c75106a9) (w 0x1c6a41bc4bf0cfe 0x20fe3c382c506fe 0xdfc15489930e35 0xd740278bd88553))) (q (q (w 0x344a434c2e5065e 0x341f5486f8eae 0x2bf400b88739992 0x18042de899389f6) (w 0x2aee3ab85fb121a 0xd8256cc0691c71 0x2dce38f8b5394fa 0x20ea5ecc3770342)) (q (w 0x29244e641b18362 0x163c2fd483b956a 0x30b62a689ea939b 0x2d6a627c54713d5) (w 0x319607c8b5b83fe 0x2c263ec0351c25 0x6fc268c0bb09a2 0x358615882249a27)))) (q (q (q (w 0xfd2709c5cf0acd 0xc42924e9d8562 0x30b2018c511006a 0xcfc6284035829a) (w 0x31462888a8f0afe 0x534628854f1411 0x31442a889ea98a3 0x15fc2c5858098a3)) (q (w 0x14ea750c5fb0bfe 0x329a751c4d509b2 0x161c0064ca780ce 0x118c5d44ea58b32) (w 0x19ae2c5866a9753 0x3a9e06080c502bd 0x3aa606d837d05e9 0x335a0a0c5630281))) (q (q (w 0x198438f45638a2a 0x1b1457b437f86fe 0xddc0d283fc95ef 0x39c4486817899af) (w 0x393c2c6876b0386 0x3aae288887d149a 0x38c2756c5bb0acd 0x161c2914eaf8b9e)) (q (w 0x3ace2c785f89d63 0x3ad628a80e30a45 0x3ade128824f05e9 0xb6c0d080db164d) (w 0x3ae61bb86df0766 0x3ab275dc6271425 0x15fc2918d651c9e 0x18745f24ebd8a2e))))) (q (q (q (q (w 0x170c3a38743063a 0x342418e87488c3b 0x1b446338bf91cce 0x170c3ab86330c3a) (w 0x18f4684461d9a2e 0x2fe4733831d0e92 0x170c3ab86d118ce 0x3a8c6f44be59a2e)) (q (w 0x1d1c3a183e3063a 0x1d5c68b861d17ca 0x153c4be4be58b86 0x121c248859e97f3) (w 0x3afe2a189709bd3 0x32286c4cd0a19 0xfe2551caa308b2 0x15742668ec1894e))) (q (q (w 0x3b160608d809d87 0x114a3edc4490fb5 0x15fc1fc4ec78766 0x140427b83f89d93) (w 0x7fc3e38b109d97 0x360a588c6790dd2 0x29a6c1c48b0b26 0x7fc4ba40a78536)) (q (w 0xee4577429b8452 0x3b3631e8e2895df 0x133c2ff4ecf92e2 0x2af41964ed18812) (w 0x185430981f7089e 0xecc0ff8920957b 0x15345e34ed38dd2 0x3b5e00380ec9dab)))) (q (q (q (w 0x24f63fd884f1279 0xd0a6c9c6051b25 0x151c4b84ed98212 0x36a475583429db7) (w 0x39c42888c7502f2 0x3b3c68a863f18eb 0x25cc4bf87631226 0x16ec7654eab9daa)) (q (w 0xfe276ec5fb0c02 0x3b742c186710b26 0x21b44554edd8382 0x44441985c509be) (w 0x20341dc886711de 0x23344db8b8908a6 0x6dc047486d8562 0x1e6447780ad1db2))) (q (q (w 0x21ac1d383b90b42 0x13ac419851b1736 0x21b476e88ab0356 0x2f944c0896d0dd2) (w 0x25241a180670562 0x1a6c31389750c7e 0x23e5dc89691d56 0xa6a056c62712d9)) (q (w 0x1aa443587d30c4e 0x14d431384688537 0x17fc7658517092a 0xacc45581c50ce2) (w 0x19c3b8846f0536 0x17fc0e288aa8537 0xa6a3ccc4df09d6 0xd044a488bb015a))))))) (q (q (q (q (q (q (w 0x2b64bd87710f32 0x17fc6b184cb1d81 0x1c3c29a86fb0812 0x170c3a48743149e) (w 0xcfc1fc429b8ee2 0x308a3ccc511151e 0x23bc44f81950772 0x3aac2d085c50836)) (q (w 0x21b60ca8afa9067 0xfe423286f91779 0x3ab4455c5370a76 0x6dc0848dcd0bfe) (w 0x2e24466886d11de 0x259c44f84df1022 0x244c769841b1736 0x1ba434d896d1d56))) (q (q (w 0x22ee4a482b112ea 0x37342ff85551155 0x197c26f88230212 0x1a9c35484bf12ce) (w 0x226c42788671622 0x25dc4b589131132 0x25b42958eab0bc6 0x252415889750d36)) (q (w 0x22ae47781b71176 0x135c1968a99045d 0x14ec0c386d713c6 0xecc4b381090a6e) (w 0x22aa117c1b7074e 0x8bc2a2889f0ff6 0x8be47789751d56 0x197c41185751641)))) (q (q (q (w 0x2af435384bf0d72 0x2b2c52488670212 0x20244068967074e 0x2e247638453100e) (w 0x23bc11788cd136e 0x3aac2f1897712d6 0x1ba434d896d0a56 0x22ec4a482b112ea)) (q (w 0x6541dc851a845f 0x25d475582b1045e 0xf04477422f9292 0x2b42d085c51242) (w 0x2e7c4b7896703fe 0x1dc4374863d1b46 0x2b64a489750d36 0x1b446338d091ccd))) (q (q (w 0x17fa455c5c308a7 0x3b443a348bb8812 0x18f468b88ab1a9e 0x189c31b85c30ee2) (w 0x2b45dc429b8536 0x2e52056cecf0c7e 0x119c6ac492194ce 0x278e084896692db)) (q (w 0xa6c54cced512e5 0x123214dcedb12fa 0xa6c5e3448d8566 0x113c4c3429b92fa) (w 0x2bee76a897c957b 0x22625dcc5d51d5d 0x1bb439b889f127a 0x2f1e0778b70927b))))) (q (q (q (q (w 0x61242bc10910ad 0xaac3554be5826a 0x25cc31380ac9847 0xa6c4c0897d15f6) (w 0xa6e70483f8815b 0x35946134afb8b76 0x15fc75684950a46 0x309e2888ba90536)) (q (w 0x11a2757c54f12e5 0x14ea57ccd0115f2 0x21ec58e45818b02 0x29e26d80a69d83) (w 0x16e030805b0efd 0xfe4278855112dd 0x153c4b984a70afe 0x286650c874a89b7))) (q (q (w 0x38a2765ca4f1481 0x38a625383f909e2 0x129c7618e771d91 0x25c42bf8e289d93) (w 0x132c7654e299d92 0x38a44b944cf899e 0x189c31b8d4e9c53 0x25f424885611d93)) (q (w 0x32da767cec309b6 0xb143434cb78766 0x31c438c8b8f0f36 0x1ad437484c9050a) (w 0x299c0b98a3b0e76 0x210c42087bd1492 0x16b41dc85e91092 0x161c4db42858dfe)))) (q (q (q (w 0x23bc08489671692 0x25ac2b380ef050a 0x3b0c2b884df12ee 0x3aac76789810aaa) (w 0x25a471481af12fa 0x38a475f84db015a 0x132c6708ebe8993 0x129c76184c907f2)) (q (w 0x150c71444c99c52 0x129c6628ce08d0f 0x2d244f188ee9083 0x26dc07781a9050a) (w 0x25ac2c38b71119a 0x1554755857112ee 0x132442087551302 0x25c42538e7707f2))) (q (q (w 0x3b0c05689690d0e 0x178c26d897d09be 0x11ec29a42859c52 0x39dc1fc855f050a) (w 0x3b0c253868712e2 0x12442dd8320850b 0x2b2c53385a688f7 0x1b8444644c98cf2)) (q (w 0x13b40d344db8db6 0x157e2278612834f 0x3aac4be8bef1d0d 0x3aac4be8eaf0e2a) (w 0x295c65b45a78e2a 0x1d5624388f48d0f 0x1a2e34585d318d9 0x14e2424c1b3123d)))))) (q (q (q (q (q (w 0x40c194488d88ce 0x38457948f585da 0x144455b491f8a2a 0x154c055809492d7) (w 0x205c09684830ab2 0x9dc3ee87970f5e 0x5cc0b8837706ea 0xfdc1fd836705c6)) (q (w 0x227c40387fb0f7a 0x6546d78c9f14b2 0xf0420f80ad12d2 0x25fc29589770dda) (w 0x324c4b380390b4e 0x25ac08388ef01de 0x14444b78a950b42 0x12041428520812b))) (q (q (w 0x2544c08e850882 0x117c4b58043152a 0x2bea04ac51112de 0x163c2f540ab8b82) (w 0x5c66c0896e825b 0x1e644bd85bb045d 0x25bc31986430c92 0x1bd40568969011e)) (q (w 0x1dda0b9ca990df6 0x5cc37a80ad184e 0x9de3988eab0e2a 0x25ec4b4863f045d) (w 0x5cc37a80ad0eee 0x9dc3988eab0e2a 0x1cc428887770156 0x3aac38a86f5015a)))) (q (q (q (w 0x39c71140ab82e6 0x2dc4060843882e7 0x2aa13bcce11842 0xa165fc80ab8c6e) (w 0x25f2171c58b07f1 0x5c2241c0ab1d5e 0x5c6055897d0aa2 0x121c288829b0905)) (q (w 0x3c76b429b8916 0x1484061856e8907 0x393c0198d788187 0x25bc5518a6909e2) (w 0x25f448983f90aa2 0xa144b981710156 0x50c75e81430536 0x252142c28512e6))) (q (q (w 0xa1446681730aa2 0x256055897d02e2 0x2ae69a8bfb0c5d 0x353a0b8c6db0469) (w 0x113463c41738e1e 0xa163a7866c846b 0x1d1c559829915fd 0x9dc554429b8e12)) (q (w 0xa6a1fcc5111aca 0x15fc17145538e9e 0x311c2a78973029a 0xb8e04a89810a22) (w 0xb8e171863d12f9 0x23e68b8757011d 0x15344be80ad12e6 0x2604171896f0aa2))))) (q (q (q (q (w 0xa6434c4095812a 0x15661d983fa85c7 0xd4e1a9825f1c31 0x36a429c847d1a49) (w 0x13f627e8ad88b4f 0x4cc19680a502fd 0x257425c462f85d6 0x19b606d88d88c67)) (q (w 0x1a661da83ab0f21 0x1d3e0e0858f1271 0x211a3cbc0e30619 0x6449d479987d6) (w 0x19bc1ee87128f7b 0x205e245835b0ce6 0x37e2466c517163d 0x153450248ef8a02))) (q (q (w 0x16fc61d491393ce 0x371c4fb4939826a 0x14407f843892bb 0x7cc0f78bf1065a) (w 0x234146496785ca 0x18a4706895c851b 0x2de46f0496b8c4e 0x324b9c2e511ea)) (q (w 0x8d468685610966 0x16644b3813c8ac3 0x112440b85270c1a 0x1d84196870d0ada) (w 0x158421c81031632 0x118c28889c90db2 0x180c30f896b08ce 0x4f631287bd05ca)))) (q (q (q (w 0x5dc4234439975e 0x1c942598db482ef 0x8d40f98d0d061a 0x13643a082e288cf) (w 0x84c29e8623065a 0x3ac23342138216 0xb8c21c817685c7 0x180c28886d90426)) (q (w 0x4f609e862505ca 0x5de0f7839d0619 0x2572109c5491b8d 0x189c09e82e39c5a) (w 0x4a4186413d8c52 0x255440289f4873b 0x119e0f78da48873 0xf244e981ef1861))) (q (q (w 0x13660ca88c48967 0x14f606f80e50f31 0x2edc1148bff1825 0x255c0888a028ac3) (w 0x12c425586328c3f 0x120a255c4b5096e 0x1b5c72585210b32 0x14842c384828963)) (q (w 0x8b225ac5130a4a 0x162c5b4422d8eae 0xabc66b44b78afe 0x19c60e286708c47) (w 0xf0437b8d5d0625 0x24ea386c6e70db6 0x24ba00cc0190c72 0x45c1fb47258382))))))))) (q (q (q (q (q (q (q (q (w 0x1d8623485388e83 0x1bf43608da70e95 0x15fc2c588d4900b 0x4ce0998184902f) (w 0x3922423c58d1c8d 0x96c251492f8ebe 0x128e2e28e7c84b7 0x38523b7c5bd0edd)) (q (w 0x162c728493b8376 0x25ae2ca8d7a92cf 0x394a4bbc76314bd 0x1c3c4c249b78ec6) (w 0x90e36f8242930b 0x23a224ac5170929 0x1bb474f45178376 0x133e2e984ce91d3))) (q (q (w 0x821e7c3cf0965 0x161460a40219662 0x182e27b860a8967 0xbda332c64f0cc9) (w 0x246c142f78dbe 0x295e2e98eca93c7 0x1ffa42fc65110bd 0x6cc59947ff9792)) (q (w 0x20ee36f883a94b3 0x285a264c6e90991 0x186c2354a178dbe 0x262c6c589a288d7) (w 0x193c6db461b93f6 0x1d6c3878e4494bf 0x2ade1ee8c1a9567 0x2b6609a813110e5)))) (q (q (q (w 0xb1441f857d1639 0x20e424286ff0db6 0x8f45f944858f3a 0x1c042ab871c8afb) (w 0x2e2c54d81248f3b 0x3c0818e949073 0x16541cf8166907f 0xcbc1e4832495e7)) (q (w 0x1b7c1be8a7095f7 0x199c6128bde94e3 0x21c27e47698ed2 0x21be2c7886e89fb) (w 0x37aa58cc5c31529 0x355a58ec57f0b16 0x1ab465b4b1f8ece 0x1b32356c1a10766))) (q (q (w 0x6946d046cd81c2 0x17146fa8bd2834b 0x2cce2838cb49663 0x1d8c48684b302f1) (w 0x182a5bcc1c10b2a 0x7042ca860117ae 0x152441089ee8c17 0x2e2e2a889de9043)) (q (w 0x20842dd85f90a0a 0x16540e0854913de 0x13dc2e085f89043 0x182c3b18a111042) (w 0x2de2305c1c10b2a 0x152450887631246 0x216a305c60b13de 0x269c1b1819901a2))))) (q (q (q (q (w 0x1cac50a88ff10fa 0x1dbc2df85651b2a 0x17ec5a185a10e16 0x182c45c8595121a) (w 0x28443b1892312ea 0x26da2b2c9ef0a92 0x15944bb882182aa 0x1524508876306be)) (q (w 0x2084300456593de 0x28442ca87630aca 0x28444bb89ef0a92 0x3a222b2c9ef0a92) (w 0x2aa42e08b4306be 0x1654498889507f2 0xd7e2b287631ce2 0x36b2410cc670859))) (q (q (w 0x13ec234485b8b2a 0x121c2fb8c670a6a 0x2a6c61549318da2 0x269c0cc83b918d6) (w 0x23fc42d83630732 0x285449885a10b8a 0x22e42ca86fd0e12 0xd7c50885650c16)) (q (w 0x28345c541999be6 0x165473881991686 0x6661af8a110aca 0x159436e83a312e9) (w 0x284242dc35f1422 0x285442d835f0742 0x1d9c50782b50ea2 0x22e40cc876b134e)))) (q (q (q (w 0xecc4c749318c16 0x132c29d81090caa 0x6dc58785f91686 0x22e42ca893111fe) (w 0x283c42d85650c16 0x1d4464d8a150ece 0x1dac4d3835f1422 0x16ec5a146558332)) (q (w 0x19562b286550b82 0x15942e283a111fd 0x285442d835f1422 0x1d9c50782b50ea2) (w 0x22e40cc876b134e 0x129444a41998c16 0x66449888ff1b9a 0x30e20ccc5650caa))) (q (q (w 0x18621afc4c3098a 0x8fa13dc27b0506 0x151c4f4423f8b7e 0x2ba22b2c63d098b) (w 0x182e54885110b16 0xbc41888dcb1a2d 0x32f43f6465587e2 0x284c0ff8b8c90b7)) (q (w 0x24c631b8627180e 0x22ea506c4cf0bfd 0x34245488749099e 0x1bec2c5857f1546) (w 0x26c41fc8ce11842 0x170c3ab89430caa 0x5d41cb83a48cab 0x1b4c38885ff061a)))))) (q (q (q (q (q (w 0x1d0c3a48129099e 0x15fc68489c91522 0x308467883a30b16 0x14441fc8ce116e2) (w 0x33e42e187571286 0x1b4441047119d56 0x170c3ab86271d92 0x1c4618887109043)) (q (w 0x1d5c73386d11d91 0x121c41048bb8b86 0x11743218d4e9043 0x22ec2e187571042) (w 0x19543884821890e 0x11a430e86559332 0x22ec4108c670c7a 0x14d230ec5c3090e))) (q (q (w 0x1b4438788ab1546 0x345c18e87470e92 0x2dc432a85c30eae 0x17fa32ac9430b86) (w 0x1952388c5fb094e 0x156c484461d8c3a 0x1fec44d86868cab 0x1a1e1d9885310a2)) (q (w 0x2c9a410c54713f1 0x18fc4b1485385b6 0x22ee2c58a909157 0x2f1a507c63d13d1) (w 0xecc46383130b42 0x3cc32a48c7948a 0x15fc45d465581de 0x195464f85a107f2)))) (q (q (q (w 0x2b2c5888a131752 0x6841fd8807148a 0x27e428883a311ca 0xd0c4a182b10aca) (w 0x22ac10f831107e2 0x11ec54846558766 0x18b43358bd50c86 0x7f62f181fd1452)) (q (w 0x19540fe856513f1 0x18b632184c48acb 0x22ee518861d1041 0x39545484a298aca) (w 0x2aec2bf858b1682 0x27e43168a2913d2 0x159451887570c3a 0x2e3446387c88acb))) (q (q (w 0x18b40ff8eba8c5b 0x151c4fc81fd0562 0x345c518863d13d2 0xfe20fec8ab0aca) (w 0x2f322b2c5f10bea 0x27e42b286fb0caa 0x22ec0fe89430a8e 0x19e449e41fd941e)) (q (w 0x2e343f883128acb 0x251c59885808be3 0x3ab44848a770b8a 0x26c42f180ef01e6) (w 0x38c46cf8a908b03 0x19c423d860a8c5b 0xc643fb87cf1262 0x33e44bf82db0b02))))) (q (q (q (q (w 0x26c4237854713f2 0x183c2f181fd14ea 0x283c45581ff0de2 0x29d46d141fd9d76) (w 0x9dc4b945819362 0x323c2d081f719c2 0x24240ca83b90e7a 0x27a403389430946)) (q (w 0x22ac2f185810562 0x19e417283331a86 0x8b4518813d1426 0x27a441081fd1332) (w 0x17042dd8a908c17 0x163c21e83f90892 0x18b232ac5111286 0x36c09180ef1b52))) (q (q (w 0x1e9432a88e51d7a 0x24240ca886d1016 0x187428884a31462 0x182c4bf84c513f2) (w 0x160415889e900ce 0x22ac2f181fd1332 0x35c20fec63d179a 0x2b2c52144c58b1e)) (q (w 0x160644088770ff6 0x15be09a85830add 0x182e289857f16c9 0x187638781351431) (w 0x1d1a316c2af191d 0xca22e8c70f0ba2 0x3446c0465585ca 0x20863ad8d6c8fe3)))) (q (q (q (w 0x351a436c2b519ad 0x7ec30a48ab81a2 0x834126467d8cfa 0x4145f8832d0c5e) (w 0xb1c72c462f8bc2 0x2604419822e9177 0x189c4b78975011e 0x18fc4a482b10c7a)) (q (w 0x25c437a80ad12d2 0x23e31b897b1d9a 0x2e1a056c6f91a45 0x23c54c422f804a) (w 0x1be60428888811f 0x25c2419c75f1309 0x23c4be8549012a 0x25604380b6811f))) (q (q (w 0x3aca444c6611845 0x5ca463c5cb036e 0x135c27041738922 0x13862e38bd089af) (w 0xe9c1ec854111f5 0x24c64e9808e91cb 0x184a4a1ccc11b29 0xe4c04749478986)) (q (w 0x16f42e38c7a8727 0x125424480129293 0x25be2a889e892d3 0x339a4b8c54913f1) (w 0x2640d98185029e 0x25ce3b38ad2829f 0x2db24bac3570499 0x32cc59a497b8b0e))))))) (q (q (q (q (q (q (w 0x28ec39b84c70f3e 0x1e7c1538b3492fb 0xb0c1e5813292ff 0x15244ed42c39442) (w 0x26062e98c328797 0x2e5209ec13d011d 0x18f44f249859aea 0x3843cc49d38c6e)) (q (w 0x39c5354a0f81ce 0x64e0c981229427 0x370a50cc2910439 0x216a510c8f9148e) (w 0x2edc06d8a7101e6 0x6f40e288d711f2 0x28a616d818b0386 0x182c547833f1991))) (q (q (w 0x153c4fa8a030a22 0x16fc2b74a318a92 0x290e0808b708adf 0x316c5218a130f31) (w 0x25041434a478a22 0xefc13e86850406 0x27945188a2684fb 0x4dc3da428793a6)) (q (w 0x273209bc70f0b9a 0x1fd451e47b58386 0x17342b349419b86 0xa062c582808acf) (w 0x1202197c32f011d 0x1202029c053008a 0x40c3cc49cd80a2 0x170c55b4a318216)))) (q (q (q (w 0x21ee43d8170947b 0x3722535c6dd06fa 0x1b8c4f74a7788b2 0x18e414346e58dca) (w 0x37aa54cc3cb1523 0x2ade5ea866b0492 0x16ec6378d651051 0x14444b48b1d1bd6)) (q (w 0xa7c06984029577 0x1acc09182a906da 0x19743d587d31492 0x1bdc760888110f2) (w 0x27844da8953176e 0x277c37188b30db6 0x197453542a98dfe 0xb2c4cf86b3011e))) (q (q (w 0x1b8c00d89eb0552 0x20a423584d50ae2 0x33842fb80ef13be 0x17046d48ba918de) (w 0x27a44b48abb09ea 0x7140c5851105a6 0x1dcc55b81c311ae 0x121c2458e208553)) (q (w 0xa1c54c85110552 0x95c17a42a99522 0x5c61bd81710597 0xdb635f86bd15b9) (w 0x100e1de83c30f3d 0x148c75a8c7d0875 0x267e2a489ec8d67 0x108c7208a5b1aa9))))) (q (q (q (q (w 0x296e012848e8847 0xf12548c54913dd 0x26221e2c79b1002 0x15344ed48018a8e) (w 0x2ade2a689529533 0x39c255dc54d1341 0x6546754ad38ec6 0x1b146cc4ae991fa)) (q (w 0xac41b08b2d1012 0x1b146824b0f8dbe 0x2d060fe8a069623 0x341250bc6ff142d) (w 0x1b341f547e98fd2 0x118c52b43eb9ae2 0x140430044638d1e 0x2db62ca872e94af))) (q (q (w 0xbe25bcc1071119 0x1b7c36586c30fd2 0x2c4417c46c386e6 0x1fa61e88b028d97) (w 0x22da0a0c14102bd 0x160c0064b0382a6 0x6544174b118b26 0x2e2e4e28166905f)) (q (w 0x223a5c7ce0d13b5 0x1e5a5d7c1230f52 0x16ec718479785d2 0x2f261b98d90978f) (w 0x2a5e2d086b7152d 0x374a5e6c3b11ad1 0x1684077873b0fea 0x1fd61d985350a72)))) (q (q (q (w 0x8825e8c68f1b0d 0x144c758422185b6 0x8461088ae297a7 0x612571c74d0535) (w 0x8ca0c2c09907ce 0x4c40c282e7138a 0x3e4677418581be 0x13c457e8e648467)) (q (w 0x341f44afd89f6 0x2e465c8896287d3 0x27141cd83890421 0x151c4d042118022) (w 0x330a5ebc9a30713 0x2fbe62580eb18fa 0x2325c8cb911299 0x23605c80b304c2))) (q (q (w 0x2792130c01310e5 0x1b4c1ce48738a9a 0x9821cec743149e 0x2fce2c98dd90b06) (w 0x295a130c01704c1 0x2042854a578382 0x2fe60038ad902c2 0xfa2274c4e91179)) (q (w 0x19fc16243e98026 0x1cac2ae82608cff 0x2fee384874d05ae 0x29cc14d866f1291) (w 0x98214dc7631252 0x2c9a2c4c5890b3a 0x165c1304bff86ca 0x1fec6e145978b0a)))))) (q (q (q (q (q (w 0x3445e94c07913e 0x25064a088fc9827 0x27b260ac3b11d25 0x16f41304c1b8a9a) (w 0x308e52b85fb121a 0x309e06d837d16f9 0x30ae4f4854d1681 0xbdc6c881f90fb1)) (q (w 0x7e616d8311019a 0x353a618c54713c9 0x114c3a44c019802 0x114e2e187570e8e) (w 0x1b321aac76306a9 0x2a6c2a24c338b1e 0x151254dc3b9024a 0x370c1e087fb113e))) (q (q (w 0x312e1d98e929877 0x228262ac65f18a9 0xecc59348a18342 0x41c4154c6b85b6) (w 0x7fc6b0482b8202 0x396c5f9816698db 0xbc05d80990136 0x2040d980330052)) (q (w 0x161406185228067 0x383c1fc40c38e16 0x243c2a6895308b2 0x22ee45d80228b0b) (w 0x2552638c5cd16d1 0xcf40474c798a8e 0xd5e1ab87129937 0x2642389cd65104d)))) (q (q (q (w 0x3a846704cb5896e 0x25542e28cbd8c4e 0x6f43b8846f0a8e 0x8fc5e18b689983) (w 0x6f466089531a22 0x16f40b94cc18ee2 0x30ec4b141738c4e 0x33e437d808f18ea)) (q (w 0x243c4b2854712aa 0x18dc4af862712b2 0x252c66088ed0ee2 0x31d631e89531cf6) (w 0x114a661ce3f02f1 0x29144aa8db1074e 0x1bc453887e50a8e 0xb6c4a9862712b2))) (q (q (w 0x1ed42e18c789993 0x330c4b18cc91196 0x345c0b9833d011e 0x252c31e895318ea) (w 0x1dc431b890f1cf6 0x354219eccc111da 0x18f44a94c758b32 0xcf619e89570a9a)) (q (w 0x282a3ebcc070fad 0x135457f4c078b2e 0x258257fc5d31482 0x53263cc33d0a9e) (w 0x39c11a4cc18b32 0x27664ec808e846b 0x254a2ecc5d914c9 0x1d7c2ff4a658aa2))))) (q (q (q (q (w 0x33263af87b49987 0x17fc5408dbd17e5 0xf642e581c30ebe 0x18042e384b699af) (w 0x31e44ab875f0bfe 0x182c5b44ceb92ca 0x133c27d8b6899df 0x15444aa89530492)) (q (w 0x25943af89610a92 0xcf463c895719d6 0x3934267821299d7 0x33ac2f785f30ebe) (w 0x25844b28c7912ae 0x13ec67744cf867a 0xcf44b084cf14ca 0x17da267cc7912ae))) (q (q (w 0x25542e18a77096e 0x1d7c19e89610a92 0x25942678c7912ae 0x133e19e896114ca) (w 0x2d9227dc54912a9 0x255a25bc511096e 0x15244b045ef8a9e 0xcfc25b45f3867a)) (q (w 0x255c2f989550a22 0x2a0c5a3433f98f2 0x8c03a44b79b62 0x39c45445f38172) (w 0x154c1428c709153 0x209a2a9c90f0d16 0x14446b58c771096 0x148402189329097)))) (q (q (q (w 0x2da46a284411096 0x212e6808511188e 0x255464f85a107f1 0x2d2441c88070ae2) (w 0x3a44658b91113a 0x243c0798c4b011e 0xfc41e086ed0e2a 0xe8c0474839832a)) (q (w 0xcfc53289608747 0xcfe41c894d067a 0x151c4aa85c304ed 0xd0c075863d12a6) (w 0x2594188890f1a2e 0x352241cc33f099e 0x23c28885c3152a 0x1b9c2a48e9312aa))) (q (q (w 0x3cc0ca883912c2 0x133c4a683b112ca 0x32140474839867e 0x254c55a8d911096) (w 0x243c09d854d1012 0x20e44ab896501a2 0x24ce19f84cf129a 0xdcc53bc0e9011d)) (q (w 0x31c64a687151722 0x20e44ab8933186d 0xcfe19f84cf18e2 0x133e2b38da916d1) (w 0x220a41cc4ff12e5 0x1c044438add14ce 0x2e5c3cf871f1006 0xa9c35186a10476)))))))) (q (q (q (q (q (q (q (w 0x24642f283fd069a 0x8ee27186df035e 0x17a2350c6df0f11 0x6c13b85a10476) (w 0xa9c3ee879300fe 0x17940ec83fd069a 0x2aac0a386a11012 0x2464465878b108a)) (q (w 0x35442b88599111e 0x253c36f8ab70882 0x34424d890f12b6 0x6bc2888d6b18e2) (w 0x353211dc33d129a 0x4544a587e30276 0xcf44a683f7074e 0x254c22f884a8277))) (q (q (w 0x299c20d854d12ca 0x9dc2d0813b100e 0x8ec04780eb1a92 0x14446b58c71035e) (w 0x258c487863712be 0xcf44a6862712b2 0x32ec403413b986e 0x23b409283b90477)) (q (w 0x36a42d08b690b9e 0x144419e894d16e2 0x1a8e31389590dd2 0x4941dc85ad0475) (w 0x252c625808e8477 0x23b408381091a92 0x1ba435180ef0476 0x25340d7862712b2)))) (q (q (q (w 0x201211dc33d18e2 0x1a8456e83a7109a 0x232c37882db1ad2 0x113c073894b011e) (w 0x3bc08485711a92 0xfe46108ce104ee 0x256448785d716e2 0x25340d780d10c4e)) (q (w 0x111a351c33d18e2 0x51c15683b502de 0x257c2f28c8107fa 0x190c40488430f16) (w 0x173419086a1111e 0x167c6f485710aaa 0x23c0738d651196 0x3040858d49104e))) (q (q (w 0x178c313895b129e 0x14444a681af01a2 0xcfc4a5833d18e2 0x8ec4b286a311da) (w 0x259426789630276 0x4ec4b185110476 0x5be5a8808e8277 0x52e0c4814b030d)) (q (w 0x2be209dc13b186d 0x2ada0c4c4910b9a 0x23a09dc13b1b02 0x25c56c423b85d2) (w 0x24ec0c181871d16 0x3a60748b8a85d3 0x389a12bc25717f9 0x23a1dac1a101b6))))) (q (q (q (q (w 0x7b4047439b8736 0x7960f2808e83db 0x23a183c307011d 0x28d4047430b8616) (w 0x133e51b808e888f 0x23a184c309011d 0xe0c04743338666 0xc36186808e8707)) (q (w 0x23a187c30f011d 0xbc407645559472 0x396072808e81db 0x23a06fc0df011d) (w 0xc0404740e381c6 0x3ae075808e8603 0x23a181c303011d 0x7a4047433b8676))) (q (q (w 0xcc6198808e83d3 0x23a172c2e5011d 0x7bc04741eb83d6 0x7ce0f9808e83df) (w 0xd121a4c2f10691 0xbc41a1434585e2 0xbfe17f808e8687 0x23a1cfc39f011d)) (q (w 0x2d3c04745e5966e 0x1e264d5808e8d47 0x23a3f1c9c5011d 0xbc40654803967a) (w 0xd761ae808e8197 0x23a425cb4b011d 0x2fdc0474883943a 0x253e621808e9267)))) (q (q (q (w 0x23a4adcc0f011d 0x318c047497398ae 0x27166a4808e9357 0x23a50eca25011d) (w 0xe3c0474a2596ee 0x45608a808e871f 0x23a51acb3b011d 0x2a9c04743918722)) (q (w 0x28e661e808e946f 0x23a553cd53011d 0x29b40474aab9796 0x2b66586808e94db) (w 0x23a57ccce3011d 0x272404749239246 0x2c36699808e9393 0x23a59bc2f119f9))) (q (q (w 0x1ffc0474247848e 0xb9e173808e8fff 0x23a0c7c18f011d 0x34fc0474aa5954a) (w 0x25464a8808e9677 0x37c21c5c38b011d 0xbc40fa4b3d85e2 0x5e6178817883eb)) (q (w 0x23a5a5cd0d011d 0x3a6404749d593aa 0x2d461788e4e969f 0x23a3c0c2f10f01) (w 0x33e40474b699d6a 0x158e2b1808e96ef 0x23a21ac2f10869 0x8b4047486990d2)))))) (q (q (q (q (q (w 0xf3e1e7808e845b 0x12c252fc2f114bd 0xbc425544b185e2 0x119e233808e8957) (w 0x23a319c2f10c65 0xbc425a417782ee 0x14f629e808e896b 0x23a178c2f10905)) (q (w 0x2bec04744839a86 0x2bce579808e95f7 0x23a32ac655011d 0x1acc04747978f2e) (w 0x108e211808e8d67 0x23a0c2c185011d 0x2fbc04742118422 0xe761ce808e9717))) (q (q (w 0x23a5cbcc41011d 0xe4c2b4408f81d2 0x16dc2d8840281d3 0x28ec26388228807) (w 0x20da51dc6ff0e6e 0x21fc433887714ce 0x2f2e0ee82f4906f 0x2fbe08280ff10b9)) (q (w 0x22d45cd82b30f59 0x27ec26f85010cf2 0x2a0430086f10b42 0x39ec2c5898b1ac6) (w 0x1eb631389ef0ee2 0x255426f83ef1169 0x1dc431f860114ae 0x189c4f786790dd2)))) (q (q (q (w 0x1d142cb8a7287df 0x161c2cc82609503 0x303e31e8a9897ef 0x30f62c68c3793da) (w 0xb6c18c8e35059d 0x48c0a280be859f 0x3a4446f8ac30efe 0x18f44ed8067171a)) (q (w 0x27d433c86150d8e 0x27c40ed81df0ed2 0x7fc37882db1372 0xd044aa83f10636) (w 0x326c1b4862713de 0x1fdc42887cf0fe6 0x224a05fc7f90f52 0x329c17d89d30d72))) (q (q (w 0x27bc0ff86f1017e 0xfc418d82db0c4e 0x1f3c1a089551936 0x1d1a05fc7f710a2) (w 0x73c3a28bdf17f6 0x1d9449489fb0e12 0x19e455c8226828b 0x1da631b89f48d8f)) (q (w 0x17c17d86b90d8e 0x27bc0ff86f103be 0xc6c16d81450c4e 0xd044aa8c9b07e2) (w 0xda405f82ce8d8f 0x7fc37889b913e2 0x5141bc862713de 0x255464d83f10636))))) (q (q (q (q (w 0x95205fc6c70682 0x1ae417c82fb11d2 0x1fec428889f0c2a 0x1bc416d89f10fee) (w 0x9c40a1871503fe 0x27d433c8929071a 0xd044aa8c9b0c6e 0x27bc3b283f10636)) (q (w 0xe6453c89fb0c4e 0x22d43c189ec84ab 0x6d41c082631afe 0x23ec07780f101ee) (w 0x322418c83a70776 0x26e449489f11626 0x197453c89fb05b6 0x250a131c3990e5e))) (q (q (w 0x31ec131825501a2 0x18dc1c6866f13ea 0x166c397872b0e16 0x7fc3788c9b1252) (w 0xd044aa83f10636 0xe643b2862713de 0x344558866c84ab 0x1cba131c7651936)) (q (w 0x1d946c9438d8c0a 0x30f43b2838c8733 0x19e469589fa8c0b 0xbe435c86150cee) (w 0x27d4302836307fe 0x1fdc55a88510c6e 0x98c0ff86f10fe6 0xfc418d8c9b05b6)))) (q (q (q (w 0x189c4f7834112aa 0x1744257826087ff 0x27ec53987091bb6 0xaac02f82ce8c0b) (w 0x1f3c112c225044e 0xeec1c082f50fd6 0x27c41b18a010c0a 0xe9c3b289b91252)) (q (w 0x3c464488fb1626 0x1bc41ff831901ee 0x98c31b89f503fe 0xfc418d8c9b05b6) (w 0xd044aa862713de 0x89a131c765071a 0x89e3f587cf023a 0xe02131cc3d04c5))) (q (q (w 0x19bc54042ab8776 0x174463d82d7018e 0x322447288fb0e8a 0x1bc464d82db1252) (w 0x25541f8831b03fe 0x1d9431389ef0682 0x1ae430a40c793f6 0xd8c5ac82f90cee)) (q (w 0x9540a281cf0cda 0x1fcc3fb8ab510a2 0xb6c49489fb018e 0xc6c0ff86f11936) (w 0x27bc1a0895507e2 0x31e13187650c4e 0xbe405fc363017d 0x27d433c86150d72))))))) (q (q (q (q (q (q (w 0x23643368c3d017a 0x1fdc55a885104aa 0x1bc464d82db0fe6 0x25541f8831b03fe) (w 0x1d9431389ef0682 0xbd205ec0c704c6 0x95446c866d017e 0x2c4c1dd838104c6)) (q (w 0x26e44f880f1018e 0xb6c05e831901ee 0x25540ff86f11936 0xc6c31389ef0682) (w 0x8944e940bf87e2 0x2fc3f587cf194e 0xeec07880f70702 0x31c05e8b130632))) (q (q (w 0x326c16d89b913e2 0xfc418d81ff0de2 0x189c4f7834112aa 0x29141138318817b) (w 0x1bc464d82db0fca 0x27bc1a0895503fe 0x2fe1f8831b0c4e 0x306a063c63d13b5)) (q (w 0x176463d80c70f5a 0x8a415988b50372 0x3bc3f587cf023a 0x322447d83a70ba2) (w 0x2c4c15589fb0eb2 0x3dc05f89f11372 0x1f94522831901e2 0x25540ff86f105b6)))) (q (q (q (w 0xc6c31389ef0682 0x326c05e89f907e2 0x106c4fd40bf8ed2 0x163c4808c230b42) (w 0x6fc2a689ed0ee2 0x23645c682b3116a 0x2f44fc80bf14e2 0x1fdc3e787690d36)) (q (w 0xb6c18c87fb113e 0xc6c0ff86f11936 0x27bc1a0895507e2 0x306a063c0c70c4e) (w 0x2fc53888d90b1e 0x326c16d80bd13f2 0x4a078c3f10636 0x24342d089fb07de))) (q (q (w 0x1dc448085bf19ae 0x17ac42e854d13da 0x18f44ed80f10d9a 0x23640638233036a) (w 0x2f44fc80bf14e2 0xfc418d8c9b05b6 0x2faa05ec7690d36 0xeec16740bf81ba)) (q (w 0x31e0ef81dd1626 0x2b34162857714dd 0x168c2d487870f3e 0x24f456289350776) (w 0x1b7c37f8679018e 0x1d644fc89ed13f6 0x26e44f887650ee2 0x27bc0ee81ff0de2))))) (q (q (q (q (w 0x1da405e86fb0c4e 0x47605e8d2c81e3 0x1f643e789270efd 0x1bfc1678ac50fee) (w 0x26e44f8875913f6 0x189c4f781ff0de2 0x2fc17d80d50df6 0x27e436f82f7062a)) (q (w 0xb6c05e80f1023a 0x1f3c0638ca6817f 0x31e3f287eb148a 0x3112078c6ff15b9) (w 0x13ac17e414591d2 0x318418241b9856a 0x1c1c35382150696 0x219c43c8a4910f6))) (q (q (w 0x299c6728e8d10fe 0x1b8437b849d10ee 0x12120e7c6ff0db6 0x16dc41183bd0786) (w 0x1b7473542158b62 0x4c0068e04844b 0x9561bb8b72844f 0x83e31e820f1459)) (q (w 0x98e0348ac713a1 0x323c6e881ff132d 0xacc0c589af038e 0x309a155ca27117e) (w 0xf344cb884b0dbe 0x98c15583d30812 0x13541d3848100aa 0x9842ff87430e8e)))) (q (q (q (w 0x1b5c3688d8113ee 0x182c3de8caf15fa 0x351c2c788e31bba 0x19044b086291422) (w 0x83c31e844515ca 0xa3445f42ab8502 0x1abc0f78b4b00aa 0x1f340ed883b0456)) (q (w 0x1974404880b0c1a 0xddc0d082b106c2 0x17d43af89af17b2 0x238c32089610556) (w 0x163c36a8afd144e 0x2b94657863d0ae2 0x1ef430584451a8e 0x2582107c281041e))) (q (q (w 0x1a84404428d86c2 0x13c44c942ab86c2 0x1f8c5d282e6856b 0x3140278798859f) (w 0xcc412383250aaa 0x13e3de8aa505ca 0x122c24388171415 0x1b7c172832c85af)) (q (w 0x7fc191831885ef 0xc1635a86bb01f2 0x34448380f50245 0x202c10783e50f4a) (w 0x6ac28d83fb145e 0xbdc1d383cf135e 0x28444fb8305132e 0x19044b082b30c52)))))) (q (q (q (w 0xbde49f86df0d36 0xbdc16b8a6911a9 0x1541318043117e 0x14c36f85630902) (w 0x182c34d82b5088a 0x72e0e58e6085af 0x7cc07580370a4a 0xa72182c56313a2)) (q (w 0x9141d283d7082a 0xc5635e8606848b 0x2e241b18ad51459 0x258415881a1051a) (w 0x30454a8e728637 0x170c2888a4d10fa 0xc6c51343239732 0x304107431b935e))) (w 0x2e6458c882113a2 0x1a5c5110b86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1646755),(15,1315075283132653581),(16,38388006967746290789048373),(17,7674638256168252850309),(23,7674732831760427630725),(24,14429757573),(25,39881403930750900836600231248417398917),(26,1144035266060599393),(30,13208400238163494363143),(32,129659876868988179732037639),(39,5172608716976298732051708656123956),(41,936859236566360199),(45,1787969188669833225),(55,8301940165559205568657),(59,109962438246537),(60,1080969475564830864),(70,515044717463179285298995593348),(71,66497340275413366634283060),(73,389300641935207681905832873525591345864708),(74,62871706577752443885592718),(82,113260906021007),(83,131402243891334),(85,7748766889280406320438368174661726),(86,631424987086748312311124402310),(94,1121513967912951894),(95,762646327728140965562447994921),(97,76472749431397802812129414),(99,420610109402299834031972350346080102457382),(101,100067571884085),(102,1491011),(103,7932901679850289528979),(107,126455716831369),(111,86321663205428),(113,10000425012),(114,86321663090740),(116,9335137992517053063220),(117,10000310324),(118,702643465285042229),(120,4686035998005518549021),(125,139102315380893),(136,13577312605486631624745),(138,1121500773101920308),(142,1139547609285271638),(146,1441221704109490207),(147,124824616379946375282081811),(148,14094213268),(150,15100780677),(151,1270082716897075218),(153,67102393593621030745907342),(155,5172559208745083154613084496306308),(156,4686035998006323879967),(157,9298280527665604337704),(158,15503646772),(159,1333105625097642020),(160,4482878044082744748514611005898892),(162,34896808379662800849669149034555489482536300724228),(165,67102393467518591308046478),(166,14765711561),(167,4888610422728648514998616997470353),(169,62870636581021727692275848),(183,1121500773102043188),(184,940927521831035346569444827156),(185,9445881520549575532763),(187,1139508573870653492),(188,9445872500154704707637),(190,62871189992352237745176712),(194,5172564143276018035603335202086964),(196,1148544363515273416),(199,475426708082676179631124676660),(201,10330316304961767612424),(204,1139537164662710374),(210,11806208975237504278545),(211,106389641527148872808505361),(216,11806353092076122742801),(220,314470926191597777816174182417),(228,419247152002633912475140212974032112369668),(229,9298239993071814344845),(230,139103322169492),(231,314474553374970580062079631426),(232,1148550411231920335),(235,900800198816596089),(236,1441214007528095761),(240,1315075283132653572),(241,89471283784231328468238340),(242,95119098552372),(244,92919806599220),(245,11342749748),(246,95118829854772),(247,11611185204),(249,11074052148),(250,584376010969020972419532521525),(252,422001312795394800300169552841032769847337),(254,138555177050236),(259,262460819745340580137078677510),(263,9408920465210988462200),(264,631419243840446822990715346996),(265,14362935417),(266,34712080154090341327987238398079206686231716421663),(267,118211594215559),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(272,8782575547291691768124030245576745),(273,69520245219352135872135336),(274,38387859177593428993368093),(275,981897982155931678),(278,1148554809278128180),(279,118210654445701),(280,279808000370424893023302664236),(281,117658347823127),(282,120960708747397),(285,12013690932),(287,1153045214363123871),(289,1711436585125765173),(290,42374254122180900571708623038769758350),(291,855784545856962612),(292,1153045214363574432),(293,14905541226988472623148),(294,102266259734690),(298,309519165960660268822827368477),(299,111225861386503992262369317),(300,13577312605485356417069),(301,1207024624592855044),(302,8855301943827497287845),(304,131956026753228),(305,614081131044651487698590179448),(306,16980336841),(307,14430052445),(310,140202162643094),(315,999917325649092740),(317,13208400238161615642671),(318,8620910540316525287064277405286447),(319,7261830582517509964676751480389638),(320,123708817088660),(322,140204713058509),(323,16107044936),(326,792356584742105985792734625824),(333,77078356174453923959717974),(336,11806488200064071442464),(338,314470018906806646047871598609),(340,8301904128510815764552),(341,2535581002713029497046704324870164),(346,1080987620258488521),(347,277330607474187983474303238160),(349,76473708580975357479878689),(350,1085473625552068770),(353,4503172830366779974592985813885070),(354,309519165997544756919495245870),(357,11363685274753373151252),(358,129757540286501),(359,42373604926609097886983108837594243124),(361,139103321989303),(362,1144037465621446814),(363,5030594715479120640605605162033265),(369,16644751560),(370,12282388532),(371,77075441242078467832651828),(372,4868335444996472794894335831359633),(375,8523395679382683246727),(376,85771907293237),(378,1387141674136010772),(379,2765598694308952176785812062095452250386341896),(382,38387564232372776082063408),(383,103916265316404),(384,103916265185332),(385,101715899752500),(386,623996742055967701241324044340),(387,846777896962129972),(388,846777896961998900),(389,828760198978109492),(390,846774597487591476),(391,846777896022474804),(393,1396149973036613654),(394,1612356293946564646),(397,6491002497550826346281188931338269),(400,1035949974515990728),(401,1148557008301645986),(407,106115288719412),(408,101717107875892),(409,136901614297140),(412,7181353014),(413,106115288604724),(414,136902151045160),(415,6198777113834055598111),(417,864792845495894069),(418,1116994424628641845),(420,1116998273120665653),(421,631424381738385790505694822520),(423,1040449725517078678),(424,126035017979635242799349786),(425,105016045478050),(426,1139547610023706843),(427,1144052860663316669),(428,981889732597473426),(430,1148524020133707828),(431,14093884498194371043399),(432,11806425149670160670752),(435,11806488233050628382752),(438,563015380873158685),(444,11363433064927097757716),(447,14020088508101261893661),(449,106115557187636),(450,869298643609600157),(451,945894393560890519292375187494),(452,109964048392256),(453,77380661434348270708318260),(455,77378373727300121617637428),(456,8043649714779698905140),(457,139101174472756),(458,9445881521098324426911),(459,864796144030818462),(460,1139547608144421021),(461,103915459944500),(462,77380661366792628775059508),(463,139100905775156),(464,4686017994053174820895),(465,123709487816756),(474,11807303351597028188189),(482,262462633466165444101101944862),(483,311992928758686608703401328670),(484,869299743725289634),(485,117661166936136),(486,1148524020670759074),(487,869299743725207604),(490,3416349),(494,1148522920622260386),(495,8523395679379461947524),(500,981900731069595794),(501,990902429477290097),(502,1013428127618293917),(506,11806479192865823432752),(508,122060556394658),(512,33853944816841031409844268),(513,314468810017930061362114166815),(520,100615985537171),(523,886432171444096445264750764070),(525,14093884498193834369118),(527,572025880273731646),(529,348491517757945247546074372038327826169908),(530,124826276857168573095288894),(531,1153061709319733421),(533,14020088505352482988085),(534,69521425950599287018160262),(535,11437661434118532382758),(536,1612358493171146819),(537,824256599484973119),(538,92370050850869),(539,887298196832829572),(540,732933046702085116059212627976),(541,950348591616016516),(542,123709152592029),(545,1139523419156750481),(547,828757449729155124),(552,108203214796074095909396553),(553,9408960997608574746814),(555,12027664488512367419398),(560,11437445230550093045801),(561,1153061707843297487),(563,1017926228882333748),(564,1035941177416278150),(565,5172583969359073119696191598248070),(566,1035945575865442438),(571,309521584181342465947833983005),(573,1035951624051941576),(577,101167016222772),(580,1013428127752904839),(582,1333127614860410897),(583,932334193106534532),(585,14093884494345342033979),(586,123709756727431),(587,8302034753246343725201),(588,14362632313),(590,113945870734200160901775437),(593,123709488029855),(597,1017926227003023413),(598,1153060606586691772),(600,923345687764066357),(601,17181941979),(602,120409677684789),(603,309521584181099266069793857565),(606,314467902216666120478404116488),(607,1657386791655301168),(608,1657386792527716400),(610,123708548292741),(612,15237582624166085443646),(615,855785096552300596),(616,7637744768020833730696),(619,126457260597391),(620,711654507393851420),(621,572025880273715260),(624,9445881516150522241184),(626,1153045214564450385),(628,8855337954478413062225),(636,72845418376549429549342860),(637,117659019452456),(638,61964864567030738534408327),(646,8855446084306689687696),(651,8302025743298309906577),(653,314474553079777614144353992736),(670,1080950232232017972),(671,314474553374993101359086887006),(672,11437445230550092947487),(674,14093884498193834369086),(677,11474406299083423137830),(681,77078356138422377825763368),(684,11806488200064608370720),(685,1013428127752511638),(687,13208765037980454543458),(688,89469365989463427767410726),(689,13154541620),(690,38387896287281848330412070),(691,140202431144086),(692,1139543211977179324),(693,9445881507354093740240),(695,9224385467181551575197),(702,1135012671898640540),(704,113945612394189443387670550),(706,76472749413377354907787304),(708,1139542661952815261),(712,8301958157414907936913),(715,139104328851662),(723,1035946125889290377),(725,106389051208812818512216095),(727,2576128491667288936085707345477676),(729,1013429776952729733),(730,4686035992508765700127),(744,1153061707037786271),(749,544968543952085012),(751,9150490359409638965264),(754,846777897297674292),(757,14765236357),(759,123156577591336),(760,22065183851956492959006742),(761,515043509127709532470593568902),(773,15101288649),(776,911158024868833601791323349031),(779,108203214751035349178564615),(781,792358399828260159625506553904),(782,5172608729671458909241187981582493),(783,911196412728114770315097800769),(784,633902377990552206066352316566),(785,11806479192864413949969),(790,19647332149671341664116744),(791,23203825322479504973538882801789166745922531623047),(793,584376010969011970168549867573),(806,13208400238161145782319),(810,828762947891413044),(811,5172583969358076896419974768468118),(812,440756830163169145189180882972),(813,9408924968811890991249),(817,77380661380295732351074477),(818,4575283464424686731308),(820,9445818464105330745520),(821,1153054010859167904),(822,963856087936049173),(824,9445746393866841890961),(826,1135039063399170220),(830,108203214796074095909134377),(831,2576175538829833561149505236582446),(835,108505778314892924187762710),(836,9445881521099398504670),(837,1148557009375387855),(840,9408965504507206557855),(842,1144046262788341934),(843,1080995317645164718),(844,14352044306644888551455),(848,15385147558008749203476),(849,1121499673590530100),(850,61146779985817524438604509915531132972),(854,38387896273750158593155101),(855,1333127614860394513),(856,7748506937589557275769059312255070),(857,8117310575441093902388),(865,4612172452821238980628),(869,7708078258235046549356053585633300),(870,14765236371),(882,126458199482487),(885,1720444884026613847),(892,72845455256526777952116878),(902,38388007003748697716809750),(904,1153045214564819104),(905,8117513240722726240296),(911,1711436585126035516),(913,140202430685341),(914,77077913344508114605678737),(918,626472622134718654160500687036),(922,869283245211238428),(925,1720444884026638398),(926,38387453479834795660148768),(928,11806208975238779297813),(935,1153045213155139729),(937,1157565308946088000),(938,1144037465621373086),(944,69521167673662057521266822),(951,140204712927451),(957,1751936540138848260),(958,1396185707164516383),(959,1787965337157812228),(960,9335065929421161644085),(962,3318039),(964,6789226065278165745716),(965,3514653),(966,1445717610041311280),(967,10367601624420723245078),(968,1751958533056086060),(969,3318029),(970,3350797),(971,103365100068916),(972,131951194325124),(973,1769972931565568044),(974,14020088509750731038780),(975,262470492037476332793191841836),(978,3449113),(979,1265537886321950728),(980,3514649),(981,3547417),(983,3318043),(984,210564597858420),(985,999917328669073543),(986,1153045214564720797),(987,3547421),(988,3383583),(989,945899833727092297571810943031),(990,1966243),(992,3252517),(993,1008926177124515936),(995,13208400242012120834086),(998,3449129),(999,3481897),(1001,3547433),(1002,500916249433740749381948322464486266339369),(1003,4685968444011242233887),(1004,1783483730447679532),(1005,15101173908),(1006,1819512527466643500),(1007,74960817064825511073480744),(1008,3252551),(1009,851275997957562420),(1011,900806792731754519),(1012,7121271975399778410631),(1015,3547445),(1016,14430052373),(1018,532377692803725957057456037941),(1021,3547447),(1022,3318087),(1023,9371774752391269875764),(1024,109963377303606),(1025,1121496923536261172),(1026,886442145340542829721786572870),(1032,3547457),(1033,3318097),(1035,1117016417478754424),(1036,1035946125218201747),(1037,139103322128580),(1038,3449161),(1039,1148557009039925468),(1041,2150173131189928875084353894891550),(1042,14610298737421724516418),(1043,756685010740740136),(1044,900800198816596040),(1045,7932964730244871258176),(1047,314471832295536066892524675092),(1049,1148541614736023735),(1051,113945944534690003400908848),(1052,1139543211977195725),(1053,15385147558008749203492),(1055,569519521387309359252769267859),(1056,72543814318143400102731976),(1058,3514721),(1059,139103053660256),(1060,549710363957796167558068674705),(1061,828760199582089268),(1063,3449191),(1064,3481959),(1065,287221736446443472858439221268),(1066,11363487112520941248532),(1067,9187446928742395822239),(1068,11843381719552337100862),(1069,1391629878520086536),(1070,963850593599782998),(1071,33854018585804027250196524),(1074,1337631219118637104),(1075,3481969),(1076,1148524020133584948),(1078,11806479219254303629329),(1079,1148554809277931677),(1080,1008886589873487968),(1081,131954818023521),(1082,657604719426961424),(1086,139103322128532),(1089,77075810226505035684167732),(1090,114855184725738376880095292),(1092,13577366650331427348521),(1093,36574359997397222918848544),(1094,1040449725516660871),(1095,15790975927630359339028),(1098,139103322169540),(1102,1441187619047702557),(1104,85771571175457),(1105,86871082803233),(1106,14020097521897922011165),(1107,9371954918371362455710),(1108,756691059061342248),(1109,14765596693),(1110,105563720646689),(1111,140204713017569),(1112,419247152002633912475140212972383449022470),(1117,596749969941091719748711989381),(1123,1148541613997547677),(1126,1139534965237276850),(1128,7084252354570109820981),(1129,38387564200849226951163935),(1130,1117012568181407864),(1143,68009641311112967805321352),(1146,968375087236694163),(1147,711649014467035166),(1152,9187491980684071280797),(1153,14610298723676822274079),(1158,1153045214430617760),(1160,36574359767707044047749149),(1161,136354475868280),(1162,38387859407283608938086431),(1163,1148541615004549255),(1164,37783212016539602115731488),(1165,101167352012950),(1166,36574359997397223053164576),(1167,120959769223315),(1168,15237582629114559127646),(1169,140754468184116),(1170,7261909810680282505964770405498952),(1173,1148557009174143198),(1175,1148541613930717359),(1176,869298643609600052),(1177,828762948495392820),(1179,1035923583082487951),(1180,68010157743385838343037070),(1181,8301967182756440096913),(1182,38387896273771049448300582),(1184,554644894855761138465722785845),(1186,136354877857879),(1187,108203214782563297027416143),(1188,9408852910117939150934),(1191,139102315061300),(1192,139104932601908),(1197,968361341596360756),(1198,136353804779606),(1203,1153045214564819145),(1204,1013428127752880263),(1205,9335137992517186986129),(1206,127008022913159),(1207,138551887888505),(1208,138552827412601),(1209,869299193969295412),(1210,1130507421997170850),(1211,139104932864148),(1212,104465954168995),(1213,8080520668986331078804),(1214,34894767858756870447681650797276955995298635137068),(1215,18112881600840249774432616872984059948),(1216,9408956492909435781240),(1218,945894393560890520941642891334),(1219,13208364209364596613161),(1224,120960910508238),(1231,123159664599136),(1237,74960485212600413229056052),(1243,139104932864188),(1245,9445818456959444811983),(1247,1085491218744877213),(1248,9408663734191356371094),(1249,7379517371482253041727),(1250,756686660007526440),(1251,77077323003645814291841183),(1252,896305396288897076),(1253,1612420616517640259),(1254,7674750865950549016711),(1256,1116972980930379896),(1257,16711024712),(1258,8117513257766230212660),(1260,846777896961876020),(1265,68009641239055924328562821),(1273,105015844151461),(1280,1139516821281816738),(1285,120960910549198),(1286,77380661308245835431665824),(1287,131951932645510),(1289,115462211084421),(1291,4686036004053637832735),(1292,1035932929870848134),(1294,6789203555527171481652),(1295,15235514564),(1296,495223772970062885818844241973),(1298,81922609283100),(1300,4564037395173951208485222875570217),(1304,1080982120351064196),(1305,11806208974138932191261),(1306,828762948361232436),(1307,9445872513898734166068),(1308,9335178524913699397684),(1309,4259615217133325877717608864581077478777798686),(1310,633902378027459205012183679138),(1311,9408852908468268966048),(1312,1148536116574019782),(1313,122060220391571),(1314,3383607),(1315,8855437072708851196061),(1316,3416445),(1317,8302025738897511932049),(1318,139103322169477),(1319,1153061708313116883),(1320,136353804632183),(1321,7342659925882862485639),(1322,544759509646406076895413289100),(1323,9445746396615486447761),(1324,549700692145365843257385468049),(1325,7637681711578803675270),(1326,16846127252),(1327,14020390255875379257397),(1328,11437512784544503603222),(1329,123709487816852),(1330,109962438058024),(1331,3383679),(1332,1013428127551529110),(1333,38388007003783337030885405),(1334,118210989957172),(1336,1387177408264028189),(1337,1148557009912430812),(1338,1157562001754161216),(1339,10537312308),(1340,1148557007965921468),(1341,9150310206077084893214),(1342,3121473),(1343,1148557008301686972),(1345,2548021),(1346,9445881521099398504638),(1347,9408668240540568117398),(1348,105561169854504),(1349,1022632168554671294810721402902),(1350,14130642861308592652320),(1351,123709152665801),(1352,126458199482470),(1353,999917328266346631),(1354,122060220809351),(1355,14094316844857841688631),(1356,117661166739542),(1357,38388006967746290789089311),(1358,2629943),(1359,819742003734659205),(1360,2150190453584585897409895756611588),(1361,8043748802220925706402),(1362,631407152995700067127346233396),(1363,828760198508224564),(1364,14765711508),(1365,76473265944736015861325876),(1366,139654620700759),(1367,15237582624166085640230),(1369,1148550411634614491),(1370,3416373),(1371,109962437861416),(1373,109964048474176),(1374,13208765033581937877033),(1375,3449209),(1376,77380661434355418943291554),(1378,4686022490505305563183),(1380,77077322891037679987900558),(1381,3383655),(1382,123314603042287727034376258),(1383,950360688727212182),(1384,1139534415481462938),(1385,1139547610023682263),(1386,140204712927420),(1387,101166009729078),(1388,828762947757178932),(1389,936859236565573641),(1391,11400650854583918886972),(1392,309521886338902304169849552916),(1393,9408979025201693687970),(1394,14094508180),(1395,14429618309),(1396,554644894855693584471312310320),(1397,945851176566060885467527635054),(1398,38385793119740276106379296),(1399,314474553190408538990575878175),(1400,18135842865286575351300104),(1401,76472859846120726573711412),(1402,1148557009912447198),(1403,11843372709052802367539),(1404,1121496923536334900),(1405,58337423106472138188800052),(1406,68010121084113462272213138),(1407,9445881522746920943823),(1408,77078245444448234050519202),(1409,4543774787472845904955789741391888),(1410,15938549896716468584508),(1411,115461875015701),(1412,15385147574505182036028),(1413,11363716799950899028004),(1414,846777346602336308),(1415,2535581007548732775505221023694868),(1416,1013431426018943109),(1417,11437512784544503603238),(1418,62871706505693199774892168),(1419,11437553318590417379366),(1420,1148541614467727495),(1421,1000352269977598010409483690016),(1422,1013431426019295304),(1423,1139543212715417788),(1424,14020097521899197399100),(1425,9408852905719624155286),(1426,314474552304843223513463832608),(1427,287221736446443471758726266900),(1428,1148555905367113890),(1429,309521886338974364513270726688),(1430,37783433354935644281241632),(1431,2150098845719558045365482201071620),(1432,9445746393866707402911),(1433,72846082454832482526281868),(1434,277331515939624790701357154348),(1435,864795044049289269),(1436,7932987261437885997188),(1437,139100570230836),(1438,7084410015748688412725),(1439,77380144799411770892746909),(1440,138555176222816),(1441,1035947774888738918),(1442,9408956494007470645368),(1443,11363757365882650009629),(1444,314474552304843223513463783446),(1446,900799097895395409),(1447,101166008926236),(1448,702644564997996597),(1449,14056927926662725967904),(1450,105563586043937),(1451,628941248031114869486241693846),(1453,93696104915636158239940630),(1454,14093623317),(1455,8117414157133750182035),(1456,4868332964281059952614886513688712),(1457,15680304481935450497072),(1458,14765670601),(1459,762637562868388334203147034674),(1460,14765154356),(1461,3023129),(1462,9445872506202488275101),(1463,8191075032088595030158),(1464,14899929238),(1465,309519165960660268824102510624),(1466,14020088513050473570349),(1467,136904298733620),(1468,1040449725516734599),(1469,38388006967749042118574128),(1470,35062058781549237465686036),(1471,19647332212727234408218646),(1472,123709487833238),(1473,1144038015242321948),(1474,123158724870231),(1475,14430011540),(1476,1441220604597764125),(1477,120958628175924),(1478,1333105625097642022),(1479,127007955943496),(1480,9298023796647515365416),(1481,9408771818932743168154),(1482,14093884496544566927454),(1483,120960373202996),(1484,140202833797270),(1485,314474553264290115618882584624),(1486,3137895),(1487,136904298733752),(1488,76775644847480476873851038),(1489,117658348609669),(1491,38385793119740276307787798),(1492,1040455223410835663),(1493,123709756727494),(1494,122060220211335),(1495,309512817329044202414858731528),(1496,74961592138865116760277112),(1497,9408965501208202059959),(1498,1144050653183565944),(1499,109960826789897),(1500,122609976516767),(1501,896317493198864519),(1502,569516195697485668369336287366),(1503,172884213875445638383925584918761343156265),(1504,13208422764408774385734),(1505,1153045213423935648),(1506,9445872500153832251552),(1507,1013432526134952133),(1508,11363757335096324431892),(1509,11363464594522804396052),(1510,292173496529775496914872295446),(1511,5760439563852157033776580529463316),(1512,9445881510652964102334),(1513,14698127508),(1514,9445818456958974943392),(1515,117661167517760),(1517,5131994375935777747448446611333268),(1518,124257968619629),(1520,1013398437381013534),(1521,11363739317949035880468),(1522,67103463518288104782012558),(1523,8523224525002509566087),(1524,68009493737162027396350088),(1526,5030552625516973389041000359534712),(1527,7896030709700805820502),(1528,860288145685758111),(1529,1080987620459790493),(1530,1396180210076278806),(1531,131956228079773),(1532,326707630253518710233325391745822972084357),(1534,13577375657532561612848),(1535,287221736446438968159098896404),(1536,77380661420845722727334087),(1537,14093884496544566927422),(1538,981897982155915292),(1539,1139542661751562446),(1540,6494006103054195196039),(1541,136352864600151),(1542,8855337954475728314409),(1543,136903559749718),(1544,13577312601638340788271),(1545,14698127381),(1546,309520675531348156986387849238),(1547,14093884498194169970750),(1548,9297978754048064987190),(1550,9298194926832661831741),(1551,9298059818841827450941),(1552,14899929223),(1553,633902377990565719612000018577),(1554,138004548583588),(1556,68009752068149049088393352),(1557,138555176845436),(1558,139651399532641),(1559,1040455223410417811),(1560,131954818023511),(1561,15100780691),(1562,108313439338637),(1563,136904231796822),(1564,14093884498194371297374),(1565,38388006967746290117943327),(1567,7674777890300112208007),(1571,1148536116574019785),(1572,139102650998985),(1574,9150589481488032718968),(1575,139651399532631),(1576,139652406165625),(1577,9150553421901131186296),(1578,172884213875453066930966378404622432133164),(1580,11437512784544503578655),(1581,999917328266420359),(1582,968389382095757447),(1583,14020088509750529458235),(1584,14093884496544902029359),(1586,93696104915653750560301097),(1587,138003609215111),(1588,127008492937417),(1589,314471831225602389870454767636),(1590,89464680079549716725309476),(1591,122060220588179),(1593,8191075032088662097983),(1594,118211258908829),(1597,981902380337037398),(1598,14765301893),(1599,108312969494662),(1601,127008023060630),(1603,14093884494345342009403),(1604,11437512780695877238815),(1605,9298167939327006572692),(1606,13208332681418425950249),(1607,19647332181198188725927944),(1608,1148548762098712766),(1609,968389382095954055),(1610,936861435925414024),(1611,1153060608667254963),(1612,9150553435095270621214),(1613,136902151184436),(1614,74961333834901890245099640),(1616,11474446838078146199614),(1617,4686036011203685048382),(1618,314472437607126708736328433696),(1619,10920936402533539455012),(1620,2150190453584401461496005454520324),(1621,4686035998005652668447),(1622,314474553190408538990576066592),(1623,13490094227),(1624,8264965591174996852832),(1625,115457101795695841719599151),(1626,8302016733350611714088),(1627,14093884496544365289527),(1628,7637857378905661513864),(1630,77380439947316950916989088),(1631,1400637077774827528),(1632,118211258949789),(1633,9408852909567780593824),(1634,8855446076609772716231),(1635,1896033036785582088),(1636,1148541614937350301),(1637,269902968640626434001976442908),(1638,262472305979617089645590052891),(1639,968389382498754719),(1640,314470925933343350887830331423),(1641,1855518784765689888),(1642,255035295425001063863829135382),(1644,255035295425001063863829135368),(1645,1080995317645164735),(1646,139104932602039),(1647,19647073926779507122102294),(1648,14899929286),(1651,72845455265533977341075596),(1652,824248351939559476),(1654,549710364806472495737670254724),(1657,136352864600161),(1658,16644636769),(1659,9150409306713055330424),(1661,11437445232199360462895),(1663,8302034753246343700625),(1664,140202431144134),(1665,1396151622304055327),(1667,1076486768202145926),(1668,131405062922374),(1669,55314223014629288371585052),(1671,136900472864808),(1673,62569032400989367489888392),(1674,139104932864184),(1675,140204444491960),(1676,66800826099900788803485832),(1677,1035950524204638342),(1678,115461677007078480159907902),(1679,1139548160853287132),(1680,139103322013844),(1683,140204444229816),(1684,15906603218),(1686,139104932602040),(1687,13577312604388260708369),(1688,8486470663288422318214),(1690,14093884491596093440062),(1691,9150598491985956544632),(1692,968384431474663519),(1693,1067476821644779680),(1694,11474167580812160262173),(1696,52896666541324006669254792),(1698,14430027926),(1699,14765596820),(1701,9150598490336890331256),(1704,14765711556),(1706,1035925232349929606),(1707,1153060608667295932),(1708,118210789040263),(1709,292173496529775496914805170198),(1711,9150598493085333971064),(1714,14765670533),(1715,11806208971389683367967),(1716,292173496603584993957834391574),(1717,14094540948),(1719,8302025738900263403679),(1720,120959769223301),(1721,120960373203077),(1723,123708548292756),(1726,139104999809212),(1727,68009715161149554038136982),(1728,14430052500),(1730,77380661434356521609183406),(1732,9445881516150522241214),(1733,11806488200064943972400),(1734,9408852908469007302810),(1735,68010194853064910488985750),(1736,11363757332347545362452),(1738,1153060609606557853),(1739,990906280721301637),(1741,9445881514501254660255),(1742,3023169),(1745,140754200043703),(1748,118211594543254),(1749,9445746389465640984721),(1751,14093884498192558989367),(1753,139102650605716),(1754,1135039063399170237),(1756,900799095143669793),(1757,93091568047714663261249556),(1758,1153061706366836926),(1759,131957436235919),(1760,136905372737720),(1761,1396185707164639263),(1762,14698111124),(1766,8302034746649542385821),(1767,15348222528170928521238),(1769,11437553318590417379350),(1770,14093884494345342009395),(1771,9445881507353287975057),(1773,1148555357825917087),(1774,9408956494009484279928),(1775,74959267587872811111186552),(1776,60150848751903525773131908),(1777,126456051982423),(1778,6247705149968904236928393518678020),(1779,115457101755155197461012511),(1780,1135030266232430748),(1782,38386863053417298511839264),(1783,1008892084880941089),(1785,1153060609606656157),(1787,15385120549605124513812),(1789,9445872500151751557277),(1790,206716575621238),(1791,1130507972356915350),(1792,77379554490089513927573649),(1793,9445746396616425996447),(1795,124809201172684),(1796,1013429777020338381),(1797,8302034753246746378385),(1798,1892439),(1799,1139532215585407016),(1800,16979828883),(1801,120410952949910),(1803,1139547059999326328),(1805,136354945376343),(1806,136354475212887),(1807,11363716799951167463444),(1808,8302016733350611976264),(1810,9150292207624044707960),(1813,136349911539740),(1814,16644636759),(1815,10920801290145732263953),(1816,14631420101),(1817,828762940978290711),(1819,8264789925497070297129),(1820,62870046294216368882516103),(1821,9445746396616359190688),(1822,16980336836),(1825,8228238763155584000133),(1830,9445746397716005118153),(1834,9445881507353288368288),(1835,8265123243003834048608),(1838,1153060607593357500),(1839,124826276857168573564903465),(1841,14093884491596093415511),(1843,1148541614467727558),(1844,69521167673658756234920070),(1846,140204444229815),(1847,117660630065216),(1848,1153060607929049303),(1849,8191322731717166416004),(1850,569514685130579030131716055190),(1852,4685909879623765975069),(1853,136904298733751),(1855,37783470270965980770877486),(1856,314474553079777614144354091049),(1857,963857191810539654),(1862,572025880273862718),(1863,172881887584468717800025651669693069017118),(1865,309520675531379683284700364822),(1867,1035942826683719814),(1869,77076953830054865602134148),(1870,96718677764131257546350633),(1872,77379738971042148947386528),(1873,131406069620886),(1874,121509860581509),(1875,6936696433976968110220),(1876,1387177408263913501),(1878,123709756727446),(1881,1013431975908999325),(1883,1387137825576951828),(1884,4686035980413466746909),(1890,118210990104723),(1891,314474553079777614144219832368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c26181210bd1 0x1b0473f84e30cf6 0x273c133871d0e3e 0x4864f386df0de2) (w 0x106c52385d7145d 0x68c2f3890711c6 0x80c0908123032e 0x1ea442288910632)) (q (w 0x1fbc5228acb14ce 0xb6c6c887e50fda 0x48634d89e70de2 0xe064f389f70fe2) (w 0xe364fb8d8113cd 0x289c0ff864712c1 0x284437883811912 0x48c02a848108ba))) (q (q (w 0x28bc2eb890701e6 0x29143d48891114a 0x29c43f287ed0fde 0x27dc4f382db06fa) (w 0x10c6a243818346 0x274422f8481077b 0x28b41c080e314da 0x27dc4f38c49094e)) (q (w 0x15021c0c51f01a2 0x48c50887a1148a 0x123c3ef80431906 0xf5e02a80f3127e) (w 0xf5c0718cbf1b85 0xf040798055004a 0x28bc48384cd0902 0x260462688d51546)))) (q (q (q (w 0x24fc068851f0702 0x68c2ae89f713ce 0xe36471838d0703 0x38921ebc5c1102d) (w 0x7fc59243ef9ae2 0x10562888c4687ff 0x19bc46a8b3d1b79 0x22bc3b785f7084e)) (q (w 0x1b2a242c75115aa 0x13c636f8ab51492 0x147e2e1863505c5 0x279c091812700b5) (w 0x27dc5cc8c6901de 0xa34481851f1c36 0x2e243d186c3055a 0x36c278880907ee))) (q (q (w 0x273c3f286530342 0x15e450286ff145e 0x29c43f788910e3e 0x2a12093c6c506e2) (w 0xe9c0938a270eb6 0x36c278880907ee 0x15e450286fd0342 0x29c43f788910e3e)) (q (w 0x1bfc51783710d8a 0x14c42208ada824f 0x13fc07a82e30246 0x16842e18ddd13ee) (w 0x1af437e875b0e8e 0x346c220806e8a3f 0x11b2037c5c31bba 0x30d401584810696))))) (q (q (q (q (w 0x36fc34b80b5047a 0x177c178806f0e96 0x11444f3820f0a0a 0xd8445f879f0976) (w 0x289c18d81d9055a 0x50c0938a110a3e 0x20b43d186c307e2 0x9d414f83a7109a)) (q (w 0x13c440483f71712 0x1af437e81a101b6 0x1c0c38086c10ca6 0x28bc4e7857b0ae2) (w 0x1c7c2bc8a050dfe 0xdc453887ef1122 0x125c171402b8d8a 0x342429a406f940a))) (q (q (w 0x1bc28885171632 0x289c0ec88bf0376 0xe9c1ca874b0eb6 0x36c278880907ee) (w 0x172c2b886fd0342 0x1bfc517802b120e 0x224438f8579140a 0xdc43628a710fde)) (q (w 0x13c443c86df0dee 0xae1b886bd01b6 0x1be4e884c511c5 0x49e517882f120d) (w 0xdcc5138a9b145d 0x28b44d789071422 0x1bdc35088788637 0xe5606d837d0697)))) (q (q (q (w 0xb6c6e18a8314e1 0x5c7628a68892f 0x145e0a6858b0afe 0x2b942408bad14b5) (w 0x34d228fc511088a 0x170428f45558f62 0x1ef413082b51546 0x145c0a6858b0afe)) (q (w 0x15d474745178c72 0x147e26d8e8d083e 0xddc28f857b09b5 0x147e0db8b3e89b7) (w 0x32322d1c1310f31 0x103c3a545a98d92 0x7fc38645d98e86 0x17d63338b1e8bcf))) (q (q (w 0x24244fc84a31331 0x128c7374605940e 0x38ea303c2d311e6 0x16340de876b1ce2) (w 0x262c4788983112a 0x1ec435846078c0e 0x1f0c2d08521095e 0x36a47098537108e)) (q (w 0x1b742888a010dc2 0x2634496810912e6 0x181c4f689a511fa 0xefc14185490c0a) (w 0xe9c13883b70786 0x36a47568e3084e3 0x2682141c511112a 0x26bc28b84af8aa2)))))) (q (q (q (q (q (w 0x170c50646078c4e 0x5060a081668cf7 0x35a234bc5070be5 0x1832358c2db06e2) (w 0x2db44fc46b9804e 0xd8c1b8837311b2 0x1b1e0ed88848d87 0x1fdc49e88510629)) (q (w 0xecc58b86790d97 0x7fc1d9893c8e03 0x7fc36584608e0f 0x1c3669389fa8d97) (w 0x22fc51682b3177d 0x286c4fb8a11132e 0x289c5878a2c8e5f 0x1b1438d474592c2))) (q (q (w 0x6a60d482aa8ecb 0x6a23b4c4a70b3d 0x20220d4c57906fa 0x7220d8c1b11076) (w 0x7740ef86c90cfa 0x30420e4c2f505f2 0x15e435042a38546 0x13cc61f467d86fa)) (q (w 0x1e1e2a189f68f07 0x48a3cfc58d133d 0x144c1f447ad82d6 0x10c19643e98a2a) (w 0x1ec60288a528a27 0x231c13084430ee9 0x163c15a874f1496 0x238c45f89070c16)))) (q (q (q (w 0x6840d58195140a 0x62c31c89af035e 0x4c27e85e08887 0x1a9a2f0c0690f06) (w 0x1abc15981db17ba 0x1f4c43385e1117e 0x19e45ca889f1136 0x190437f8a1112c2)) (q (w 0x28fc36a8a2f0c52 0x30cc2d089d10a42 0x111475984c50b1e 0xad428b818b144e) (w 0x28b431c8a050c16 0x178622183f10576 0x265c14f844f177d 0x258457d8c290902))) (q (q (w 0x14c04b80691422 0x2744314864108ce 0x289c222801901da 0x182c15a8a1b139e) (w 0x2d14517851713ee 0x18a423646a78c72 0x357c35380071b2e 0x292c36b86d50a2a)) (q (w 0x111429085290bf2 0x182c15a85170316 0xaec5168639140a 0x634483844307e2) (w 0x1784471819f117e 0x2b9421a81ca8d4f 0xc1468c80b30592 0x1114003806d0046))))) (q (q (q (q (w 0x110c1f882bb0316 0x26c31c860b056a 0x22fc50286a7102e 0x238c0c68907033e) (w 0x2dbc65741cb8bc2 0x72c04680690f32 0x162c40b8d5f0136 0x67c48388bf0d4e)) (q (w 0xad42f088e3031a 0x62c31c8a050c16 0x72e0708cae833f 0x120215dc0690f05) (w 0x2fb416184d304c6 0xfa2161c4f30136 0x2fdc29083eb09fa 0x111400c81cb0586))) (q (q (w 0x110c0c58639144e 0x65c48381ad117e 0x65e0cf81a311c6 0x1b403481cb0f31) (w 0x36043c3406d8c72 0x68e2c7819f940a 0x10544cb8c3b145d 0x150c50889f71926)) (q (w 0x29dc07389d10c52 0x28b40e581a30a3a 0x289c2c7859b140a 0x106c50841ad8c72) (w 0x1dac5178629145a 0x3acc4868a3f0b42 0x1e845338543140a 0x18e451380d10246)))) (q (q (q (w 0x27dc07a8055032e 0x6b429481ad029a 0x14a20d6c907088a 0x11fc0d641a38346) (w 0xa641ec8694835b 0x38720a5c4dd0296 0x27dc0a582998b92 0x121c31c8c9d0c52)) (q (w 0x39c4e8845b0142 0x2744021847f01c2 0x2860d680e101ce 0x27da0a5ceb31c39) (w 0x6b40a58d810532 0x11fc0508d8113ee 0x2845fb8d468143 0x2dec517414b8c72))) (q (q (w 0x28147598a3f0b42 0x19743378a2d0a86 0x18a423f8a110c66 0x1ac0a689f7088a) (w 0x22fc51382b313a2 0x247c07387df00da 0x29dc31c80a117ee 0x12d4130406d8296)) (q (w 0x274453b844500da 0x2fdc48f814b01ce 0x2fdc50f86390142 0x1b631c84450142) (w 0x28b4050c3730555 0x3443ef85710b36 0x72c5728a130a42 0x18e451384450daa))))))) (q (q (q (q (q (q (w 0x6c20a5c9af032e 0x2dcc45f865d059a 0x190423e896104c6 0x2814516837308fe) (w 0x11142b8858f0b36 0x26bc0cb8639144e 0x48a0a5c1cb0296 0x3e416d81ff0f1e)) (q (w 0x18a452889971422 0x1143ef83490652 0x1b5c068804300d6 0x14a41f585eb13ee) (w 0x72c0a5814d0a42 0x65c31c8a27088a 0x29dc0d1414b80aa 0x67a0a5c4450296))) (q (q (w 0x67e0a5806d0386 0x55c0d1c14d0f0d 0x1b40e18a05033e 0x19044b0406d8296) (w 0x3041a785a68297 0x150c4fb8d810a22 0x2eb41c6899682af 0x940ab87991926)) (q (w 0x27dc6c0814d0a22 0x1b431c846f0a86 0x7fc3d3812282af 0xd74517419f81f2) (w 0x21b429789af0836 0x299c3d4880d0246 0x6b63e487d10f9e 0x6c61e7832f0655)))) (q (q (q (w 0x9544048e7f1611 0x8a40fd862306ee 0x28b425d82f7035a 0x273c2b8858d102e) (w 0x6c44d7806d11c6 0x289c159819f132e 0x65c02a86291422 0x145c4fb86390032)) (q (w 0x241a0d6c157140a 0x2ff407a8a2f07ca 0x20343d288670246 0x18340d2865d1016) (w 0x2b3c1968303074e 0x26bc0d68b650daa 0x67c4cb82e50362 0x11450888bf0566))) (q (q (w 0x1e6431480690086 0x34401280ed0fbe 0x65c51384450032 0x18e403688e300aa) (w 0x55c502851713ee 0x36c1be81c881eb 0x22641e787ef109e 0x146c2a289af113e)) (q (w 0x11416b832d074e 0x286c4e780390086 0x36c1be86a0835b 0x36d45fe830d10c6) (w 0x315212ac60d0cba 0xdfc38c85450dd6 0x6b45248a67132e 0x1e643e587c905ae))))) (q (q (q (q (w 0x9540ed80270d5e 0x98c33c88bf0566 0x190423e8a1112c2 0x1b5425d86ff0c52) (w 0x28bc55685710dae 0x351c5728261145a 0x3d43ed8d21041e 0x273c51384450032)) (q (w 0x1b447181971436 0x27dc31c860b056a 0x3d60ab8a050a2e 0x225c091852f0835) (w 0x6b644786a10f52 0x24054864100e1 0x330a038c0f5001e 0x6b451740a99bba))) (q (q (w 0xaac4d781c50152 0x289c03888bf0bbe 0x182c15a8055032e 0x2a3c28b89f70c72) (w 0xdf4290857101b6 0x238c28a881b145a 0x111407a856300da 0x2842036c157140a)) (q (w 0x1b603680718c52 0xc1207aca3112e5 0x182c15a805305a6 0x11140d88543140a) (w 0xb9424180f513ee 0x6431c806d079e 0xb4c4e6830482af 0x18e4222860b056a)))) (q (q (q (w 0x27dc0ab8e1d00da 0xb941e7848301ea 0x14d20abc0190c72 0x144453b81ad871a) (w 0x150c4fb8d81029a 0x55c4cb846f00a2 0x29b40718798841f 0x1e1c12ac6391b02)) (q (w 0xe34549420f841e 0x36040a6825514ee 0x11bc107854313ee 0xc12107c157132e) (w 0x12042c6881708b6 0x111431c860b056a 0x1cbc517426380da 0x259c2fc875f038a))) (q (q (w 0xc6214cc517139e 0x20c43fd88510b52 0xb0e2d08531106a 0x28e422d80130532) (w 0x2e2c368850f0876 0x28440ff826316ca 0x120431480f9089e 0xad42b189f714a2)) (q (w 0x83c502860b0a2e 0x19044b08157132e 0x18e451384450032 0x6ec564415780da) (w 0xecc1d88a2f120e 0x18c5bf88bf074e 0x265c0cf80f903fe 0x3784028804d0562)))))) (q (q (q (q (q (w 0x1b5c21d80d112c2 0x351c5c586411422 0x27dc240862916ca 0x145c15a82630ac6) (w 0x289c22280190c16 0x26bc03681970c72 0x68c502419f82ae 0x14443c3420f833e)) (q (w 0x3872164c19f140a 0x337c48342cd833e 0x7fc29d8c5b01de 0x238c50889970702) (w 0x29dc22f86291926 0xb344fb8d8104aa 0x28140cb846f0562 0x26bc31c8a27033e))) (q (q (w 0x52c164820f02ae 0x201c2648a2e8297 0x38720abc3a707ba 0x6b44cb419f84c6) (w 0x95422f8c9314ee 0x67c4fb8d810a22 0x67e2378263140a 0x7fc16141ad8346)) (q (w 0xcbc4cb829901f2 0x1ec2107c9451422 0xd1c1588b8902ae 0x19bc516820f135e) (w 0x18344b083e908ce 0x272422d8a1111c6 0x29dc1818641089e 0x18a436b850f0daa)))) (q (q (q (w 0xad45b28d470902 0x27dc0d68a050c16 0x640a5819f029a 0x1b431c8a27088a) (w 0x28b41b987448297 0x28bc317872e82af 0x70c51f8d3b0166 0xbc40268157135e)) (q (w 0x19bc339846d0cba 0x289c24386330956 0x3444b0844f139e 0x28b461d8996809b) (w 0x29ec5d18bbd145e 0x6f420e85d90ed6 0x1b445088a0507e2 0x20345b18a2e833f))) (q (q (w 0xac40ab828d090a 0x19740cf89af06e2 0x17e42fb8c7d0c1a 0x13541f7879900de) (w 0x1341f4845b09a6 0x1b5c36a851501a2 0x289c00c8b651a8e 0x120428b814b032e)) (q (w 0x19044b086291422 0x18e4502860b056a 0x22c2026c44500da 0x18643f7820103f6) (w 0x1a8438e884d1122 0xdf436f86790dfe 0xf4c5be899680df 0x28bc3af8749074e))))) (q (q (q (q (w 0xdf415589af00de 0x134c26a80db0dbe 0x163440b88e3145a 0x258402685710b1e) (w 0x19042278a11128a 0xad424089f70c52 0x1114502860b0a2e 0x286c4e78639144e)) (q (w 0x1360a5806d032e 0xf4c3f788051609 0x48402c89970392 0x11bc5b880ef0246) (w 0x48636f8a1b139e 0x1c7c38e869d1781 0xde40ef807e82af 0x55c44887ef1d52))) (q (q (w 0x241c0958acd0f2a 0x175c0d385e90936 0x1b7c09085a11302 0x1e2c0a48147109a) (w 0x27dc0d489af111e 0x19f442187a30a86 0x25844e78a1b01b6 0x1204680876880ff)) (q (w 0x117403f8a108243 0x150c4fb8121089e 0xdb40a185710bc6 0x289c2228641145a) (w 0x52c03681970c72 0x10543c3407f809a 0x1fc090c8e317ee 0x22fa03fc04d0c72)))) (q (q (q (w 0x55e14f82b31a26 0x18e403f837d0241 0x1fe0a58a2d009a 0x137c48385ad1735) (w 0x39c2408157193a 0x27dc6c0845902ba 0x284437486790a86 0x289c22289610c52)) (q (w 0x28bc516804d00da 0x166431c8bf700fe 0x27dc6268a468243 0x190409085430636) (w 0x52c31c85990c52 0x2dc2090c07f009a 0x27dc2d085ad1932 0x265c03885430836))) (q (q (w 0x221c3f78a671b22 0x36c1be88a51122 0x1fc517812111c6 0x1340a58639144e) (w 0x1c602681a3145a 0x3bc3548b6b0245 0x14ec33c80630566 0x13345088961117e)) (q (w 0x18a432084df09e6 0x105422c8a2f0902 0x36040a680d11c2e 0x65c31c8a27088a) (w 0x1343c3807100da 0x13ec28b8a64809b 0x1fe3ad8d8880db 0x17ba090c1ed0619)))))))) (q (q (q (q (q (q (q (w 0x174c718406d80da 0x154c3458e0e82af 0x65e36e8dba82bb 0x41c0808e0f0e25) (w 0x144467085390baa 0x17547078990833f 0x255a0d1c5110b9e 0x68c1fc858d0b0a)) (q (w 0x25820cfc90f033e 0x232a0d1c06d0c6e 0x253445489c51cf2 0x69e0368961067a) (w 0x257c2738a8d1bcd 0x69c55481a30ae2 0x189c4ac819d0b5a 0x1b44b0833d129a))) (q (q (w 0x6764a9819f11da 0x27144138b511031 0x189c43e8a4d1152 0x67e03689610a22) (w 0x6240d1caff180d 0x6744b2815d0e9a 0x1444313819f12ae 0x25820aec06d12c2)) (q (w 0x5740cec06d0c7a 0x6760ce8ab682bb 0x255c56984891969 0x1b44b08511033a) (w 0xcfc1ce415d82ba 0x23b41cb8343074a 0x163c0ba835b1296 0x32f468480ad063a)))) (q (q (q (w 0x1d5c5cc845307f2 0x2c642e18e671a2e 0x144419e890f12ca 0x4ec4ab851712c6) (w 0x2b6036896102ba 0x128c4768a9b1a1d 0x25640d08b491296 0x2b44b1894d0c4e)) (q (w 0x15c4288853701de 0xfe42c78b911196 0xcf409d8957121e 0x2b60ae806d12c2) (w 0x2b42e085bb1969 0x57409d89570a22 0x254a056c06d12c2 0x1b44b0863d0a8e))) (q (q (w 0x81a036c0ad12aa 0x7bc351403f807e 0x4ee1b28e1e815b 0x57604080e502cd) (w 0x24920bac24f1615 0x1cdc3cd86c1102a 0xc520cec6e9190e 0x67e3748c6104e6)) (q (w 0xc320d3c62708f5 0xec53041a983e6 0x2454f403b9626 0x1dac1c98e5c835b) (w 0x182c0bc41ef8b1a 0x365472180ec83e7 0x1b4428a8afd1c9a 0x2d943058d4703e6))))) (q (q (q (q (w 0x1dac2c681ef0032 0x104c68a82e283df 0xb8a100c1ef03e7 0x1704100c201136e) (w 0x1dac2c6890d03de 0x8060f78200841f 0x8045268b510a75 0x70c10785f70996)) (q (w 0x8063b5858d121a 0x1b4428881f30e55 0x7bc48682010a46 0x38020f9c76b0b1a) (w 0x32c46642018b92 0x39c40bc40cb95a2 0x2d0a127c76b041f 0x7d2131c8d50c4e))) (q (q (w 0x1b3c368870b1c62 0x163433385691a3e 0x93a0fac63b03e6 0x93e0f7821303e6) (w 0x9ce4fb80bd1a29 0x7cc245876b02f1 0x9cc0f78c0a851b 0x334447c4299849e)) (q (w 0x151c4e989df13d6 0x104c11f85a100da 0x34541aa81730682 0x984385872b0532) (w 0x1dac1398e0d051a 0x16340fa81f303de 0x7cc3b5820f049e 0x7cc2c680e883e7)))) (q (q (q (w 0x7bc109827281d3 0x15244db8c0a83eb 0x7cc1c981ef03ea 0x2da44b4843683df) (w 0x7bc44a8a4d095a 0x28dc36880e90f7a 0x7cc1c9876b0b1a 0x1c0d6876081d3)) (q (w 0x6e633c81b883df 0x1c246c28b370e55 0x1a4c3478d84841f 0xc92127cac107ba) (w 0x300a139c2e5154a 0x19e45658a67062a 0xa665ae871c851b 0x185a161c6db08ed))) (q (q (w 0xb7c0ef81c91542 0xbd435f86c905ba 0x293c29b41c985f2 0x1d5c68b85c3063a) (w 0xc747518cda8593 0xb263138d170592 0x12c02285ed02a5 0x42c5d083290a76)) (q (w 0xb945dd86370df6 0x36c0cb42cd8666 0x37dc40442d785b6 0x10e408d868685ef) (w 0x201c3e483150ab2 0xac433c828d0e0e 0x189c4f786f113ea 0x1b208dc21f0766)))))) (q (q (q (q (q (w 0x36741b041eb83d6 0x26dc4fd836317fa 0xac431389ef0536 0x4744d1863713ea) (w 0x303c4f6858d00da 0x7dc5a8832c8607 0x1cdc5c68155074e 0x299c3e689db121a)) (q (w 0x19e46b28b6502f2 0x1c2c403880b0dd2 0xd844fd86d10dfa 0x355c5398727192e) (w 0x1634181865d0d86 0xac431389ef12ee 0x4744d1863713ea 0x303c4f6876300da))) (q (q (w 0x27b41998d148607 0x2fba181c303181e 0x17f452c8be50b66 0xf8404c823d1252) (w 0x35c2898074860b 0x12e405980b70066 0x19bc0438501192e 0xf8418285bf04c2)) (q (w 0x24a431e8dfb0132 0x165410086370c4e 0x65447d81a111b2 0x4744d181ab116a) (w 0x27b43b183030316 0xa6c4fd4033981e 0x189c4f781ff0236 0x4744d1806d0c6e)))) (q (q (q (w 0x30dc2c680331316 0x18e44ae40338c7e 0xf0420f40d78066 0x3d61e780f4823b) (w 0x2d342744201931a 0x1d5428684808537 0xa3443043038a66 0x19e41d981ff0222)) (q (w 0xc363698308860b 0x277218ac63f00d9 0x2e744c3431b8c72 0x263218ec6790836) (w 0x3440e4433d973e 0x292414c8d90867f 0x98a14cc6df156a 0x154418d42639c12))) (q (q (w 0x17542e787c28637 0x312412a8c5b06ab 0x2a8a1adc99f0dba 0x117c2888c490186) (w 0x60c04b8dde8187 0x131c42f4365830e 0x35c4fa436d996e 0xde61388cb281af)) (q (w 0x1bc4528862713dd 0x8243f1437f8622 0xcc41728979064a 0x8f404b82188703) (w 0xf942eb8849030e 0x27642be8222871b 0x140404a439385ca 0x13dc5e98012812b))))) (q (q (q (q (w 0x2c021d2c8ef0172 0x245c11e828f0ada 0x1404047816114aa 0x29dc2c7800f015e) (w 0x2c043878012815f 0x1c94168828f09ba 0x2cc0428087122e 0x163c53b83a5015e)) (q (w 0x1240288043015f 0x21475381408093 0x24da0a0c2410736 0xf940c382470132) (w 0x228446286590b96 0x1cc40c582e50622 0x2fa20b0c1a1032a 0x2e3411488f900aa))) (q (q (w 0x241444082b10fa6 0x24243ad86db0dee 0x89a120c92b0e92 0x9042de85c7012a) (w 0xa540b789070dc6 0x8646aa83e30526 0x195c47f806d03ee 0x164c047409585ca)) (q (w 0x62c2de85c7044e 0x23ac1ee808507c6 0x14f2120c8a3032a 0x9042c781670e4a) (w 0xcb41ee839b010a 0x23ac451818b012a 0x65417281610cae 0x2142c7808e812b)))) (q (q (q (w 0x195c47583dd07c6 0x12c057408f85ca 0x23c19687b1008a 0x195c45188eb012a) (w 0x6540c583f105ca 0x37c47b408f82c2 0x220c552820b088e 0x91c543891b0652)) (q (w 0xb940b0808f0662 0x267c502408f832a 0x5bc123838d012b 0x22dc47e83e51382) (w 0xb9404788db125a 0x6540d781ab0316 0xc7c553408f8342 0x482057ccb105ca))) (q (q (w 0x252090c2e70fc6 0xb9405783250666 0x236c47e810907ca 0xb9c0f28b0c812b) (w 0xe044bc83250412 0x2be1f282e50662 0x21d43cc858f0cb5 0x147c2e8800c82c3)) (q (w 0x7962e5875b00fe 0x482120c7110019 0x172c6cd82410d26 0x6a2090c0e50016) (w 0x54452541a981ca 0x28c14e8b9300f2 0x2c39f81a90fc6 0x1f8c0f689aa80f3))))))) (q (q (q (q (q (q (w 0x2c03c8ddb05ce 0x187409083f101ca 0x1e60c585cb03ca 0x14042528077006d) (w 0xde04580e51b9a 0xbfc01b82b51d65 0x34588808b02ce 0xb94199831f00f2)) (q (w 0x79430e80e5015e 0x172c08280ff02c2 0x6540d0808f012a 0xf940c581ab035e) (w 0x41407f8161154e 0x684047809505ca 0xde0d581af032a 0x363411385c71c15))) (q (q (w 0x3a0c06280c90b22 0x23ac0248ba311ee 0x287410482728093 0x163c024833114ee) (w 0x12647583f105ca 0x170c67f818914a9 0x1ae203bc08101ca 0x1a4c01780b31922)) (q (w 0x23ac1ee85c3013a 0x29c1688022805f 0x2ca40af874b009e 0x1fc33a802f0fc6) (w 0x1dc2c18b110b66 0x5044f18af307ba 0x42c47b80e50102 0x23ac02485c30206)))) (q (q (q (w 0x23c04a80371146 0x62c0d781950342 0x8b4715402f87e2 0xbc462810911b2) (w 0x6540d0808f012a 0x68426c402f835e 0x6bc0ca88fc806f 0x13e0d78dee8093)) (q (w 0x23ea017c13d005d 0x1de0ca83a30a92 0x38e203cca3517e1 0x414359408b808a) (w 0x29dc5a7830b0f12 0x1dc0a182e50b1e 0x25603c84ce811f 0x22da04ec1091236))) (q (q (w 0x27402440a3835e 0x6bc4cf409d811e 0x3022047c08f013a 0x21443886a313e6) (w 0xf6c07280df0fc6 0x1ffc194893317e2 0xb944968a0502de 0x23c017818b035e)) (q (w 0x2760d580a30092 0x1f8c0138d410649 0xc24185808117e2 0x24b465880e51096) (w 0x6ac051809d035e 0x9e0c582e50092 0x14042828bf317f1 0x2040118b3309ee))))) (q (q (q (q (w 0x1a5a040c09901ca 0x20467b87990c86 0x3fc08282090512 0xb941f083250132) (w 0x29e1728a1c813b 0x1914111807502f9 0x190c31386a302b6 0x1ef449f8ce90a0e)) (q (w 0x274053800b03a6 0x23aa04ec2e5020a 0x65448340a7832a 0xb9453b8308815f) (w 0x2e402185f28167 0x3a0448285070c86 0xa5c145863f00da 0xbc485818b074e))) (q (q (w 0x23e2062c62711fe 0x40c47d863d0a8e 0x69c2d940c991ee 0x3240118ba30a0a) (w 0x45419282890526 0x1f8c1cf81fd018a 0xb940ca80b306c6 0x9c04e80af014e)) (q (w 0x21d2011c08f0316 0x228c08280ff154e 0x8e17280230356 0x22fc0b7891b00f1) (w 0x8c04781ab1146 0x19e4430811080f3 0x23fc48288fb084a 0x2fc416688f91216)))) (q (q (q (w 0x2e404284df0a0a 0x82c036825d0162 0xfc43cc80450096 0xe9c313802f0316) (w 0x1f8c35180df01ca 0x246c19489331b82 0xbc172816f0ffe 0x65403c8023004e)) (q (w 0x241c49f8094804f 0x23c0118195004e 0x9e0d088e28047 0x22405b89f30bc9) (w 0xd640c085c9180a 0x445f88105001e 0xca2025c09707b6 0x12c245808d008a))) (q (q (w 0x25c082800705ca 0x14142a888d6808b 0x97c13480b68097 0x228404b804b008a) (w 0x2fc4027818b0342 0x11601180370022 0x238474083630159 0x7f40d088e711ba)) (q (w 0x1bec68a806d0eda 0x11401383290416 0x13c01783a717e2 0x4141728be70022) (w 0x2362022c023006e 0x114267404b8a92 0x1160118037020a 0xdc0d084a30095)))))) (q (q (q (q (q (w 0x238203cc023009e 0x20c01280bb0a0e 0x2fc40c783531d02 0xe4c1b1857d074e) (w 0x23241f882e513b2 0x862041c06d11ba 0x22617283291266 0x342c313808303f9)) (q (w 0x345431f86270112 0x9c0d088a111ce 0xdc027804500f2 0x8e017818b0046) (w 0x68402584a3009d 0x1160118333004e 0x1141728a7702ed 0x9846ff8d7c80f3))) (q (q (w 0x25ec5ed8d7f041a 0x4142ca839f14ee 0xb42d1408397e2 0x14f457989ab02c6) (w 0xb60418595073e 0x1e401687671245 0xccc198818b07e2 0x25aa016c0450046)) (q (w 0x152443a89290b8a 0x2c00887bd127e 0x8c199802d002a 0x112016c1ab008a) (w 0xe6c0ae40798746 0x2742041c36514b2 0x339c3f1815d0116 0x34dc0418d5f010e)))) (q (q (q (w 0x141c172832d1276 0x5ec69b81648107 0x21416386f909f2 0x141c1f08bf10fc6) (w 0x57467b80828113 0x21c6af40838112 0x1f8c0a780991666 0x4cc45d408b8a0e)) (q (w 0x357c49d809b19ee 0x23628385931a6e 0x23e09880df02c5 0x224045808d0106) (w 0x29dc0b14083917e 0x41449d80128113 0x10dc21d85268117 0x29dc0b380870116))) (q (q (w 0x23c0ae8089026a 0x21453b81668113 0x1b62044c08917e2 0x381c1ab80170876) (w 0x17242df80870026 0x53c04c8b330102 0xe6c3f18bf1057e 0x222040c50705ca)) (q (w 0x11401680810b1e 0x22e2040c02f0316 0x152445a4087827a 0xccc0c580830102) (w 0x1e40d580450046 0x20424c893e8103 0x1e6011833300f2 0x2fcc7018a5704c1))))) (q (q (q (q (w 0x1dd4022818b1b56 0xfc40168079005e 0xa02040c0230666 0x17ec2df826114ee) (w 0x1544459408397e6 0x1dd4022818b0106 0xbc03c83f1005a 0xccc0d58081117e)) (q (w 0x62c27240838046 0x44433c80868113 0x219c04185c90112 0x1b6c37086f710fe) (w 0x22fc45e88c31182 0xb403c87750102 0x1b4199802f07e2 0xb60d580230662))) (q (q (w 0x19e403cc13d13f9 0xd6c50340819406 0x15446fe86f713ba 0xd5404d8c728107) (w 0x1bf42ce85890e6e 0x267c394872d0212 0x21e50286e1073e 0xfcc3ce85af1045)) (q (w 0x3a3461c8837076e 0x21c50386db0cc2 0x204249861f093e 0x1140b4818b0cba) (w 0x27fc4de81ab0146 0x292415883f10ef2 0x219c43b8a6710f2 0x1b84501808310fe)))) (q (q (q (w 0xccc502802f1412 0xcc403681af005a 0x2ff403c40458046 0x20c43f8867008a) (w 0xcc40368a030562 0x28140178a090dc2 0x6bc0118333005a 0xccc18d8a04805f)) (q (w 0xbc0d78023005a 0xdc03b80ae805b 0x8c199802d0092 0xb62a688f88047) (w 0x39cc0618a4d13b9 0xbe2888a950a6a 0x116504851713d5 0x262a03bc54f0635))) (q (q (w 0x174c13040798a92 0x151c41440818b9a 0x274428b81d68107 0x15aa043c7990c6e) (w 0x20c42e40898eb6 0x20e21b8019010e 0x20a4041854d10e1 0x1b200cc4370032)) (q (w 0x1bcc1bf40838c8e 0x23628182b48117 0x5ca047c5c31291 0x17543d940958eae) (w 0x2760848bee8137 0x28a053c5c506a9 0x189c40c40a38356 0x2be3138320815b))))))))) (q (q (q (q (q (q (q (q (w 0x2982058c65314bd 0x146441f40b38dce 0x3163ad8a3c816f 0xea064c5171979) (w 0x193c200403b8dce 0x3960ca8d6681bf 0x2cd2088c7510715 0x1bc42c041218c9e)) (q (w 0x4ce3708a6a8263 0x12da0a0c1c11845 0x540c2414f8dce 0x56e0c8822482a3) (w 0x19fa0aec279033d 0xdcc278415f8d02 0x58e374898482c3 0x9120b2c1b3059d))) (q (q (w 0x1b842aa4167847a 0x5ce129897e82d3 0x108a0bbc6e904f9 0x25d4186417b83aa) (w 0x1b20bec6d31096 0xae403641818582 0x63e324806c830b 0x1b20c8c63b00d9)) (q (w 0x1904036419f8c56 0x6ce318806c8353 0x1b20e9c63500d9 0xcd403641d58682) (w 0x7b619d806c83cb 0x1b2035c06b00d9 0xcc403641e983d2 0x88e11b806c841b)))) (q (q (q (w 0x1b2104c20900d9 0x82c03641e783ce 0x1b611c806c8417 0x86210dc21f0435) (w 0x87c1a34219843e 0x89e10f864a844b 0xd2203ac21f00e9 0x87c1a24237843e)) (q (w 0x87e10f83428473 0x25f211ec30305a9 0x10f407642418c9e 0x18e40eb4245970e) (w 0x75e3cc863713a2 0x91e41d8b0705e9 0x1c6c2b886c516cd 0x76c306865d0e3e))) (q (q (w 0x912123ca49048e 0x20a200cc5110032 0x153c2a689d10c86 0x663cc801910e2) (w 0xe12122c6370f31 0x2b5c19584210412 0xc440f2810907a2 0x170c2358ce08413)) (q (w 0x2742129c5170a22 0x21743cc85490c6e 0x318415b40198032 0x1b60f3806c84bb) (w 0x48a0f3c4e30b55 0xdcc093425f807a 0x1bb418b4127945a 0x15d416242698766))))) (q (q (q (q (w 0x9862bf826084e7 0x12741e083390429 0x292433c8ca30836 0x1bdc43b8a6710f2) (w 0x14ea10ac6ff0dc2 0x3bc2d086c10abe 0xf0405981690e6e 0x299c56588810ff6)) (q (w 0x1b8436e86f710ee 0x36a473a40b38cf2 0x269a0b4c5111a8a 0x5b439c42798c0e) (w 0xbe40a386c502d6 0x5b62888a1282d7 0x263447e80b313f9 0x356404d8a090c52))) (q (q (w 0x72c5fb81d7082a 0x27740b6869b029a 0x153c2a489ed0aa2 0x5b668087c28167) (w 0x72e536856310e1 0x27b213ecea51ae1 0x15444ee85491982 0x34042c381368513)) (q (w 0x1f0a09bc41504fa 0x277420a81370512 0x24b42a4855113da 0x9f61b1830e826f) (w 0x214a144c1ff0261 0x18dc501428b8762 0xa4e31e8a04851f 0x174c29d4295826e)))) (q (q (q (w 0x159c4968aa30f86 0x1f0c2cc8990852f 0x189c0c4826d053b 0x174c14e42b58a22) (w 0x39c13b429d8a22 0xae60248c14856f 0x7fc2f880b91c6d 0xe9c204840700ea)) (q (w 0x1d64693874903aa 0x263437882b9134a 0x18dc2268a031462 0x3bc4ee89fd11fa) (w 0x3a5c05784d509ae 0x189c6708511152a 0x113474d42b9970e 0xadc5c382b90202))) (q (q (w 0x624496829d152a 0xa7615a85110c4e 0xae603382b119b1 0x23f402483b1062a) (w 0x113450181d70202 0xad44ee89fd0c6e 0x29042328a77170e 0xa745cb85990f86)) (q (w 0x144450286270312 0x40c63f8af8857f 0xb3664d8d268583 0x263415f82cf934a) (w 0x1f0c52084650582 0x2e5c53b8599170e 0x14443138189053a 0x29ca14eca05056a)))))) (q (q (q (q (q (w 0xa745a0859b1a52 0x4dc50282950a22 0x151c31e89dc852b 0x281414a89ed056b) (w 0x10fc3634137826e 0x20743e684751c5e 0x2bfc423406580ca 0x281c4d2875314f2)) (q (w 0x14441b1837d06e2 0xafe36e834a852b 0x8720d1c5110345 0x1da42404217842e) (w 0x1f0c62484410a42 0x87620a85111a02 0x87610e845f04a9 0x2774160c6391405))) (q (q (w 0x5b2168ca050aa2 0x5b620a844108f2 0x1b8c133c2670729 0xd3c62489fd140e) (w 0xb5636e8511052e 0xb54518802515c9 0x36c28885db131a 0x2814160869b052a)) (q (w 0x117c1de42958c7a 0x5b414a82e78396 0x18f416a8a04852b 0x1b8c36e826685ab) (w 0x18f4502845d13fa 0xb5429980c3140e 0x129c0a640c3925a 0x30c68087c3192a)))) (q (q (q (w 0x236c20a8295043a 0x7bc5a88d6a8187 0x338452085d70f86 0x189c0c485111a8a) (w 0x35ac178846883df 0x37a41fc4267890e 0x99c3e185d315fe 0x6247368c9b03de)) (q (w 0x281431387591a4e 0x269406189dd0aa2 0x30e2888137125a 0x13541fc8af51bd1) (w 0x99c3e181ef8ba6 0x189c0c48511125a 0x203c1b0828e852b 0x351407781230f52))) (q (q (w 0x68406d8371052a 0xa564ee806711b6 0x29144c683b10a81 0x48c43887a11ab2) (w 0x35ac06880eb0182 0x3bc2eb87c311fa 0x14446a28ce11482 0x340a16ac62713fa)) (q (w 0xbfe0ff80f3197e 0x263419982e51bc1 0x35ac47e80d105fe 0x1f0c00780070bae) (w 0x14444968469015e 0x277403382d513fa 0xb540f786270312 0x6844968067052a))))) (q (q (q (q (w 0x189c0c489dd11b6 0x27742a88a05062a 0x63c003c0c3026e 0x1af456f8196831f) (w 0x5342b883950d7e 0x30c1b880db000e 0x281436e813711b6 0x35945a8418f831e)) (q (w 0x211c14b8aa903df 0x4dc0c78a071892 0x63e00384150a22 0x874035816d0395) (w 0x63e0038137031e 0x5b610e816d05cd 0x281a012c02516a1 0x15c44238a030556))) (q (q (w 0x36c1b8814d0c72 0x1c20a818f02da 0x4dc46d80c30342 0x152415a8a04800f) (w 0x1e00380c393da 0x41c04f839102fd 0x24c420c81d70b9e 0xc2c18380e304ee)) (q (w 0x168472f409f9936 0x4a465382770f92 0xf0447e809f03b6 0x26340ff893d074e) (w 0x1bfc33c848301ea 0xc5428880071412 0x18f44ee854713da 0x27e64d892d0d36)))) (q (q (q (w 0x168429c844f0639 0x4a62888c21020e 0x21c409bc0eb15cd 0x24f41e088fd0252) (w 0xb9411d898d03fe 0x151c4f68315013e 0x1bfc33c863d13ba 0x326c37d80071412)) (q (w 0x27c53a86fa813f 0x27e14789a51936 0x1684053811d11f9 0x5b60808870823b) (w 0xb420bfcc5b0a76 0x375462c418f813e 0x220443b87fb14ce 0x32845fa421d8782))) (q (q (w 0x3cc10e86f70d6e 0x371472b421d8782 0x11644e4823b019e 0x316c0bf88710396) (w 0x14fa067ca6d125a 0x29c6248a070db6 0x87447e80cf0b42 0x27742a489ed0dd2)) (q (w 0x1c50486790aa2 0x63c34d8201019f 0x15444f689dd14da 0x24b404f8a050a92) (w 0x32e411e409f934a 0x14845bc8043114e 0x320c28880070396 0x1a6c2228c6908ba))))))) (q (q (q (q (q (q (w 0x15244f6817f8582 0x189c502855113ba 0x236a04fc09f13fa 0x220452387ef168e) (w 0x85437b811d11fa 0x1b8436e852b137a 0x29c4a0411d9406 0x4744fe8c690b42)) (q (w 0x23f40848e12823b 0x263431489fd042a 0x1c50489bd023a 0x1b742458a030a56) (w 0x4741328a06823b 0x18e404f8293023b 0x2cc22c8bf6831f 0x2cc1ca88da8167))) (q (q (w 0x1b8450186df0ae2 0x2ce0a680071412 0x9424041cb8526 0x5346c084450b36) (w 0x14446d48535099a 0x9662487c31546 0x18e40c781cb140e 0xa4a0c7c09f125a)) (q (w 0x63c0e5c9ed0a92 0x40461d88fc831f 0x113451881d7131a 0x12442cf82b70a4a) (w 0x30841fc8b71090e 0x1c504892d015e 0x27f42a389ed0a22 0x27742a88a050c4e)))) (q (q (q (w 0x31d2100c7151406 0x23f446d80a70892 0x27f416d8c3b14e2 0x12c4734421d8c4e) (w 0x11243aa88570212 0x28c211ec5110c4e 0x229c2cf8da901ce 0x14445c38d510aba)) (q (w 0x368c206815284cb 0x2aa427580ed116e 0x135c66288a708ea 0x2b42d38169089e) (w 0x113451885391b52 0x8f40538265087e 0x263419b831500ce 0x22643f7881d043a))) (q (q (w 0x8042d08b95113e 0x1c50487150dfe 0x27b431b8a030a22 0x281431389fd0a8e) (w 0x152a076c9dd0aa2 0x3bc6708319089e 0x301c47e8da90baa 0x7fc36582db0782)) (q (w 0x33740ea898d0966 0x3b45038a751a5a 0x280c33c86e90a22 0x27b44d2809f0c6e) (w 0x27f40038a090a8e 0x27742a88a050c4e 0x7dc20b409f831e 0x299c0558aeb0b42))))) (q (q (q (q (w 0x61a055c6791596 0x8a2076c53b09ae 0xa34239818f8f92 0xac41d981ff060a) (w 0x37846ac81d68403 0x3ac0188802843b 0x154431b8a048063 0x80418a423d93ba)) (q (w 0x280c0038a09013e 0x281431389fd047a 0x872100c9dd0aa2 0xccc0188a31015a) (w 0x8f4100898d05ca 0x15442a38a0513da 0x334a100c92d13ba 0x4240b780ab074e))) (q (q (w 0x2ae19980230dd2 0x802132c2b119a9 0x33c160428f8c7a 0x33e1478a050402) (w 0xa562888c9304a9 0x2634067817f13f9 0x28142a489ed052a 0x2c9a067c201051e)) (q (w 0x4645338b71152e 0xfdc6b4880701de 0x1c50483b30dda 0x5fe06782db013e) (w 0xa4c06780770165 0x20bc47e4077940e 0xa4e08488fc851f 0x18f4502811d0049)))) (q (q (q (w 0x33c49680770c72 0x1de11e80258396 0x2d40a981591551 0x29c14740b58172) (w 0x282446d826701b6 0x189c067809f000e 0x28142a389ed0a22 0x168401289dd0aa2)) (q (w 0x1774609882e8173 0x27c0038a0911fa 0x75a08ec5a1019e 0x54e6d98e1101ce) (w 0x48a0acc5111a61 0x202c26487a508e2 0x23f41dc8125100e 0xdc40bf898d0212))) (q (q (w 0x282446d804f01b6 0x1c2a389ed019e 0x27f403b8a03013e 0x27742a88a050c4e) (w 0x26320bfc0ef004a 0xdcc0108a9b0526 0x5640bf8153140e 0x27c06780071412)) (q (w 0x189c4fe854713da 0x944ee8551140a 0x26320bfc0771406 0x33c08580510fea) (w 0x27c2a389ed0a22 0x282403b8a030cf2 0x281431389fd000e 0x5fc01289dd0aa2)))))) (q (q (q (q (q (w 0x6e414f8b028397 0x1d541dc873d0a12 0x19e404f88fd0092 0x1c50480771406) (w 0x36a461085a113fa 0x72c6a284d70a22 0x2814313854713da 0xbc401289dd0aa2)) (q (w 0x301a0dcc0cf02fe 0x165c55481b91c26 0x72c2888da900ee 0x944ee854713da) (w 0x2fdc7098a0a8373 0xdcc36f80b9023a 0x35146d481b9140e 0x1dc0bf8c210396))) (q (q (w 0x27742a389ed0a22 0x9604f80cf004a 0x39a403bc0471a89 0x5b205cc6270a22) (w 0x29c22080b9020e 0x24b41fc8d511aca 0x2632053c511004a 0x88c2d381090e0e)) (q (w 0x281c3bb86ff0df6 0x1a6c012809f07e2 0x27f40038a090cf2 0xecc35840b98c4e) (w 0x4240278201131a 0x236c6678da901de 0x1a6c05c859b0b2e 0x27f43748511013e)))) (q (q (q (w 0x29c0038a090c4e 0xa6014822e814f 0x21c406086390159 0x2e65c380250052) (w 0x2e203bc04300ed 0x4040568d4508f2 0x1dc43880a71406 0x2d5a053c0250052)) (q (w 0x2e1c6a882770182 0x11e46a240b98a22 0x54c50340ad815a 0x1ba43588e9311b6) (w 0x23f41dc862713fa 0x27c02480ef1412 0x2e40568103131a 0x21c44968007014e))) (q (q (w 0x126012802900ee 0x1dc02482550401 0x4646b44049804a 0x29e16d83b318d6) (w 0xdc450380fb11b5 0x176a056c09f06e6 0x111405680a7023e 0x1b8428882550dba)) (q (w 0x1c5048049140a 0x36a42cb40a7813e 0x2cc0148a071462 0x14440128639029a) (w 0x2814053898d052a 0x15444ee40298092 0xa60248a050052 0x7fc45b80a30c59))))) (q (q (q (q (w 0x15444ee806b00d2 0x27f46ac898d0766 0xa4021888d008e 0x28242888049140a) (w 0x9402a809f000e 0xc9c1488218804b 0xa6176810311ea 0x30a023caaf031d)) (q (w 0x7ac56c4049804a 0x1ae1b58e1e80d3 0x17e02f81df15e1 0xc92051c1ff0e01) (w 0xcbc172886902f6 0x17044dd40a787a6 0x3a41698988815b 0x170c58c842c8167))) (q (q (w 0x7c42258c248173 0x1cc03640c18ce6 0x24bc0be85d880db 0x2c6426a89c91d42) (w 0x170c2888ce10172 0x30e204874880e7 0x33843a484d50171 0x982067c5c30a22)) (q (w 0x3ee4e485231ad6 0x17f208cc4f50cc5 0x75a08ec57f0b7a 0x3600b8013001a) (w 0x4e00580110031 0x6408587b11645 0x1b4c00980c50182 0x170c5d980b70da2)))) (q (q (q (w 0x20cc1e9807f001a 0xaf434686688027 0x29c4bc83831262 0x3200bc3d3065e) (w 0x2f5400640198cd6 0x29e0de8b31047e 0x665ea82490031 0x2de11f85c90019)) (q (w 0x17fc2fd857f0119 0x171c2de800c8183 0xc2a062cbc30182 0x42c32a416d83d2) (w 0x18820bdc20d0416 0x5f62eb83e50212 0x1b446338d070a69 0x21a0bfc7470e92))) (q (q (w 0x21e00a800b0022 0x63e1ec85d702fd 0x1a92043c087138d 0x6e62b985770e2e) (w 0x1ac17c864d078d 0x1b8c373898e8397 0x9bc254850883d3 0x21604280bb09a2)) (q (w 0x207a05dc0051635 0x130427741f18cde 0x1c3c5d4800c8433 0x19ec00642238da2) (w 0x15444c4422f8e22 0x23404785fe847b 0x8fe3a8876f178a 0x32072c2b101c9)))))))) (q (q (q (q (q (w 0x1d6c03f87470e1e 0xdac62f42618b86 0x1fec1b981f884df 0x7e61d783a90fde) (w 0x5a110c3730441 0x343ae84ff0026 0x4e41983d300fe 0x75a00bc10103ad)) (q (w 0x2e00a800b0022 0x28c4172820d02d9 0x2c3af80728023 0x4042268798802b) (w 0x5b60df8b6080e7 0x2ea0dfc2350f31 0x37406a811f040a 0x1fbc1b98bc90262))) (q (q (w 0x27844f489891022 0x154444089e513be 0x113c29b80ef0dee 0x11a426a892b0dba) (w 0x3342888535152a 0x102403640bb83d2 0x2410b8b290816 0x5fc3a1867b0ce2)) (q (w 0x12bc3af8253125e 0x2a5423484d50176 0x153c00385110a6a 0x78475440bb8016) (w 0x1a6409687bf11ae 0x247444082ad0fde 0xdcc0ca86f71116 0x277c4f488f90dc6)))) (q (q (q (w 0x6c257855113ca 0x28c4084833904a6 0x24ac05d831118de 0x14ac36e854f000e) (w 0x2a5423484d50a6e 0x9200dc5110a6a 0x1cc4e140258a9e 0x27a40d086db123a)) (q (w 0x12bc2a88c1f11ae 0x7b400a40738746 0x7a4012892b00e6 0x6c4e480110a4a) (w 0x2a5429b846909aa 0x4600585110a6a 0x4400dc5170049 0x2ea407d4011833e))) (q (q (w 0x2c2888b1919c2 0x1e2a7800680e7 0x882008c1910021 0x2c19140bb83f2) (w 0x268466488d681f7 0x27843f780bb14e2 0xa244ef411f85b6 0x27242918b1d1752)) (q (w 0x1b6c37b8881023e 0x15444c486e713d2 0x144458c85170022 0x33842278b9901de) (w 0x46005800701f6 0x359208fc9c915cd 0x14445d4812d963a 0x324412341318a2e))))) (q (q (q (q (w 0x21e41d387ef089a 0x1b8c37b891d1102 0x4c405c89df09aa 0x75c6708373032a) (w 0x144458c8b990206 0x1b6c00884a311f2 0x145c07d855113d2 0x2f440964131800e)) (q (w 0x145c3af83d304a6 0x2c645cc810303ae 0x4c408f412d8a22 0x75c2a8812d1342) (w 0x2c6467080110206 0x144400385171732 0x170c01240078016 0x6e40e44007800e))) (q (q (w 0x4603584e71112 0xce208fc37311a1 0x4b63298651196e 0x2794606829b0d51) (w 0x6e616e8bfe8263 0x1d343848df30101 0xf407e41e995c6 0x7a600581e8807b)) (q (w 0x21ca0fcc04d19e9 0xc540fc4205829a 0x3cc35a8d5a842f 0x36c1b882db0516) (w 0x1ab435b8c6a8443 0x5340ac423586e2 0x2aa46b28b5105e2 0x2f32123c6270a22)))) (w 0x1c467a428981e6 0x189c0c4815680e3 0x35441fc8157985a 0x28f8016)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1823994134176776196),(3,17114521721),(5,163),(6,14631420108),(8,2256101351694005077789366972894003633042629742268952944660),(9,631422266302691423639804846263),(10,631418941572174998429398138932),(11,968361341193601156),(12,1153054010859249824),(13,14430052473),(15,1315075283132653581),(16,38388006967746290789048373),(17,100609676443681),(18,15034146937),(19,1116978477548445729),(20,69521167556555819269013545),(21,74958013056127568376668189),(22,109961766772766),(23,76472749413357012466270280),(24,1121514516997251124),(25,139104932773974),(26,1144035266060599393),(27,86871888109601),(29,11437526295343385714695),(30,59488591613429783203977222564698316818),(31,262464748901864310168371920935),(32,129659876868988179732037639),(34,1144032511308595272),(35,314470925933343347038734303240),(36,1835104),(37,117658214146076),(38,16644644984),(39,123155771826209),(41,936859236566360199),(45,1787969188669833225),(47,2213848006016427524101),(50,4694824118081669508205403457459639240043601937),(52,828762946682650664),(53,11363757363134139375636),(54,4056937535863910488900512301219880),(55,11602063203521004759501972476541663822177571676180),(56,138555109081185),(57,77077876478043214352932916),(58,900795251014271017),(59,14429528199),(60,117659958976566),(63,1148550411231813822),(64,1148549861341847756),(65,16174882856),(66,326708294684930341953505692676495208751240),(67,9408852905718483189919),(68,9408924968811891450064),(69,14362271799),(70,123709689569481),(71,1148541615004549206),(73,389300641935207681905832873525591345864708),(74,1148554810285105371),(77,118211392823431),(78,824246153117728854),(79,15033172032),(80,309519165370242854677112946708),(81,38387564200831634094071849),(82,113260906021007),(83,9445818456958974828703),(84,631424381738331741262315782264),(85,41376582540004405519032963642356564016),(86,9445818456959310553295),(87,1121518367436030152),(88,1711473419906539573),(89,1139534414206214216),(90,64987437442540837125865608),(91,9445746398264686805151),(92,77077507516134644034158792),(93,8782592879058586439311844178305065),(94,1121513967912951894),(95,762646327728140965562447994921),(96,1153045214564786336),(97,77380661366792629110907041),(98,1153061707440529568),(99,420610109402299834031972350346080102457382),(100,9445854485756463734944),(101,76472897032376939128995893),(102,1491011),(103,77380661330765482835902654),(107,139102583128150),(111,4132561606655657492524),(113,10000425012),(114,11806425149669825126431),(116,139103321989175),(117,10000310324),(118,569519521387264314457717989526),(120,4686035998005518549021),(122,72543482146124789858730036),(125,140204712927447),(136,9408979012003527122996),(138,1121500773101920308),(140,77380661380305078199910573),(141,5050914267210340127817505995825190),(142,9445881507354026573984),(143,864776898751209525),(144,33853944744784538091667500),(146,1441221704109490207),(147,42208100647457215668807150002067906580),(148,4361111770523534340076616561385513),(150,1720444883825246273),(151,1270082716897075218),(152,911196411842562968386049474601),(153,4686036011203349094429),(155,14429495348),(156,4686035998006323879967),(157,11363716802699946532884),(158,15503646772),(159,1333105625097642020),(160,77380661375801479444799633),(162,34896808379662800849669149034555489482536300724228),(165,136352931708980),(166,14765711561),(167,37783396254276416444817437),(168,631416521322206814367086944308),(169,139102650605702),(171,75263860487251424854392929),(172,1035946125218201734),(173,4686017966014822866973),(174,14094924830806597050415),(175,314474553079813667132507963450),(176,15385147566805177770004),(177,115465624213973144219402310),(178,5172559195142712139902418035023924),(179,5172638442649035714316601402818702),(180,69521167628617264081068182),(181,285874473309124637477335163233158465984683044296122388),(182,39881383643390443759082513017571754120),(183,1121500773102043188),(184,940927521831035346569444827156),(185,2211045117290069552543044051877937),(186,93091568025197764837515309),(187,1052357243690982082456530075695),(188,9445872500154704707637),(189,968374534258720808),(190,9445881515600095142047),(191,77380661330763833568460990),(192,106114751766568),(194,106114751782952),(196,1148544363515273416),(199,77380661330759984271073439),(200,1974312),(201,10330316304961767612424),(203,93091752515155400356765716),(204,1139537164662710374),(206,4259929638372505564529364250155246634733518892),(207,1892392),(209,9445881522748598730967),(210,11806208975237504278545),(211,1121520016971981000),(212,1646632),(214,100066162565253),(216,7121267462454033694772),(217,16175128616),(220,35061247124809444355211284),(223,8855428065506643558534),(228,32704533607949322257717609316852706240407930216468),(229,2194764098992872730424063778775275530777156015270861717524),(230,139103322169492),(231,314474553374970580062079631426),(232,1148550411231920335),(233,15503794216),(234,136902151184424),(235,9798992004),(236,1441214007528095761),(240,1315075283132653572),(241,89471283784231328468238340),(242,106115288719400),(243,106389641527147772424486943),(244,77078356174462170296934557),(245,11073388584),(246,106115287646248),(247,8117513234125992140853),(248,1148557008301686989),(249,1139534413735321653),(250,1139534415145738326),(252,16643981409),(254,138555177050236),(256,123158724870196),(258,1080984871277297761),(259,262460819745340580137078677510),(260,532372554315810976548017905704),(261,100616522227752),(262,101717106917416),(263,42540468506036443022952400717771669557),(264,631419243840446822990715346996),(265,14362935417),(266,21104030033902548466409865462323626015),(267,8053858344),(268,61151302975540050532602803672572100624),(269,1035927981061619753),(270,64986552030362042471956612),(271,864792845494951977),(272,2398324456700952961053),(273,9408970008107035582668),(274,1116998273120780329),(275,1117024664419893289),(278,1148554809278128180),(279,77380661308245835633057952),(280,279808000370424893023302664236),(281,117658347823127),(282,314470017836850448827634917396),(283,1116998273119723561),(284,1116994424627699753),(285,12013690932),(286,109963377582134),(287,9408979012006144376918),(288,4259615217133407037070513422980605916079407148),(289,1711436585125765173),(290,136898996650116),(291,1121517267923992629),(292,1153045214363574432),(293,14905541226988472623148),(294,102266259734690),(295,633902378470248612377576964258),(297,77077507516134642892816518),(298,118210989965364),(299,111225861386503992262369317),(300,13577312605485356417069),(301,1207024624592855044),(302,519972560624373217060127809748227319988240),(303,7261795920196409974008161302020103),(304,9408924968811555815614),(305,8302016733350611320934),(306,279805581116707001826910928918),(307,69520983183700023686955061),(308,11437553318590417354774),(310,140202162643094),(311,14020088509750529450037),(312,4686031507602916499503),(313,2535581007851997329148947311476765),(315,999917325649092740),(316,1013428126544085056),(317,13208400238161615642671),(318,828752501322260532),(319,7261830582517509964676751480389638),(320,123708817088660),(321,139103322169494),(322,140204713058509),(323,16107044936),(324,35665710025607360463241247),(325,287221736372633977464543240212),(326,15237582624166085378086),(327,9187469458836301004897),(332,126038264890353077132386357),(333,1080973871396167761),(334,631417127814443117372970565728),(336,11806488200064071442464),(337,13577312601638340780073),(338,314470018906806646047871598609),(340,8301904128510815764552),(341,2535581002713029497046704324870164),(348,279805581411868421654376161312),(349,932355636938809479),(351,37783396506498337012621332),(353,37783396506483493739683869),(354,309519165997544756919495245870),(356,77078208559968937301237943),(357,11363685274753373151252),(358,140204444229684),(359,9408960997050831863860),(361,139103321989303),(363,11363739320697814949917),(369,16644751560),(370,12282388532),(372,4868335444996472794894335831359633),(375,8523395679382683246727),(378,1387141674136010772),(379,11843345687452890603540),(382,38387564232372776082063408),(384,103916265185332),(387,846777896962129972),(389,828760198978109492),(390,1130506872912248884),(391,846777896022474804),(393,1396149973036613654),(394,2039848),(407,106115288719412),(409,136901614297140),(412,7181353014),(414,9187347844602723565622),(415,32704533652867093293764209770469827150526495948841),(424,126035017979635242799349786),(430,1148524020133707828),(431,14093884498194371043399),(432,11806425149670160670752),(435,11806488233050628382752),(438,519972560624358358756936039308879915761708),(444,7748194942846118547145597597253679),(451,945894393560890519292375187494),(452,109964048392256),(455,77378373727300121617637428),(458,37783396506511533299638301),(459,864796144030818462),(460,1139547608144421021),(462,77380661366792628775059508),(464,4686017994053174820895),(465,123709487816756),(474,11807303351597028188189),(482,262462633466165444101101944862),(484,869299743725289634),(485,117661166936136),(486,1148524020670759074),(490,3416349),(491,9150598493086475280504),(494,1148522920622260386),(495,8523395679379461947524),(500,14161658060),(502,1013428127618293917),(506,11806479192865823432752),(508,122060556394658),(511,2576175535806817837663254319800352),(513,314468810017930061362114166815),(520,100615985537171),(525,14093884498193834369118),(531,1153061709319733421),(533,14020088505352482988085),(535,11437661434118532382758),(536,1612358493171146819),(537,824256599484973119),(552,108203214796074095909396553),(555,12027664488512367419398),(560,11437445230550093045801),(561,1153061707843297487),(577,101167016222772),(582,1333127614860410897),(583,932334193106534532),(586,123709756727431),(587,4686035974915774210077),(590,113945870734200160901775437),(593,123709488029855),(600,923345687764066357),(601,17181941979),(606,314467902216666120478404116488),(607,1657386791655301168),(610,123708548292741),(619,126457260597391),(621,1416267481396878665428754937948248756262780957),(624,9445881516150522241184),(651,15101255881),(653,314474553079777614144353992736),(672,11437445230550092947487),(674,14093884498193834369086),(684,11806488200064608370720),(685,1013428127752511638),(688,89469365989463427767410726),(689,13154541620),(690,38387896287281848330412070),(695,9224385467181551575197),(715,139104328851662),(723,1035946125889290377),(727,2576128491667288936085707345477676),(730,4686035992508765700127),(749,544968543952085012),(755,314474553374925513824739254294),(757,14765236357),(762,139104395993276),(770,9297717512285737893918),(773,15101288649),(776,911158024868833601791323349031),(781,792358399828260159625506553904),(818,4575283464424686731308),(821,1153054010859167904),(822,963856087936049173),(824,9445746393866841890961),(829,9445881507353758130336),(836,9445881521099398504670),(840,9408965504507206557855),(848,15385147558008749203476),(854,38387896273750158593155101),(856,292173496603562474858977927190),(870,14765236371),(882,126458199482487),(899,38387896273771049649627177),(902,9187442425142835134550),(913,140202430685341),(922,869283245211238428),(925,1720444884026638398),(926,38387453479834795660148768),(928,11806208975238779297813),(946,14020088509751603200051),(951,140204712927451),(957,1751936540138848260),(958,1396185707164516383),(959,1787965337157812228),(960,9335065929421161644085),(962,3318039),(965,3514653),(966,1445717610041311280),(968,1751958533056086060),(969,3318029),(971,103365100068916),(973,1769972931565568044),(974,14020088509750731038780),(975,1139532216121892960),(978,3449113),(980,3514649),(981,3547417),(982,84627131806909561951125512),(983,3318043),(986,1153045214564720797),(987,3547421),(988,3383583),(989,945899833727092297571810943031),(992,3252517),(995,13208400242012120834086),(998,3449129),(999,3481897),(1001,3547433),(1002,500916249433740749381948322464486266339369),(1003,4685968444011242233887),(1004,1783483730447679532),(1006,1819512527466643500),(1008,3252551),(1011,900806792731754519),(1012,7121271975399778410631),(1015,3547445),(1016,14430052373),(1021,3547447),(1022,3318087),(1024,109963377303606),(1032,3547457),(1033,3318097),(1035,1117016417478754424),(1037,139103322128580),(1039,1148557009039925468),(1041,2150173131189928875084353894891550),(1042,14610298737421724516418),(1044,900800198816596040),(1045,7932964730244871258176),(1047,314471832295536066892524675092),(1052,1139543211977195725),(1053,15385147558008749203492),(1056,72543814318143400102731976),(1058,3514721),(1063,3449191),(1064,3481959),(1066,11363487112520941248532),(1068,11843381719552337100862),(1069,1391629878520086536),(1074,1337631219118637104),(1075,3481969),(1076,1148524020133584948),(1078,11806479219254303629329),(1079,1148554809277931677),(1086,139103322128532),(1092,13577366650331427348521),(1093,36574359997397222918848544),(1095,15790975927630359339028),(1098,139103322169540),(1102,1441187619047702557),(1105,86871082803233),(1107,9371954918371362455710),(1109,14765596693),(1110,105563720646689),(1111,140204713017569),(1112,419247152002633912475140212972383449022470),(1123,1148541613997547677),(1129,38387564200849226951163935),(1152,9187491980684071280797),(1153,14610298723676822274079),(1158,1153045214430617760),(1160,36574359767707044047749149),(1161,136354475868280),(1162,38387859407283608938086431),(1164,37783212016539602115731488),(1166,36574359997397223053164576),(1168,15237582629114559127646),(1170,7261909810680282505964770405498952),(1180,68010157743385838343037070),(1182,38387896273771049448300582),(1187,108203214782563297027416143),(1191,139102315061300),(1192,139104932601908),(1197,968361341596360756),(1204,1013428127752880263),(1206,127008022913159),(1207,138551887888505),(1208,138552827412601),(1211,139104932864148),(1224,120960910508238),(1231,123159664599136),(1243,139104932864188),(1247,1085491218744877213),(1249,7379517371482253041727),(1252,896305396288897076),(1253,1612420616517640259),(1256,1116972980930379896),(1258,8117513257766230212660),(1287,131951932645510),(1291,4686036004053637832735),(1292,1035932929870848134),(1296,495223772970062885818844241973),(1298,81922609283100),(1300,4564037395173951208485222875570217),(1304,1080982120351064196),(1305,11806208974138932191261),(1309,4259615217133325877717608864581077478777798686),(1313,122060220391571),(1314,3383607),(1315,8855437072708851196061),(1316,3416445),(1318,139103322169477),(1326,16846127252),(1329,123709487816852),(1331,3383679),(1336,1387177408264028189),(1339,10537312308),(1341,9150310206077084893214),(1342,3121473),(1343,1148557008301686972),(1348,105561169854504),(1349,1022632168554671294810721402902),(1352,126458199482470),(1354,122060220809351),(1356,117661166739542),(1357,38388006967746290789089311),(1358,2629943),(1360,2150190453584585897409895756611588),(1364,14765711508),(1365,76473265944736015861325876),(1369,1148550411634614491),(1370,3416373),(1373,109964048474176),(1374,13208765033581937877033),(1375,3449209),(1378,4686022490505305563183),(1381,3383655),(1386,140204712927420),(1391,11400650854583918886972),(1392,309521886338902304169849552916),(1395,14429618309),(1396,554644894855693584471312310320),(1398,38385793119740276106379296),(1399,314474553190408538990575878175),(1403,11843372709052802367539),(1418,62871706505693199774892168),(1419,11437553318590417379366),(1420,1148541614467727495),(1422,1013431426019295304),(1424,14020097521899197399100),(1427,287221736446443471758726266900),(1428,1148555905367113890),(1429,309521886338974364513270726688),(1430,37783433354935644281241632),(1431,2150098845719558045365482201071620),(1436,7932987261437885997188),(1437,139100570230836),(1438,7084410015748688412725),(1440,138555176222816),(1443,11363757365882650009629),(1444,314474552304843223513463783446),(1448,702644564997996597),(1449,14056927926662725967904),(1450,105563586043937),(1453,93696104915636158239940630),(1455,8117414157133750182035),(1458,14765670601),(1460,14765154356),(1464,14899929238),(1466,14020088513050473570349),(1467,136904298733620),(1468,1040449725516734599),(1472,123709487833238),(1473,1144038015242321948),(1474,123158724870231),(1475,14430011540),(1476,1441220604597764125),(1478,1333105625097642022),(1479,127007955943496),(1482,14093884496544566927454),(1483,120960373202996),(1484,140202833797270),(1487,136904298733752),(1491,38385793119740276307787798),(1492,1040455223410835663),(1493,123709756727494),(1495,309512817329044202414858731528),(1496,74961592138865116760277112),(1498,1144050653183565944),(1499,109960826789897),(1500,122609976516767),(1505,1153045213423935648),(1507,1013432526134952133),(1508,11363757335096324431892),(1509,11363464594522804396052),(1511,5760439563852157033776580529463316),(1515,117661167517760),(1520,1013398437381013534),(1521,11363739317949035880468),(1528,860288145685758111),(1529,1080987620459790493),(1530,1396180210076278806),(1534,13577375657532561612848),(1536,77380661420845722727334087),(1539,1139542661751562446),(1542,8855337954475728314409),(1547,14093884498194169970750),(1548,9297978754048064987190),(1550,9298194926832661831741),(1551,9298059818841827450941),(1552,14899929223),(1557,138555176845436),(1559,1040455223410417811),(1560,131954818023511),(1561,15100780691),(1564,14093884498194371297374),(1565,38388006967746290117943327),(1575,139651399532631),(1576,139652406165625),(1577,9150553421901131186296),(1582,968389382095757447),(1584,14093884496544902029359),(1586,93696104915653750560301097),(1589,314471831225602389870454767636),(1590,89464680079549716725309476),(1591,122060220588179),(1597,981902380337037398),(1605,9298167939327006572692),(1607,19647332181198188725927944),(1609,968389382095954055),(1613,136902151184436),(1617,4686036011203685048382),(1618,314472437607126708736328433696),(1619,10920936402533539455012),(1620,2150190453584401461496005454520324),(1621,4686035998005652668447),(1622,314474553190408538990576066592),(1627,14093884496544365289527),(1635,1896033036785582088),(1637,269902968640626434001976442908),(1638,262472305979617089645590052891),(1646,139104932602039),(1648,14899929286),(1654,549710364806472495737670254724),(1657,136352864600161),(1658,16644636769),(1661,11437445232199360462895),(1665,1396151622304055327),(1674,139104932864184),(1675,140204444491960),(1678,115461677007078480159907902),(1683,140204444229816),(1687,13577312604388260708369),(1692,968384431474663519),(1694,11474167580812160262173),(1698,14430027926),(1699,14765596820),(1701,9150598490336890331256),(1704,14765711556),(1708,118210789040263),(1709,292173496529775496914805170198),(1714,14765670533),(1719,8302025738900263403679),(1721,120960373203077),(1723,123708548292756),(1728,14430052500),(1733,11806488200064943972400),(1735,68010194853064910488985750),(1736,11363757332347545362452),(1741,9445881514501254660255),(1745,140754200043703),(1748,118211594543254),(1751,14093884498192558989367),(1756,900799095143669793),(1767,15348222528170928521238),(1769,11437553318590417379350),(1771,9445881507353287975057),(1777,126456051982423),(1778,6247705149968904236928393518678020),(1780,1135030266232430748),(1782,38386863053417298511839264),(1790,206716575621238),(1801,120410952949910),(1808,8302016733350611976264),(1814,16644636759),(1816,14631420101),(1817,828762940978290711),(1822,16980336836),(1834,9445881507353288368288),(1841,14093884491596093415511),(1844,69521167673658756234920070),(1846,140204444229815),(1848,1153060607929049303),(1853,136904298733751),(1855,37783470270965980770877486),(1856,314474553079777614144354091049),(1867,1035942826683719814),(1870,96718677764131257546350633),(1878,123709756727446),(1881,1013431975908999325),(1883,1387137825576951828),(1884,4686035980413466746909),(1891,314474553079777614144219832368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee414781390059 0x4e60058d5107f2 0xa2616d86f10511 0x912147c299112d) (w 0x233c47880e118ba 0xbac19340e18a22 0x9160058bf1049a 0x15c409c871500e1)) (q (w 0x202038c571029a 0x15344ef40818c6e 0x5340fc86270273 0x5344f4424d8ae2) (w 0x7a401a42918a9a 0x234c5dc802c806b 0x324c070402d8562 0xac405188d3005a))) (q (q (w 0x359450782050a22 0x14441fc8d511552 0x15c414880350286 0x15c4123402d8016) (w 0x1c410b802d006b 0x2c5a016c24d03f2 0x18dc016407183fe 0x6644fe402d83f2)) (q (w 0x301c2698d5881c3 0x66637d84b3043e 0x2ee4158867915d1 0x28242d087631406) (w 0x283c0f481990ec6 0xfc41fc8d511552 0xc54005862701c2 0x38601685710c6e)))) (q (q (q (w 0xdcc4178bb911f9 0x28220ccc5a10dbe 0x6660cc814d053a 0x6640f4c5c1178d) (w 0x2aa40688d5107f2 0x15c40708b410016 0x3c01440e1805a 0x21540e4400f8c4e)) (q (w 0x66642c83f68053 0x81627b85010019 0x3a0476383b911e1 0x38401a42178562) (w 0x3860f48d50806b 0x620f4c00b07f2 0x7342fa876702aa 0x13fc1118688849b))) (q (q (w 0x744044875b0172 0xa4622489688447 0x1b346a8829383ae 0x14442b882958bd6) (w 0xa5e01a802d140a 0xee441786b51949 0x170c2e28a2f120e 0x36c01383710b42)) (q (w 0x128c4cb429d91c6 0x238c0168a051d72 0x32156c035052e 0x1d9c41c8e71015a) (w 0x202c0778cc6815b 0xab448381250a6e 0xa7406d802706e2 0x238c288802d140a))))) (q (q (q (q (w 0x28ba15ac035052e 0x279c03382b50446 0x2b451685110a2e 0xb45028297053a) (w 0x88e0c88571006a 0x8844cb8c6f0f01 0x7bc29142b7920e 0x28bc2888b9903df)) (q (w 0x284433c8234857b 0x1e042518c2f132e 0xadc47180db004e 0xa5c14e88e3004e) (w 0x88c513802d140a 0xb7c02d4235806a 0xee44f38825164e 0x241c0e385050b6e))) (q (q (w 0xab42fd85f7024e 0x1b7c2ba857b056a 0xfc411a8a2d0eea 0x9c1b889cf1436) (w 0xa5c14e88e301b6 0x1cc42b8802d140a 0x15c415e80350446 0xd414b802d140a)) (q (w 0x345598188805b 0x2240e8850309fe 0x7fc37480c6806b 0x15c40a68aba80b7) (w 0x35441238399134a 0x2682044c02d0ae2 0x219c544814d0022 0x226444d87ef109e)))) (q (q (q (w 0x16840688b95113e 0x1b7c37f83f91552 0x26744d889ad134e 0xb42b889a51352) (w 0x2622008c00b0c4e 0x1534063c9e91442 0x49e2b8814d1772 0x2c2b883f91aa2)) (q (w 0x153414341d19b46 0x153460682fc8447 0x88c09c829b0cf2 0x10142078609010a) (w 0x5a41d383c9081a 0x189c19b8c931462 0x35441fc85a11aca 0x15c45548a0f00ee))) (q (q (w 0xfe4093800b0a22 0x7442b882471aa2 0x18dc04480110016 0x4618a802d013e) (w 0x55a03bc37b1795 0x2c6a883f9029a 0x27c0088571010b 0x7e45024011805a)) (q (w 0x822008c011005b 0xb4c4cb4089836a 0x2a54507409f81d2 0x4e62888523024f) (w 0x5362888d731761 0x1d7c043817d0471 0x55e0e18018810f 0x420bec00b07f1)))))) (q (q (q (q (q (w 0x912008c57103d2 0x2240848181030a 0x2b7c6c8408983ca 0x161c00641818dbe) (w 0x1b7c65641858b32 0x2f3c5ca41b586e6 0x241c508818d0a8a 0x1edc53384a3033e)) (q (w 0x6044488887132e 0x4451786ff0e3a 0xdf406d8a270dbe 0x746016809f145a) (w 0x102450c800900d9 0x94c20583d3079a 0x118c33d8671019e 0x2e6458c81ef102e))) (q (q (w 0x144447181d10ebe 0x1802004c00b005a 0x19c412488171a96 0x216c6c8406d838a) (w 0x4e20e8c37d01b6 0xb409cc58f01c2 0x48a004c9af0012 0xbe40c686bf02d6)) (q (w 0x224425187ef120e 0x265c3d4878b112e 0x60444786a10e3a 0x1b7c016801106fa) (w 0x4e4471416b8dfe 0x27c516816b0273 0x36c09c416b805a 0xb44f3806702d6)))) (q (q (q (w 0x36c1be8bae8273 0x241c07788e3031a 0x1d7c0438b990f6a 0x4409c8a2f0b86) (w 0x279c033809f145a 0x145c4d78009005a 0x2c5944009805a 0x4e600583dc810f)) (q (w 0xf7a0b5c00b091d 0x2c4e441e98016 0x8260058cec83f3 0x2752088c00b0221) (w 0x2c59c42238016 0x8e60058276846b 0x592122c00b071d 0x2c0d841658016))) (q (q (w 0x926005824e8363 0x3d2017c00b005d 0x2c10e40f58016 0x64e03181928017) (w 0x2210ec0f303a1 0xf5c070424f8322 0x70c10e88e284a7 0x29c00c89070316)) (q (w 0x243b9809f145a 0x19c4cb802d135e 0x16dc0494277849e 0x1f406f81210786) (w 0x1ac390812b00f6 0x1ee40a3814900ee 0x1e841ea8ab51492 0x36c36f81230f46))))) (q (q (q (q (w 0x2dc203bc6ff06fa 0x4403b80ef04a6 0x27c51689cf1436 0x241c12780670d36) (w 0x1b445f818b014e 0x1dcc00c81c311c6 0x1de01689af0012 0x1dc51786250025)) (q (w 0x9dc01689af0012 0x26016851713ce 0x7345268b510505 0x1eb40974013805a) (w 0xac12d800300c2 0x1ebc3e0801f15c2 0xd343ee87d90f26 0x21b45c483f7054e))) (q (q (w 0x1e2c40481470292 0x223c35089190f52 0x440098a2d0dbe 0x9c51389e71436) (w 0x24471837101b6 0x73407081268027 0x7e01685950a22 0x2ed40c0402b8026)) (q (w 0x34450789971632 0x440708523029a 0x163c288800906e6 0xac5168061805a) (w 0x128c48340138026 0x4475c8aef132e 0x238c1b88027005a 0x4a015c6df0012)))) (q (q (q (w 0x45c0da40138322 0x128c4cb8bc91ba6 0x1fec3f78125120e 0x28bc59088911022) (w 0xb4008858f006a 0x265a03bc00906e6 0x2ec45088a270146 0x2d4414e81e9015a)) (q (w 0x734526858d145e 0xb4288800901f6 0x71c163811880f7 0x9844cb83e50272) (w 0x3bc2c5881703a2 0x1d6c5cc80350032 0xaac0158a27145e 0x36c1b8807b145a))) (q (q (w 0xb400888e3004e 0x4c033800907e2 0x93400f800993ce 0x22009c009005a) (w 0x1dc0098a2d00c2 0x240098a2d0dbe 0x2642004c02d0a2e 0x14446d48e130b2e)) (q (w 0x17a42d282c48027 0x13b469781e70546 0x3a7200fc19b0566 0xdcc1dc8b2114fa) (w 0xf440848168804f 0x37a445380ae8057 0x41c009402d848e 0x39c573403582a6))))))) (q (q (q (q (q (q (w 0x1de04d816a80c3 0x1ee0c4874d0345 0x99a03ec759031d 0x38c40068d510b32) (w 0x6242888d4504da 0x101c05a40938c4e 0x5fc26b80751bd2 0x338461080af1082)) (q (w 0x349c3ac862702fa 0x1f6313807c80eb 0x338204dc3150011 0x1fdc2ea8851157a) (w 0x3bc1238b5b0b2e 0x1f5c47c8013006a 0x277c37486790136 0x15344f280090c4e))) (q (q (w 0x23e40848012806b 0x33744d082b111a6 0x189c4ef80351312 0x242a6809b13ca) (w 0xd403d89ea806b 0xd62a680090c4e 0x283c0808ae71051 0x3c409488d702b2)) (q (w 0x277c18882db018e 0x27e4f489e50c4e 0x169c26b840d02d9 0x14446a281691b52) (w 0x2b40308a30815b 0x106c44d88670262 0xac47c802d0b5a 0x27a42f183371b46)))) (q (q (q (w 0x189c4ef89e50cf2 0xae4f5809f1312 0x6bc1b98b531641 0xac4d0402d8dbe) (w 0x27a44f289eb005a 0x22cc04080748057 0x9bc46b801f0b32 0x2924433884514e2)) (q (w 0x1fcc3fb87f9156a 0x6b416d86f116b6 0x39b403e898911f2 0x189c4ef89b50bc6) (w 0x2144f486df13ca 0xac04980ef0e62 0x1af418c8988803f 0x1c741798a311542))) (q (q (w 0x292441d8ae704de 0x34406a80dd148a 0xd8415588071012 0x26840d783731232) (w 0x26d404980ef003e 0x279431389df13c2 0xd401589e90dbe 0x24008854d0136)) (q (w 0x47c0688180803f 0x5f4415858f15ce 0x30ec47985c50ab6 0x144413c89b30dfe) (w 0xa6408b8dce8057 0x1bb40da83b30302 0xb61b982db0dfe 0x33ec2288e7f0855))))) (q (q (q (q (w 0x1b043f9884d1122 0x2f240c086a10fde 0xd6378837305b6 0x34406d8b831551) (w 0xac0168a15006a 0x8e2015c5110c4e 0xd6526858d01c2 0x186288804910fa)) (q (w 0x3bc46e818b03a1 0x17046d487b50192 0x1dc4288862704c6 0x74439a40758012) (w 0x2dc406480ef0316 0x162c006407d8ee2 0x239a040c5c101c2 0x62c10e88e11876))) (q (q (w 0x1dc403a807d0192 0x24040817d0b1e 0x28ac01689ac80eb 0xc4406680750056) (w 0x19c00485110022 0x1ba406d806e8057 0x26544cd88cf131e 0x9c47f402d819a)) (q (w 0x9e36f89a7142a 0x77421887ef0391 0x1c74570884d1122 0x1be36f86ff0d42) (w 0x239c4d981a10555 0x9e08f802700de 0x26b448281a115dd 0x3440138a2b11c2)))) (q (q (q (w 0x128c518811f15ce 0xac19c802d1cf6 0x2dc4670858f089e 0x1240d3808102fa) (w 0x14ac0308b410dbe 0x24313801f0022 0x2ad401440118136 0x9e40388091596)) (q (w 0x27a40408a290191 0x39ec3b8898901d2 0x31bc0174029834e 0x1cf428d85a103fa) (w 0x128c47c83b9032a 0x268405182b11312 0x27ac33c89dd0052 0x4431389df13ca))) (q (q (w 0x46004809b003e 0x8ba00fc01f0091 0x1bec164821f0812 0x6242e1875702fe) (w 0x26c008801f0c4e 0x189c03d40118012 0x4431e8008803f 0xa607b84568023)) (q (w 0x2600486370021 0x27f44c784a311fd 0x13400482e28023 0xb604688c68057) (w 0x1c6a017c78d07f9 0x13637f8b211996 0x1f6412586850549 0x15c02e877f000a)))))) (q (q (q (q (q (w 0x15e3af80c4800b 0x2402ec5431531 0x18f401540618092 0xaa030c06100df) (w 0x6f42144075862a 0x8a41d38233053e 0x19c0ff846116b6 0x1fac52287cf00ea)) (q (w 0x36c0458d910fca 0x27e41be862713de 0x1dc400480bd0066 0x39ec4c5407b8056) (w 0x276c4d1807b00fb 0xe2203dc02b0012 0x2d0403d8d1503aa 0x21601580610bc6))) (q (q (w 0x21410f81f31001 0x178c5a0807b1a2a 0x277a042c02b00c2 0x29145ad808b8a8e) (w 0x24e07c8d910fca 0x1ec6f180db1002 0xc541be802b0c4e 0x216030802b010a)) (q (w 0xe2204dc2051bad 0x214015807b1cf6 0x26c45a407b80c2 0x1d5c04a88fb03b2) (w 0x2ad44fd828b1012 0x2d046c880210dbe 0x2401989ef1316 0xdc42f1802b0c4e)))) (q (q (q (w 0x27aa042c1a101b6 0x16341d383b3041e 0x151c4c480f90d62 0xfc42f18b410ec6) (w 0x1ec0428de30342 0x26e015862700c2 0x151c4c480930629 0x189c0428de30136)) (q (w 0x36c1b880610056 0x30c44fa408580f6 0x21600480850127 0x1b7c03a802706c1) (w 0xcc4f789db1682 0x189c00489b913e2 0x36c1b885e30056 0x1f545fe40278342))) (q (q (w 0x26e15886791cc6 0x26c4f584270491 0x163425981790976 0x21542a389b513be) (w 0x20345338ab510ce 0xc541b088071012 0x178c3138b410ec6 0xac0d080db06e2)) (q (w 0x151c013409b804e 0x32a411887c6813f 0x2ad442a8a7100d6 0x15ec40388091596) (w 0x2841b0805f0aea 0x277c37780750562 0x1b7c04f89b513c2 0xac31380270136))))) (q (q (q (q (w 0x24c0d080db06e2 0x1ec0308009010a 0x299c2d78162804f 0x201c330865f1596) (w 0x1bfc1588361165a 0x1ee74083b7075a 0x13ac0328889067d 0x201c565880b0dbe)) (q (w 0x219c4048a49156a 0x1bc0134065901a 0x151c31e88d6804f 0x9c015800911b2) (w 0xce01989f8804f 0x1be71e82bb0019 0xca042c5430091 0x124004802b0a86))) (q (q (w 0x55448681788137 0x1d8c2ca89b70966 0x9c04d81fd12ee 0x82c3f4409b8056) (w 0x319204fc41103ae 0x24045eb40a18dde 0x1842c7802b0012 0x22b414440a3804e)) (q (w 0x1d5c437814111f6 0x244f7802113f6 0x1842c7802b0c4e 0x8604d8373004e) (w 0x2fc05e805b0e19 0x27c44f789db1346 0x33401586270012 0x1d4045805b8622)))) (q (q (q (w 0x22a056c02b0c4e 0x303411440b58c4e 0x106c4f58141176e 0x26843e7889f0ee2) (w 0x2842a387f70ff6 0x168402d80ad03fe 0x9c2c7809b0146 0x16e015807500c2)) (q (w 0x3e468b8ba7189d 0xdcc1588021043e 0x26c188805b07e2 0x8603a802b00c2) (w 0x262202dc07d1345 0x16c2a389a11cf6 0x8401580610012 0x286258832c80fb))) (q (q (w 0x11c0068e3103ee 0x282023c5a10b7e 0x4d4052850b1c62 0x60c0c382e90bf2) (w 0x6dc04e8d8f008e 0x2a6c74088fb074e 0x276c03382b106e6 0x2e32050c58f0bd6)) (q (w 0x1943e688670c22 0x13ac0ec880b101a 0x27ec3ab8141116a 0x262c2f581d70142) (w 0x26e44f889ef13b6 0x9c619858f0012 0x84015862700c2 0x26c03e82b106e6)))))))) (q (q (q (q (q (q (q (w 0x2d4015406580ea 0x15458a40a180ca 0x24e40238205001a 0x4146c7809705d2) (w 0x2482023c1b70b1e 0x76403d88070a5a 0xe9c02388b30356 0x1bfc54d8e8111f2)) (q (w 0x26d44f082b106e6 0x12ec32f8ccc808f 0x1c0c137824306a2 0x1dfc5508e311206) (w 0xbcc06880d50a52 0x8ac0c981dd03be 0x29243e687a50ac2 0x2edc0ec88091016))) (q (q (w 0x5043f388f91166 0x27ac3ab809510de 0x17ac0eb8039008e 0x151c4f089b51312) (w 0xdcc15880650142 0x50c010807d07e2 0x163c2f1809b0dbe 0x1d403080271866)) (q (w 0x86015863d0056 0x2601080090125 0x84004846f050d 0x8607f81d68013) (w 0x5041028e5517e5 0x18e44ed40278382 0x2431b802a8073 0xdcc37f828e8013)))) (q (q (q (w 0x1d0417c402b9b5e 0x962023c0090dba 0x7d44d1405584a2 0x233c25188c480c3) (w 0x318425f882280cb 0x28ec0af83c51872 0xe54035865f0aea 0x1b8436e80db0266)) (q (w 0xbd203ac6ff0012 0x185203dceb704ae 0x27e201fc613007e 0x15403d406180c2) (w 0x1a7c01f40558cf2 0x1b240e583f5054e 0x5c413d83c480f7 0x2436e806b1946))) (q (q (w 0x1b743b282f880d7 0xbbc0eb407d8012 0x25e2a880088127 0x225452682350505) (w 0x1b241bc803e8137 0x28633c86e30d8a 0x28e50a800713dd 0x9e43b987350031)) (q (w 0x1c48540a58bc6 0x1c4d140ad91f6 0x1c50440b59366 0x1b9c05d40bd93da) (w 0x55a05dc0090dba 0x93430240bf8ee6 0x2cbc023406580ca 0x5dc1d982690076))))) (q (q (q (q (w 0x35406e800905b6 0x27c40038a228077 0x26e400389d6808f 0xdec165807c818b) (w 0x2436e813a80fb 0x1b740ba8d8a818f 0x1aaa06fc36f0012 0x2772073c6650432)) (q (w 0xda417c40e98c52 0x3c600486dd05ba 0x2a42030c06113d9 0x27e207bc9df0a2e) (w 0x27ea07dc9e90a2e 0x1c51540ff98a2 0x145c4f2410193ea 0x180c0658e30820b))) (q (q (w 0x14445d4809b112a 0x153c02480f701f6 0x3de2a780088197 0xb207dc5490011) (w 0x145c024402d8e46 0x25c29580ca8213 0x26c4c440cb8012 0x25c3148b8e8137)) (q (w 0x32e00480cb1522 0x277208bc5490671 0x2ce08489a10166 0x24059854900c1) (w 0x7ec13883868167 0x48a084c6e30d0a 0x1e143998005007a 0x574125825d007e)))) (q (q (q (w 0x1b1436482df0142 0x56c078891107ee 0x68416b83b5032e 0x1eac40880db06e2) (w 0x4b456588810fde 0x1b7437b887714ce 0x251a002c0090dc6 0x32dc0ce873b0d82)) (q (w 0x1caa01ec3b3025a 0x1634078c1050ece 0xf433c80491a3a 0x2f8c0bb80ef06c6) (w 0xecc6e980df0076 0x1fec408887f05b6 0x4b456588810fde 0x1bdc43b8a670a56))) (q (q (w 0x2405986e30dba 0x9fc34184568077 0x3474078403d807e 0x3bc07e83b9051a) (w 0xbe400e83630246 0x22043f787ab05f6 0x1b7437b887714ce 0xc29580090dc6)) (q (w 0x1ff401e40038002 0x763cd87c50fba 0xa3401ec0650209 0xbe4001819507e6) (w 0x4103801d0d92 0x1f743c2858d1596 0x4b444087ef018e 0x1bdc43b8a670a56)))))) (q (q (q (q (q (w 0x2405986e30dba 0x4141b185f48003 0x37940f080a105ea 0x2b2c3c887bf0002) (w 0x21dc533852b025a 0x22043f780b3018e 0x2437186dd0dee 0x1541d0803c8003)) (q (w 0x1fbc02480011d6e 0x1bdc43f88671102 0xec00486e30dba 0x6059852b000a) (w 0x734001c7f113b9 0x32c07b800101a2 0x1f8441e4001812e 0x184c26189250b72))) (q (q (w 0x1cec1d086c10e0a 0x1a140ae83b70e6e 0x1bdc43b8a671596 0x400486e30dba) (w 0x25c07b80b30a56 0x6a44ed40018196 0x400480058a92 0x152406b4001812e)) (q (w 0xee28b89b8803b 0x242a489b5137a 0x1b2402c825e807b 0xdc40d081971162) (w 0x22043f787ab01b6 0x1b7437b88771596 0x26a02ac0090dc6 0x1fec03880490a2e)))) (q (q (q (w 0x1b8c36e86f71102 0x39a02cc0b30012 0x19e45fe86a9093e 0xfea00ec01d0562) (w 0xabc09182291c66 0x204c00e80630356 0x204442a80c70fba 0x219c3f787d30f56)) (q (w 0x299c084811710fe 0x16403c88771596 0x1bdc44087fb00e2 0x2405986e30dba) (w 0x15402585951156 0x22043fd8071022e 0x21dc5658a670212 0x1b8c01e86dd0dee))) (q (q (w 0x1641e5899f0166 0x1bd400082370012 0x3dc01e80b307e2 0x604b80090196) (w 0x83a00ec0070089 0xa141408155167a 0x9ac04685f7011e 0x29fc3b78751047e)) (q (w 0x15243cf89fb103e 0x2400e899f0796 0x3dc05983f10002 0x6065860f012e) (w 0x2da01ec1e5013d 0x25c2022c0c11786 0x25c4f480090a2e 0x600080f7140e))))) (q (q (q (q (w 0x2622025c1d311b9 0x276c4d088f90112 0x276c00389ea80ab 0x239c00388d880b3) (w 0x22043f7807c80cb 0x1d2038c8791492 0x11203ac009168e 0x27b44fd875f037a)) (q (w 0x2b403ec059003a 0x26fc4d14089816a 0x27e0d989de8137 0x286004837d0bb5) (w 0x23fc4f785c5148d 0x67c059c9df11ba 0x404b869b0142 0x27ba05bc0f70092))) (q (q (w 0x3dc05b819f0022 0x2de05289da8023 0x2dc052809b0095 0x12e07b8049012e) (w 0x6c4d182a91315 0x12c050809f0137 0x40248011050e 0x46004809701ee)) (q (w 0x32025c1d313f9 0x35bc52e83e90ade 0x2f8404fc58f0502 0x12c28b88d911f6) (w 0x2860cf89de8097 0x4406880db0096 0x3b2008c0f7012e 0x163c5af81bf020e)))) (q (q (q (w 0x268446b88f90e6a 0x12e1b181a913b6 0x1fbc34d860f17c6 0x168465183a71102) (w 0x21dc53386ff172a 0x2437186dd0dee 0x208c025879c814b 0x124052806b06be)) (q (w 0x1d424e83a70b42 0x19e46518b950862 0x1c434d860f0dfe 0x21e452488810fde) (w 0x219c43b8a671596 0x1b8c36e86f710fe 0x12e00480890012 0x1ae4d080bf11ad))) (q (q (w 0x29a02ac05511ad 0x145c4d088f90ee6 0xa1c0248039014b 0x512025c04b0073) (w 0x22043fd82db158a 0xa05bc87714ce 0x131401e40bf8a2e 0x268c47d898b0cda)) (q (w 0x2dc02a80bf13da 0x1bfc33c843116ea 0x12c06a80db01ba 0x292404b800101ee) (w 0x1bdc43b8acb10f2 0x2400886e30dba 0x25c00480890072 0xaa44c4401181ee))))))) (q (q (q (q (q (q (w 0x152400840399342 0xe44ee40118012 0x12e28b89f0807b 0x444ff854913c2) (w 0x4607b80970012 0x27ba02ac0e913f9 0x154050851703a6 0x262a02ac09701ee)) (q (w 0x100c5ca40a18a2e 0x2b2c5338b751396 0x21e443b849d1492 0x1a6c33c8ca30dee) (w 0x1bfc00486e10dba 0xf040a7806a816f 0xa1c00489db0072 0xa1c02480830073))) (q (q (w 0x404b8055016e 0x162008c01101ee 0x6a402c40558c52 0x460088009012e) (w 0x444f0804b13fd 0x242a480f7012e 0x1c403d82f88023 0xdcc36e8161018e)) (q (w 0x2b2c44087ef1022 0x21e452480b110ee 0x27a025c00907e2 0x65448a406b836e) (w 0x1ee00483730dba 0x145c47d806b0cd9 0x35dc032409f81a2 0x16dc02640b180b2)))) (q (q (q (w 0x193c0cc8a490b62 0x49450b83b91012 0x36c1b986dd032a 0x2fe37f80090dc2) (w 0x27a01dc03b1369 0x25c07d803b017e 0x30600080f70022 0x3044ed8a6311ad)) (q (w 0x25c07d80db01a2 0x3ec00480970162 0x27b2058c0db01a2 0x3dc04b80b10006) (w 0xec026400381f6 0x193c2d885b71492 0x49450b882f1012 0x2c61b980090dba))) (q (q (w 0x6dc02280830ee9 0x1bd428b88d911f6 0x20e39883f10e2a 0x1dd463585071b71) (w 0x128c2c785fb1312 0x235c1f681b70b8a 0x2c404189db11f2 0x1c5400486dd0dea)) (q (w 0x20e398837307e2 0x2ad452481710481 0x12840dc85b114ce 0x20bc57788071012) (w 0x1b740928a170772 0x1bfc00486e106e6 0x128c4c440c18342 0x3040d489db11f2))))) (q (q (q (q (w 0xec04181a118d6 0x3dc04b80090dba 0x4407d800306e6 0x20e07b80490002) (w 0x25c04181d300b1 0x12a063c0fb0012 0x28c37286f70bb6 0x1b7431c89f5018e)) (q (w 0xc000801106e6 0x16407b80bd0a2e 0x3ec0418009012e 0xfe364803e8097) (w 0x1fbc565823105f2 0x15d42bd82750756 0x222c440887700e2 0x1b9437b82bf0586))) (q (q (w 0x18e44fa80c70146 0x1b7428b804b0442 0x11c001800106e6 0x2f404b8059018a) (w 0x2407b80fb0106 0xfa025c0110342 0x58456582f90d3e 0x1c415383ab0fde)) (q (w 0x2474440887910ee 0x28c37286f71116 0xa2c31c89f503a6 0x27ec01688fb032a) (w 0x11c1b986dd0a2e 0x2f402580650012 0x3ec001808300b2 0x2404b80f70022)))) (q (q (q (w 0x62c02240038002 0xac403d888b11f6 0xdcc31c89f50eea 0x1c5436e86f507e2) (w 0x145c00486e10e62 0xfe31489ee8023 0x236475985a1172a 0x299c433808d00ea)) (q (w 0x21fc038860b0fde 0xa1c6fe888110ee 0x23ec0de80450ee6 0x1bfc00486e1013e) (w 0x27c404b803b0bc6 0x400180111346 0x2dc01f40458a2e 0x25c24b809b007f))) (q (q (w 0x4428b89f10012 0x12e02280010006 0x23644df803f050d 0x444d180450096) (w 0x404b851713e2 0x227402640118006 0x305c404879d098e 0xa640158891113e)) (q (w 0x1b8436e80bb0766 0xae1b986ff0012 0x23e405f80c10161 0x178c01589890946) (w 0x276c28889e10076 0x128c2ed89888057 0x82201fc00911f2 0x2ea46b280e103de)))))) (q (q (q (q (q (w 0xe544ef857112da 0xe424b80b71312 0x50c06d837d007e 0x278400486e10dba) (w 0x4401589db0a22 0xae04b80010006 0xac46b858f0529 0x25c00889db0a22)) (q (w 0xae2a780488023 0x242a480090022 0x4404f80588023 0x16201cc009012e) (w 0x40404b80090c72 0x244201fc0090022 0x23645c481a105ee 0x7401683730562))) (q (q (w 0x16436e80ff0112 0xe400480ad0bc6 0xfc04b80110002 0x18a4372402d8006) (w 0x654158888b0073 0x11600486dd06e6 0x8a417c8ca90145 0x1c43e987ef0c52)) (q (w 0x11c36e8dfd1102 0xacc02f8063018a 0x23641be81c5116a 0x3fc02b81c30cda) (w 0xfc0168045016a 0x74000800300b2 0x2404b85e30022 0x4402c801d0072)))) (q (q (q (w 0xac2f18009012e 0x71402b40018012 0x242a480008007 0x2675680808003) (w 0x1384335811d0019 0x145c4b7400d8eb6 0x15242a78a0713f2 0x293407182928023)) (q (w 0x1444012887d1036 0x75a012c0010022 0x5ec034848301c6 0xb600082e5041a) (w 0x162a880250009 0x24a01cc1a90425 0xfe288844d1772 0x2afc3dd86291521))) (q (q (w 0x201c40583cb14ce 0x35c15885590aa2 0x89459d88d90342 0x7d437a80050622) (w 0x942a7806113da 0x11600080110a92 0x23c01784df0bed 0x22bc0f883630cba)) (q (w 0x1144fd8ad50ea2 0x89459d88d90342 0x7d43cf86f50622 0x27b406b80610562) (w 0x9400885490a9e 0x84a017c001000a 0x1160008a771a8e 0x12040d280430865))))) (q (q (q (q (w 0x21ac22d88b51022 0x14c5fe8c7b00de 0x2aac0eb865d0cde 0x2d94046856301d6) (w 0xac4222860b1a8e 0x10e00082e501ae 0x44411f806f038d 0x2aac4fd81d70cde)) (q (w 0x2d94021856301d6 0x236410984451a8e 0x1e409e8a91008a 0x1843cf81f5005e) (w 0x14012854f13da 0x1600080110a92 0x14516863d1855 0x2e007800a8023))) (q (q (w 0x3e17283330062 0x9618a81a919e9 0x2254071829113a1 0xbe50281cd149a) (w 0x14440028315004a 0x7a012c0010022 0x73200fc6370c7a 0x52c6794031806a)) (q (w 0xbc0008005006b 0x40088511000a 0x3bc1d98264805f 0x23e405580131312) (w 0x27944ef82b111a6 0x18f431389eb1342 0x15340008637003e 0x4288894f16aa)))) (q (q (q (w 0x12f4007898c8027 0x27f450180670562 0x277450489a5009e 0x18dc00f80130062) (w 0xbc313863d129e 0x401280110a22 0x3c4a8802e801f 0xb8a007c0010022)) (q (w 0x400780050296 0x345418089b6800b 0xca009c00112ee 0x14009800f010a) (w 0x15344fe40058022 0x4633c8706801f 0xc3408980510421 0xf9c04c8691030e))) (q (q (w 0x29dc2c7815102ca 0x4e00081bb0b96 0x7e11d80e30615 0x9660f81a11239) (w 0x644017c10513e9 0xce00081368063 0x152401585510061 0x1c541d980248063)) (q (w 0x9646b86e70db6 0x17140768a95002d 0x328c47c83a7037a 0x26840cf89df042a) (w 0x14441d18033004a 0xc4406689db00b2 0x6a42f180050db6 0xc42a485510002))))))))) (q (q (q (q (q (q (q (w 0x34f468140258056 0x940a589128063 0x64451340438002 0x67c5084045804a) (w 0xddc37f86ad0cf2 0x41d188e3000a 0x28cc35d8af6808f 0x241c2b886f11ab6)) (q (w 0x3bc62982231422 0x2e6458c8ce100e6 0xddc0238a2f0b86 0x238c0198511000a) (w 0x944fb80430746 0x11e00080450d36 0x3bc0798b81120d 0x171462980ec8097))) (q (q (w 0xe9c1e0890714f6 0x9cc38d404d8bc6 0xc1c22883630e3a 0x2fd416c86c905c2) (w 0x1fec524884f062e 0x227c44b88990406 0x12c0268545127a 0x1bc451786ff0cf2)) (q (w 0x7b40cf8a11002a 0x238c0228047135e 0x27dc02183a30066 0x7ac18880cd000a) (w 0x4012814b13ce 0x7e000801e8087 0x940a58e2d0085 0x136c46b40258002)))) (q (q (q (w 0x277c1d183b30a82 0xac10989e100b2 0xc4406685510a9e 0x1b6c37b88810ff6) (w 0x36ba021c0010dce 0x1bfc150836706da 0x18e43128042808b 0x183c0214047800a)) (q (w 0x299c53b80451b02 0x220443b88e11022 0x247437b837506ee 0x11c08089f50766) (w 0x437380050db6 0x84c1d188d68087 0x11600085510056 0x2382023c1a10c72))) (q (q (w 0x11c4fa8a030746 0x402181af0342 0x4fc02a80a28087 0x29dc18781db18da) (w 0x1564445806506c6 0x20445c487d30db6 0xac43738dfd1102 0x11e00080050086)) (q (w 0x19405e8a7700d5 0x27f2025c001015a 0x12c37f80110166 0x14113869b08de) (w 0xe8c4ed40118d36 0x12e00088d713ba 0x236c6c58a7704f9 0x186a027c001017a))))) (q (q (q (q (w 0x23ec45a83630026 0x453b83a3061e 0x2e1c5bc8a248027 0x23644628511007e) (w 0x76c00f804f0026 0x180c314804b027e 0x11c0d581af0022 0x20443e980e51712)) (q (w 0x10c6fe82b11102 0xfc411286e7000a 0x152400080250622 0x4e2f389de8023) (w 0xac05280f30c4a 0x276c02c8639000a 0xfe2a882870c72 0x236a00dc01b1341))) (q (q (w 0x12c6c0851714ee 0x145c4fe40438002 0x33407982150026 0x106a009c6db0622) (w 0x27f447e82551a72 0x11e000800513ba 0x185407686c9085d 0x19e42e281bd074e)) (q (w 0x277c47c81ff1946 0x153c00980470a2e 0x2b2c44087fb0036 0xfc6fe887714ce) (w 0xa2009c0050dce 0x1b243cd8319102a 0x186430a866106be 0x19e41dd83bf039e)))) (q (q (q (w 0x27c44f781ff1946 0x22043fd8311019a 0x37f443b8a671596 0x1401f80130dce) (w 0x1e0038c508027 0x22d42a780030179 0x123402c800713f6 0x37f444087d303fe)) (q (w 0x2d405180050dce 0x75a001c03f0026 0x2c747108b69092a 0x153c4ee8ba90066) (w 0x400185110c52 0xc31489da800f 0x4400380250022 0x245b84003804a))) (q (q (w 0x15242a88002800f 0x238c1d189128007 0x2600080030296 0x4600080030069) (w 0x15ec2ab81731655 0x323c35d82e1098e 0x2bb438383ff1bda 0x3341bb81a10766)) (q (w 0x4e37f81ff0622 0x1dec04884550081 0x34c06c81e30f7e 0x1fe43e787a90246) (w 0x62c079877d0fee 0x1b400c8907117e 0xc440668773014e 0x6600081ff00ce)))))) (q (q (q (q (q (w 0x13400c8565144d 0x286c37f8013135e 0x279c0ff860f00ce 0x1e5c20982248027) (w 0x1f3c65381db003e 0x1fc1d383130fee 0x40ff8311001a 0x661d882b8801b)) (q (w 0x543af80c30151 0x345138019135e 0x121c26a8907031a 0x3bc629810d1d2e) (w 0x2e6458c80b919c2 0x183c0098a2f0b86 0x279c0128311000a 0xcc00485110296))) (q (q (w 0xc4fb8011140a 0x7e45d540098002 0x205c1318523092a 0x28140048a111752) (w 0xc4fb85110022 0xc0a58e2d0002 0x29dc6bb40038002 0x28411e40098002)) (q (w 0x362a480030056 0xe2008c2b11711 0x240224013805a 0x23e2004c1430056) (w 0x8c60f84a3122a 0x18e401e89db00b2 0x1436d87150d36 0x10c46c40158002)))) (q (q (q (w 0xcc07a89a08037 0x6c200fc0010a2e 0x23404e81d700a6 0x182c47d84830ac6) (w 0x276c10a832f088a 0x4400f89ef1346 0x1b8437b88811022 0xb9409e80050db6)) (q (w 0x7e000802f0076 0x1f41ae8869021d 0x22044088011016a 0x111437185630dee) (w 0x3fc02c80a3003a 0x54017801b003e 0x1436d854f0056 0x4e0008013027a))) (q (q (w 0xcc081810b03ad 0x15440094015800e 0x1524001800d0012 0x27dc00a89128013) (w 0x240a58003132e 0x240a58e2d0002 0x5c73440038002 0x1dc0c240098252)) (q (w 0x42888b9712b6 0x235c2bc83fe801b 0x32ac47c800d183e 0x6bc4c489df03fe) (w 0x189c38a80490a9a 0xc01983150c7a 0xae44704013800a 0x2d241bb8c1f183a))))) (q (q (q (q (w 0x85a00bc7150766 0x5c4c789951832 0x75c2b88a43006e 0x2040778c2102fa) (w 0x18dc0d383a3000e 0x189c00287150026 0xc01983150c7a 0x18dc00140138002)) (q (w 0x23e40798264802f 0x8e4645401b9386 0x6bc00d85d7001a 0x27ac4ee89e50312) (w 0x3628886270e2a 0x4006854d0401 0x7600789de801b 0x344c4854d1319))) (q (q (w 0xc2006c627003a 0x76470890506ee 0xe9c4858757019d 0x189c00e82650032) (w 0x40ff83a3006e 0xe740b380868033 0x33c0648c01072e 0x189c26b83a30eae)) (q (w 0x40578ce109aa 0x266c00c8a14803b 0x75c521801d13d6 0x3bc61082390436) (w 0x340d380070102 0xc540198013002e 0x189c00287150c7a 0xa006c3f10006)))) (q (q (q (w 0x18f40014013862a 0x236200fc05d0033 0x340c00888fb10de 0x1f243e78a45101a) (w 0x27b431e89db171a 0x46c15889fb003e 0x4c0ff801713ea 0x344f7898b000a)) (q (w 0x23e2006c0030c4e 0x27744f58cab0012 0xa1c5bb82cd03fe 0x144431389a113be) (w 0xcc2a6801f8002 0x9600280030c7a 0x24f41e0800911f9 0x7fc0128a030cf2))) (q (q (w 0x189c31e80330a22 0x3c00286ff0006 0x18f4019801f0c4e 0x24f2004c0050006) (w 0x7fc33c88f30782 0x1c13c89ad1056 0x1437f800916ee 0x2600080030066)) (q (w 0x3e00082cf1411 0x8e4415821b0039 0x20400389b31842 0x1438a8b77034e) (w 0xc019863d0c4e 0x9400740078002 0x4c00b8009000e 0xcf2003c003001a))))))) (q (q (q (q (q (w 0x26244c18c9b0a9a 0x34001863d000e 0x219424640078002 0x10a445a829f09d6) (w 0x27b43b881bd048a 0xe9c1e088fb00ba 0x276c37f8679127a 0x14166863d13f6)) (q (w 0x27bc4fa8c9b03fe 0x268c00080030c4e 0x5c00980071316 0x2a7444e4007801a) (w 0x7fc46b8c1f0626 0xa1a004c0f90a8e 0xc4c3fd889f0a8a 0x1407c854703fe))) (q (q (w 0x3e00c808a801b 0xecc0018627001a 0x360098007002e 0x6a00ec543000d) (w 0x279443780271146 0x2a2a00dc0950eae 0x366c4038677148a 0x235c1d389c30022)) (q (w 0x27743ab801b0012 0x7400c8c4f13ca 0x189c6f180050e2a 0x5c07c800d0006) (w 0x4c0ff80070a8e 0x2400780068013 0x2002004c0030c4e 0x2600380090032)))) (q (q (q (w 0x2772006c0191341 0x3464d8019173e 0x7400380030a8e 0x23ea003c0010012) (w 0x2c4ed4009813a 0x3e000833305ca 0x419982e50015 0x642a6800e8017)) (q (w 0xc19982e50906 0x150c00080070026 0x280c00a89f4801f 0x4600b800f000e) (w 0xe9c1dc800902dd 0x189c4f789fb0a36 0x16c15880010046 0x1400889ed045a))) (q (q (w 0x4c005800f0622 0x1c19982e50906 0x5ba004c0010006 0xe9c47c81150042) (w 0x277c4f5851b0b6a 0x151c00080230c4e 0x120c0048c310562 0x5c199801905ca)) (q (w 0x1c00980050006 0x8b410040058002 0x1c00c800f000a 0x32000c0010006) (w 0x600080090a8e 0x640008e7b1709 0xc003800f0012 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h28 h44 h64 h76 h106 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3608,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z946,Z4136,Z946,Z946⟩,Z1634,(R Z2487 u108 108)⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,(R u21 Z1143 21),(R Z1866 u108 108),Z2815⟩,⟨⟨Z551,Z3975,Z551,Z551⟩,Z1326,Z2052,(R u57 Z3111 57)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1524,Z2358,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,Z4159,Z990,Z990⟩,Z1653,Z2639⟩,⟨⟨Z344,Z3896,Z344,Z344⟩,Z1187,(R u37 Z1913 37),Z2869⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3992,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1379,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3183⟩,⟨⟨(R u12 Z789 12),Z4067,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1546,Z2382,Z3432⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,(R u85 Z1062 85),(R u106 Z1749 106),(R u116 (R u114 Z2689 114) 116)⟩,⟨⟨(R u65 Z434 65),Z3916,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R Z670 u69 69),Z4013,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1438,(R u44 Z2229 44),Z3251⟩,⟨⟨Z818,Z4089,Z818,Z818⟩,Z1572,Z2413,Z3491⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3826,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1105 85),Z1801,Z2768⟩,⟨⟨(R u106 Z492 106),Z3957,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 Z1248 57),Z2017,(R u57 Z3000 57)⟩,⟨⟨Z719,Z4031,Z719,Z719⟩,Z1496,(R u101 Z2310 101),Z3301⟩,⟨⟨(R Z906 u50 50),Z4108,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1596,Z2434,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4140,Z967,Z967⟩,Z1638,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,(R u85 Z1156 85),(R u101 Z1890 101),Z2837⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,(R Z1337 u122 122),Z2058,(R u121 Z3132 121)⟩,⟨⟨Z776,Z4053,Z776,Z776⟩,Z1532,Z2365,Z3331⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4163,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,Z1657,(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨Z353,Z3900,Z353,Z353⟩,Z1194,(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z621,Z3998,Z621,Z621⟩,(R Z1391 u123 123),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z793,Z4073,Z793,Z793⟩,Z1554,Z2390,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),(R u114 (R u106 Z1755 106) 114),(R u116 Z2693 116)⟩,⟨⟨(R u65 Z447 65),Z3942,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨Z697,Z4017,Z697,Z697⟩,(R Z1446 u76 76),(R u44 (R u12 Z2233 12) 44),(R Z3262 u123 123)⟩,⟨⟨Z830,Z4094,Z830,Z830⟩,Z1580,Z2417,Z3508⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,(R u85 Z1110 85),Z1814,(R u114 Z2791 114)⟩,⟨⟨(R u106 Z504 106),Z3961,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1271 121),Z2029,(R u57 Z3010 57)⟩,⟨⟨Z724,Z4035,Z724,Z724⟩,Z1506,(R u101 Z2317 101),Z3305⟩,⟨⟨Z923,Z4112,Z923,Z923⟩,Z1600,(R Z2459 u64 64),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4151,Z981,Z981⟩,Z1643,Z2613⟩,⟨⟨Z305,Z3879,Z305,Z305⟩,(R u85 Z1166 85),(R u101 Z1895 101),Z2850⟩,⟨⟨(R Z561 u76 76),Z3983,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1341,(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨Z780,Z4059,Z780,Z780⟩,Z1538,Z2369,Z3347⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1022 116),Z4167,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u37 (R u1 Z1672 1) 37),(R u116 Z2680 116)⟩,⟨⟨Z400,Z3905,Z400,Z400⟩,Z1200,(R u101 Z1938 101),(R u116 Z2904 116)⟩,⟨⟨Z645,Z4004,Z645,Z645⟩,Z1422,Z2196,Z3211⟩,⟨⟨Z797,Z4077,Z797,Z797⟩,Z1559,Z2398,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z1771,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,Z1230,(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨⟨Z707,Z4021,Z707,Z707⟩,Z1470,(R u44 (R u12 Z2243 12) 44),Z3293⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4098,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1585,Z2424,Z3514⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3840,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1129,(R u44 Z1827 44),(R u114 Z2797 114)⟩,⟨⟨(R u12 Z515 12),Z3965,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1288,Z2042,(R u57 Z3014 57)⟩,⟨⟨Z747,Z4040,Z747,Z747⟩,Z1512,Z2329,Z3309⟩,⟨⟨(R u114 Z928 114),Z4127,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1606,Z2471,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3649,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z4155,Z985,Z985⟩,Z1648,(R Z2619 u52 52)⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,(R u85 Z1170 85),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3987,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1365 u28 28),(R u121 Z2106 121),(R Z3179 u64 64)⟩,⟨⟨Z785,Z4063,Z785,Z785⟩,Z1542,(R u106 Z2373 106),Z3399⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z1036,(R u101 (R u65 Z1698 65) 101),(R u116 (R u114 Z2685 114) 116)⟩,⟨⟨Z404,Z3911,Z404,Z404⟩,Z1213,Z1957,(R u57 Z2916 57)⟩,⟨⟨(R Z665 u69 69),Z4009,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1429,(R (R Z2220 u108 108) u123 123),(R Z3234 u64 64)⟩,⟨⟨Z811,Z4083,Z811,Z811⟩,Z1563,Z2404,Z3460⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3817,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1085 21),Z1796,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z470 12),Z3951,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1235,(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z712,Z4027,Z712,Z712⟩,(R u85 Z1487 85),(R u37 Z2285 37),Z3297⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4102,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1589,Z2428,Z3521⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3859,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u21 Z1133 21),Z1848,Z2811⟩,⟨⟨(R u12 Z522 12),Z3969,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1311 u28 28),Z2047,(R u116 Z3096 116)⟩,⟨⟨Z763,Z4045,Z763,Z763⟩,Z1517,Z2345,Z3315⟩,⟨⟨Z941,Z4131,Z941,Z941⟩,(R Z1630 u64 64),(R Z2483 u108 108),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z4137,Z954,Z954⟩,Z1635,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,(R u21 Z1144 21),(R u37 Z1879 37),Z2823⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1328,Z2054,(R u57 Z3112 57)⟩,⟨⟨Z773,Z4050,Z773,Z773⟩,Z1527,Z2359,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4160,Z992,Z992⟩,Z1654,(R Z2646 u123 123)⟩,⟨⟨Z346,Z3897,Z346,Z346⟩,Z1189,(R u37 Z1915 37),Z2875⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3993,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1384,(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3184 u64 64)⟩,⟨⟨(R u12 Z790 12),Z4069,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1547,Z2385,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u114 Z1750 114),(R u116 Z2690 116)⟩,⟨⟨(R u65 Z437 65),Z3917,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z671,Z4014,Z671,Z671⟩,(R Z1441 u76 76),(R u44 (R u12 Z2230 12) 44),(R Z3258 u123 123)⟩,⟨⟨Z819,Z4090,Z819,Z819⟩,Z1573,Z2414,Z3495⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3827,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),Z1808,(R Z2776 u50 50)⟩,⟨⟨(R u106 Z495 106),Z3958,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1251 57),Z2019,(R u57 Z3001 57)⟩,⟨⟨Z720,Z4032,Z720,Z720⟩,Z1500,(R u101 Z2311 101),Z3302⟩,⟨⟨(R Z908 u50 50),Z4109,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1597,Z2435,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4148,Z970,Z970⟩,Z1640,(R u114 Z2586 114)⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,(R u85 Z1157 85),(R u101 Z1891 101),Z2840⟩,⟨⟨Z558,Z3980,Z558,Z558⟩,(R Z1338 u122 122),Z2060,(R u121 Z3137 121)⟩,⟨⟨Z777,Z4055,Z777,Z777⟩,Z1533,(R u106 Z2366 106),Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4164,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,Z1658,(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨Z363,Z3901,Z363,Z363⟩,Z1195,(R u101 Z1935 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,(R Z1392 u123 123),Z2170,(R Z3207 u122 122)⟩,⟨⟨(R u12 Z794 12),Z4074,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1556,Z2391,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u114 Z1757 114),(R u116 Z2698 116)⟩,⟨⟨(R u65 Z449 65),Z3943,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨Z698,Z4018,Z698,Z698⟩,(R u21 Z1449 21),(R u44 Z2240 44),(R Z3263 u123 123)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4095,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1582,Z2418,Z3509⟩⟩,⟨⟨⟨Z177,Z3832,Z177,Z177⟩,(R u85 Z1111 85),Z1815,(R u114 Z2792 114)⟩,⟨⟨(R u106 Z505 106),Z3962,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1274 121),Z2030,(R u57 Z3011 57)⟩,⟨⟨Z736,Z4036,Z736,Z736⟩,Z1507,(R u101 Z2320 101),Z3306⟩,⟨⟨(R u114 Z924 114),Z4113,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1601,Z2464,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4152,Z982,Z982⟩,Z1644,(R Z2615 u52 52)⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,(R u85 Z1167 85),(R u101 Z1896 101),Z2852⟩,⟨⟨(R Z562 u76 76),Z3984,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1362 u28 28),(R u121 (R u106 Z2096 106) 121),Z3155⟩,⟨⟨(R u12 Z782 12),Z4060,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1539,Z2370,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1028 116),(R u37 (R u1 Z1677 1) 37),(R u116 Z2681 116)⟩,⟨⟨Z401,Z3906,Z401,Z401⟩,Z1201,(R u101 Z1939 101),Z2909⟩,⟨⟨Z647,Z4006,Z647,Z647⟩,Z1424,Z2214,Z3231⟩,⟨⟨Z805,Z4078,Z805,Z805⟩,Z1560,Z2399,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z1773,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z460 12),Z3947,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1231,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z708,Z4022,Z708,Z708⟩,(R u85 Z1475 85),(R u44 (R Z2244 u42 42) 44),Z3294⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4099,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1586,Z2425,Z3515⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3841,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1130 21),(R u44 Z1836 44),(R u114 Z2798 114)⟩,⟨⟨(R u12 Z518 12),Z3966,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1296,Z2044,(R u57 Z3015 57)⟩,⟨⟨Z749,Z4041,Z749,Z749⟩,Z1513,Z2332,Z3310⟩,⟨⟨(R u114 Z929 114),Z4128,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1609,Z2476,Z3574⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z986,Z4156,Z986,Z986⟩,Z1650,Z2620⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,(R u85 Z1171 85),Z1905,Z2859⟩,⟨⟨(R u12 Z570 12),Z3988,(R u12 Z570 12),(R u12 Z570 12)⟩,(R Z1366 u28 28),(R u121 Z2109 121),(R Z3180 u64 64)⟩,⟨⟨Z786,Z4064,Z786,Z786⟩,Z1543,(R u106 Z2374 106),Z3401⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R u65 Z1703 65) 101),(R u116 (R u114 Z2686 114) 116)⟩,⟨⟨Z405,Z3913,Z405,Z405⟩,Z1216,Z1958,(R u57 Z2918 57)⟩,⟨⟨(R Z666 u69 69),Z4010,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1431,(R (R Z2221 u108 108) u123 123),(R Z3235 u64 64)⟩,⟨⟨Z812,Z4084,Z812,Z812⟩,Z1566,Z2409,Z3465⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3820,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1086 21),Z1798,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z471 12),Z3952,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1239 57),(R u101 Z2000 101),(R u57 Z2947 57)⟩,⟨⟨Z714,Z4028,Z714,Z714⟩,(R u85 Z1488 85),(R u37 Z2296 37),Z3298⟩,⟨⟨Z883,Z4104,Z883,Z883⟩,Z1591,Z2431,Z3522⟩⟩,⟨⟨⟨Z258,Z3860,Z258,Z258⟩,(R u21 Z1140 21),(R u116 Z1850 116),Z2812⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,(R Z1312 u28 28),Z2048,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z764,Z4046,Z764,Z764⟩,Z1518,Z2349,Z3317⟩,⟨⟨Z943,Z4132,Z943,Z943⟩,(R (R Z1631 u28 28) u64 64),(R Z2484 u108 108),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4138,Z956,Z956⟩,Z1636,(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,(R u21 Z1145 21),(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨Z555,Z3977,Z555,Z555⟩,Z1331,Z2055,(R u57 Z3117 57)⟩,⟨⟨Z774,Z4051,Z774,Z774⟩,Z1529,(R u106 Z2361 106),Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4161,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,Z1655,(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨(R Z349 u69 69),Z3898,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,(R Z1389 u123 123),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3192⟩,⟨⟨Z791,Z4070,Z791,Z791⟩,Z1550,Z2386,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u114 (R u106 Z1752 106) 114),(R u116 Z2691 116)⟩,⟨⟨(R u65 Z443 65),Z3940,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z674,Z4015,Z674,Z674⟩,(R Z1444 u76 76),(R u44 Z2231 44),(R Z3259 u123 123)⟩,⟨⟨Z823,Z4092,Z823,Z823⟩,Z1574,Z2415,Z3500⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,(R u85 Z1107 85),Z1809,(R Z2778 u50 50)⟩,⟨⟨Z502,Z3959,Z502,Z502⟩,(R u121 Z1265 121),Z2025,(R u57 Z3002 57)⟩,⟨⟨Z721,Z4033,Z721,Z721⟩,Z1501,(R u101 Z2313 101),Z3303⟩,⟨⟨Z920,Z4110,Z920,Z920⟩,Z1598,(R u44 Z2440 44),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4149,Z979,Z979⟩,Z1641,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1892 101),Z2841⟩,⟨⟨(R Z559 u76 76),Z3981,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1339 u122 122),Z2061,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z778 12),Z4056,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1536,(R u106 Z2367 106),Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z4165,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1659,(R u116 Z2678 116)⟩,⟨⟨Z378,Z3903,Z378,Z378⟩,Z1197,(R u101 Z1936 101),(R u116 Z2897 116)⟩,⟨⟨(R Z643 u5 5),Z4000,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1393 u123 123),(R u44 Z2175 44),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z795 12),Z4075,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1557,Z2392,Z3446⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3786,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u114 (R u106 Z1758 106) 114),Z2700⟩,⟨⟨(R u65 Z450 65),Z3944,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,(R u101 Z1986 101),(R u57 Z2929 57)⟩,⟨⟨Z701,Z4019,Z701,Z701⟩,(R u21 Z1461 21),(R u44 (R u12 Z2241 12) 44),Z3291⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4096,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1583,Z2420,Z3510⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,(R u85 Z1112 85),Z1817,Z2793⟩,⟨⟨(R Z506 u76 76),Z3963,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u121 Z1277 121),Z2031,(R u57 Z3012 57)⟩,⟨⟨Z737,Z4037,Z737,Z737⟩,Z1510,(R u101 Z2322 101),Z3307⟩,⟨⟨Z926,Z4124,Z926,Z926⟩,Z1603,Z2469,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z4153,Z983,Z983⟩,Z1646,(R Z2616 u52 52)⟩,⟨⟨(R Z323 u5 5),Z3881,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1168 85),(R u101 Z1898 101),Z2854⟩,⟨⟨(R Z563 u76 76),Z3985,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1363 u28 28),(R u121 (R u106 Z2100 106) 121),Z3158⟩,⟨⟨(R u12 Z783 12),Z4061,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1540,Z2371,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1033 116),(R u37 (R u1 Z1678 1) 37),(R u116 Z2683 116)⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,Z1202,(R u101 Z1940 101),(R u57 Z2914 57)⟩,⟨⟨Z648,Z4007,Z648,Z648⟩,Z1425,(R (R Z2217 u108 108) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z806,Z4079,Z806,Z806⟩,Z1561,Z2401,Z3456⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,(R u21 Z1081 21),Z1775,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z462 12),Z3948,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1233,(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z709,Z4024,Z709,Z709⟩,(R u85 Z1481 85),Z2276,Z3295⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4100,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,Z2426,Z3517⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3854,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1131 21),(R Z1841 u52 52),Z2803⟩,⟨⟨(R u12 Z519 12),Z3967,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1309 u28 28),Z2045,Z3052⟩,⟨⟨Z756,Z4043,Z756,Z756⟩,Z1515,Z2339,Z3312⟩,⟨⟨Z930,Z4129,Z930,Z930⟩,(R (R Z1628 u28 28) u64 64),Z2477,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z4157,Z988,Z988⟩,Z1651,(R u116 Z2626 116)⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,Z1180,(R u37 Z1907 37),Z2862⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3990,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1373,(R u106 Z2150 106),(R Z3181 u64 64)⟩,⟨⟨Z787,Z4065,Z787,Z787⟩,Z1544,Z2375,Z3403⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3753,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 (R u65 Z1704 65) 101),(R u116 (R u114 Z2687 114) 116)⟩,⟨⟨(R u1 Z408 1),Z3914,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,(R u37 Z1959 37),(R u57 Z2919 57)⟩,⟨⟨(R Z668 u69 69),Z4011,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1433,(R Z2222 u123 123),(R Z3236 u64 64)⟩,⟨⟨Z813,Z4085,Z813,Z813⟩,Z1569,Z2411,Z3467⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3823,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1103 85),Z1799,Z2753⟩,⟨⟨(R u12 Z473 12),Z3954,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1242 57),Z2009,(R u57 Z2950 57)⟩,⟨⟨Z715,Z4029,Z715,Z715⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3299⟩,⟨⟨Z894,Z4105,Z894,Z894⟩,Z1592,Z2432,Z3524⟩⟩,⟨⟨⟨Z262,Z3861,Z262,Z262⟩,(R u21 Z1141 21),(R u116 Z1854 116),Z2813⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,(R Z1314 u28 28),Z2050,Z3105⟩,⟨⟨Z767,Z4047,Z767,Z767⟩,Z1519,(R Z2351 u42 42),Z3318⟩,⟨⟨Z944,Z4134,Z944,Z944⟩,(R (R Z1632 u28 28) u64 64),Z2485,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4139,Z957,Z957⟩,Z1637,(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,Z1154,(R u101 Z1889 101),Z2829⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,(R Z1336 u122 122),Z2057,(R u57 Z3118 57)⟩,⟨⟨Z775,Z4052,Z775,Z775⟩,Z1530,(R u106 Z2362 106),Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1013 u28 28) u52 52),Z4162,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,Z1656,(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨(R Z352 u69 69),Z3899,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,(R Z1390 u123 123),(R (R u106 Z2168 106) u122 122),(R Z3205 u122 122)⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1553,Z2388,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R u106 Z1753 106),(R u116 Z2692 116)⟩,⟨⟨(R u65 Z446 65),Z3941,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨Z694,Z4016,Z694,Z694⟩,(R Z1445 u76 76),(R u44 (R u12 Z2232 12) 44),(R Z3260 u123 123)⟩,⟨⟨(R Z824 u76 76),Z4093,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1579,Z2416,Z3501⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3829,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1108 85),Z1811,(R u114 Z2790 114)⟩,⟨⟨(R u106 Z503 106),Z3960,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1268 121),Z2028,(R u57 Z3003 57)⟩,⟨⟨Z723,Z4034,Z723,Z723⟩,Z1504,(R u101 Z2316 101),Z3304⟩,⟨⟨(R u114 Z922 114),Z4111,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1599,(R u44 Z2442 44),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4150,Z980,Z980⟩,Z1642,Z2594⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,(R u85 Z1159 85),(R u101 Z1894 101),Z2849⟩,⟨⟨(R Z560 u76 76),Z3982,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1340 u122 122),Z2064,(R u121 Z3143 121)⟩,⟨⟨Z779,Z4058,Z779,Z779⟩,Z1537,(R u106 Z2368 106),Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z4166,Z1021,Z1021⟩,(R u37 (R u1 Z1666 1) 37),(R u116 Z2679 116)⟩,⟨⟨Z395,Z3904,Z395,Z395⟩,Z1199,(R u101 Z1937 101),(R u116 Z2903 116)⟩,⟨⟨(R Z644 u5 5),Z4003,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1421,(R u44 Z2177 44),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z796 12),Z4076,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1558,Z2394,Z3447⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3787,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z455,Z3945,Z455,Z455⟩,Z1229,(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z705,Z4020,Z705,Z705⟩,(R u21 Z1467 21),(R u44 (R u12 Z2242 12) 44),Z3292⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4097,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1584,Z2421,Z3512⟩⟩,⟨⟨⟨Z186,Z3835,Z186,Z186⟩,Z1128,Z1818,(R u114 Z2796 114)⟩,⟨⟨Z512,Z3964,Z512,Z512⟩,Z1282,Z2033,(R u57 Z3013 57)⟩,⟨⟨Z740,Z4038,Z740,Z740⟩,Z1511,Z2325,Z3308⟩,⟨⟨(R u114 Z927 114),Z4126,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1605,Z2470,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4154,Z984,Z984⟩,Z1647,(R Z2618 u52 52)⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,(R u85 Z1169 85),(R u101 Z1901 101),Z2855⟩,⟨⟨(R u12 Z566 12),Z3986,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1364 u28 28),(R u121 Z2102 121),Z3178⟩,⟨⟨(R u12 Z784 12),Z4062,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1541,(R u106 Z2372 106),Z3388⟩⟩,⟨⟨⟨Z87,Z3730,Z87,Z87⟩,(R u116 Z1035 116),(R u101 (R u65 Z1692 65) 101),(R u116 (R u114 Z2684 114) 116)⟩,⟨⟨Z403,Z3909,Z403,Z403⟩,Z1205,(R u101 Z1941 101),(R u57 Z2915 57)⟩,⟨⟨Z651,Z4008,Z651,Z651⟩,Z1427,(R (R Z2219 u108 108) u123 123),(R Z3233 u64 64)⟩,⟨⟨Z807,Z4080,Z807,Z807⟩,Z1562,Z2402,Z3458⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3816,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1083 21),Z1787,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z465,Z3949,Z465,Z465⟩,Z1234,(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨Z710,Z4025,Z710,Z710⟩,(R u85 Z1482 85),(R u37 Z2278 37),Z3296⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4101,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1588,Z2427,Z3519⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3858,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u21 Z1132 21),(R u116 Z1847 116),Z2806⟩,⟨⟨(R u12 Z520 12),Z3968,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1310 u28 28),Z2046,(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨Z757,Z4044,Z757,Z757⟩,Z1516,Z2343,Z3314⟩,⟨⟨Z936,Z4130,Z936,Z936⟩,(R (R Z1629 u28 28) u64 64),(R Z2482 u108 108),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4158,Z989,Z989⟩,Z1652,(R u116 Z2630 116)⟩,⟨⟨Z343,Z3886,Z343,Z343⟩,Z1182,(R u37 Z1908 37),Z2863⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3991,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1375,(R u106 Z2161 106),(R Z3182 u64 64)⟩,⟨⟨(R u12 Z788 12),Z4066,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1545,Z2379,Z3428⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),Z1712,(R u116 (R u114 Z2688 114) 116)⟩,⟨⟨Z429,Z3915,Z429,Z429⟩,Z1218,(R u37 Z1960 37),(R u57 Z2922 57)⟩,⟨⟨(R Z669 u69 69),Z4012,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1435,(R u44 Z2228 44),Z3239⟩,⟨⟨Z817,Z4086,Z817,Z817⟩,Z1571,Z2412,Z3488⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3825,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1104 85),Z1800,Z2767⟩,⟨⟨Z491,Z3956,Z491,Z491⟩,(R u57 Z1245 57),Z2011,(R u57 Z2953 57)⟩,⟨⟨Z718,Z4030,Z718,Z718⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3300⟩,⟨⟨Z897,Z4107,Z897,Z897⟩,Z1595,Z2433,Z3525⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3862,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u116 Z1863 116),Z2814⟩,⟨⟨Z550,Z3974,Z550,Z550⟩,Z1325,Z2051,(R u57 Z3106 57)⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1520,(R u106 Z2356 106),Z3321⟩,⟨⟨Z945,Z4135,Z945,Z945⟩,Z1633,(R Z2486 u108 108),Z3602⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
