import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288670247) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 1108007568553951430) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 69825364451415) (lf 3293467)) (node (lf 122606218076311) (lf 127008023109831) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 62128917192721) (lf 111830139851395718072385586)) (node (node (lf 927837190414786694) (lf 138549740404776) (lf 927837190414786694) (lf 927837190414786694)) (lf 99517816152213) (lf 104576584825608357357961242) (lf 14093884496544902398014)) (node (node (lf 711652314142883974) (lf 131956831289446) (lf 711652314142883974) (lf 711652314142883974)) (lf 17248542897) (lf 9371954918371161129118) (lf 3408183)) (node (lf 10625473221738958618640) (lf 99135754527523827993837576) (lf 15638012073) (lf 3359091))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 5839151123) (lf 8523800679)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 335897) (lf 68725987057741) (lf 17249067233)) (node (lf 1269787) (lf 811075) (lf 1153045214564843680) (lf 3457353)) (node (lf 15100813457) (lf 1794253) (lf 16175177933) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 120960574963860) (lf 2097384)) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810925) (lf 121510330736797) (lf 3326211)) (node (lf 1286173) (lf 13758931077) (lf 61029808365639) (lf 3408215)) (node (lf 12148088997) (lf 15906480325) (lf 8855513644349823500462) (lf 116557896908816)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 1712209) (lf 1007733)) (node (node (lf 918828892453732493) (lf 17046986878) (lf 918828892453732493) (lf 918828892453732493)) (lf 434227) (lf 1108007568553853078) (lf 14020088509751603462204)) (node (node (lf 5838675991) (lf 15772336214) (lf 5838675991) (lf 5838675991)) (lf 4228341791) (lf 105785658223678075989245982) (lf 3326241)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 15638257833) (lf 3408231))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 114912724066449) (lf 2023603)) (node (node (lf 97317584773257) (lf 109963242962996) (lf 97317584773257) (lf 97317584773257)) (lf 99517749035156) (lf 16846151899) (lf 141304358985967)) (node (node (lf 2214797335) (lf 16108052592) (lf 2214797335) (lf 2214797335)) (lf 17248526497) (lf 106389051217826615441096736) (lf 3227961)) (node (lf 88521357598865) (lf 128107132035271) (lf 876643) (lf 3252619))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 14698602707) (lf 974951)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 4094124059) (lf 68725718556701) (lf 17249050849)) (node (lf 10404224882845128286226) (lf 1859779) (lf 1892579) (lf 3244363)) (node (lf 417827) (lf 1925327) (lf 1957999) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 14227767331) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 1761367) (lf 8389615675)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 12685107381) (lf 9298167940976811278492) (lf 3449251)) (node (lf 85837127663781805736230924) (lf 47834058006599) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 11611185285) (lf 15906480269) (lf 62129856946257) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 1044928033423917192) (lf 53331750412305) (lf 1007735)) (node (node (lf 43432789811215) (lf 109962437656616) (lf 43432789811215) (lf 43432789811215)) (lf 837768498751226002) (lf 48934106603545) (lf 1153060609606910172)) (node (node (lf 5838659591) (lf 126458870415456) (lf 5838659591) (lf 5838659591)) (lf 12819325087) (lf 123710025162911) (lf 3195179)) (node (lf 18144022470673) (lf 57729259987013) (lf 1974505) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 132506252353681) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 126455917625396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 516135) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (node (lf 2214797321) (lf 17047576702) (lf 2214797321) (lf 2214797321)) (lf 140750240579744) (lf 12986944727638820388896) (lf 3350935)) (node (lf 15100813471) (lf 936859236700815496) (lf 1925347) (lf 3375485))) (node (node (node (lf 40134925950981) (lf 131951999451166) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 102762974726248130400632900) (lf 2023639)) (node (node (lf 46732801155093) (lf 1925187) (lf 46732801155093) (lf 46732801155093)) (lf 12819325083) (lf 121510733455517) (lf 17248952545)) (node (lf 120407194837147) (lf 11953832472922519257092) (lf 15906414757) (lf 3359055)) (node (lf 1466531) (lf 7315529805) (lf 69826572574799) (lf 86871082516496))) (node (node (node (lf 110512261111941) (lf 15033172003) (lf 110512261111941) (lf 110512261111941)) (lf 97318524493969) (lf 103367511432038939215151174) (lf 16980599003)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021045) (lf 53332690034775) (lf 3178765)) (node (lf 121508719730837) (lf 56629748359175) (lf 128108608413863) (lf 3211615)) (node (lf 6912548903) (lf 7449862223) (lf 13577312605488510795824) (lf 85772107743256)))) (node (node (node (node (lf 1409392645) (lf 10940022812) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 53331750395921) (lf 1007667)) (node (node (lf 113810124972175) (lf 126455112319016) (lf 113810124972175) (lf 113810124972175)) (lf 4094074901) (lf 53332287332425) (lf 1153060608667254972)) (node (node (lf 118208171548823) (lf 138553498501216) (lf 118208171548823) (lf 118208171548823)) (lf 17114325151) (lf 122609976598687) (lf 3375413)) (node (lf 18143888220177) (lf 57729796874309) (lf 1908905) (lf 3408241))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 5839167571) (lf 8389566549)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 4228177943) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 87971199107220) (lf 1597507) (lf 141302345474257) (lf 3342663)) (node (lf 10805813393) (lf 647245) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 11275624488) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 102762974726246480931749908) (lf 17181884648)) (node (node (lf 83417800140907063963435012) (lf 16107724912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3187075)) (node (lf 981871590655615122) (lf 14295834821) (lf 129757540286628) (lf 3473749)) (node (lf 99517413531813) (lf 14832771277) (lf 110620845065368920025317422) (lf 98965710602256))) (node (node (node (lf 110512261243017) (lf 1925155) (lf 110512261243017) (lf 110512261243017)) (lf 11879686289) (lf 103367511432038939215052822) (lf 9372081034554964132026)) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (lf 12684992669) (lf 53332690001951) (lf 3375385)) (node (lf 86441664369572614550765582) (lf 118211393167559) (lf 9076870067985174806694) (lf 3440993)) (node (lf 127004935774343) (lf 14966989007) (lf 132507057856689) (lf 92369177608216))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 3288670217) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 16174686353) (lf 999917328870719638) (lf 14020088513050675347516)) (node (node (lf 2080579607) (lf 123159664394326) (lf 2080579607) (lf 2080579607)) (lf 139100905971869) (lf 69825364418639) (lf 3375389)) (node (lf 105014032031887) (lf 118211393151111) (lf 62129453998121) (lf 3228003))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 132506252353743) (lf 2056439)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 963857191810515078) (lf 138553901154406) (lf 963857191810515078) (lf 963857191810515078)) (lf 17248542881) (lf 9371950412022486253726) (lf 3473719)) (node (lf 88521357631641) (lf 99135754527527676485877768) (lf 1925227) (lf 3391859))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 14430150867) (lf 8523800663)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (lf 3557105689) (lf 53332555702301) (lf 2105599)) (node (lf 17044376608787) (lf 1614019) (lf 1153045214430625952) (lf 3490121)) (node (lf 1335331) (lf 1925325) (lf 16980484301) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 117112082825364) (lf 2056315)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 139103053717661) (lf 3350935)) (node (lf 33537051025429) (lf 14295801989) (lf 61029808365607) (lf 3424599)) (node (lf 11342749829) (lf 13758931085) (lf 9372026984762365821102) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 53331750412361) (lf 958563)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 417811) (lf 9076798001593970114710) (lf 141304224653501)) (node (node (lf 5838659603) (lf 131955757547606) (lf 5838659603) (lf 5838659603)) (lf 8523341883) (lf 123710025195679) (lf 3375401)) (node (lf 8191210140627843104910) (lf 8486466157489704943750) (lf 16175145191) (lf 3424615))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 132506252353741) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 116560312827956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 14967070875) (lf 141304358953199)) (node (node (lf 1677910025) (lf 16912449643) (lf 1677910025) (lf 1677910025)) (lf 17248428193) (lf 12986944728738600517664) (lf 3309881)) (node (lf 10805829785) (lf 128106595147913) (lf 1007723) (lf 3449251))) (node (node (node (lf 1122313) (lf 126454441230366) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 14430134419) (lf 974935)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 8254890043) (lf 123709890978005) (lf 2105597)) (node (lf 10404369013426501148690) (lf 1613893) (lf 15906709701) (lf 3260747)) (node (lf 811043) (lf 1794243) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 110510650499205) (lf 14228414548) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 48934106488855) (lf 8523833435)) (node (node (lf 117108525703317) (lf 13422649416) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 9298154428528259072156) (lf 3547567)) (node (lf 121506840682651) (lf 56630151028807) (lf 108203214755541699262988326) (lf 3391835)) (node (lf 12148056197) (lf 6376005711) (lf 13577312605488510992464) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 53331750395977) (lf 974931)) (node (node (lf 87420906365063) (lf 116559507521576) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 53332287348809) (lf 1153060609606910140)) (node (node (lf 87421443301523) (lf 15033262176) (lf 87421443301523) (lf 87421443301523)) (lf 17114325179) (lf 123710025097375) (lf 3244331)) (node (lf 53328528793629) (lf 48933703852103) (lf 16175145161) (lf 3211631))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 8855378520966094717072) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 12080472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 516119) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 84628054144109948558278664) (lf 138554572243056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1153025970829394080) (lf 123710025212113) (lf 3547567)) (node (lf 88521223381137) (lf 1044945627757707400) (lf 2056427) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 102762089264516544363790356) (lf 17114783959)) (node (node (lf 46731190509573) (lf 1597547) (lf 46731190509573) (lf 46731190509573)) (lf 16845889723) (lf 123709890928845) (lf 2105585)) (node (lf 102814874558611) (lf 117111747322053) (lf 129757943185604) (lf 3375445)) (node (lf 1859747) (lf 7315497029) (lf 69826572574767) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 15033720928) (lf 92919001391241) (lf 92919001391241)) (lf 11879702673) (lf 103366625961301253300994070) (lf 16980598971)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (lf 12685058221) (lf 69825498701915) (lf 3522833)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 9076870068535266394310) (lf 3318163)) (node (lf 6912598055) (lf 7449731087) (lf 13577312605488242360368) (lf 86871619387416)))) (node (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 62128917192777) (lf 811091)) (node (node (lf 96217938911367) (lf 11275165736) (lf 96217938911367) (lf 96217938911367)) (lf 93091568025196665124454420) (lf 53332287332377) (lf 2089087)) (node (node (lf 118207768879239) (lf 139653010145376) (lf 118207768879239) (lf 118207768879239)) (lf 140200551768223) (lf 140202699579551) (lf 3391797)) (node (lf 53328528777241) (lf 57729796874249) (lf 15638012073) (lf 3441009))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 6107603027) (lf 8389566517)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 11437512784544167936022) (lf 53332555767885) (lf 17249067261)) (node (lf 84122707067016) (lf 565315) (lf 141302345375905) (lf 3375433)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 13429734148749316948012) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 102762974726248130400518164) (lf 17181884648)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 123709890863261) (lf 3227907)) (node (lf 981886983952629915) (lf 117111478853765) (lf 129757942939812) (lf 3490133)) (node (lf 95119098552453) (lf 15906513101) (lf 140203907735727) (lf 9664225296))) (node (node (node (lf 7379454313395251101828) (lf 1335403) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16174686381) (lf 103367511432038389123694614) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 15772319828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16980091053) (lf 69825498701903) (lf 3408153)) (node (lf 88521357615255) (lf 113812943986823) (lf 1908841) (lf 3473761)) (node (lf 783718705347707014) (lf 16040730831) (lf 141303419347121) (lf 98966247473176))))) (node (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 7046832169) (lf 14966972559) (lf 9445818463007429755056)) (node (node (lf 918820095555379332) (lf 16912769148) (lf 918820095555379332) (lf 918820095555379332)) (lf 8855234388183685070992) (lf 1108007568553951382) (lf 14020088513050675216444)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 9298010295745849426076) (lf 69825364418591) (lf 3522845)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 1908967) (lf 3342691))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 123709085573265) (lf 2023651)) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (lf 103366241173668) (lf 14832853203) (lf 14093884494345342271550)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (lf 12685025441) (lf 1843297) (lf 3506487)) (node (lf 88521357631633) (lf 99135754527527676485861384) (lf 893035) (lf 3473779))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 14698586323) (lf 1040503)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 171527303921688) (lf 68725987057693) (lf 17249067249)) (node (lf 32437673631771) (lf 1630403) (lf 1859683) (lf 3162443)) (node (lf 303139) (lf 1695939) (lf 16980484269) (lf 3441023))) (node (node (node (lf 110512261111943) (lf 13422362659) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 117110136283283) (lf 117661166649416) (lf 117110136283283) (lf 117110136283283)) (lf 68723570745373) (lf 8265136760400524181660) (lf 3391749)) (node (lf 33537319477269) (lf 7822338331541218279556) (lf 56631493189671) (lf 3473751)) (node (lf 99517413499013) (lf 15906611405) (lf 9372022478413690945710) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 62127843434569) (lf 958547)) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 53332287348821) (lf 141304224522429)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 8523341871) (lf 123710025162959) (lf 3457321)) (node (lf 8191210140627843072142) (lf 1646665) (lf 15638257865) (lf 3457383))) (node (node (node (lf 13221666949) (lf 10469859356) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 132506252353737) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 117659824472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 14698569883) (lf 141304358887647)) (node (node (lf 2214797333) (lf 16913358972) (lf 2214797333) (lf 2214797333)) (lf 104466222547104) (lf 12986944728738600452128) (lf 3326265)) (node (lf 123705863954585) (lf 128106595131529) (lf 1941739) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 10604077086) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 8043744303020015894674) (lf 2089207)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 139103322218715) (lf 17249050865)) (node (lf 87421711769747) (lf 46734412161093) (lf 15906709669) (lf 3293515)) (node (lf 1351843) (lf 1925339) (lf 62129856897103) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 14362001443) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 47834326425623) (lf 8523833403)) (node (node (lf 99516071190661) (lf 15772221512) (lf 99516071190661) (lf 99516071190661)) (lf 16980091067) (lf 9298167940976408625308) (lf 3383707)) (node (lf 103914386186389) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3440987)) (node (lf 6641602578041397330052) (lf 5436465167) (lf 13577312605488510992432) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915941000) (lf 62127843418185) (lf 1007715)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 33538661834773) (lf 53332287348761) (lf 1153060609606779068)) (node (node (lf 118207768879251) (lf 15772418144) (lf 118207768879251) (lf 118207768879251)) (lf 12819226783) (lf 140202833862815) (lf 3309867)) (node (lf 53328528793625) (lf 57729796874311) (lf 16175145129) (lf 3285391))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 1204243) (lf 15772057652) (lf 1204243) (lf 1204243)) (lf 319511) (lf 53332555817045) (lf 9445881521099197104318)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (lf 140750240481440) (lf 141302345490653) (lf 3178821)) (node (lf 10805813401) (lf 1044949476249747592) (lf 1941613) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (lf 11879702671) (lf 102762974726248130400632852) (lf 16577781975)) (node (node (lf 46732801187861) (lf 1925315) (lf 46732801187861) (lf 46732801187861)) (lf 12550824091) (lf 139103322218709) (lf 2105569)) (node (lf 120407060603027) (lf 13758963909) (lf 129757943185572) (lf 3391829)) (node (lf 1351717) (lf 5167947789) (lf 69826438291535) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 15435874339) (lf 110511187435657) (lf 110511187435657)) (lf 16174686383) (lf 103367511432038939215151126) (lf 17114816731)) (node (node (lf 117108525670533) (lf 117661971955796) (lf 117108525670533) (lf 117108525670533)) (lf 12685058205) (lf 53332690001999) (lf 3178773)) (node (lf 1302559) (lf 56630687883271) (lf 9076870068535266394278) (lf 3375457)) (node (lf 6912532487) (lf 100949364644900102929432590) (lf 13577312604388730732592) (lf 10200834072)))) (node (node (node (node (lf 78582687194285503361908741) (lf 98966515908636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417379) (lf 53331750363153) (lf 811059)) (node (node (lf 113810124955783) (lf 15771959336) (lf 113810124955783) (lf 113810124955783)) (lf 103915996995749) (lf 48933972287513) (lf 14093884496544902529118)) (node (node (lf 118208171532435) (lf 15435915366) (lf 118208171532435) (lf 118208171532435)) (lf 1144019321196232862) (lf 9371954918371161194702) (lf 3506485)) (node (lf 53328528777233) (lf 99135754527527676485877828) (lf 16175145161) (lf 3457393))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 5704933395) (lf 7852433461)) (node (node (lf 10403094675) (lf 13422362691) (lf 10403094675) (lf 10403094675)) (lf 434217) (lf 68725987057749) (lf 17249067261)) (node (lf 87971199107208) (lf 581699) (lf 1153045214564942032) (lf 3408201)) (node (lf 10805780625) (lf 1695949) (lf 13429788191944845393964) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 12080930868) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 121510330671253) (lf 2097398)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 68723570860085) (lf 139103322218653) (lf 3252619)) (node (lf 981886983818403986) (lf 13490495621) (lf 1892455) (lf 3539285)) (node (lf 11611218085) (lf 14027432077) (lf 140203773452495) (lf 13087408144))) (node (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 11879653521) (lf 122609976631447) (lf 68727732019261)) (node (node (lf 7822122132367603810436) (lf 131955623329876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16980091037) (lf 53332689936415) (lf 3522841)) (node (lf 122606352326811) (lf 127008023060679) (lf 62129454243913) (lf 3490145)) (node (lf 1035923583015338118) (lf 14966972615) (lf 141303419117745) (lf 10201096216))))) (node (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 16040714383) (lf 974965)) (node (node (lf 918828891648401540) (lf 17046683683) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 1108003719927611542) (lf 14020088513050138345532)) (node (node (lf 1677910023) (lf 14362173526) (lf 1677910023) (lf 1677910023)) (lf 1564735) (lf 105785658228184424664121374) (lf 3522847)) (node (lf 8191075032088930599054) (lf 7896134315035445444742) (lf 15638257865) (lf 3359079))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 132505178579145) (lf 2023635)) (node (node (lf 82209907429036952849055752) (lf 13087703092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241173652) (lf 14832853147) (lf 115457101795695841518534718)) (node (node (lf 18143619768341) (lf 16107044971) (lf 18143619768341) (lf 18143619768341)) (lf 17248526513) (lf 12986944728738600517712) (lf 3522871)) (node (lf 10805829789) (lf 128106595147973) (lf 909419) (lf 3506547))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 14295916691) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 68725718556749) (lf 17249050865)) (node (lf 50029859676187) (lf 1728707) (lf 13060772241828601151522) (lf 3195211)) (node (lf 319523) (lf 1794255) (lf 9298240007368015970476) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 13423108168) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 120960574849172) (lf 8389615707)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (lf 11658617006051033448476) (lf 9298167940976811344028) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 12148121765) (lf 14832738445) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 62128917192783) (lf 958515)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 48934106603593) (lf 139104127525053)) (node (node (lf 5838725143) (lf 139652339056726) (lf 5838725143) (lf 5838725143)) (lf 8523341855) (lf 140202833862871) (lf 3162411)) (node (lf 1318945) (lf 44535120453701) (lf 15638257833) (lf 3506535))) (node (node (node (lf 13221798021) (lf 15771861020) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 123709085524113) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 516147) (lf 16846119067) (lf 9445881521099734106334)) (node (node (lf 1677893641) (lf 17046683755) (lf 1677893641) (lf 1677893641)) (lf 140750240579760) (lf 12986944728738332016672) (lf 3178813)) (node (lf 10805829777) (lf 1044949476249747652) (lf 1958123) (lf 3219847))) (node (node (node (lf 40133315338245) (lf 15771877406) (lf 40133315338245) (lf 40133315338245)) (lf 7449468943) (lf 1744981) (lf 2023655)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 12685107355) (lf 139103053766869) (lf 17249050849)) (node (lf 102815008792731) (lf 46734143692805) (lf 15637979301) (lf 3342667)) (node (lf 1368227) (lf 1053962173398220994) (lf 62129856897071) (lf 85771570872336))) (node (node (node (lf 110511187370117) (lf 14362632278) (lf 110511187370117) (lf 110511187370117)) (lf 11879702697) (lf 52232641372183) (lf 17114833147)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 103916399665309) (lf 1826911) (lf 3457287)) (node (lf 121506572181645) (lf 47833655336967) (lf 108203214782563297027211302) (lf 3490139)) (node (lf 1368103) (lf 5302181903) (lf 111225344864161882050265136) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 483373) (lf 62128917192781) (lf 1007699)) (node (node (lf 96217938927759) (lf 123156577386536) (lf 96217938927759) (lf 96217938927759)) (lf 4094074917) (lf 48934106505241) (lf 1139548160517701820)) (node (node (lf 87421443301511) (lf 131956428636256) (lf 87421443301511) (lf 87421443301511)) (lf 17114325167) (lf 140202699579599) (lf 3326251)) (node (lf 53328528793617) (lf 44535120453641) (lf 1908937) (lf 3375473))) (node (node (node (lf 79187223900077411688054791) (lf 10603487262) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686285) (lf 1728595) (lf 1126035161941164210)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 4228276247) (lf 53332555816989) (lf 9445881518900173848766)) (node (node (lf 720660063086346376) (lf 139654889193596) (lf 720660063086346376) (lf 720660063086346376)) (lf 140750106263712) (lf 141302345490641) (lf 3342661)) (node (lf 123705863938201) (lf 1044949476249731208) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 11274616867) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 102762974708232082422267924) (lf 17249001705)) (node (node (lf 46732801122309) (lf 16107044931) (lf 46732801122309) (lf 46732801122309)) (lf 16845856923) (lf 123709890928797) (lf 3162371)) (node (lf 837756402579759250) (lf 112713432342661) (lf 127558517031076) (lf 3424597)) (node (lf 29140078338053) (lf 14027432133) (lf 69826438291503) (lf 92368640737296))) (node (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 11879686313) (lf 103367511405016791359471638) (lf 17114816699)) (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (lf 16980091061) (lf 69825498701911) (lf 3227925)) (node (lf 86441664369572614550798358) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 3408225)) (node (lf 96218610196615) (lf 14027448519) (lf 132507057856721) (lf 10939990040)))) (node (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 62127843385361) (lf 679987)) (node (node (lf 113811198828687) (lf 131952670539816) (lf 113811198828687) (lf 113811198828687)) (lf 103915996995733) (lf 53332287234073) (lf 14093884496544902529086)) (node (node (lf 118208171532423) (lf 15772467302) (lf 118208171532423) (lf 118208171532423)) (lf 17248542909) (lf 8265145767599913156766) (lf 3522869)) (node (lf 53328528744465) (lf 99135164195684672269221896) (lf 16175145129) (lf 3482023))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 6107619411) (lf 2023543)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (lf 434201) (lf 53332555767837) (lf 17249067249)) (node (lf 87971199090824) (lf 680003) (lf 1153045214564941984) (lf 3424585)) (node (lf 15100813465) (lf 1679555) (lf 16980517101) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 120960574963908) (lf 2015464)) (node (node (lf 117108257235091) (lf 17046683715) (lf 117108257235091) (lf 117108257235091)) (lf 68723570860061) (lf 139103053717709) (lf 3293443)) (node (lf 981886983952621714) (lf 14295867589) (lf 57731273482279) (lf 3359063)) (node (lf 99517145063557) (lf 14832738501) (lf 9372026984762366017742) (lf 109960827043856))) (node (node (node (lf 9887797121270329483268) (lf 16107044899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16174686377) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 138552693194836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996946589) (lf 69825498701855) (lf 3277083)) (node (lf 105014032031895) (lf 118210990497927) (lf 62129454243881) (lf 3514795)) (node (lf 1384489) (lf 16040714439) (lf 9445818464107210014896) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e61b6849308e1 0x24ee02d80670029 0x24f607981df0559 0xc3c49fc6650d41) (w 0x10e423a49418c8a 0xc4c18b822a9287 0x184c30b86a08627 0x18c0378014928b)) (q (w 0x11e43098472928f 0x21e1f1808688e7 0x120223cc2f5054d 0x1d7a4a4c6530a2e) (w 0x11cc39d894b8f82 0x25361b685810742 0x1eca4a7c4ff1281 0x254e3bb89518f6a))) (q (q (w 0x255e29589558d02 0x1a7a050c2630141 0x18b435749598b96 0x142c1e7495b8c4e) (w 0x18b4230495d8a26 0x123c22a495f8d22 0x194c24249618872 0x524b2c11912c7)) (q (w 0x1efa4b3c0dd01da 0x25ae3d889698f82 0x190c28286850d42 0x45c00a496d8cca) (w 0x43c23b496f8226 0x10e4325848f12e3 0x120c313848892e7 0x3e41ad84628907)))) (q (q (q (w 0x25d64a887988913 0x22e24bbc5eb0d02 0x1a424bcc8b70b7e 0x1a4a4bdc8b90d96) (w 0x25f647f82f70d96 0x25fe36586d51231 0x188c34849818cc2 0x2616365865d1307)) (q (w 0x8aa4c3c1ad0279 0x4f24c4c311062a 0x1af434a498b8356 0x3c4230498d8cde) (w 0x26462d08660931f 0x1f043a949938d92 0x1b2c49b49958ebe 0x1ebc3a349978d86))) (q (q (w 0x6fc0d588489333 0x26324cec13d1337 0x1f043ba499f85ee 0x14bc4d1c7bf1343) (w 0x1bb43d08620934b 0x1e8635d86608ddb 0x1d924d3c31b0455 0x1d524d4c78d0f3e)) (q (w 0x26b63bb89ab8f6a 0x14a24d7c5971001 0x166c2a949b18eea 0x1d7e4d0875e9367) (w 0x1d7c23849a18a52 0x1df63bf877c936b 0x26e63e489b78a5a 0x1a724ddc7ab0ead))))) (q (q (q (q (w 0x1a824dec4710c2e 0x19bc34949bf8566 0x270e0da88149383 0x20924e2c59d0cc1) (w 0xa9a4e3c81d01e2 0x9dc11549c98c52 0x1934328890e9397 0x224c078888a939b)) (q (w 0x238c07888a8939f 0x274e3e0879693a3 0x3c448049d58f0e 0x3c447e49d79176) (w 0x1dcc3a649d9916e 0x276e10c83bb0e2a 0x23944eec6510cb9 0x278621b848693bf))) (q (q (w 0x26f24f1c28f054d 0x197a1f7c3ef07e6 0xbdc34a49bd8b42 0x114c306845a93cb) (w 0x6ac18c833488a7 0x864371871688b7 0x20940da813c8e2f 0x27a6221846093cf)) (q (w 0x8aa4f5c3030d29 0x146c4b249ed8ce6 0x14b44d1894092cb 0x3a407588aa93df) (w 0xf5c1da49c7938e 0x8cc11549f18766 0x1c6e3da871a93e7 0x1d6a4fac79f0eb1)))) (q (q (q (w 0x6fc457475b8efe 0x6dc0d1884893ef 0x7340e782108347 0x134c26583ce93f3) (w 0x27ee11c822a8997 0x1e1a4fec3150622 0x1c5410c49ff8f82 0x2806326865c8e2b)) (q (w 0x84a4e9c9d30f7d 0x9fc19a41f983f2 0x28164a284749407 0x4fa503c26f0425) (w 0x52504c1b501d2 0x454420c8391082 0x211a505c1190236 0x282c43788c712de))) (q (q (w 0x21ac4b788449417 0xbf419b4a0d9186 0x13143424a0f836a 0x284e1ac84629423) (w 0x15c450ac64f0cbd 0x285e0ce852c8ae3 0x1a1250cc0750279 0xd8c2314a1b8966)) (q (w 0x23c424c88fe943b 0x22a424c88aa943f 0x288e1ed85529443 0x289640084991005) (w 0x224a513c6c31201 0x4fa514c8910932 0xf842e34a2b81ce 0xff4255851c945b)))))) (q (q (q (q (q (w 0x1da228ec18d030a 0x28be393847b0dd6 0x1d8a518c3590aad 0x28d63e28a338f56) (w 0x1eac39f4a3788e2 0xe8c51dc7791473 0x1f3251fc52f147b 0x1ea436d4a4180ae)) (q (w 0x291600087131487 0x171a523c34b0aa5 0x29262a98557047a 0x171c11c823d0429) (w 0xbc4180822a9497 0x4521874885e3 0x25542934a438776 0x1b9c3d98684949b))) (q (q (w 0x29464a98684949f 0x13dc2384a538a62 0x1cf252bc64314ab 0xe7452cc7550f6a) (w 0x1a6034821494b7 0xa9252ec5c30aa9 0x268c3504a5f83ce 0x1b8637186e094c3)) (q (w 0x155c11c85fb1459 0x17ee0f08555042a 0x149a0fdc1cf03f5 0x13fc371c7c90efa) (w 0x291c2284a2d929e 0x298e3bf8766948f 0x192c23847258e4a 0x1b6439a835094cb)))) (q (q (q (w 0x299e07089e28e6b 0x1152338c6710c6d 0x29a631e84bf01aa 0x1a12535c64f0cb5) (w 0x254c2984a6d8cca 0x14aa538c68114df 0x26b429549b5936a 0x1ba43db868094e7)) (q (w 0x2992374c4550eae 0x106c2984a658872 0x29de21c845494eb 0x14aa53cca510a55) (w 0x19dc1154a7b8ebe 0x29fe3bf874294fb 0x262237ec6eb0df9 0x69c19b833505f2))) (q (q (w 0x2a0e210852e9503 0x114c542c9bb0f6d 0x155c2da834b0d02 0x2543c6390aaa) (w 0x295236dc6dd0db6 0x10e43218455132a 0x295616d86848dbb 0x16ea1e9c3d30d01)) (q (w 0xeec3a286d90f22 0x2a2e37587269513 0x2a362988a3b073d 0x2a3e20d85830745) (w 0x1bac38f4a9180b2 0x1c7e52282188dd7 0x862522ca3b0a61 0x1d241dd47138e26))))) (q (q (q (q (w 0x2a4e174822a8e93 0x1ecc22886170d09 0x1e72373c6e70eaa 0x1e763bd87558f3e) (w 0x1d0254ac6cb0cb5 0x30c1484a978f3e 0x106c21087de8523 0x2a6e02a87d69533)) (q (w 0x1bea54ec5c50aa9 0x12ec22846fb9356 0x1b6436b8000953f 0x20cc25f84548db3) (w 0x439a86d69543 0x1cd616088a08daf 0x115253ec5b314f9 0x6bc19646fb8df6))) (q (q (w 0x2a9616088a29547 0x29ee27b8a7b14ad 0x295a553c66f0d61 0x12cc2304aa98872) (w 0xd8c2ab4aab8192 0x2abe187896c955b 0x2ac608084ef0909 0x14ba559c083015d)) (q (w 0x2ade2398ab58ebe 0x228a55cc35908bd 0x1b7255dc89509ee 0x2b255ec63d097e) (w 0x35455e4abf80ce 0x2b0603980b0957b 0xe8a561c0c90271 0x64c53c4ac58096)))) (q (q (q (w 0x1212563c63b05c6 0xb5431b4ac98886 0x1d7c2934acb85ae 0xeec4cc8770959b) (w 0x1d409f45098a12 0x2060408abe9333 0x61a55fc079027d 0x40423b4acf829a)) (q (w 0xaec392847695a3 0x44c0ae47258c96 0x2a4a569c18d0316 0x7ac1544a9385e6) (w 0x2b061408ac095ab 0x2b5e2ab83e10aa9 0x2584542ca850d09 0x18ec17180d50992))) (q (q (w 0xc3c087872495b3 0x2b762cb866095b7 0x165c32f4adf8daa 0x159c30a86a695c3) (w 0xdb4282847295c7 0x186c2b34ae5892e 0x2a4a574c47715cf 0x2bae19a833104e6)) (q (w 0x33c576c4c912c1 0x1974313845e95df 0x15341524af189aa 0x197431186290d26) (w 0x9e41894af38cc2 0xa9257ac331066e 0x8e4349862f0466 0xcc40f3898895ef))))))) (q (q (q (q (q (q (w 0x107c1d14af9854a 0x1324542845495f7 0x1a72542c6390cca 0x132422a4afd8b96) (w 0x5140a389da95ff 0x2c0e4e985f29603 0x1eac3e24b058d3a 0x2c2636a865c960f)) (q (w 0x193c2c285490aed 0x2c3636a89dc9617 0x265422a4b0f915a 0x14c3ef4b119286) (w 0x18e4577405380b2 0xbdc4968a9295df 0x2c563bf878e9627 0x8aa58bc5850cb5))) (q (q (w 0x22da58cc2eb05f2 0x1bec0994b1b8b22 0x2c762cb83b48df7 0x15b458fc9a908ed) (w 0x1d0e58a87429643 0x2c5a58ac0cf1509 0xffc2f14b238c9e 0x17542eb89da964b)) (q (w 0x2c9e30d856a8baf 0x1e6a594c58d0cbd 0x14044ed479b8f56 0xf442dc830b061a) (w 0x17b434f869d07d6 0x1eac3cb87c50be6 0x15b43c3878b0f82 0x172c320866503e2)))) (q (q (q (w 0x2cae0f7856887d7 0x2cb62b3861b08f5 0x11da597c03d0279 0xdb42478961132a) (w 0xaa24cac4390c8e 0x2cc6076813f0042 0x25ba599c5051281 0x11ea59ac1ad1662)) (q (w 0x1c8c3b282bb0c3e 0x1a9c30c82ba8c3f 0x1eac3cf87c50e46 0x259a30cc78b0f1a) (w 0xfac40847238072 0x2cde13a833492cf 0x2be41798a931312 0x1e3c2b54b398362))) (q (q (w 0x1d9e3b3861d0efe 0x1a1259dc6d50cc1 0x1d9c3924b3d8992 0x2be2392c64708ee) (w 0x1d9e0d8898905e6 0x15b42e58591101d 0x141430f4b3f8af6 0x203a30fc30f021e)) (q (w 0x2be459c82f712ce 0x1e7c30f87f30362 0x15ec36a8b3f0f1a 0x203440587fd0fee) (w 0x259e0f888130fea 0x1fec4b3836d135d 0x19343288805057a 0x2cec58486290c7e))))) (q (q (q (q (w 0x2ce62cb88f092cf 0x1ccc30e87270575 0x2ccc30c87cb0ad2 0x2cfe187810f0a0a) (w 0x6340c2850b02b9 0x142e19a80dd04aa 0x210c59a87670272 0x22fc476822b167e)) (q (w 0x15ec36a8b390b2e 0x172c31f8629037e 0x2d0e2cb88669683 0xbd417482f31682) (w 0x25745694b4185ee 0x6fc4c4833504aa 0x165c4544ad38456 0x210a5a0cb41168b))) (q (q (w 0x2ce44768af9167e 0xa940e6859715e6 0x1b542e58b41168a 0x18fc31481bf0af6) (w 0x165c2c888ee9683 0x2d1e17b8af2968b 0x7c41b68b411689 0xe4c1c784509693)) (q (w 0x1d5c2b485f30c36 0x1ed43d587890f32 0x17ca1c7c7b30f6e 0x1c2c3cb8207072e) (w 0x75434f87bf0f82 0x18a419882a5060e 0xe3c34243938c7e 0xaa21c7c6390992)))) (q (q (q (w 0x1c2e23183978a9e 0xe3c47a875781e2 0xe4c16d82f5104e 0x15ec332859713be) (w 0x194431f86290c4e 0x2d1c486438f8b96 0x22b42c8890b071e 0x19440df86d51692)) (q (w 0x165c479438f83e2 0xe3c487836d0727 0xb044b38b3b057a 0x1e2a1c7c6510c9a) (w 0x13bc2a04799960e 0x1d8456847bf8812 0x1ecc06487b50272 0x10e43328685150a))) (q (q (w 0x1efc34e47b38c72 0x199458247bf8be6 0x2b463b2847093bf 0x2c165a0848f14c9) (w 0x26144c7890d12fa 0x1944313862312f6 0x15b43c6879f0eca 0x25ee2bd863f0b96)) (q (w 0x262c09c87230319 0x187c4298b350ece 0x22e4442892d11ba 0x22aa391c1bf121a) (w 0x1a4c17b8b0f160a 0x25ec299872309aa 0x194431486230daa 0x16d43c6879f0eca)))))) (q (q (q (q (q (w 0x1f043cb84090bde 0x18fc2e5856d0f0e 0x187c41e45338af6 0x229c45a8b0f15a6) (w 0xbdc17d82ed10ba 0xf6426e84cd0d26 0x14cc277853f0e46 0x1b5420485ef0b6a)) (q (w 0x19443148623037e 0x1f043cb878d0f3e 0x18fc2e5856d0f0e 0x257441e45338af6) (w 0x187c5a388a7116a 0x15b43c6879f0daa 0x17be2bd863f0b96 0x17bc391cb471159))) (q (q (w 0x17be32886d509b2 0xf941ef82a30ab1 0x2cd457c895d0272 0x24b446e861f10a6) (w 0x17bc48688b9110a 0x1e7c29985410a86 0x1b542e5856d0f1a 0x18a431281bf0af6)) (q (w 0x24da299c6510c7e 0x17be36a88bb168e 0x26224aec6d5168d 0x25ee198833704f6) (w 0x1e324bec95d1635 0x16444994ad38f3e 0x17bc299897d160b 0x28bc15d45338c9a)))) (q (q (q (w 0x1e342b5861d0c36 0x141430f830f0f3e 0x16444858935021e 0x1944326863f0af6) (w 0x142c54945ef83e2 0x1d9c09c82f505d2 0x2144285cb3515f2 0x16440df892911b2)) (q (w 0x17be31486d50bde 0x234448483eb1261 0x1efa2d1c5a310f2 0x1f043d587970f8a) (w 0x172c2b687870f16 0x6fc28547878cca 0x1d944b989008a17 0x153c3cf88f308c6))) (q (q (w 0x754103870d0b2e 0x15ec09f82a90096 0x13244ca8392840f 0x3a44eb88350c72) (w 0x215408782070192 0x1e1c470890f0a16 0x15ec36a85ef0b46 0x18fc3148627037e)) (q (w 0x81e0f886510c9a 0x21bc1f585911101 0x70c430887b1112 0x1944326857b040e) (w 0x22ec1f58b1a840f 0x216c45288b3161e 0x7c415e8533040e 0x2cec2bd864d071e))))) (q (q (q (q (w 0xe2a103c2c112ce 0xd5c00183b108fe 0x13ac07f83bd077e 0x4fc25180bb02e2) (w 0x1d42a08543027a 0x1bc5154171885e 0xe4e15e88ba871f 0x25b2047c08f1601)) (q (w 0x19721f5c2e30992 0x118a103c6d5040e 0x1d5c45844eb8a9e 0x19743138629057a) (w 0x165c47445338cc2 0x1eac3b18475091e 0x14140878b330f8a 0xaf4458850b1096))) (q (q (w 0x194449289050872 0x21dc314863f0c9a 0x23e433088cf123e 0x1b5432e86d50a66) (w 0x257415e88b08a17 0x81c404850b1246 0x141442942078582 0x4e2299c90d126e)) (q (w 0x197a2d1c13d003e 0x1c3632785ef8b0a 0x81a3b1c58b0cc1 0x1e6c39f42078e1a) (w 0x1e1e12883348e7f 0x1e6e1798a931312 0xcc419b82791311 0x9cc04b82648f7f)))) (q (q (q (w 0xbcc549879b1312 0x9e419b479b8f7e 0x2bac18b83131526 0x10b42c9860292cf) (w 0x135426e80fc92fb 0xc00586cf0d2a 0x2be651a8942945f 0x2c1e00f80210559)) (q (w 0x156258dc045165d 0x16fc3494b2f8b6a 0x23e2169c2d31683 0x24125a4c8fd0b96) (w 0x23ba5a5c8f90872 0xab25a6c90b06da 0x94c4f94b4f8192 0x141457c8b3293e7))) (q (q (w 0x27ca57cc64b021e 0xcdc15382ad051a 0x2d4e078846296a3 0x15545aac6330549) (w 0x2d660f2898896af 0x2d4a5adc6330551 0x95c3584b5d8886 0x18041f4808a96bf)) (q (w 0x25f403d8431015e 0x9d419a825f04c2 0x1b8637080008c03 0x15624bec48f15f1) (w 0x27d42284b618472 0x9b43f747418e82 0x9b43f149f5926a 0x2d8e463890b1276)))))))) (q (q (q (q (q (q (q (w 0x2d96470893b13e9 0x262409180050c01 0xec17982f51526 0x19743148b348c03) (w 0x180411388d5063a 0xcdc174833513ba 0x180650081bf027e 0x23bc21c848f0e49)) (q (w 0xaea5a6c90b169a 0x1c9c3c585690c3a 0x1f2c3e287330f56 0x19945a685cb0d3e) (w 0x1c9e2e58b3e8c3b 0x187447a88fd108a 0x2d361b68724967f 0x243c4798439091e))) (q (q (w 0x5d45064b679202 0x165c5b3861d167e 0x18fc3278b310a16 0xc1c330865d0c52) (w 0x180419a89dd0202 0x7fc13382050402 0x1c2a300c207037e 0x198432e86270c52)) (q (w 0x187450086008c3b 0x235459a831c8c03 0x1644330461d844e 0x18fc2cb8b3e8e17) (w 0x2d9c21780b0966b 0x97c3858b3513ea 0x193c54989890a16 0x277432e864d0c3a)))) (q (q (q (w 0x3c409a829f0cc2 0x80410281010c02 0xc1c19b82f305d2 0x81c13381bf066a) (w 0x2d1413687dc8c03 0x18761c6894700ea 0x208a4a3c10f10a1 0xdb423689d1150a)) (q (w 0x1eac3c5856d08d6 0x251c2e5869f0f8a 0x3c40648293166a 0x1562235c6650c7e) (w 0xf0c2d688d506ca 0x142c30e846b1312 0x1894326864f16ca 0x19844ee865d16c6))) (q (q (w 0x37407882a30e16 0x180409c813d0b46 0xbd416d8201040a 0xcd4183833705e6) (w 0xa8e1038267037e 0x2ce430c836d0ad9 0x43c2c889330b96 0x24dc42985331246)) (q (w 0x2624486863f0c9e 0x19844ee865d0626 0xbcc18382a3125a 0x6fc19b833505ee) (w 0x81c100820504ce 0x1cfc1d142a38daa 0xf0e20f85cb0be6 0x11ae00280030245))))) (q (q (q (q (w 0x2a12236c5cb0bd9 0x28d423a450b891e 0x1f34136880e8a67 0x172c1b68b208c03) (w 0x9b449946198c86 0x10e4542461d8fda 0xcd239fc0cf0922 0x1c9a4fac1b11312)) (q (w 0x1c2c40747278c96 0x193c40988090e4e 0x27d43f98b090c9a 0x99c17b82f31022) (w 0x1b544ee8805101a 0x2cd62c8865a9613 0xcdc0e0870b0c01 0xb0436a82671612))) (q (q (w 0xa8c10382050402 0x15b43cc86a48547 0x2c26321836d0b96 0x1e2a59cc48f1285) (w 0x2d0c330478b8f56 0x222421c850b0daa 0x1934442881910d6 0xbd406480f110de)) (q (w 0x277432e82db05ee 0x74436a82a50552 0x1fda3d5c2a3039a 0xa8e15187ab0582) (w 0x8aa3d5c4d508c1 0x2bfa59fc2fb05da 0xc125a1c63d01aa 0x2c42182c21b044a)))) (q (q (q (w 0x18ec1f54b118872 0x2d16011846287d7 0x2d8e31380ef027e 0x2d96136841f13bd) (w 0x2bea5b3c36d08e1 0x1ccc3834afb80ae 0x4f406f893a8e0f 0x1b54385493b8272)) (q (w 0x2c412f8b3e96d3 0x163403a842f02e2 0x1b543308337066a 0x22c4087861882e3) (w 0xc4c327883d1176 0x22d417d865d13ea 0xdb43d94b6b8daa 0x1c3440e88b10992))) (q (q (w 0x22d44be883d1502 0x123c325833705b6 0x1ecc50083928f67 0x22a42478b6b1172) (w 0x22d4227843902e2 0x1b541338337066a 0x2da445b826d0fb2 0x14944fb82050402)) (q (w 0x132a0b8c2a3040e 0x150c2a080b1080a 0x24ea1c9c075085e 0x1e7c30f883d12de) (w 0x22a41b6856d0f1a 0x22ec45885cb0726 0x1974326864f16c6 0x9b43ec81711156)))))) (q (q (q (q (q (w 0x229c3258b69116e 0x99c29289f7116a 0x1b541038201040a 0x5c61518b0f0546) (w 0x5c2102c6650d3d 0xb043fd4171857a 0x5c615e82a302e2 0xa8c0b882bd10b9)) (q (w 0x1acc2ed8a7c82e3 0x214a103c9a70d6e 0x9ec19b42a3821e 0x16b4349439385e6) (w 0xcc41538b510c5e 0x188c35b442f85ee 0x43c42544cb8d6a 0x1ad614781228c3f))) (q (q (w 0x28235bc505127d 0xa404340a1880e 0x19e62d98678810f 0x177a2f2c5af0bc9) (w 0xd141c545df8b5e 0x17862d785e08717 0xe1a1c4c3450711 0xd1c2264387868a)) (q (w 0xd961a18364889b 0x178a0fec1cf03f9 0x16b42e345e38b5e 0x7b60e681ec8b8f) (w 0xa423c6c6510cb1 0x194432f429185aa 0x24ee0e689f28f67 0x27124b7c5af1649)))) (q (q (q (w 0x3a423c49a78da2 0x16f62d285bc93e7 0xd422ddc5a50b75 0xcf41bb43518676) (w 0x17662d385d886ef 0x2aa22a3c5a90a8d 0x6cc04049f7891a 0x29f63278b288103)) (q (w 0x2a4249cc6471271 0x4145724a91893e 0x2b963648af09553 0x2bda578c63915fd) (w 0x190c35b43018602 0x1b7624686dc8d6f 0x1efa525c5ad1495 0x140c1f747bf835e))) (q (q (w 0x2b1e2628ac687df 0x1ba257bc6471641 0x190457146e98c72 0x2bfe2be8b0895c7) (w 0x175a30cc57d0c31 0x6bc3cd45d78b4e 0xf0e2be83c28f37 0x72000c6df0001)) (q (w 0x1bbc01b401d8dca 0x1b7e3878218806f 0xeea10cc7110431 0x1d1c1dd46e58e8a) (w 0x1c3e3a583ba8ddf 0xeea388c74d0775 0x1d441fa43bb8e9e 0x1d163b584a087eb))))) (q (q (q (q (w 0x12823a3c76f0941 0x1e0c2a344a18eda 0x151e3c285468e97 0x18823a6c7a30c41) (w 0x1e94310474f8f4e 0xfd63e083f48c43 0x1d1200ec7b50039 0x1ed43a647458f6a)) (q (w 0xde3cf80368e9b 0x1c123a3c77f0e8d 0x1ccc37947058e66 0x1b7e3d686de8de7) (w 0x862372c7ad0dc9 0x1ebc37742198f5e 0x1bde3d486f68ddf 0x1d2a394c7a90e51))) (q (q (w 0x1e5438747338f52 0x1c063b987008e1f 0x1c42000c7730001 0x1cc438447118ee6) (w 0x1cb6398872c8e13 0x52398c8d50029 0xd1c00a43c5878a 0xd0e1a18014868f)) (q (w 0x523a5c85f0029 0xce400a475191a6 0xd161a280148673 0x521a4c3490029) (w 0xf2c00a43bf877e 0x1dae44780148797 0x523b6c8bf0029 0x237400a476f9186)))) (q (q (q (w 0x1dfe47080148ee7 0x523c1c8d90029 0x233c00a4785918e 0x1e7e3ff80148f2b) (w 0x523d1c8cb0029 0x1f7400a47a5914e 0x5641080148f4f 0xf3a009c013079d)) (q (w 0x241e747a990c6 0x3e00783ce8013 0x1cc21e7c87d0f51 0x744148473190fa) (w 0x1d2e0e1874a8523 0xce23a8c87b0ea1 0x74c1a4433990c2 0x151e0e585468693))) (q (q (w 0x1daa399c1cb0e65 0x219c3b6476b90b2 0x1dbe435876e8edb 0x1dfa3b9c8850ee5) (w 0x22043c1477f9112 0x1e1643787848f07 0x1e7a3cac8770f29 0x21cc3d1479f8fee)) (q (w 0x1e9642e87a48f47 0x523d3c7d50f4d 0x123455e40159032 0xfbe32183ee8f53) (w 0xaa22fdc5990bf5 0x1daa3d6c1e1051e 0x22c23d7c0df01de 0xd0a3dac8b70b96))))))) (q (q (q (q (q (q (w 0x1f06233898f088e 0x2440bb808f02f1 0x12cc296408f82f2 0x1f7624f8a748fab) (w 0x1ffe129825f0155 0x290a410c02b0549 0xe9242fc43d0876 0x29141d248638836)) (q (w 0x1a5411c89ec90fb 0x19bc359488f8d32 0x9e4139822a914f 0x230e1878844917f) (w 0x231e20784170775 0xeea465c02d01f9 0x14c429784bb09f6 0x268c29548c7918e))) (q (q (w 0x12d4279852a919f 0x25a44a2845491a7 0x14ac3bb87751356 0x231e46988c691ab) (w 0x22a469c2790115 0x7c42b543e387c6 0xc3c27f86a491b3 0x39407c833891bb)) (q (w 0x25161f2869491c3 0x159a4f6c3791291 0x1cbc1734a438b96 0xb2e16586df05cf) (w 0xb2a397c12708a9 0xb2e34486810b56 0x1a7a522c5ab0d01 0x1c442848715058e)))) (q (q (q (w 0xb7c33486848a13 0xcfc19d845094eb 0x91c12486a4957b 0x92635e89c0848f) (w 0x20ca4e0c5a51489 0x1a72522c2f705ea 0xd0a584c5ab0b4e 0x3e43b94b0f805e)) (q (w 0xbdc4428b129643 0x2c3e0e68b0e9627 0x13a2592c66d0d3d 0x1e12594c46307be) (w 0x24240098009001e 0x28ee51d83a496a3 0x284a5b5c2db14d9 0x28f42984b6d81ca))) (q (q (w 0x1a9430886a2947b 0x1a8e18687148c23 0x24da352c8cf127d 0x482467c85309fe) (w 0x29e25b7c481008e 0x2dce27f8b718cca 0x2dd627d84f30e21 0x2dde46f851b107d)) (q (w 0x1e6c57582611525 0x8aa3cdc1af0f7e 0x24c213dc27b04ea 0xa925bcc5b30d5e) (w 0x2de25bdc1d1039a 0x1ddc2944b798b5e 0x28ee51d852696fb 0x23ec422879b0fc1))))) (q (q (q (q (w 0xbd45bd4b7f90d6 0x3941a24b819032 0x122622184889707 0x10a62148357076d) (w 0x2e161bc85190901 0xd140e88671079d 0x9740fd46718692 0x10a20fdc5770ae6)) (q (w 0x27c421a406b80d6 0x3942314429876a 0x14ac4d68454970f 0x208641082a6935b) (w 0xdfc1d38b870689 0x17821d3c4890886 0x2514124448984c2 0x2dbe5b78962928b))) (q (q (w 0x2e2629589a30d39 0x2ba5c5c6650d39 0xc6c35840af812e 0x1afc32c431b8bb6) (w 0xe9c24045db8c9a 0x33c57843a78886 0x2e3e55e88c0971b 0xcf419d839d1179)) (q (w 0x2e4e0f782129723 0x2e562b985710ae9 0x11fc1c34b978c9a 0x57a5ccc04707fa) (w 0x95c1994b9b8182 0x16cc189822b0996 0x106c29346778cee 0x13b41e084e6973b)))) (q (q (q (w 0x13b627c883a89cf 0x13fc44a86531145 0x159423d4b9f89f2 0x7cc4ed843f0e9a) (w 0xaec11882c907a2 0x18ec144896d0d02 0x2544087830f0cca 0xb244e78a128593)) (q (w 0x5dc0bc852d07da 0x2a2c3838a330efa 0x1f2c3e187c50f92 0x253c3fc88931122) (w 0x12542468493021e 0x228c44a8899061e 0x215c32686510c9e 0x18fc313889b111a))) (q (q (w 0x43c50242c9973e 0x18fc32688a3061e 0xfb6369866087a3 0x172c44f843f8b3a) (w 0x185c1b6869d1122 0x227a5cfc47508e6 0x19944bb4ba18b22 0x178435849778b96)) (q (w 0x1b2432e4ba38c9a 0x2e9e3608a00974b 0x941f3816f0115 0x5be05680b1046e) (w 0xc0414282d30455 0x227417b833704a6 0x3b409f42d390b2 0x1b3c21743e780de)))))) (q (q (q (q (q (w 0x2eae26a84669753 0x2eb607f800b00f5 0x16c04a842502dd 0xcc43b582d3001e) (w 0x2ea417b80dd01da 0x13343678859113a 0x172c5d0409589b2 0x1d4c15a89ff0ada)) (q (w 0x22644b0836d132a 0x18fc451857b112a 0x2e9c33089dd0c9e 0x222c31e80d5174a) (w 0x12cc26e881b012a 0x2563678adf1122 0x1f2419a830715c5 0x1d9453188bf15a6))) (q (q (w 0x299421982ed0b96 0x1a54247836d113e 0x22642fb84ef07f2 0x228c2bd889507b6) (w 0x193c2a1853f0c46 0x2e9c33089dd130a 0x224442c889d174a 0x25656f80950d9e)) (q (w 0x19844c2854b15c9 0x254449816f89aa 0x1f2430840958d9e 0x2560df8094884b) (w 0x25b2266c70d1131 0x224c30687c10966 0xdb4519897308f6 0x1c3459988990f8a)))) (q (q (q (w 0x45441d88950a0a 0x40442c876b0226 0x2cb22fbc6450076 0x14143e28a330f16) (w 0x228c1b685cb1666 0x192c3868ba71132 0x45c08d883b112a 0x4fc09e87af0202)) (q (w 0x228456f88911126 0x1a7a4c2c1bf012a 0x11dc1588a630f92 0x199421c848f15ee) (w 0x225431f836d0b96 0x197444c88a30202 0x1c345d3813d13ba 0x228456f88910daa))) (q (q (w 0x227c4c281bf012a 0x2b962bd8b3a930b 0x2c624c2cb69130a 0xf0c40d87d704e6) (w 0x227c44c8a8506da 0xb6c13385910e1a 0x216444e8331066a 0x9ce36a8439091e)) (q (w 0xb6c17c8a851035 0xf0a596c439091e 0x227c3eb84cd06da 0xcdc4bd87bf04ce) (w 0x22741398989165a 0x2244247804b10b2 0x4e40648b3b0daa 0x6fc04a88a115be))))) (q (q (q (q (w 0x107c5d04273930a 0x11dc3b28a970746 0x12c59d84cd06da 0x2b7c448848f0c86) (w 0x19c3eb81010872 0x9cc01d81130ed6 0x25f441d4273930a 0x228456f889104e6)) (q (w 0xfc1c44273812a 0x9cc586889492fb 0x3c004807a84e7 0x9ca596c4310856) (w 0x2e9c451427395ca 0x277444a427384e6 0x273c1cb8b5296d3 0x20ea1cbc8931116))) (q (q (w 0x206c08982e3155e 0xec25984d70ed6 0x273e31d813908c2 0xfe41eb85910865) (w 0x117402d85430a7e 0x2d8c31389cf0f5e 0x193445189dd112a 0x1bac14d43d78cba)) (q (w 0x1a1459787bd03aa 0x18ec332841f12ee 0x16c17187d71742 0x135c06487af1036) (w 0xf5c22f84630966 0x228c44c83970512 0x189c314864d0c9e 0x2cec32e857b0c4a)))) (q (q (q (w 0x261413988930daa 0x224404a88a1037e 0x13bc0c3409595be 0x10740b3852d0282) (w 0x16c44887d7033a 0x45c09e80630072 0x25a43be894f1076 0x1ef43d887bb0e0a)) (q (w 0x9ce26286650d0a 0x9ca1cbc6c31401 0x15aa139c63b05c6 0x11c4239861b056a) (w 0x1f5a1ebc94b13fe 0x12c02d83a3083a 0x8bc20985d68867 0x5a42948145028e))) (q (q (w 0x1b820a2c19302ce 0x50c1dd8b0103ae 0x5dc1f984c3096e 0x5e4571824f028a) (w 0x64c3838ad30f92 0x1da43b28a63061e 0x40408b84731076 0x1dd414d8433027a)) (q (w 0xf5c38187190e76 0x223442b849306da 0xcc04a88971136 0x227a0a1c6450512) (w 0x1d942c88ad31486 0x15ec305860d08e2 0x17e42e5889e828b 0x1f2419b869315c6))))))))) (q (q (q (q (q (q (q (q (w 0x298c18782db15a6 0x11cc41d81430eca 0x4f40808117028a 0xdb41eb873b0866) (w 0x22642cb88910926 0x225455d86230c9e 0x228436589dd0cba 0xe5c451864504e6)) (q (w 0x1ebc0648095112e 0x50e2bd80eb1036 0x228c36582731141 0x25444b8661072e) (w 0x3ac40d87af0192 0x7438f41438286 0xaec03e81f303ea 0x1f0c40d8a8b02e6))) (q (q (w 0xb8c14b82990f96 0x24fc16d82dd05c2 0xc3c450863b12da 0x44c060883b0d96) (w 0xd2c2598289016a 0x225423088990ed6 0x2d8c23188a31576 0x1ecc313863f0c9e)) (q (w 0x215c330865f0c9a 0x25444b889b111a 0x4e401d81010096 0x293200ec143027e) (w 0x18ec3328b2f0926 0x12cc45088951576 0x1b2c20e86310886 0x19743eb846308ce)))) (q (q (q (w 0x19c01080231122 0x228c09f806f16c6 0x106c51d407d872e 0x22442498591113e) (w 0x11841a583ad0966 0x111c44a8abb08c6 0xe5c03e876b022a 0x12c01d801d0af6)) (q (w 0x225c0a1813f0272 0xf4441d401d812a 0x15ec3eb865f0352 0x12c1cf83a1083a) (w 0xdb423981010276 0x22644a589691472 0x14ac38687750ef2 0x12cc1a5818f0926))) (q (q (w 0x2b1a03ec46308c2 0x1b2c45086650592 0xe5c45186610cbe 0x10844dc86108287) (w 0x167444c889f0b96 0x20ec18781430b1a 0x6ac451881b0fae 0x22441cb81b5037a)) (q (w 0x225c23084b300fa 0x50e00e818f012a 0x1a140a2c9530a59 0x18ec33282e30842) (w 0x206c3eb88a1113e 0x6f436586d31146 0x5e60c78397036a 0x5e440d84c51141))))) (q (q (q (q (w 0x189c32e81b50d96 0x7404a88970286 0x75e1cb8aba8287 0x27744f484b302f1) (w 0x228a0a1c143112a 0x20ec27f822f872e 0x110c32884850232 0x75c2778095112e)) (q (w 0x11d2127c095112e 0x26d214bc52b0ebe 0x93c0a142c986da 0x50e00e8095112e) (w 0x225a1e8c5971121 0x5e600e809502f2 0x172c21089b911b9 0xdb420e8ab687e7))) (q (q (w 0x227c2ce88910926 0x1f5c41d810f07e6 0x226445181bd0356 0x225431f864f0c9a) (w 0x225c4ee865d0cc2 0x5e400e818f012a 0x5e657f83d0803b 0x189c348854b08bd)) (q (w 0x1b2c32e86610c46 0x7425984c51142 0x3ac40d8095112e 0x1a4a00ec24f0286) (w 0x19945634143967e 0x293c3e1424f89fe 0xb8c49f866507e7 0x13b444a4413898a)))) (q (q (q (w 0x117635e8aa68867 0x197225bc067027d 0x36c3b544c38d96 0x1c0e2c8865e89db) (w 0x11d2266c5cb0999 0x192c4a58969137e 0x1a1414c84548e3f 0x199438f87b10ea6)) (q (w 0x123421c863d097a 0xcc44fe86928e3f 0x227a3d7ca8105fa 0xacc448859d02f2) (w 0x1ea4588836d056a 0x1ebc40d80d5097e 0x1984311864f1132 0x1c7c45086cb0986))) (q (q (w 0x6ac0eb83971146 0x123431e8859113a 0x744498095112e 0x227a0bcc8950c96) (w 0x22642da85f908da 0x1a4c451857b04ce 0x198450786230c9e 0x1b2c26182fd072e)) (q (w 0x22844a7822e83af 0x1f24534881b03ae 0x1d9453189ab0eaa 0x43c27c84750ec2) (w 0x123432581791076 0x25444b88950872 0x13b20bcc01d1126 0x168c09c8487007e)))))) (q (q (q (q (q (w 0x75e0da81191316 0x13bc117c4cd0d39 0x168c3b5844b090a 0x20ec0d5811904e6) (w 0x1a143d88969129e 0x12f431e80d505c6 0x1914369889f1126 0x277436188a30cca)) (q (w 0x9ce32884c31142 0x1ddc24184ef0a4d 0x11541a389ab007e 0x4e421b844b0192) (w 0x4640eb898b0b46 0x28a420d8a2d1076 0x224c25e88591122 0x18c1a341d7836a))) (q (q (w 0x206c57081d688db 0x1b4c451889f04e6 0x130c45089dd0d86 0x224c31e81790ca2) (w 0x7604a8897003a 0x2c1c3b5828f13e5 0x282417a81390076 0xa5a0bcc0e9036a)) (q (w 0xdb455b41d789f2 0x740bc888a84e7 0x12141fe838882f3 0x13b6328844b090e) (w 0x44c08b80670ed5 0x17e60d48139027e 0x45c09e49859076 0x26e602d81a9136b)))) (q (q (q (w 0x1daa4dfc5cb0c21 0x26e42fc80ed01ba 0x17cc3ce85308bf3 0x273e3288ae08f3b) (w 0x27f62468a29112a 0x28a61c983130661 0x67441d85f90fad 0x46c09e45f98326)) (q (w 0x29b44504a4380b6 0x278a536c2db05ee 0x174c5c449e381ba 0xb942db871316ea) (w 0x254453a86850d02 0x199425f88c70eee 0x226c44688570c8a 0x10e416448c78c72))) (q (q (w 0x225455d88991122 0x27742c5859d0c7e 0x227c36986610cba 0x228c2fc84bf118e) (w 0xb2644989fd072e 0x22842fcc6cb168d 0x1cac39687290592 0x4940bc881b058a)) (q (w 0x744458095112e 0xb262a7866082f3 0x263c15382a90d1a 0x3c4313862916a6) (w 0x1cae00e888b02f2 0x153c32f472d8cba 0xab431a8b53118f 0x222c0bc80f1054e))))) (q (q (q (q (w 0xaa24fec72b003a 0x231e2338635118e 0x1cb44fe868d131e 0x222c0bc80f10e56) (w 0x45c09c468d803a 0x13e4298883b031e 0x1cec54b83d70ef6 0x225c249836d073a)) (q (w 0x2d4c1a580f1012a 0x222c0bc898f0966 0x4ea1ebc649003a 0x1cae08d8487007e) (w 0x106c3b583d7112a 0xaa444c889f051e 0x153c38685911122 0x25444b835906c6))) (q (q (w 0x2d4c32f857b01e2 0xf5e0bc801d1116 0x2cc409f803b0ed5 0x111c15383290272) (w 0x4fa396c0f10c6a 0xca44fec1390076 0x4fc19482ac958f 0xf5a580c023005e)) (q (w 0x7444581790e5a 0xc3c4c2807a87af 0x4e409f85f70076 0x225455d88a300fa) (w 0xa9c16d86510c9a 0xaa40178a131122 0x189c31480f116a6 0x17de30b829680fb)))) (q (q (q (w 0x25444b807d07ad 0x228400e888b02f2 0xb24154407d8d1a 0x3c4313862916a6) (w 0x1f400e888b02f2 0x1a2200ec07d0cba 0x18942ab407d94de 0xb264ea856c82f3)) (q (w 0x2c421ebcb271271 0x2ce2346c4bf01aa 0x65c41d472d821e 0xcc457a83190fae) (w 0x26160c78859113a 0x2ce2169c2d30661 0x154423249d59296 0xa9c31786350d2e))) (q (q (w 0x1a5e2c288988aa3 0x1a4a537cb231131 0x298c212454d8a9a 0x2cd2212c9390b96) (w 0xe642b54b278d7e 0x1dd434285270c2a 0x252c4a886e715a6 0x18e449c87610eca)) (q (w 0xdb432384bd0872 0x16142a485529673 0x24fa59fc34b0b6a 0x7ac3b54b638c86) (w 0x2b5607c8ad49753 0x250a5d7c443090d 0xd642334bb18c8e 0x3e4072876a9767))))))) (q (q (q (q (q (q (w 0x2ede05887d6976b 0x2eda5dcc6c71669 0x2da25dbc4090842 0x2a025b4c60d1272) (w 0x206c175c2eb117e 0x66c4c2883b0fae 0x216444e8195033e 0x28fa4c2c01d0ff2)) (q (w 0x22541b68ab70256 0x224420d898513ba 0x16142cb889f1132 0x193432d8b270af6) (w 0x4ae00e87f90d86 0x28fe32986c30cb9 0x743fc8495112a 0xbf4271898c9777))) (q (q (w 0x2ef615f888a931b 0x14aa095cbbb0255 0x2e7c44a4a6194c2 0x196c1dc86510bb2) (w 0x179c36985910b76 0x14ac3ba89691296 0x16142a48b948773 0x172c44c85d98c9e)) (q (w 0xacc2e483b9113e 0x86436f87930f22 0x215c5c4893f049a 0x14ac3ba89691136) (w 0x199453c89570462 0x24fc163812b1146 0x14ac3ba89690c8a 0x4ac451866514f2)))) (q (q (q (w 0x27145b488908433 0x22642e5889f0da6 0x181c5c485c90bb2 0x4ac45186650432) (w 0x86629587751296 0x17fc31182750285 0x227c2df85911772 0x216444e85c90b96)) (q (w 0x42423a41438d96 0x15a2159c651112a 0xacc32d857b0562 0x184434e86150c2e) (w 0x743fc86410286 0x50e3658a6f0d96 0x225444c8109173d 0x1fe431f86510c9e))) (q (q (w 0xace4b4894b003a 0x25a410c81431141 0x14ac3ba894b13fe 0x27720a1c12b1146) (w 0xfbc1fa42198d96 0x25a44a585d106d2 0xfbe4d485668773 0x2264295c64115f9)) (q (w 0x1ecc3ba858512d2 0x227c332841b0a5e 0x277436586d31142 0x1dd44b4822e8c0f) (w 0x1994117c41b0a5e 0x1b2c36988a1113e 0x2254321822e8f27 0x8be09588a30c0e))))) (q (q (q (q (w 0x222c4d4c0f708f1 0x164432d8629057e 0x224c40d822f113e 0x1fe433284bd098a) (w 0x22543218793003a 0x4ac45181430c0e 0x16fc4c18bb894df 0x24e434b865a9307)) (q (w 0x185c3ba894b0566 0x227c20d822f0a5e 0x1e4c53788a11306 0x228c30388950c86) (w 0x8be0a184b30256 0xace0dc88bf066d 0x181e1178add1121 0x189c23080f71779))) (q (q (w 0x206c570801d0ff2 0x228425e84c51126 0x8bc44886070d96 0x22420a1c1430966) (w 0x125424f8895139e 0x17aa117c01d0ff2 0x181e2e5852b13a6 0x117a34bc57b0cbd)) (q (w 0xdb41a588950886 0x165c44883a3074a 0x149c25986970cbe 0x1f143e48a390efa) (w 0x17bc44c43a58a56 0x8bc0a18131074a 0x2284332801d0ff2 0x228c369889f0d96)))) (q (q (q (w 0x2b8444841318256 0x227c09883a58836 0x190c58841318da6 0x1154309869c8bdf) (w 0x1ddc3ba89ab12d2 0x184c1d285268c27 0x133433284bd0c72 0xe940988892874b)) (q (w 0x1b2c36988a1113e 0x50c096812b1146 0x4c600e87f9045e 0x224a175c2eb0f7d) (w 0xa9c51980f71286 0x14ac44587c505ea 0x193c44a8899057e 0x4c4314863f0ca2))) (q (q (w 0x1994369889f0252 0x206c17586cb1142 0x20ec0cf87d70336 0x1fe41178143032a) (w 0x228c44e8859003a 0x95c58c41298256 0x69c18c83310996 0xbcc52f412b9502)) (q (w 0x2ec05f84848263 0x85c03f40bf8ca2 0x1bfc099814b014a 0x1b9438781070de2) (w 0x14c41ea843d10be 0x5a40b3845308aa 0x1bf438289bb0efa 0x1a143de87b70f76)))))) (q (q (q (q (q (w 0x66c25f86650c72 0xb6c17b881b1142 0x1dac00b882101e6 0x226c4468857017e) (w 0x13fc27d84f309de 0x3240948abb1146 0x1fe45da88930936 0x22fc1964017803a)) (q (w 0x2cbc538407f835e 0x227c33286390842 0x197436586d31142 0x262403f87d7014b) (w 0x20ec3288859113a 0x1fe424d812909fe 0x194405240bf803a 0x29600e87f90936))) (q (q (w 0xf6c27384b10011 0x1b2c12181830132 0x9e403f80ab0166 0x2943eb81af0f36) (w 0x206c0cd84bf017e 0x2c1c079802d004a 0xa3c14f82a10ed6 0x18bc3198635051a)) (q (w 0x22745da8893002e 0x149400e87f910b2 0x228c27f883b09de 0x59a00bc1291576) (w 0x33c0c587050282 0x29b440d80970f7a 0xb6c17a8a93063e 0x960d78859113a)))) (q (q (q (w 0x2661568b5900fd 0x27a444986390049 0x13140c5815d094e 0xc7c40d80970336) (w 0x1dac04c82f51526 0x743fc828d051e 0x6bc00b8abb09de 0x21643cd86cb1142)) (q (w 0x228c27f883b113a 0x9c05540258252 0x63408e876b0042 0x2a4c18f8327012e) (w 0x1e6c01282a70552 0x13bc42c889d035e 0x228c27f883b1576 0x224a012c0170252))) (q (q (w 0x126c448865f074e 0x1fe442c85310fba 0x194409484ef003a 0x276c185869e8133) (w 0x1a1c2dc85b7099a 0x1ddc3ba895112d2 0x206c12284c50132 0x227416d82f51526)) (q (w 0x216444d888d10ae 0x4a432284fb09e6 0x255404c40a58cca 0xab41478ba88133) (w 0x227c21080a5054e 0x228c36586d31142 0x67c00b81291576 0x743fc80250fae))))) (q (q (q (q (w 0x29140d382d2802f 0x12f425f88a11036 0x194400b865c804b 0x2a6a00bc1291576) (w 0xdb441d8a3d0f36 0x106c4ee889509f2 0x165c44f88991122 0x216444e8b270b0a)) (q (w 0x2eec094801d0ff2 0x1b0c32d857b130a 0x10ca052c0170c9a 0x131440d89dd0256) (w 0x294259899f1142 0x216444e80170d86 0x9200bc12909de 0x228452286cb0f7e))) (q (q (w 0x216444e84bd097e 0xe5c10c8aba804b 0x277455d40a58252 0x1422059c129072e) (w 0x1334342869f061a 0x16e42db895112d2 0x14c404c87770eea 0x223442b819f0842)) (q (w 0x13dc27d84f31136 0x1fe424d8abb0c8a 0x13fc41d8025003a 0xe5c45186650252) (w 0x227c05288a10c72 0x1a7a04cc0b30da6 0x14c43ba8969099a 0x743fc849b0c8a)))) (q (q (q (w 0x2944508665004a 0xc1c05986d3113e 0x2aec08f81af031a 0x20ec04c87d70126) (w 0x5c1cb88a309fe 0x297a012c12909de 0x2ac01f848b0c6a 0x19440cd881b0106)) (q (w 0xc8418f801d0ff2 0x6bc0c689890166 0x1f5c0498abb023e 0x227427780170132) (w 0xe5c45184ff1076 0x2242052c8590252 0x9420d8bb700be 0x6bc0c68321014a))) (q (q (w 0x227c04c87d70126 0x47c27780b30da6 0x5c45184ff1076 0x9609483971576) (w 0x47c0128ac91125 0x2aec27f86511076 0x13bc00b83971146 0x1b0c35940178252)) (q (w 0x1fe400b8bbc804b 0x27fc5744017803a 0x12cc536405f9296 0x13bc30681b10a7e) (w 0x2aa423984771076 0xdb42e5805f0f62 0x228c2cb8891092e 0x743fc8109072e)))))))) (q (q (q (q (q (q (q (w 0x19842bd864f1132 0x277444a865d0c7e 0x26600b88970daa 0x1f242b682b10d3d) (w 0x2643b28a6315a6 0xdb4332857b0b96 0xe5c45185971122 0xbdc45086610c7e)) (q (w 0x225432e864f1132 0x5c44b86d513ba 0x225c36a86611742 0x33c0994099802e) (w 0x6ec3eb881b00aa 0x743fc818f0382 0x2752052c017112e 0x29441d86f90a0a))) (q (q (w 0x190c00b88970362 0xe5c57c88a2814b 0x5c36a88968167 0xcc405283d0817f) (w 0x124433083971146 0x277444a81091126 0x26405f801d0ff2 0x2bcc05988a0814b)) (q (w 0x124405287671076 0x277432e88950c52 0x216444e8893017e 0x5c44b801d0ff2) (w 0x1f245b140a58132 0x165c4488aa914c6 0x20ec51785051142 0xa9c3b38899176a)))) (q (q (q (w 0x198431186290c9e 0x1fe442c889d0cba 0x228c00b8897003a 0xcc418380a5072e) (w 0x2664ee88950132 0x172c02f873b0745 0x125c1b68055083e 0x165c2c88891113e)) (q (w 0x198432788990af6 0x40c4ee865d112a 0x228c00e87f90c8a 0x7043eb83971076) (w 0x5c44b80990362 0x2ef400b88970daa 0x186200bc01d0ff2 0x42423b405f8872))) (q (q (w 0xe7c02a87da8133 0xcec19e84090862 0x29636a853e80ab 0x2ce22f802d08c1) (w 0x5da05fc1bf0149 0x13fc3e58707061e 0xa1c5984107929e 0x41c3e1818f0e9a)) (q (w 0xce441f8639129e 0x46446d86450cca 0x230446f81010182 0x263c1cb84850986) (w 0x5c445287fd1192 0xd0419f82bd0582 0x129c25584ad0282 0x1b451541298ca2))))) (q (q (q (q (w 0x50e0cd85308267 0x197c2d0858f0711 0x12ac25683c70902 0x4a6094888d0ca2) (w 0x196a0a5c2bf1149 0x18e455e41698d86 0x130c46d4177897a 0x2643b089ab02ee)) (q (w 0xcf419f88bd092e 0x2c3a0c1c8c50c96 0x70615682a7051e 0x85e40f8151107d) (w 0x1a54117c2f70295 0x95e25384af0d96 0x9e60ca819b042d 0xbd414fc1c108c9))) (q (q (w 0x15ec1d042a181ee 0x8c0b38215025e 0x9bc19c8b0f098a 0xa8454987ad103e) (w 0xa7c16d82c1111a 0x229413c88e108ca 0x230412b88db057e 0xcec46888610306)) (q (w 0x1c1425384ad0282 0x2643b28a970ed2 0xcf419f88bd092e 0x1182097c8c50c96) (w 0x2bbc10b416791c2 0x2e9446f88db1666 0x1f243b089ab174e 0xcfc24b809914c6)))) (q (q (q (w 0x59c460864b067a 0x52c46484a7095a 0x4be46288bd025e 0x1b5416089911119) (w 0x33c25f845282cf 0x85e05e83388307 0x129c25680b308c2 0x1b2c4f5814a8167)) (q (w 0x5dc0c188db103e 0x1d844d580b31182 0x59c46484950132 0xcec19f833d025e) (w 0x231432584a7095e 0x233446c888c825f 0x106c46b858b0b3e 0xcec19e857b073a))) (q (q (w 0x59e5698a970682 0x295c12bc6c311bd 0xcf40bb87531296 0x17242ec4279867e) (w 0xa8636588da853f 0x231432e848d04f2 0x9e609480b31182 0x1ff413c80bf1191)) (q (w 0x12ac2538129025e 0x9e60d6853e825f 0xcfc19e84910131 0x1b2413c42b18c96) (w 0x1a5417b88a484f3 0x115c46d897f0c7a 0xcfc067818315e2 0x3cc23c42d38676)))))) (q (q (q (q (q (w 0x55419c82bf114a 0x1d844d582d3103e 0x129c25784910562 0xb4e36589e482ab) (w 0xbf445287a9103d 0x236c365869505a6 0x295c3b089ab02ee 0x1ff405f88c9091a)) (q (w 0x237c05988c102aa 0x231409786290c9a 0x12bc19f833d0252 0x85a059c4a70956) (w 0x65c541412981de 0xa3c0f58338825f 0xa5a0aac2a7055a 0xc7e08784f90326))) (q (q (w 0x25c21d2c42d1179 0xab21d3c33f067a 0x6b40ac43d183c2 0x2419c43d5836e) (w 0xf64211842d8026 0xbd40ae443191a2 0x6ac0ac4433859e 0x107443e4479836a)) (q (w 0x12be11e81ec8917 0x4e2258c2fd0d29 0x1bc09f44cd8356 0x2362273c33908f2) (w 0x10ca284c341067a 0x77c19c46138f5a 0x1b9615382ad051e 0x171433782fb0d25)))) (q (q (q (w 0x2f407a83388de3 0x15602a83a481eb 0x22921d2c17b027d 0x191446f46f99042) (w 0xcfc331866f0dda 0x164446b46fd8682 0x1c1631184c28dff 0xcc4168815f0f5e)) (q (w 0x1b2c468886102d6 0x94c447470f85fa 0x57c0d38a810662 0x218438786950ce6) (w 0x2cc17e86cb11a2 0x1d9e2cc86608e1f 0xafc3fe84790661 0xb3c1688821114a))) (q (q (w 0x1b2c387815d05aa 0x1ea16ac0b30672 0x1d9c23180a9075a 0xcbc19886610276) (w 0x52e153814a8153 0x19441d6c379090d 0x125424f88c5117a 0x12141fe84868e1f)) (q (w 0x1da60a587fc87fb 0x2292054c6cb0152 0x6fc1984793854e 0x2a4272814b0ffa) (w 0x2f400282d102a6 0x1b2c06180c1018a 0x6fc09c40a987ca 0xcdc12989fa8297))))) (q (q (q (q (w 0x54e46888610662 0x54c0da81ab02b5 0x192c23b41538ed2 0x1212272c33f067a) (w 0x2a40a947698ca2 0x2f436586950d26 0xafc3fe40a98186 0x2a638280a88187)) (q (w 0xb3c17e84cd02b5 0x6a4039813682a7 0x1ea62cc888c8e0b 0x2a406080bd02a5) (w 0x26ac24d8182817b 0x2f411787fc82a7 0x2a605982d50152 0x27a205ec3df08c5))) (q (q (w 0x11820c1c4431652 0x2ca423040bd817a 0x238430986e4845f 0xb0415f888d114a) (w 0x1b423c813e85ab 0x4ea00ec2bd003a 0x67424543a5874a 0x19c45e87db0926)) (q (w 0x15ec1d2804b00de 0xd1c0ac833b0cbe 0x8bc4628627018a 0xb543fe81290306) (w 0x236c430881f098a 0x59c31041299192 0x199424982890c76 0x27cc46f88bd114a)))) (q (q (q (w 0xcfc1cb865f09ce 0x18d431380f50682 0x2cc22188c50c96 0x3d450e80a911b6) (w 0xe044a441838672 0x192c46688df118a 0x229216ac6490c8a 0x22921d2c0c302aa)) (q (w 0x60c1d282f50186 0x2a409480f51192 0x19340b440c38166 0xe9628b87688307) (w 0x237c1d281d71189 0x40c0ca870f020e 0x4e43fe4103867e 0x12cc06081410206))) (q (q (w 0x4c06282d508c2 0x20fc23080bd02d6 0x3d406180c5029a 0x236c05988d10252) (w 0x1422061c8c90152 0x85a07ac6490b02 0x229416d82a71042 0x40e14382890d0a)) (q (w 0x1d4c3ad86ed0f76 0xd0419f849902ee 0x19943228639097a 0x22f2094c3a511be) (w 0x4a63288129075a 0x41c04081970fb5 0x48446f840507f2 0x27b4240883f02b2))))))) (q (q (q (q (w 0x2cc0a08379170a 0x40432880a911b6 0x20fa040c0c10672 0x120446f8181129e) (w 0xb6c37c416b9292 0x1a1414382890303 0xcfc32286650dda 0x5fc26541d78682)) (q (w 0x3043288b6f0d86 0xb5c16886b8842f 0x2cc10b896502be 0x237a10bc0c10ca2) (w 0x2e641ff821703ae 0x1d6c4b487bb02d6 0x22f424c81770ea6 0x4a406083390102))) (q (q (w 0x230431c88c9097a 0x194405488db0186 0x1d3414488a48103 0x39c16787c302aa) (w 0x20fc0ac815f129e 0x18e41a0833f0232 0x1914430844b068e 0x60434241298cca)) (q (w 0x1d6c37687bb0512 0x126c0aac1770ea6 0x191433281290ffa 0x18e425e8341067e) (w 0x218422583470c6a 0x4840bf80248253 0xa9c00e88a48243 0x5640af80e7059e)))) (q (q (w 0x4a446f81210232 0x2a446d80b308fa 0x194406188c11192 0x112c1a386350c5a) (w 0x2e4200ec8610102 0x106c2be8759152e 0x1afc24c88d702ee 0xde44ad88cd117a)) (q (w 0x120c28b83ff0702 0x3243c941218a2e 0x26ac3a684590512 0x57c4a782cf0f86) (w 0xd0419d833f107e 0x19943228639097a 0x253 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,1376296),(14,67707778930701274042122307),(18,1148555360443547838),(27,128450951049373550557331463),(41,900799093062967305),(42,99140809552467941359378457),(47,2576145825245727513677003969839126),(52,8560081976655388745861),(53,1044947826981871749),(62,2535588435190149223542019976560672),(63,70729171056982811749900433),(64,67707778944240660494991427),(67,108313439240333),(71,26125523834744210752942738446213621525698821931025),(74,123706333667368),(76,103367511405016791359471641),(80,131401304367238),(82,123709958095008),(84,139098623885379),(87,62870636662092569238446220),(89,120406926213187),(94,117112082899092),(95,123709958095001),(97,1008923424922320963),(122,1612345296346964009),(129,7707699451303440421596611345932339),(131,38388006895649661806395414),(144,5172546826926543283951630514036803),(148,36225073545284311210675734153863536707),(149,77380661348778228520837277),(151,106389641527148872540086289),(152,12148162733),(153,761196308493181061),(161,106389051208817216625811481),(162,14056855885013754445856),(165,123705327009940),(169,15385021453371428806681),(170,16260688885023453832471422530255848021082394738755),(179,128456965048270786713428035),(180,17114775784),(183,140754468741333),(184,1843241),(187,12544348973408136634435),(188,135805256892580),(193,2089192),(209,725165861937872926),(224,887312492832915590),(246,810742502202318980),(252,8560329678483520290951),(253,74357498236005667501834374),(254,126455515504774),(258,14093884498194169970750),(259,42540468488705584851994937015665967263),(268,2072791),(279,76170591758968490734878868),(291,14093884494344268161071),(292,140204713017532),(295,38388006895680449608409117),(299,17248010307),(313,2089328377956747197197808744792086),(316,9335065933273747415193),(317,1085496165540438178),(328,12081062043),(331,2393564522011669832017055712542742),(335,1892463),(336,17247993923),(337,1134993975838171159),(344,1540278907021320217),(345,77379886378341758651310225),(356,111527760786504077349011494),(357,63140865388218693927506769568942276636),(361,139104999932085),(371,14314948152665208881180),(373,9445786897123208568977),(376,9335106447525834768546),(384,1153060604975915181),(386,1135011022027219100),(393,1148546560659128482),(397,77380661420849022000029855),(399,292183169117072673797705031709),(412,80273342496835),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,1459208065542299652),(434,954875284611965060),(443,12027736546106405347334),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(455,905311496569036933),(457,1153054007906115744),(459,255),(467,12618104419557713666079),(476,8376949637233741160043772073599049),(477,15053020595190753755202),(479,923326993851793540),(481,2576145825245727450618361171550216),(482,932334193106534532),(485,986377388634980484),(487,119860593524899),(488,103366241099924),(489,114852565098911131373248581),(490,8302016706409154158738),(491,487341176321185540725606491530273262977062),(497,887303695062114436),(499,905323041642455173),(501,314474552120465855868293079069),(502,1974504),(503,103669742959008987713650758),(505,14130768977492932526140),(506,124825649582289029129879566),(510,1108003719927685270),(521,2576175540341175249067532026814493),(530,2576145825246059586596628249255998),(532,594281344819589377503037358216),(534,8634058124478225891395),(535,9445872475961690423444),(536,72846082662029955517431875),(537,981888634763567250),(543,1974473),(550,981902380739747986),(553,12544200349672429617172),(557,1153061704151851161),(558,1148557009711120574),(565,117658348609669),(566,63778253305456582278062212),(569,12617996333166656798742),(572,981873239855931538),(577,122060220711062),(580,1080995317645164735),(592,126941712488478997090025498),(599,1067452079008948356),(600,1153060609606779037),(603,720660062952104069),(609,2072822),(613,1153061708313116862),(614,87421443293332),(626,1540279456911351830),(629,1049455825259896980),(630,8486470657787508711558),(644,13208400238713586081833),(645,2576175530970856381356046513578004),(654,5152286701149998147341654684778638),(661,14093884496544566927454),(665,115759001083088888255889430),(675,224307217981506),(678,9445872513899606540453),(680,76472675617387814373859476),(696,15503777959),(721,87971199107205),(733,1639371844329504812),(734,1639378441399271468),(739,1135039063399170220),(747,2576140873485644109582156943425570),(748,1949927),(749,17114734824),(751,1144046262788341966),(752,1080995317645164718),(753,1144046262788145326),(754,1144045712428351662),(759,2576153250166027710283027342082068),(763,2495028564418346339810553052266518),(764,2072757),(765,77682782123219643855609992),(768,8855121781692070961176),(771,314473646385435442613838397520),(776,1720444884026638398),(780,2576145825245727513675354702397462),(782,9298239956233342033961),(783,1035914782559625239),(784,128150638416193211930918962),(824,5132058759699407531524040141357188),(827,633902378396380560843347345568),(828,1144052860663316666),(838,19608465937530313344243866009583460374),(843,2015337),(849,122106193731488467881656354),(850,2576175540340474259280834415018016),(858,7896021713497137275014),(859,14093884498192089202719),(875,188188649182078803550041849860),(876,14351864145614343290884),(877,14647012050793696116740),(878,314471832406338143370275766292),(879,14352044302795457003554),(880,15089733908562725355524),(881,14130642861308592717904),(883,1032479775975929111078129664060),(884,309521886043754414385807376404),(885,3547445),(886,124826092412252981700476978),(887,14499618272979467206722),(888,140754603188397),(889,3547409),(891,3252501),(893,19275672138467955724088101795205906440),(894,15238150153586308833330),(895,15637282883),(896,3318043),(897,2015473),(898,6235715653377287422097),(899,3547423),(900,3350817),(901,2097393),(902,231),(904,14942340130748496445506),(905,14610298719827390726178),(906,14905446625006743552034),(907,15089914065743839068194),(909,3416373),(911,38388006895683750425436213),(913,1153060607189762100),(914,2109625641027444646751467171266582),(915,314474553079782138636379930655),(916,3252537),(917,9076766473643973836935),(918,103367511432038389325045791),(919,6896306495139223013310336451420183),(920,129202415255684),(921,218259904028738),(922,138549740404761),(927,38388006850642804537008153),(928,99438428722307900170190916),(929,2941257),(930,126035018123768025208995866),(931,129661795582611912733114394),(932,14610298737421724516418),(933,80273342496803),(934,126035018231867610875183154),(935,129359564235807841105625138),(936,80273342496875),(938,3481969),(939,8597142120530150047897),(941,3514709),(943,2892119),(945,17181843687),(947,2097321),(948,122060220809366),(949,756685010740740136),(950,900800198816596040),(951,954843394345042004),(953,1134987379439861884),(958,3514721),(959,1143994578694602878),(961,1080944183911415920),(962,963850593599782998),(963,1153025969956905120),(965,3449191),(966,17181769943),(970,1035908187637710950),(972,3137895),(973,9445786907568770375825),(974,2292184663456931934276724996833312),(975,684627416702812184),(976,17114833128),(977,1008886589873487968),(978,810728206269186100),(979,657604719426961424),(980,15636914216),(981,1139534415078768788),(982,99517144924307),(985,1900759),(986,8855473082259450224692),(991,9445786911417061073041),(992,544757999263912821904232202372),(1002,12987503176741796053024),(1023,7047444454062500708488),(1056,711649014467035166),(1071,2150145892881844370974053398265860),(1073,812122821762973238486863740936),(1086,2109610786955935926285395390889992),(1095,633901773306272447823716139170),(1107,9445881522749001416894),(1119,1053944579265675409),(1121,954849990944653375),(1123,9076788993295270715540),(1125,7822306782151550607506),(1127,9372080983420290474079),(1129,7527068804979180544132),(1130,21103847432788343848839105142306635796),(1134,14093884494345342296095),(1180,103366958043230825345597513),(1181,1053947328648847525),(1182,846776247090651269),(1183,14093884498194169839678),(1184,1720444885033271327),(1185,103367511432038939215175702),(1186,9445881522749269713084),(1187,1080950779504418839),(1189,3383639),(1190,2089320948503085798949074168365064),(1191,1720444885033295903),(1192,3416445),(1193,3121505),(1195,2535603292888878138225496202870816),(1196,115457101795695841719935038),(1198,16980385973),(1199,9445872506202152935572),(1200,102762974726247580644745236),(1201,1148539965200285846),(1203,77380661348755688532476049),(1204,3383679),(1205,3137917),(1206,314474553190408551085338230815),(1207,1144046262788087982),(1209,12617964806319058239519),(1210,3121521),(1211,2576175539736601708340871393149008),(1212,1067452076055724084),(1213,77380144839925472955728031),(1214,1035941177416278153),(1215,17247993952),(1216,15570272352),(1217,140754468872412),(1219,1013397337601654920),(1220,1053947327709200543),(1221,87421443293320),(1222,140204712829085),(1223,990909030104211609),(1224,17181515945),(1225,139103322054825),(1226,287233222348656069942127542292),(1227,17248010364),(1228,905311496300560529),(1229,88520954478622),(1230,689133215487361054),(1231,140204712886453),(1232,103668968123693699798007840),(1233,3137889),(1234,14130642861308324216864),(1235,16175079625),(1236,117110136520861),(1237,3416405),(1238,2352999702804366491168061698342932),(1239,128103305773080),(1240,124522938512046053061689376),(1241,1062973770363863209),(1242,720663361822457991),(1243,15827743316089871400992),(1244,87421443252359),(1245,3449173),(1246,16510427305),(1247,14093884491596093440062),(1248,1711436585663029340),(1249,725166411693146140),(1250,17181843657),(1251,689132662241525788),(1252,135802303979668),(1253,8633913993345218453666),(1254,16576921686),(1255,1761481),(1256,7379386762146062336052),(1259,9371635122109512581172),(1260,8855126288044705611828),(1261,2150158270771006118241827568320546),(1262,2097367),(1263,2576175540341064627155384631164976),(1264,1108003719121911891),(1265,103366240968851),(1267,7822108620468337147932),(1268,120960709206164),(1271,314474552489441286233616810015),(1272,1044947826982305928),(1273,99517748977817),(1274,77379886544969447977009311),(1275,12618144956902162473030),(1276,127554691555464),(1278,87971199090823),(1279,3383655),(1280,2097407),(1281,1153054008510062752),(1282,7748727257969557929808502066757654),(1283,1044931332160143496),(1284,99516339658888),(1285,689133764974657566),(1286,7822108621017824526366),(1287,1153060604640207001),(1288,114852565098911131708653597),(1289,117112082866324),(1290,1900775),(1291,106389051217826614903808017),(1292,905311496300576913),(1293,14020520860264573075516),(1294,117112082432133),(1295,9298113886230101631065),(1296,7822320306140880773172),(1297,1044959372391325892),(1298,7822320290747717984280),(1299,141301472280660),(1300,633902378027499722565288738976),(1302,38388006895682650980876319),(1304,1044959372659728548),(1305,3449175),(1306,3137879),(1307,115759001083088888255889478),(1308,3449161),(1309,2109610787560546446077945300156424),(1310,2109610786955935926285395525107720),(1311,2089175),(1312,5608458756888971116553),(1313,968361891083722887),(1314,103915996545052),(1315,6896603643066146632069766890299474),(1316,76171182126846889913057476),(1317,76171182140357687318487176),(1318,2535603292888878138225496202870864),(1319,15385147574505182036028),(1320,13023964333070359429180),(1321,2535603292888472287334577115463712),(1322,14020376745076497219676),(1323,103367843486943064869191750),(1324,2793801),(1325,103064763441275221303672900),(1326,1139538264241840292),(1328,2576168112700238546999185020272672),(1329,3514711),(1330,12617996333166656921670),(1331,103366241001619),(1332,102762273731957281459183645),(1333,17181769959),(1337,12581116359116990382112),(1338,14020088509750529450013),(1339,102762974726248130534875156),(1340,2535603292888472296343975930331168),(1341,314466089824209518745889587232),(1342,1892553),(1343,3514697),(1344,9445786904819991306397),(1346,314474552157359355011298205716),(1347,4706078626515515369947978233716756),(1348,277331515939624790701357154348),(1349,3547447),(1350,1967621539120760380468360454078472),(1351,812122821504678280811744927752),(1352,99136086609449551411879961),(1353,1053946228801650850),(1354,16980558056),(1355,3481929),(1356,900799097895395409),(1358,1139538264241578148),(1359,841834289141892124979080306756),(1360,56497301374353818056886856690868830228),(1361,855787295105867921),(1362,139649252048921),(1363,9445881522749001547966),(1365,117112081981461),(1366,1044959372659425413),(1367,38388006981251043833643039),(1368,1108003719926767639),(1369,62870636653085369849487502),(1370,12654903335411560087584),(1371,240188780625143531241661005846),(1372,120960574963913),(1374,12544308438262711230531),(1375,905316444572688532),(1376,72845455238512379174199438),(1377,87971199107093),(1378,99136972084698533870510150),(1379,1157529018351911047),(1381,1108009767241474203),(1382,12654903335411828588624),(1383,67101286662874168734933134),(1384,128150490734138837296627782),(1385,3481959),(1386,117110136520837),(1387,127558517104804),(1388,37783433260371048564957213),(1389,314463369556620914147390177311),(1390,2097353),(1391,1843401),(1392,2015433),(1393,7748766872050519959116362566647870),(1394,1843305),(1395,108203214782563847118676038),(1397,77379886387346209127006353),(1398,841837009925958029095454613524),(1400,102763306749625409193877524),(1401,140754468438197),(1402,77380661348759536823173265),(1403,2231322579062941979623303044972566),(1404,4686035993059998212127),(1405,812122821762932697843678650385),(1407,314470925933343368481358725158),(1408,9482513762529372700805),(1409,14130714927699528908848),(1410,138554102481008),(1411,103366240837765),(1412,1720444884563615838),(1413,15503769766),(1414,1843415),(1416,2393611563733162676467502080507924),(1417,103915996954748),(1418,314474552157359355011298205721),(1419,17181884647),(1420,1053946228331790493),(1421,91819959591047),(1422,114362699792520),(1423,108505446138378965351972886),(1424,76170185763930494244798588),(1425,2097383),(1426,14093884494345342009403),(1427,17114775793),(1429,108205022599515166275854434),(1430,4888640138428559205244554033037449),(1431,124257968619629),(1432,815249399827603589),(1433,1720444885033213983),(1434,17181884657),(1435,1153054008510111904),(1436,20771276762517267261319185874404474918),(1437,1900769),(1438,114852565098911130903347229),(1439,15503040581),(1440,1153060609606951100),(1441,102763306749625409194074141),(1442,959382179284066437),(1443,17181941941),(1444,8855473099851636269140),(1445,1035945576267300947),(1446,2109625641027444646753116438708246),(1447,103366241058837),(1448,981902380337037398),(1449,959382182505652377),(1450,124807187701924),(1451,1062977068026208420),(1453,124806717800596),(1454,968391031027835033),(1455,77380661420849018577494191),(1456,1017921279804940452),(1457,14093884498192559169598),(1458,21104030026474001425656910898033664017),(1459,846786653983331405525146026057),(1461,14020376746176210174044),(1462,959382182841196691),(1464,2576175539736011349473519827648544),(1465,2576175539736011340464119670374431),(1466,122408425186410819356295234),(1467,1004420922859872286),(1468,1153056760309465214),(1469,12617949347),(1470,125731864331660682236395552),(1471,9445687828371732676624),(1472,12148039708),(1473,64382642513860942950875268),(1475,959382182505652371),(1476,2576168112700718175857000131002400),(1477,14093884498194169970782),(1478,102763306749625409193877529),(1479,12544740797021346791491),(1480,12101964889459450839107),(1481,1044931881915711527),(1482,1108016365787996386),(1483,1148548762434330850),(1485,981886983952621719),(1486,106389641527148872808988745),(1489,633902378359568160581247025326),(1490,16980558049),(1491,2089185),(1493,1139534415078654100),(1494,4300366066397728973297321344311428),(1495,1108003720128938134),(1496,103366958029716727928627222),(1497,120960574890132),(1500,16980558065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126424183791179 0x1994094851902aa 0x7409088df0c8a 0x20431a844b068e) (w 0x2cc1a0833f10c2 0x230431c88c9097a 0x231405488db0186 0x199408186ec803b)) (q (w 0x236c1a0833f0c8a 0x2063ad87bb0ea6 0x92081c0c512c5 0x574090c2d705a2) (w 0x1f6c2cb806a8253 0x55620d8421117a 0x2e420b4c65102d1 0x5540b4857b0b2e))) (q (q (w 0x236c0bb8759152e 0x7a418d822a82d3 0x16442a9855b0c56 0x234443083610b82) (w 0x2184103416b8d7e 0x5ac46b418191a2 0x1944094814f02d2 0xce400488c11192)) (q (w 0xcca0b4c8d10206 0x1f6c36182f9117e 0x235c0aa8531033e 0x1944468886102d6) (w 0x198c52a867682ab 0x236c43086c3004a 0x5560ae81550ca2 0x240aa814f0251)))) (q (q (q (w 0x5ec0bf83390ffa 0x237c0b480c10232 0x18e425e88d10102 0x26ac3bb88c50ca2) (w 0x23240bb875b0f76 0x482094c8c111b6 0x2e6c08141218ca2 0x253c46f812102be)) (q (w 0x25a44628129107e 0x236c46481770ea6 0x6d409c41039182 0x4a651f85208243) (w 0x4a40ba808116ed 0x232425e81770206 0x231446d88c10c72 0x20456184588207))) (q (q (w 0xcec19f817d16ee 0x5d446d8639097a 0x4ea094c8c50232 0x20422c81558192) (w 0x18e425e833b067e 0x206462811911b6 0x15ec2bf85db11ad 0x11643a989ff0a12)) (q (w 0x192404088df02aa 0x26f403788cd111a 0x120c225834706fa 0x218408c8129090a) (w 0x18e425e833b067e 0x206462865111b6 0x4a61be858d13e1 0x25a44a78a3f11bd))))) (q (q (q (q (w 0x55641f88db0ea6 0x178408386b911bd 0x1f6c213847f032e 0x40403583b713e2) (w 0x1bc094859706ae 0x89416b82d10012 0x23440608b9b0672 0x1ae41f86510282)) (q (w 0x31424383ab0cbd 0x1ac09d806f0672 0x2040aa84590192 0x126c24c87fd117a) (w 0x2314328801d0206 0x12f4059833b067e 0x30c46086391192 0x197a00ec0a911b6))) (q (q (w 0x193432588bd02ce 0x237c326875915c2 0x5dc3a9894b13ee 0x7419e88db091a) (w 0x2a446480c31182 0xb5c16886b2803b 0x2063cc856680d7 0x237a061c70d1199)) (q (w 0xc1c19a4103974e 0x1f1c2f9869f04ce 0x159c4ff8ad30f2e 0x197432788cd0b96) (w 0x1504204843111ae 0x1b541a0833d017e 0x191459d857b037e 0x14aa05fc8db0cca)))) (q (q (q (w 0xd0419e85cb0102 0x4a637f80818cca 0x1b5432e864f119a 0x2fc2778b3b0af6) (w 0x2cc5d388df0c8a 0x2a600e80a911b6 0x167c059c1711119 0x139205fc6d10cc2)) (q (w 0x42424b85cb07de 0x277432788c5119a 0x19141a0833d0cba 0x22f20b4c6d502ab) (w 0x235c0b4816b95be 0x7405487fd017e 0x5a62bd8660817f 0x2fa0bbc6d10cc1))) (q (q (w 0x233205fc01d15ca 0x193432d417b8b0a 0x298c04c417d8d82 0x22f428484970f1e) (w 0x16142cb888d119a 0x192c0be857b0b32 0x23120bfc33f067a 0x1b040bf81d793ba)) (q (w 0x2a43fe80bf11be 0x11c242401d803a 0x59c3ac40a98902 0x5fe16087a8817f) (w 0x12f424c80bf1579 0xf5409e40bf8c72 0xfc45e80bf1192 0x2a4241844906fe)))))) (q (q (q (q (q (w 0x230408d86510016 0x2cb43688542840f 0x4f446b806100c6 0x564007808109b6) (w 0xf54288850d11be 0x46c00588d10a1e 0x232210bc4ab09de 0x233445e8217017e)) (q (w 0x230410385850b2e 0x2dda05fc8db0af6 0x3ac0ac81750252 0xe0c466800f017a) (w 0x121c27784ab070a 0x46c05f84430152 0x234446d817f0ffa 0x15ec328801d0016))) (q (q (w 0x2fe1c18482817b 0x235a05ec2190179 0x110c05441298afa 0x2f43d9417f8ca2) (w 0x29741b28556817b 0x1143568482840f 0x19642a485770ae6 0x121a10bc3850ca2)) (q (w 0x161410b42d5808a 0x192432288cd11be 0x2b4205ec01d017a 0x163445e849302ce) (w 0x85e325833f067a 0xcfc31e80d108ad 0x257446440d18676 0x23242cc80b28637)))) (q (q (q (w 0x3ec25582788167 0xb3c0b6815d02ae 0x2cc32c86230d2a 0xc6c36a80030016) (w 0x1962059c8c909aa 0x257c5d586270a96 0x135436a80b30f56 0x1bf434a40b39192)) (q (w 0x3fc22b816d0ea6 0xa2419d833f0192 0x55e45288c10c7a 0x12ac1fc842b001d) (w 0x20fa0b6c53f0a86 0x25cc27787fd04f2 0x123c19e8a650562 0x1840db813e84f3))) (q (q (w 0x1ff406a888d103e 0x2b4c068845701ea 0x9e43b087651356 0x2c19d833f02ae) (w 0x123c46486d50006 0xc6c45288c10c7a 0x1ff41ea818c81a3 0x252c4ca82b10202)) (q (w 0x27416880d50a26 0x57440f800f0ea6 0x137426c8b8f02b2 0x18f406884b3094e) (w 0x229405988c1091e 0x233400588d10636 0x1844c340b39192 0x1ff441f8101111a))))) (q (q (q (q (w 0xac44b984e501ea 0x2e3c3a9894b13fe 0xcf4227848f0c72 0x45c0c640d19192) (w 0xe720abc00b07aa 0x102421181298252 0x1d9454b81b10a82 0xcec19f833d0132)) (q (w 0x1ff424b85130c96 0x144c04e82d102ae 0x135c007815902ba 0x129c06888c109a6) (w 0x1b5400588d10966 0x1024094409d9192 0x2a5c0d8854302da 0xcf424b80990eca))) (q (q (w 0x192c19d833f11a2 0x237c2be808081a3 0x5b4277851511ae 0x3443fe81ad0a7e) (w 0x2e8a068c64b11a2 0x148c11282d705a2 0x5b425583f902be 0x55e005853f0a86)) (q (w 0x57e25581bb02b1 0x14f420480550251 0x2643b28a9702be 0x55c0df87fd092e) (w 0x2cc46d809d01a2 0xcfc468833d0daa 0x2324325800b0676 0x1aca02ac8c5119a)))) (q (q (q (w 0x27632686af0912 0x1c34464805502d5 0x154a02ac01d017a 0x125404c40b386b2) (w 0x266325833f067a 0x2c403582370301 0x193404981a9015a 0x1ff446f87db11ae)) (q (w 0x106c02584ef107e 0x26452b8409083a 0xe741d08939074e 0x3d43c78a7f14c6) (w 0xcec19f833d0b02 0x237a035c4930c96 0xcfc19e8a571402 0xa0430140998926))) (q (q (w 0x106c2e487db11ae 0xe742b38409083a 0x3461a0833b067a 0x180c2e48b930add) (w 0x10743ed828100ba 0x235c1a0833d0812 0x2b4c0b380d10afa 0x124c04c8765152e)) (q (w 0x9fc46b41298c96 0xb4419741578afa 0x7dc0ee822b059e 0x23444308213042a) (w 0x4a41cf804b02ae 0x2a5c569816701a2 0x1ac44680990eca 0xcf456e88bd0926))))))) (q (q (q (q (q (q (w 0x2314325801d0676 0x15438688cd017a 0x1ae2cc865e803b 0x295c46f40998c9a) (w 0xe7439d894b0132 0xcfc19e857d0836 0x34636988d70676 0x13dc29586650541)) (q (w 0x55e32689bc8253 0x237c52b8a350251 0x235c06888bd02ae 0x34619f833d0da6) (w 0x1e2c23d82b50add 0x172c09487c51466 0x192c1a0833f067a 0x1b4c46b415f89ee))) (q (q (w 0x193446f815f02cf 0x124c45e85a10cbe 0x1e6428440d181a2 0x1b4c46b857f0252) (w 0x34444682570c96 0x1c344668055003a 0x84a00ec0bd118a 0x2624196405580c2)) (q (w 0x3463128a30817b 0x4a6311862d0151 0x2eca0b5c2890e99 0x112c063416d81e2) (w 0x31e08a80dd051e 0x10b20c0c44708c1 0x2fa11bc8d1001e 0x9042e340bf8236)))) (q (q (q (w 0x9e62238a1284af 0xeba150c5490aad 0x168459d42b186b2 0x1b540df8540856b) (w 0x5c43b38094859f 0x148a04ac2cf0a6a 0xef42a189dd035a 0x25436a8ba70782)) (q (w 0x55446b4095859e 0x237c4c8859f117a 0x19845d3888d0af6 0x1b5404a87fd0582) (w 0x43c289883e812b 0x13bc251847b046e 0x1ff40df85410a86 0x22344c888bd02aa))) (q (q (w 0x298c4ee88c502e2 0x40c2e585670f1e 0xd0419f833d0c92 0x5ec330857b012a) (w 0x1c2c46b40958cc2 0x8fc2e34095812a 0x25636a80948207 0x22320aac4490151)) (q (w 0x197a11bc1710ece 0x14ec05242cf8b1e 0x29604a82370a72 0x223405285370ecd) (w 0x5ea04ac09502e2 0x75a052c88d01ea 0x1e3c53f8b910926 0x15ec2c288cd01ea))))) (q (q (q (q (w 0x23242cb88bd0836 0x3d633087a9012a 0x15ec10b80811199 0x13dc36588db0c96) (w 0x232407a86c311be 0x57c4664081812a 0x237c040865f0c9e 0x3d404a88c90d86)) (q (w 0x57e3268ae08103 0x1cec4ff85990149 0x29645e857b1722 0x5ee04087b31189) (w 0x165c0bd40a5814a 0x22f2052c0a502f7 0x2324052841b02f6 0x269430840a5812a))) (q (q (w 0x75e36580f482f7 0x188456986970acd 0x1b0c46f86650b96 0xd0419f833d0c92) (w 0x204462865101ea 0x75c46d863b0512 0x2b8445e40c38186 0xd8c395833881eb)) (q (w 0x110c5a980f1018e 0x126424f88c10ffa 0x194404a88c9003a 0x22940528081118a) (w 0x231432880f50186 0x20637f801d8102 0x204330801d02cd 0x2062218a12803b)))) (q (q (q (w 0x27a204ac3890901 0x3743d640a581e2 0x155c25785528187 0x59e06f827881eb) (w 0x19720ebc0630279 0x1b0c4b742178d76 0xb4626a845e846f 0x148216bc0f10551)) (q (w 0x1e409e431b8782 0x24009876e8667 0x1dba1abc8fb001e 0x1dba1bcc0dd01da) (w 0xa921bec0db01ce 0x272a1bfc1e1051a 0x64c539438384de 0x276a1c2c4bf14d2))) (q (q (w 0x255a1cfc30b061a 0xe9631c84bd0cca 0x2e221d3c02f03d9 0xf5625e83ad8cca) (w 0xfe606680d70dc1 0x1e7a202c4bd0dcd 0x2034004800f0026 0x189c06f84628847)) (q (w 0x10ae365842e884f 0x10b633282e31421 0x10be20e81970a5d 0x2192218c59910ad) (w 0x2c7c2b5444b8b2e 0x11f62c2887488b3 0x15aa23fc41b1479 0x72c0e3864706da)))))) (q (q (q (q (q (w 0x15a223ec47d0913 0x5c442b448b8b96 0x374076874a895f 0x21942ce887e89a7) (w 0x71c2b484890b96 0xaa226ac57b0396 0x78451844d98c6a 0x13962cc865a89b7)) (q (w 0x2192273c2c110ad 0x162c2ce88750912 0x14360d583308a13 0xf42287c397110d) (w 0x166c5ab451181e2 0x193c167451383c2 0x145e07682ac859f 0x136e43484db10c9))) (q (q (w 0x221a291c5990f65 0x14de32285358d86 0x192443a863f162d 0xf841b245378a6e) (w 0x139e2cc84e68a73 0x2a1a29dc9ff0ad1 0x27843a6453d8192 0x15a42698789007e)) (q (w 0x4642e58139027a 0x161441b88750356 0x12642738a2d0fea 0x7240e38639097a) (w 0x221c33285370396 0x15ec2fc8883147e 0x1b4c43f841b0cbe 0x14aa269c6510cba)))) (q (q (q (w 0x1d2c3e3817f09de 0x15a4580828f15a6 0x172c0788b530eae 0x161427388750fea) (w 0x71c26988690886 0x221c33285370396 0x15ec2fc8883147e 0x1974369887f0cbe)) (q (w 0x194432f844b0ca2 0x112c58688708897 0x2cec2cc84ae8897 0x134e50a8874895f) (w 0x72431c84390e99 0x29fc54744e78396 0x124c244836d0f1e 0x150e078813e8a83))) (q (q (w 0x172c44386c312cd 0x1e5c3e985f3037a 0x15044ff80570406 0x106c2c288750912) (w 0xb043fa859110fe 0x112c43688790386 0x21942bd84af10e2 0x14aa101c4310b2e)) (q (w 0x21d4218c66509ee 0x1226326864f110e 0x199429ac5350cb5 0x14ac14f88748a83) (w 0x80c32f454b8d3a 0x72c0e3848a8adf 0x1b0c44384d3038f 0x14dc3e2878b0cc2))))) (q (q (q (q (w 0x13dc34e448b8406 0x14dc29a84d38cca 0x21c424584890406 0x220c225886d095e) (w 0x172c29a45c18bf2 0x21c424584890406 0x220c225886d095e 0x21d2245c5c10bf2)) (q (w 0x17042e4848b0bb2 0x139c26d88568917 0x21d43e1857f0afa 0x15bc312864f0912) (w 0x14dc2fc88830cca 0x12bc438844b10da 0x221a225c48b0406 0x112e101844b0306))) (q (q (w 0x112c43f820307d9 0x112e25e8a768407 0x292a245c44716d9 0x12be2aa855707c2) (w 0xdfa05ec1ab0179 0xc4c59b44db85d2 0x14de51483931526 0x3ac14d82e3102d)) (q (w 0x18ec0e281c90192 0x21920e2c20310b6 0x21a438d81c51426 0x18ec50d84608adf) (w 0x7144a8820310b6 0x1d3421b88690e36 0x72c101885b0c76 0x10743e945c18392)))) (q (q (q (w 0x20dc42b8a2d00e6 0x1d2c2498113057a 0x12cc26b802310e2 0x118409f88870076) (w 0x6d423183970242 0x7142e082e3102e 0x10dc2b788690e36 0x80c42d863b0e9a)) (q (w 0x152a090c1c90396 0x122443f41c589ee 0x1fd22a5c6d310e2 0x80c42d8121057e) (w 0x484332850e8243 0x176c2bd85088243 0x20dc12788168a13 0x6fc0d581b510e2))) (q (q (w 0x21d2287c20310b6 0x19343278887038e 0x165c23e8864838f 0x4843c481c70cbe) (w 0x193c2c5865e838f 0x21d426a83ec88fb 0x21fc284888708fa 0x71e0908789038e)) (q (w 0x1fd410182bf10b5 0x198459d854a89ab 0x1f0c0e3857b0cbe 0x122443841218242) (w 0x19943a687c31676 0x72c0e4864d110e 0x10e4101885b0c76 0x19940e241c78242)))))))) (q (q (q (q (q (q (q (w 0x2cec43885350f86 0x7142a084e6838b 0x196a0e2c1c70242 0x71443f81c78da6) (w 0x1a1416d897a8913 0x1bb441b87b10a1e 0x1934443866515f2 0x72425e848d0912)) (q (w 0x18ec0e588790386 0x48421c820310b6 0x4860e2887f0da6 0x4860908b3b10e1) (w 0x216c2cc82bd10ad 0x48609081c38406 0x13520e2c5991675 0x70c33041218242))) (q (q (w 0x48609088830d96 0x1d320e4c4dd0d29 0x192c09041cb8cd6 0x4843d9886c8243) (w 0x1b409f41218386 0x18141fd85e48387 0xbc1b242038bfe 0x54433c863687f7)) (q (w 0x1cca0a8cacb0522 0xd042a342918682 0x95e1f482568683 0x1bc2244c4430ed1) (w 0x3c41bc44d58d7a 0x85e326821686f3 0x9226ec64f1729 0x1b1c4c140258c9a)))) (q (q (q (w 0x142632288dc89cf 0x2512005c00b09d9 0x18ec21644ed8cde 0x143e07887c0885b) (w 0x14da29ac02d1601 0x13dc38f45378d8a 0x17e247805e8a83 0x2ce21dcc5030771)) (q (w 0x193459345478926 0x13b635d84ec8a97 0x1092269c64309a5 0x18ec209442589ee) (w 0xee620683b88827 0x103625a84bb0775 0x14e0298a411001 0xb1c38985d70521))) (q (q (w 0x2d8c34e8231049a 0x1d143e489c10d02 0x1d8453189510e9a 0xa2c08580b91286) (w 0x10e431c8645003a 0xb1c38940b98242 0x2d8c34e8231049a 0x25443e489c10d02)) (q (w 0x44423b876114c6 0x1bd437b86d906de 0x15be0908645003a 0x2d8c11882c70d45) (w 0x25443e489c10d02 0x162e090876114c6 0x2c2434082310e25 0x1d3437687c30f62))))) (q (q (q (q (w 0x191415b82c7061a 0x58c3a345c18242 0x270414a83bb01b2 0x1f0c3e489510e9a) (w 0xdb41a085c10d42 0x1b842c5847106d2 0x44408486db0002 0x4842b78645003a)) (q (w 0x12840b18148852b 0x1e442dd85d10e22 0x8c4163830d0dbe 0x27043408b630d3a) (w 0x162c4a887c90e02 0x250c3b08a631466 0x191400e80b9052a 0x123c57c84390c72))) (q (q (w 0x2e6090834d069e 0xadc37083410dd9 0x2d8c1b7836d0216 0x252c4b4847108ea) (w 0x5260908645003a 0x1d4c34280b908a9 0x18e41a781490f62 0xd0205cc439091e)) (q (w 0xc34118874f0e2e 0x1a141b682b7058e 0x11d45b18b090d02 0x252c4b487bb08e2) (w 0x2e422887530eb6 0x10e424786390c8a 0x48436b40b98242 0x58e1f086988293)))) (q (q (q (w 0x197431386290ead 0xade07287ac852b 0x154c2aa83df07f5 0x83a1fdc5bf09ce) (w 0xdb42b344a18b32 0x1bbc3b8850689cf 0x191c1b684768a0f 0x162e07c8b828adf)) (q (w 0x5241dd84b908a1 0x11422ddc1210dc2 0x25444d584c707a6 0x1b6437a80d887a7) (w 0x3b425b40d98242 0x45406e8138896f 0x175e0df813e8b83 0x1564018859504ad))) (q (q (w 0x2d6c17b8363155a 0x3c403681df055a 0xd0c274846483bf 0x243a12bc3bf0796) (w 0x2152232c4ff09f2 0x1196232884709ee 0x176e35586a90c6d 0xe0c11581f70419)) (q (w 0x8bc12b83cd00c2 0xaa40e88635051e 0xbdc17482f503c2 0x77c078851105e6) (w 0x1f440ce881483bf 0x64c0cb87ce841b 0x1074477420d841a 0x1d7c4a142578842)))))) (q (q (q (q (q (w 0x144625e848d0a4e 0x120a2f2c9a50a55 0x120a2ffc0450092 0x184201dc03b007e) (w 0x140434e46119606 0x1ce41bb46138cd6 0x140428189da86ef 0x48442f46218242)) (q (w 0x18b609086e08c57 0x2335c1210db5 0x48438a40018242 0x23e090808e8cef) (w 0x1c4a34bc1210e2d 0x48436f46998242 0xb2e09082ca8d43 0xe7a351c12113b5))) (q (q (w 0x4841fc439f8242 0xfe632887028243 0x1aa640480730fcd 0x1aae47f86c711f9) (w 0x19da357c599002d 0x189c55c46b98002 0x23c420e87ec8d7f 0x115c09083ba8d83)) (q (w 0x1b5e20d85f28da3 0x249236cc0610279 0x1e8a36dc64d0c9e 0x24540098009001e) (w 0x1b8631683ba8dbf 0xa94583828f0f3d 0x128c20184228dcb 0xf9435e845d114e)))) (q (q (q (w 0x193417b8249133e 0x92426a83128493 0x58a124c7f7101a 0xf641d8416387be) (w 0x314256815c87cb 0x13d4278874888bb 0x1b9e12080888d7b 0x1a4a377c34d0dc1)) (q (w 0xe1a378c5ad0b66 0x18d45a946f5807e 0x3c44fe82a70382 0xa4614887488def) (w 0x2e633284f70171 0x24c45bc83190a3d 0x4fa28fc3cd0792 0x256237cc13d0176))) (q (q (w 0x16b405946fd8cca 0x1c2a059c8ed0b62 0x110c04a46ff8da6 0xe7a04ac65102fe) (w 0x16e435147018b6e 0x1b0c32686b08e1f 0x24b458986f08e23 0x1b2c3b34227844e)) (q (w 0x1c4e1b6839c8de3 0x154c3d9834b1212 0x1c562d885ad0b32 0x13721bbc62d06ed) (w 0x1c5e2d885af0b0a 0xe9e2aa83a70aa5 0x8862d885ad0442 0x1cc238dc10b08e9))))) (q (q (q (q (w 0x5a38fc0dd01da 0x199459e472b82e2 0xf5a399c2db1626 0x44c38243d786da) (w 0x16c398473981b6 0x1d162cc872a8e63 0xb523a3c6290549 0x27fc1eb42d58092)) (q (w 0x27cc117474b9296 0x197c07886270c52 0x1f0c4d58a468e9f 0x16b4246843909a6) (w 0x16bc26e891f0b96 0x24c436989290b62 0x245425e86390d86 0x1984365892d0daa))) (q (q (w 0x15f424987148b5b 0x88455f88ed0836 0x10b441781b501d6 0x254451c874f116a) (w 0x16b43e187c511f6 0xf343d9890909a6 0x247c2e586cb125a 0x16bc36a891509ba)) (q (w 0x24c436989290b62 0x88640686610d86 0x424239836d0165 0x134c3e28a33092a) (w 0x13dc365892d0b96 0x247c11086c31262 0x24a42d885af09ba 0x198436a89150da6)))) (q (q (q (w 0xf5439789428167 0x23ec31c84bd0872 0x1f144d58a330166 0x125427b84d30f86) (w 0x172c32086cb125a 0x1b5448a84dd123e 0x1b4c49485b10b5e 0x88433086c31262)) (q (w 0x2cc3d989088167 0x88607882a68167 0x1c422d6c94b0add 0x16bc2d989310a3e) (w 0x24e430d84e68a3f 0x134c3e28a330f16 0x24a22d7c64109ee 0x2ca2d8c0b30b22))) (q (q (w 0xaf445a45b38b32 0x89e2d9889d044e 0x24c432689dd0a3d 0x23b42d789088a3f) (w 0x147c2e5859713ba 0x1c5c48f80b30af6 0x16cc39589150b62 0xb044064227844e)) (q (w 0x2c39887e88a3f 0x46413685a3027a 0x13bc29089df0356 0x227432083cd0792) (w 0x16bc484841b0b66 0x1b5448a859711da 0x16c436189310b96 0x1b2c4968717123e))))))) (q (q (q (q (q (q (w 0xf36059857b044e 0x4e409e803b0e3d 0x22d442781ab0232 0x12f424c82bd145a) (w 0x24241e6809511f6 0x165c476841b0b5e 0x2454059857b0792 0x172c365892d0daa)) (q (w 0x227448f86c31262 0x1c5c2d882270b66 0x2ce2d9889d0a3e 0x106c24984f70a4d) (w 0xf260758138844f 0xf363208a370a55 0x1f1430d878b09cd 0x172c320852b079a))) (q (q (w 0x16c09e44e786da 0x16be02183888a3f 0x16c627d85d50d39 0x14aa2d9c6a10f21) (w 0x8c23347118cca 0x1c5e03685d68e2b 0x172c29586150ad1 0x1cbe02b83a28e3f)) (q (w 0xf22398c1110cd5 0x35c33543c9836a 0x1d5e0a484508e9f 0x21223afc5eb124d) (w 0x6123b4c1a70376 0x18c3b94771829e 0x1b823c8c0dd0f1f 0x204a3c9c34f06d2)))) (q (q (q (w 0x9263fd88110492 0x1ea62d585a90dd9 0xa461b4836d0521 0x12e626384b90e91) (w 0x15b2263c1ad1029 0x17140f647ab83e2 0xc4e05983128f5b 0x2622115c0b30455)) (q (w 0x2cc54047af8166 0x17ee05985fa8f7b 0x2a4a3e0c0b31491 0x2cc58c47d38166) (w 0x1f6e059897a8faf 0x1efa3eec0b31275 0x2cc4fa47bf8166 0xbc605982f08fcf))) (q (q (w 0x223f4c0b315d5 0x2cc57a40098166 0x1ff6059888e8feb 0x3a406c0b3117d) (w 0x2cc009400f8166 0x1e6e059879a8027 0x14da13dc0b304f5 0x2cc03f45378166)) (q (w 0xbae05982ea80ff 0xaca095c0b30255 0x2cc1c142b38166 0x2ce05980bc8707) (w 0x1dca05ec19d0a61 0x6c43f948158226 0x20a240bc99b100e 0xb9a40dc1b5037e))))) (q (q (q (q (w 0xc2428342e78d42 0xc4a184c39f0d46 0xcd419b850785e6 0x1f4c18983308d43) (w 0x1a86350826f04ee 0x207e0e881cd0551 0xcd2410c06103f9 0x6ac4e1482f8706)) (q (w 0x20ee03987de906f 0x11da150c5890541 0x20a22c4c11106de 0xa820d1c1a3098e) (w 0x39c3d142a183c2 0x166c1d940e781b6 0x20fe06d8138898f 0x24009800f0029))) (q (q (w 0x131e03c84c6909f 0x85242bc5cf0be5 0x78426d859b0706 0x18408b813689b7) (w 0x217e13b87ae90b7 0x20da286c50d066e 0x43c41e4837821e 0x21a62ca821290cb)) (q (w 0x1a7a377c34f0ddd 0xd040e545d38ba6 0x35c33584b88397 0xd0622b8451019a) (w 0xd3c377862d0395 0x12e613787d68397 0x4e2436c209027d 0x8c417341b7836e)))) (q (q (q (w 0x1a04163824d05cf 0x12f449f8b8b0d0a 0x1e642b648718cca 0x72243ac5cb0dfa) (w 0x163c53541c98d92 0x1a7414f88b090f3 0x594438487f8a56 0x298c4a887c90d0a)) (q (w 0x2c444a182970ec2 0x199421c84f7097a 0x43c27c894290e3 0x156414788ca9107) (w 0xb6c1568b55054a 0x113c37486850b6a 0x2d5454e822a910f 0x85412882f106fe))) (q (q (w 0x12f405c42f18422 0xdfe030877e8173 0x223603680610ee5 0x223e2aa83e10b8d) (w 0xf8432d86d30b8d 0x155c2aa8629047e 0x16641e88b5b0552 0x14e42aa43d183c2)) (q (w 0x166432f86250aae 0x7841e880ed089e 0x198431285fa87a3 0x22342cc865f0bf7) (w 0x1e42fd48918186 0xf461e885a1137a 0xbc218fc64b063d 0x81a178c1e113f2)))))) (q (q (q (q (q (w 0xbc403680610692 0x113c2cc81e10186 0x1e4178420787a2 0x81e1e882070b42) (w 0x19821e8c6c90ecd 0x14e22fdc59f0d8e 0x14e62ab8555005a 0x224e31286290552)) (q (w 0x113c2cc81e10cbe 0xdd40fa8724912f 0x190c31c88708e4b 0x2266361892490e3) (w 0x1b2c16986230cb5 0x15541aa810285a7 0x18943a38557113b 0x7842d089bd134e))) (q (q (w 0x173c0f98568914b 0x1c3e2db870e916b 0x78415486291379 0x22fe03b87ec917b) (w 0x19943dd80e1110d 0x1c4409875b0f3e 0x136c0c1845500ca 0x20444038639097a)) (q (w 0x22940f085a10fee 0x1bea443c8bd0192 0x38441484c90332 0x1c403b87a30fca) (w 0x42426d804b00ca 0x10e448c88730c72 0x1943b941998192 0x20cc26d893d14ce)))) (q (q (q (w 0x12f425f8885148a 0x136c0cf88be9183 0x21c427b8885052e 0x22fe084864b0872) (w 0x1dc37d819f0fdd 0x222431c84db0096 0x42445f8183126e 0x32444381991182)) (q (w 0x81c21c88a5117a 0x1b920ccc8970b42 0xa92372c1e105ee 0x221e14786fb85ee) (w 0xb4a45ec1e10f46 0x299c3d342d38966 0x66c0cf82f70f9e 0x13dc443877e8f9f))) (q (q (w 0x192c08487cf052e 0x264c37288bd05a6 0x1e84032807100ee 0x16840f0819905e2) (w 0x6661038439112e 0x2004169c9931149 0x1244246848f100e 0x1e920ccc2070332)) (q (w 0x60c45d42078226 0x71445780b905e3 0x6642cc88a91172 0x4044c5883c8dcb) (w 0x22ea3d0c87115f2 0xad445787a102ae 0x1b940cc88b900f2 0x1e8615a86e482af))))) (q (q (q (q (w 0x1e84457887105e1 0x16840ab87fb0212 0x55e0cc88b90dca 0x1982178c6cb10f1) (w 0x1bc40ab46e58d96 0x22bc15a88a882af 0x6640ab848d091e 0x6661b287c082af)) (q (w 0x298c56987c915c5 0x140c2ea84710eca 0x224c32d42b586e6 0x1eba3d0c59903c2) (w 0x171634983310b8a 0x203a3e7c1130f05 0x45c40a4871857e 0xedc1fb838a902b))) (q (q (w 0x11c3b948798766 0x225e0998772910f 0x22960f1835d02f1 0x45c45ec1130efd) (w 0x7f612881fc917f 0x4da128c2150422 0x1d940648a97158a 0xdb421c856f132a)) (q (w 0x20a40d181329183 0x232656c88288347 0x232e06482e31509 0x68a257c549095d) (w 0x44c3d1866515b2 0x246c57c8849022e 0x23360ab86d50d86 0x239c55f88cb0345)))) (q (q (q (w 0x45c08987a3119a 0x246c57c88491336 0x55c21c86d50d86 0x133403080e68347) (w 0x199456c88291316 0x1b0c48d8af91092 0x39e0ab81a30daa 0x39c47380791315)) (q (w 0x1b0c48d8af91092 0x201a073c1a30daa 0x39c0ab86d5057e 0x12bc12840e792fe) (w 0x2b3449c41a383c6 0x296c1a044af8836 0x13d4278846f0dde 0x1a021a0c63d0872))) (q (q (w 0x11be33284d30bd2 0x20ee09b8abf1075 0xf542f285d106ed 0x95c0cb810d14f6) (w 0x10e455f883b1086 0x1ba2086c665097a 0x10e433284d30bd2 0x150449a45e9897a)) (q (w 0x68e2cc81a29197 0x45c089877f00da 0x233623484f708ca 0x25443e4846f11e5) (w 0x298c0c7841b157e 0xa5c28880c90ec2 0x10e44668b111286 0x204a237c101097a))))))))) (q (q (q (q (q (q (q (q (w 0x18f423788cd8a82 0x39c36186d31196 0x2b3c3bf446f82ae 0x216c41a806d0142) (w 0x32406a81370e0a 0x1bb433e829a8143 0x16dc2aa829103aa 0x1d5423b85eb0b6a)) (q (w 0x1d4c3ac86eb1296 0x172405084550eba 0x22642cc85d90a92 0x18f421c841b1182) (w 0xd02050c4bd02ae 0x106c050810b0222 0x6ac144833311e6 0x13bc27b84f108ca))) (q (q (w 0x286361815708d2 0x63c20d84211075 0x2c4414b85110192 0x1d5a148c4bd0872) (w 0x29343bb85b71356 0x35c41d82570a4e 0xccc25e863d0192 0x1ddc2f485268683)) (q (w 0x11543a989ab12d2 0xd02288c4bd0872 0x33421c81ab0222 0xd0441b810c8683) (w 0x32406680d501ae 0xa4433280b90a22 0x2cfc2f5410d8c7a 0x26ac3aa85c908a2)))) (q (q (q (w 0x22643bb877b0bb2 0x23cc20d84af0a4e 0x43c42a81ab0666 0x10e40508291021a) (w 0x1b4c36181570c7a 0x11bc46680e7097a 0x1b0c07381571196 0x1dca050c01d0da6)) (q (w 0x45c089888d0346 0x214c18789be821b 0x1f24386810d1246 0x24cc080894314c6) (w 0x265c27b88110da6 0xfba086c0e70142 0xdb449c82918c2a 0xd062e584f709ce))) (q (q (w 0x91c2de866d0b65 0x1b5c2f5869d045a 0x176411385c90976 0x298c3aa87750f92) (w 0x106c27b87651296 0x8b621c83411246 0x218c297804f0341 0x1d644d58a970eee)) (q (w 0x1c24090862d08ae 0x12ec25a840d0f26 0x7431e8439097e 0x1142027c3690836) (w 0x149c3bb89ab0396 0x42c0878369009e 0x8b44a184710b12 0x18f421c841b0682))))) (q (q (q (q (w 0x13e14484f7003a 0x6d442983851065 0x23c403c83331316 0x204427b810d009e) (w 0x10e405089971266 0x13e36980e702ae 0x13a050c4f70a21 0x13e3258157057e)) (q (w 0x1e8a073c30f07d5 0x212408b81130346 0x2c2c488410d80f2 0x11ec0f783670aca) (w 0x2a2c3a68a330576 0xc3c3e587c30f8a 0x4040868b330a0a 0x1994321863d0872))) (q (q (w 0x39c40d410d8512 0x43409e899d01cf 0x201c473891b00f2 0x25fc36a86c30da6) (w 0x13c248848d091e 0x1392027c76702ae 0x12e43de410d8c9a 0x6d43eb83368343)) (q (w 0x7340e7820e8347 0x4360868936845b 0x15e2123c4210be5 0x48420643eb870e) (w 0xbb43d7882e87df 0x10360d5850d05f6 0x1142237c59b1149 0x25bc2ec43ef87de)))) (q (q (q (w 0x13e365804e88f7 0xdb41e6829108e1 0x20d2148c6430b96 0x65c294451181aa) (w 0x43c29985088acb 0x1d9a299c4f70c96 0x217c19845b3809e 0x2eb22dec1a70f7a)) (q (w 0xbb417e87e7101a 0x94c3fe42ed85f6 0x18b615e80168bd3 0xbf40e4466d8b66) (w 0x135626a83128393 0x2a3a33ec2bd1145 0x100c453469d80ae 0x1532358c66f0d62))) (q (q (w 0x153615682a70c5e 0x1fea382cadd1151 0x2bcc4544709968e 0xbdc382475795ba) (w 0x130a382c66d0eae 0x1d5e3fd82f71392 0x22c44578341116d 0x2ee42c2854d0f27)) (q (w 0x2e9432d84390c86 0x1f9c2a688ba8fcf 0xd04458454d8cb6 0x190c5dc8585116e) (w 0x153417b88bb115e 0x153621c865b174a 0x186445781010295 0x7c44bc814b8682)))))) (q (q (q (q (q (w 0x1a4c44588bb1162 0x188c33d84391392 0x1f9e2a6864f0c7e 0x22bc1a08979074d) (w 0x52c45b482f9676 0x22c40f8882f0b22 0xbec17b888b1176 0x189431f864f0fce)) (q (w 0x19ec21c87570a9a 0x153632187928297 0x6fc30c85c510c9 0x22c44bc854d03e2) (w 0x19ec44588bb10ba 0x10e45798b410d26 0x1716261864f0c46 0x168c09e82ed1079))) (q (q (w 0x18640df8101021e 0x20bc2c888b70a9a 0x22ec42e88b103e2 0x171417d82f71116) (w 0x130c312863f0c9e 0x1c141c6814b0e12 0x16cc33d8439089e 0x52e36582170cda)) (q (w 0x52a176c33b0ddd 0x52e2d980170582 0x1a9a17dc5f91165 0x1f0c23a85690572) (w 0x5aa15cc7610f12 0x1714475416b8c7a 0x19343a38add03c2 0x18fc0b588b305ee)))) (q (q (q (w 0x1b2c21c85ab0b52 0xb040f0889a8a9b 0xbdc2a687471016 0x13dc15c816b1166) (w 0x16a42d385ab0872 0x2474326892f0c7e 0x6c429f454d8c9e 0x141422a884d0966)) (q (w 0x1ea415c875309de 0x18f4144816b01aa 0x16a42d385ab0872 0x244c0e4882d05f6) (w 0x193c497891d0a9a 0x130c311863f0c9a 0x1b2c0b4814b0d96 0x5a604d822a8297))) (q (q (w 0x4da0d8c19d1359 0x1eb42ab41c980c6 0x10845be42b98aa6 0x155a17dc4f91356) (w 0x84a29fc35d03d6 0xe122a6c9f90706 0x1e44fc438589f2 0x1c7a2d4c7f710ce)) (q (w 0x1db22d5c9ff12d2 0x16ce0098009001e 0x1552116c27f0459 0x18945a083a70476) (w 0x164436385bf0c46 0x17862f08aa68b8b 0xe3c4fe88bd0271 0x178635885e08c33))))) (q (q (q (q (w 0x2a3a336c64716cd 0x12b4226404d809a 0x98c1f540c5818a 0xf8a04dc09f0136) (w 0xfa437340298052 0x98e075837c813f 0x184a1bec6511749 0xcfc31543e38c86)) (q (w 0x36600e80d8867f 0x1bf20a4c33b0291 0xcf41bb43eb8c82 0xdde32487aa867b) (w 0x1622226c6410b61 0x192445a44ad8c96 0x4be27f812e8b13 0xf4a202c6390809))) (q (q (w 0x191c3a543d38c72 0x14360d5850c8b63 0x1c92309c5a50e1d 0x190415a462b8222) (w 0xfee2c883fa856b 0x26a2d5c6410b55 0x191c1eb409b84b6 0xf5e320871e84b7)) (q (w 0xd02273c57d09cd 0x124c25743418c8e 0xa462be8290895f 0x16ea047c191011d) (w 0xcec0e5433f867e 0xab427185508397 0x5ba181c30301ee 0x124c1a0416f8d92)))) (q (q (q (w 0xcfe31c833e8677 0xd065dc862507f5 0x1b821fdc4391359 0x248220ac41500a2) (w 0x26022a8c5830b02 0x123c33d88e70b2e 0x27fc1bb45bb891a 0x52c39585ba8d27)) (q (w 0x1b1e36589908d4f 0x1a9c1e885bb0295 0x17442e5833c8297 0xe7420a83a0867b) (w 0x123440343d18b06 0x123c47344158922 0x182c2b545bb891a 0x16142ee8b968ba3))) (q (q (w 0x16045a645dd8a92 0x35441546a783e2 0x1b9e54b8afa8dc3 0x1562103c117040d) (w 0xcda2e1c5c306be 0x8aa2f4c3310bd2 0xb0444546ef84a6 0x1fe237ec2f1057e)) (q (w 0x1bf43fd82f1057a 0x1bf63218a0485e3 0x1982220c4410e35 0x37c3c14295852a) (w 0x86c10f831c8e0b 0x1c262e284c2863b 0x204a258c4e30961 0x74437d470f857e))))))) (q (q (q (q (q (q (w 0x3040ae46fb839a 0xd1a0aec18d0316 0x15fc474418b879e 0x84a2a8c55111de) (w 0x66c40442818502 0x6743e6471b9056 0x185c148471f8fe2 0x7c42d5429189ce)) (q (w 0x16ae5bd885c89cf 0x1c12392c0670ed9 0x166c1db470581de 0x1cc23a5c35900f2) (w 0x169c3af47318216 0xbc440445a78b4a 0x252c4b486fc85e3 0x217237ec3070eea))) (q (q (w 0x37c1bf47578df6 0x1d7e13e8aa286ff 0x15623c4c0610f45 0x1ea60f5879386c6) (w 0x5c160862d0ff5 0x124c24a88008f57 0x4e403387ce8f5b 0x6a44dc8705027e)) (q (w 0x27f4011876c8e0b 0x106c2d347cf827e 0x110c24045a7924e 0x1fe61718a788fcf) (w 0xe2236bc5830dad 0x146624284870a32 0x1cb632285050e59 0x1e1a416c2e904f5)))) (q (q (q (w 0x18943e0425984b2 0x7440e986368f0f 0x22ac0a588ac8c6f 0x21bc0a5886a905f) (w 0x2d440a58356906f 0x20ee03d813e86af 0x1a1e34386090d11 0x13a2344c57d0e25)) (q (w 0x119e2338463094a 0x12963ec80751151 0x1bc3e881130f4d 0x44c392471380ea) (w 0x27f438988430fbe 0xa12389c13f0272 0x2ab210fc21f044a 0x1202112c1eb16b6))) (q (q (w 0x1202392c6290c6a 0xa423d3c345068e 0x199c309484d89ee 0x131453a86850ccf) (w 0x199e334866690bf 0xb262bf82c90dad 0xcc236bc4931099 0x292a432c1bb0fae)) (q (w 0x1b43c4489b8046 0x73c0e985768f13 0x3d62c880f4914b 0x20de0b7837d106d) (w 0x1664453c2bd0ed5 0x22ce00680070022 0x88c0e7847b1615 0x193435d85e088f7))))) (q (q (q (q (w 0x145412d88728bc3 0x15b42e484cb09de 0xdb4323894b13fe 0x106c2498ab684b7) (w 0x110c31b451586da 0x74416b48b58cde 0x194c45a48bd839a 0xf3e22483ce8ca7)) (q (w 0x12823a7c0cd0e9d 0x1eca45ac1cf039a 0x18b409e88b50416 0x1e1441c87f70356) (w 0x1c505800d0022 0x164c51848b58fee 0x2162460c1d3039a 0x213444048cb8b32))) (q (q (w 0x2cec2d4822d10e6 0x18b41cb88890b32 0x199a45ac8b5119b 0xb2434386850b9e) (w 0x220413387b105b6 0x152c22d825b0662 0x12f405c877f0632 0x218400680070022)) (q (w 0x22143fb81ab0c92 0x96e1b681f10296 0xb261c685a10b51 0x2204444841b1459) (w 0x13942d4c6d30d86 0x19442618885097a 0x3400382c90eda 0x1b5427245cf8022)))) (q (q (q (w 0x1e1432885cf10e6 0x4400388b5119a 0x27a22e7c62d001a 0x2064259878504c6) (w 0x221412785a9109a 0x1b4c36588731102 0x1fdc1cb88890daa 0x1dbc31682c90eda)) (q (w 0x1d9c008800d000e 0x93e45a85cf0c5a 0x2cea2d4c3f70711 0x12a404a45cf9166) (w 0x18dc2618679078e 0x1dbc3c284430ca2 0x441c684990926 0x256114800d000e))) (q (q (w 0x12343b785971461 0x74c0e689cf10de 0x219c008800d000e 0x15742e78873012a) (w 0x1db2127c24f072e 0x21bc21c8adf0a16 0x1b545d389dd1112 0x2e0400680070022)) (q (w 0x32444282d710d6 0xb6c0e681d10552 0x93c42e87570b56 0xf0433c450b8fee) (w 0x18dc29c85910b8e 0xd2c21b86510ab2 0x258422984550f0a 0x1a6c39987b71376)))))) (q (q (q (q (q (w 0x340038011043a 0x8a411181d3039a 0x32444284c90c72 0x8a64358499071a) (w 0x1dac087825b1071 0x15ec4378157132a 0x1dfc361818313ba 0x3400380110452)) (q (w 0x13242d5863910f6 0x221416b886b1702 0x1fdc3ab82a90192 0x734127885d03a2) (w 0x1e12114c50b10e6 0x1ec44b484d3139e 0x220444485cb0e66 0x8a4433843f072e))) (q (q (w 0x2e042d5850b10e6 0x21ac3ab88850c72 0x44127885d05ae 0x734006800703a2) (w 0x1cca114c7f70446 0x16ac31c8b8b12d6 0xb5c442886b1702 0x7340e8885d0eae)) (q (w 0xaf4127c7f70446 0x1c00882c90ed6 0x17543208867001a 0x1dfa12dc22909f6) (w 0x44433825b02be 0x216212dc00d000e 0x16d430342c989ca 0x166411685551102)))) (q (q (q (w 0xddc2b388590c2a 0x8b632081d3039a 0x21343c185fb0e11 0x4436589dd10de) (w 0xa4c444800d000e 0x1e0c13f84a08783 0x442c0857d10b2 0x73c0e6800d000e)) (q (w 0x2b4c3e38b8a8943 0x93c1e0822d110a 0x175427d80950942 0xdac1cb88890c82) (w 0x8a42ae825b0816 0x15ec1bb88ca812b 0x25428588728453 0x74c0e68ad6812b))) (q (q (w 0x93e2aa85c7045b 0x15e41c083cf0ce1 0x73c00680070022 0x176c3c6425b83a6) (w 0x110c0e981d109ba 0x74c26e88a512de 0x1daa0e8c64f0446 0x17741c343818582)) (q (w 0x73c006847b1616 0x73410e824e8783 0x11a41e0421d83a6 0x218c02c8094849f) (w 0x16641a587950ed6 0x8742ac857b0b0a 0x254451c86870b6a 0x131429387770ef2))))) (q (q (q (q (w 0x2e042d5888505b6 0x442f3885d0eae 0x74c0e6800d000e 0x21da1e7c2bf0836) (w 0xd9223dc0950e1a 0x8b42ab887703a2 0x1c2f3857b0afa 0x7461c681d3039a)) (q (w 0x58a116c3cf08f5 0x2520b1c6cb05fa 0x16643ca876b0582 0x1c0088585079f) (w 0x12862f3821d001a 0x195412d896f0901 0x170c27782230bce 0x110c25081d3039a))) (q (q (w 0x8b444484f70f0a 0x96e0068011000e 0x1dac11487431521 0x1e34240859906ce) (w 0x2542e586510d96 0x1e14221825b0f2a 0x1c008888909ee 0x128411684ef001a)) (q (w 0x20e418c85e08453 0x194c43784f9049e 0xc2c592424f8446 0x1284127822884b7) (w 0x8a6116838d0bce 0x1b2c32880590591 0xc34309422d88f6 0x87402c88ca849f)))) (q (q (q (w 0x1daa116c22d08f6 0x87404a859900b2 0x21bc1e0814b0f2a 0x1c00885e7045a) (w 0x8a4435838d001a 0xf041e7821c80b3 0xe3400680070022 0x21ac2f3814b08d2)) (q (w 0x16641c0422d8452 0x74c0e685570593 0x34008800708f6 0x1cf40a980148617) (w 0xd2c1b2886302c6 0x164114886b071a 0x8b43c281d108f6 0xc2c0068011000e))) (q (q (w 0x164164821c80b3 0x1c00885e708f6 0x127c23d4059801a 0x8dc330405980b2) (w 0x163432785770aea 0x74c0e7809510ee 0x207c42e41538446 0x179c2cb821c82c7)) (q (w 0xe020e7c05910ce 0x74600680070022 0x54c0e886c7039d 0x16602c88670bce) (w 0x21ca0a9c7670e55 0x8720e7c059106e 0x16443981cf0e8a 0x1cc04340598bce)))))))) (q (q (q (q (q (q (q (w 0x15cc12e85e2810f 0xb043cf41cf8aee 0x1e7c164865e83a3 0x8762bf84e683a7) (w 0x74a111c7451675 0xd1c1a284871416 0x5d402c865108d2 0xf14111869b0a42)) (q (w 0x19443d380590796 0x1f7419b41d380b2 0x179c3e042298662 0x1641df83430692) (w 0x8de2e38558845b 0x149a12ec2a10ed5 0x28fc3bf42a1897a 0x16140fd41d383a6))) (q (q (w 0xc2e2cb87c08593 0xefc1a485e70cf6 0xae2186c0590686 0xd2418687730b2e) (w 0x1640ff82930686 0xefc1e283cb0b66 0xd0c22f41ff80b2 0x10d215cc059068e)) (q (w 0xc361d783b300ee 0xd141a185e70b36 0xefc1e283cb0b66 0xd960ff876b00b2) (w 0xd9426b84c701f5 0xd1c1a2834308c6 0x7fc3b582930b66 0xf2c1df83c50572)))) (q (q (q (w 0x179c18540fb80b2 0x7fe2d983430692 0xf2c0e980fb06ae 0x3ee02c83c5077e) (w 0xd0c2f382d30619 0xf2c2d985a1068a 0x1e9402c83bf078a 0xf2c0ff42b981f6)) (q (w 0x19ec02c83bf078a 0x7465a981d083ff 0xd0c0ff877306ae 0xf141e581d3068e) (w 0x3ec3d28059077e 0x1e5207dc2b90ed6 0xd0c2be858304ba 0x8b20ffc0fb00b2))) (q (q (w 0x13bc04e422d8b32 0x1dfc28a866f0d76 0x1b7c00a884d0336 0x424116816f0606) (w 0x125c16787950bce 0x55c3b78b530f3e 0xd0c1a382930ea2 0xf140e98b5101f6)) (q (w 0x5602c83cb077e 0x541a283490591 0x74204ec64f00b2 0x1dac02c83470686) (w 0x40402f41d1802a 0x2e9c074877f036e 0x12f426486df109e 0x108c0f883570ee6))))) (q (q (q (q (w 0x1e5400a876b0582 0x2d440e8876f013a 0xf141df80fb03a6 0xf420dbc0590796) (w 0x44408582ed0e82 0x132a085c48f0872 0x2bdc18385c90d86 0x13d4278810b0d4e)) (q (w 0xcec257877f09de 0x18e421c83390ea2 0xdb40f883570ee6 0x2743ca80150ed6) (w 0x7443b7848f03fe 0xefc07d81d316a2 0x6dc02c83cb078a 0x140c280810a83ff))) (q (q (w 0x2e9c3bf829100be 0x7c40db81ff0dbe 0x18e404e879506da 0x1dbc1ab848f0ee6) (w 0x1d4400a876b03a2 0xf140e98b510672 0x3ec02c83cb077e 0xf140b886de802b)) (q (w 0x17e02c83cb077e 0x261c07f820b0f79 0x1dac02786610272 0x108c42081ad00be) (w 0x543a88109021e 0x4040e98b51089e 0xf1436f80fb0afa 0x17e02c83cb077e)))) (q (q (q (w 0x1daa04ec1ed046d 0x179c3e085990216 0xd0c19c87510692 0xdb400a87a50c7a) (w 0x12f425784f109ea 0x10e407d814b0ee6 0xefc1e281d316a2 0x17e02f80590796)) (q (w 0x17c3ca85850f81 0x52c1a183490bce 0xefc1e281d316a2 0x2d8202fc0590796) (w 0x10943bf410b8466 0x1b5436183070dbe 0x2d440da81a3065a 0xf2c1df83c503a6))) (q (q (w 0x86c17c80fb00b2 0x213c08582c30846 0x15bc3b089ab1686 0x16643ca876b013a) (w 0xd242f387c10b0a 0x543d284390686 0x52c3b980fb091e 0xefc1e281d316a2)) (q (w 0x17e02f80590796 0x1dfa04ec2d10dbd 0x1e54249884d042e 0x74c5a8822d059e) (w 0x1641e583bf078a 0xf2c116809d01f6 0xd1c1df83c50686 0x229c02f876f00b2)))))) (q (q (q (q (q (w 0x1a2202fc0150f4a 0x10e4247845114b2 0x42e51187c0813b 0x1e120d6c0ef08c5) (w 0x1e120dbc0dd01da 0x1e12033c06700b6 0xab2036c06100da 0x273c48741d189d6)) (q (w 0x7fe30a868483a7 0x82e0a584bd126d 0x272431a81d10cbd 0x2b1c3bf42218442) (w 0x11942d8422d888e 0xe7409c873b117e 0x246c20d84930652 0x16040b8893506da))) (q (q (w 0x1b4c0f8865f139a 0xd2c2a788f30f66 0x24941168b531426 0xa54451870d03d6) (w 0x24044eb81e10442 0x1740fc422d9176 0x7e60f088ba80bb 0x80a11bcaa51025)) (q (w 0x80e10d8233047a 0x7e611681f9046d 0x22fc09e837f0271 0x8ce27c8514845b) (w 0x3ac14d82e31069 0xf1c21442378192 0x8cc0ac804711e6 0x1be40cb80eb0efe)))) (q (q (q (w 0xcac16c87ef027e 0x153413e83270642 0x24d442a891b0426 0x59c47941598202) (w 0x1dfc37c818f0466 0x27342358159008a 0x197c3d986230c52 0x249408085990cc2)) (q (w 0x246c42a8935059e 0x13144db871c82b3 0x265c232863b046e 0x10842cc86610f66) (w 0x20d40c781bd0fde 0x5641e4813d0276 0x71448d81d50512 0xfb20acc9350cfa))) (q (q (w 0x19f40ac82338b3e 0x43c249827282b3 0x27342328197083a 0x197c3d987ef11e6) (w 0x564104807300f2 0x246c167892510aa 0x2a320acc67d038a 0xd2c249836d0966)) (q (w 0x63c4e6841d08c2 0x23cc22380df084e 0x1dfc116865f0fde 0x84104807300f2) (w 0xb3c492804b00c2 0x118c01788be8413 0x22fc4c5422d8276 0x197c313822d01de))))) (q (q (q (q (w 0x16640e2891b0412 0x1eba0acc67d02b2 0x1efc13e83350476 0x12e42de41af835e) (w 0x1f5c3af42098f7a 0x76c05587af012e 0x9e13e8021004e 0x118a04bc1590e1d)) (q (w 0xbe221802f0056 0x25e480809703f1 0x30605d80c102e5 0x1a1a0acc447170d) (w 0x70a0b9c2e50b72 0x74c47941db8056 0x197a0e9c499091a 0x25c479859d01a2))) (q (q (w 0xfe448740d19202 0x6b2068c0d10926 0x74c06841ad86b6 0x74e386892281a3) (w 0x7e609e80610e55 0x22c01483e90ab5 0x8de5ba8676845b 0x2dc211dc5970561)) (q (w 0x17dc5c4425d89ee 0x15c437a8a0684e7 0x193c35681cf0bc6 0x1c3445842b18806) (w 0x46c08a87a48573 0x85e10b88b88593 0x2b72168c2610455 0xb4e45488b90d96)))) (q (q (q (w 0x22da17cc9cf1159 0xb3c458884d0bf6 0xb4c24982171176 0x213415c42cf9172) (w 0x22ec5dc88b70573 0x22e41698493042e 0x22dc42688b08607 0xb3c1818b230b8a)) (q (w 0x124c10b88bb0d96 0x22b210bc8b905a6 0x277445642cf8a46 0x85e45c86cb042e) (w 0x22bc45c816f105d 0x22bc45c837d042e 0x2c8c458416f842e 0xb4e4e788a8842f))) (q (q (w 0x1814301823f05a1 0x9f4034423f859a 0x155c1f0889a80d3 0x22b20f1c1e30aaa) (w 0x21fa168c84d0f66 0x1994181c77512d2 0xb4450a88b08617 0x22bc11988b70b32)) (q (w 0x124c16742d18446 0xb3e11188af05a2 0xb3e16780991175 0x85a168c7310d79) (w 0x124c38588b7109a 0xe5c45d89dd115a 0xae210bc223115e 0x22ec11188af0926))))))) (q (q (w 0x85c36988b7072e 0xb2401787928573 0xbe3288443090e 0xbc4558a210541) (w 0x15b42b483670a8a 0x16d4100878b0efa 0x181c4ef87c50f92 0x22c43da86410a56)) (q (w 0x5bc332838d0e1a 0x1eac45b841b0b06 0x22ec44582b9115a 0x22bc10b86d3072e) (w 0x2f8446 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(5,1035946125218201747),(7,119860593524871),(9,119860593524883),(10,815231805896556657),(11,1376296),(14,67),(18,140204511576254),(19,418473607445983379613346308229),(20,108313439338637),(23,810740298212253748),(27,128450951049373550557331463),(29,122060220211335),(38,812122821504678280811744927751),(39,9482387620504831451221),(41,900803498021822473),(42,8560081976655523029127),(44,1335409),(46,8560329678483520364679),(47,80273342496881),(51,7895895594564756512854),(52,1044928033289543813),(53,2015401),(54,7895967656007152246870),(62,2535588435190149223542019976560672),(63,7010609527005029589137),(64,118211795820692),(67,7268791877096472420489),(71,389300641935232441916208542080267184160785),(74,10939588632),(75,139649050722388),(76,2089129),(77,609136323133382041685091147919),(78,2353039319605706712966174352154692),(79,130302598054029),(80,2576175539736601658792478325252116),(82,990910129817165977),(84,1108007568553951367),(87,62870636662092569238446220),(89,6936768499818081542297),(92,4686035998007800537161),(94,106389051208817216625811473),(95,999917328669024391),(96,6936696433976968110220),(97,99517144965267),(98,117661972979867),(99,968373436022988947),(104,1144046804959764569),(108,15717068780756244143063044),(115,3265846794227947155795928961949727),(122,8892348564808010104964),(125,657599221734449224),(129,1135039063399170237),(131,38388006895649661806395414),(133,9298240004618700071108),(134,1153060054414377084),(144,15089819494550180372486),(148,138003609215111),(149,9445881505700933525661),(151,106390158108042179712901137),(152,12148162733),(153,761196308493181061),(161,106389051208817216625811481),(162,14056855885013754445856),(164,2804229396311381688324),(165,16979255381),(168,5152356035464600899817050412916891),(169,2097377),(170,1108007568822427783),(171,761166616981053492),(172,117111143178387),(174,549711270910478344857154977934),(175,2089161),(177,10939957300),(179,117111478493331),(180,6862963503626974257287),(181,126035018231857714398117941),(182,990909029500231833),(183,12080611380),(184,1843241),(185,14020088508101261893661),(187,16175136993),(188,135805256892580),(189,314470019017617729175188652064),(190,17114661089),(191,122060220833927),(192,120960574455955),(193,2089192),(197,65894242622850078675615876),(204,623994323909315716578583052420),(208,9445584238988468936861),(209,9445525694942092173465),(214,959382182840967301),(215,9445494164796898271377),(216,19275773565373370295648761432623972369),(219,7896021699202881994838),(224,887312492832915590),(225,761196308224704645),(226,1843369),(227,16510755048),(228,7416311777694326096007),(229,312048047561845286035970809474571681425499417196249094),(231,628947897750361596845895565510),(232,8597142120530619834516),(233,16912449638),(235,905311496300576903),(237,761199057473577093),(239,1008923426667438233),(241,9298240004618699743365),(246,810742502202318980),(252,1013397887357468807),(253,74357498236005667501834374),(254,126455716831366),(255,14020088509750999482428),(257,77380624486820780614983845),(258,14093884498194169970750),(259,6641544022998964535348),(260,1153014424212332701),(261,9371513496330056687701),(262,711654512695975969),(268,2072791),(270,15237582624166085640233),(271,1080966726785761424),(272,959370086870884500),(273,225),(274,1044952223686230149),(275,106390158108042179981795401),(276,1153024871183458464),(277,102266259734690),(278,8560063959507563290756),(279,76170591758968490734878868),(281,1974441),(283,2576128492272046993798201285656620),(285,117111948648646),(287,633898146454972586095898132642),(291,111225344864159682556985361),(292,684616420914790424),(295,2576175538829759688598220408610874),(296,8560325171035266678918),(299,1080973868241920017),(300,140749233774752),(301,1720444884563640379),(302,2576175539736011340464121482543136),(305,707149264137011284),(313,21103888029794898941769543500360318998),(316,117111478452371),(317,132503634845858),(320,8892375571561427640456),(328,38387564200847579227545673),(330,140751784026265),(331,2393564522011669832017055712542742),(335,1892463),(337,1134993975838171159),(344,42706317734700763817299667225237061801),(345,9445579744734690386065),(346,314468205850222213968555532350),(347,117110136447123),(357,7707625169460289786072603707146268),(359,98967388495924),(360,262472608284899501994368229380),(361,118209580171316),(362,1108003719927357575),(363,959366238378950809),(371,32947139568993738032529436),(373,1153010575720292497),(374,262470492295739760873408970758),(376,1139509671972618264),(380,110512998891572),(381,6916581478613943833437058046877713),(384,1153060604975915181),(385,874040074083383631147178901556),(386,1135011022027219100),(388,17614218290707897049534109230584676396),(389,874040074083397141946061013044),(393,140200551743650),(397,9371954918370355814558),(398,139650795937950),(399,29319845722928921511714845),(409,905316444572688534),(414,314470926228392185669124931588),(415,3791296842547722409961443992853214910822268932),(416,139104395886792),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,1459208065542299652),(443,13208364209916567142441),(444,815235655193903188),(449,102266461036706),(450,240186967199511615049595871261),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(455,905311496569036933),(457,1153054007906115744),(459,255),(463,314468809833471633322033012780),(466,314474552895283167754157989920),(467,8707908162161353261224),(470,2576175540340953888138649525747744),(476,124826276857160326758129737),(477,15053020595190753755202),(481,2576145825245727450618361171550216),(482,932334193106534532),(484,117108525703318),(486,2576168111189302633407583976308806),(489,126035128930331057606770765),(490,2576175540340953888138649257287712),(491,945894393560867997995703713830),(497,1720444884026613847),(498,8154384229017440518280),(499,905323041642455173),(501,14093884498193834369086),(503,31058203380799044036959832094193432394881371906054),(505,14130768977492932526140),(506,124825649582289029129879566),(508,1974487),(509,2352999702804366491169161411297300),(510,1108003719927685270),(514,126035128817741066922393660),(518,9445872469364620648601),(521,314474553264218049226603929629),(522,1008889885388103765),(533,1139510222399996052),(534,14020097521897922011165),(535,106389051217824415410806801),(536,115457101809203891151839319),(537,981888634763567250),(543,1974473),(544,12618104422856315822099),(549,841837009926003066741935742996),(550,14093884496543895789647),(553,12544200349672429617172),(556,19608222563471558921442954922405707798),(557,1153061704151851161),(558,116010960257179),(562,1144031963700273247),(563,76170591736445543856177300),(565,117658348609669),(566,63778253305456582278062212),(567,135803176296581),(569,12617996333166656798742),(572,981873239855931538),(574,1974503),(575,2292169806060655839924442538180616),(577,122060220711062),(580,122060220833942),(581,117111478722707),(594,6641516992599805034512),(598,12617969311018801242119),(599,279805582297442758076450619465),(600,1153060609606721693),(603,815239503753126021),(609,2072822),(614,87421443293332),(617,14093884498193632993367),(618,140204712648866),(620,116010624778388),(621,905323042246508680),(626,17181884585),(630,140204712763580),(643,1148522921024987298),(644,1720444884026662943),(646,9445579735388841566361),(647,66498779207020608142491780),(648,9371648620261259255829),(649,1062960025595977897),(650,279805582297442755326731616278),(651,846776246755074181),(652,609136020496080754006604038278),(654,5152286701149998147341654684778638),(655,720660063086321799),(657,1761449),(661,14093884496544566927454),(665,38387453493358240603979807),(666,1157533418277511301),(667,1148550408278655136),(668,8560307180278673342613),(669,124825944802264998271008806),(670,4706078626516400827190808117182549),(671,1044959371854258309),(672,4686035998007800537141),(673,959366237170901128),(675,2535556245424471096730552237522982),(677,2089201),(678,1044937379474096264),(680,1080990367828746281),(690,871539107576435633693464453137),(695,103366958002694580072947734),(708,13208377720715449483311),(709,7859209291242790887558),(721,87971199107205),(723,13577884560991651110985),(724,1035942826683719814),(726,124825391300854247923982358),(727,1035941177416278159),(728,1022569908321500267456127115302),(733,1008916273667170389),(736,968373436425642131),(739,1135039063399170220),(744,108203214814089044510162982),(745,115457101795695841719599151),(747,123705326993544),(748,1949927),(751,1144046262788341966),(754,2576168111189302646921681460396064),(756,9445872497403912011936),(759,2576153250166027710283027342082068),(764,2072757),(765,16980517033),(767,122060220457095),(768,8855121781692070961176),(776,314470926191642825358326612016),(777,309519165997544756919495245870),(780,628934294383083077014524166270),(782,9298239956233342033961),(783,1035914782559625239),(784,2576128491667288936085707345477676),(789,31435871735624144177840135),(790,1376309),(819,37783470270965980770877486),(821,1787965337157812228),(822,103366958029716727928602697),(827,1819512527466643500),(835,1711436585126035516),(838,19608465937530313344243866009583460374),(841,15237506058024617820201),(843,1842030525603495980),(844,1783483730447679532),(846,812122821504678280811744927761),(848,9445881483161414942880),(849,262470492037476332793191841836),(850,2576175540340474259280834415018016),(851,255042247670922662602304987158),(852,8486263457566811160592),(853,1157541660789178452),(855,1908776),(856,9445881522749001294014),(858,7896021713497137275014),(859,14093884498192089202719),(860,262463237744553761983627837444),(862,119687567288493311217205314),(863,135804451725513),(864,9298059812248247607377),(872,31058203380797880962463520292804677593601029873670),(875,4685981958111478079561),(876,761196308224721031),(877,16576921702),(878,314471832406338143370275766292),(880,8486204891529061244949),(881,14130642861308592717904),(882,2072808),(883,1052283189384296471174108749841),(884,309521886043754414385807376404),(885,3547445),(886,124826092412252981700476978),(887,860289795288826018),(888,2072745),(889,3547409),(891,959370086870941849),(892,87971199082632),(893,16980025507),(894,106694750809236017345388566),(895,241),(896,21104030014093391959346481738845511724),(897,2015473),(898,8855396509522657943664),(899,3547423),(902,231),(903,139648178307125),(904,14093884498193834369118),(905,5903647235698736742416),(906,990909025943101573),(907,1013402835159777413),(909,8486204919017993150497),(911,5756068777312087449624),(913,1153060607189762100),(914,122060220711091),(915,314474553079782138636379930655),(916,3252537),(917,1843368),(918,12618144951404470018079),(919,812120101089506725772310945809),(920,1787976885251268612),(922,138549740404761),(924,6235715655576511996049),(927,38388006850642804537008153),(931,135802303979684),(932,14610298737421724516418),(933,959381083329470617),(934,126035018231867610875183154),(935,14647097636781151133702),(938,3481969),(941,3514709),(945,17181843687),(947,2097321),(948,88521222914078),(952,57430876234641815261855886),(953,1134987379439861884),(958,3514721),(959,1143994578694602878),(961,1080944183911415920),(962,963850593599782998),(963,9298271534214540787908),(964,8264902537481343279200),(967,76169742915970285777748092),(968,623982535000677781013844230268),(970,1035908187637710950),(972,3137895),(973,1153021021282099345),(974,2292184663456931934276724996833312),(976,1153038066262646953),(977,1008886589873487968),(980,1062973771169046661),(981,12080971928),(982,900803494868099159),(983,105014904504479),(985,1900759),(990,1153018272503029917),(999,60453559718556563250757704),(1001,103915996954786),(1002,12987503176741796053024),(1003,103915527094429),(1005,9445818436614452674719),(1006,105015844151461),(1011,1108007568553976006),(1012,9445588749185166082193),(1018,9445881487009235861649),(1020,20771662175342365051649850820803166237),(1022,77380587498732848208527522),(1023,7047444454062500708488),(1030,102266460979345),(1034,9297875169613139968124),(1035,88517128732696),(1037,88520954478620),(1040,8486285993161497190537),(1046,1085471426193268898),(1053,495226796502223160088556781700),(1055,720662262310944915),(1067,111225344837137533896097839),(1069,6235720160275651002503),(1071,517249969260299925194123394567616422330397),(1074,9445746380120731697309),(1076,1085464278562291848),(1078,8596943937406124630164),(1080,131951596798005),(1082,2576175540341064600133235500367910),(1084,70126184003803232857030790),(1086,2109610786955935926285395390889992),(1089,103367511445549738097287199),(1091,9298055312498387615868),(1094,9297920205609078169724),(1095,76171182117836390177013924),(1096,1135006623242330236),(1097,9113736524087724253348),(1099,623972862819375629482782146684),(1100,141302680240230),(1102,623994323909315710530799247524),(1118,117110136397977),(1119,9371662145907978174590),(1120,132505446981795),(1121,954849990944653375),(1123,9076788993295270715540),(1124,4543646026293664514514498343215157),(1127,9372080983420290474079),(1129,7527068804979180544132),(1130,21103847432788343848839105142306635796),(1180,103366958043230825345597513),(1183,14093884498194169839678),(1184,1720444885033271327),(1185,103367511432038939215175702),(1187,1080950779504418839),(1189,3383639),(1190,2089320948503085798949074168365064),(1191,1720444885033295903),(1192,3416445),(1193,3121505),(1195,2535603292888878138225496202870816),(1204,3383679),(1205,3137917),(1206,314474553190408551085338230815),(1207,1144046262788087982),(1210,3121521),(1211,2576175539736601708340871393149008),(1214,1035941177416278153),(1215,17247993952),(1221,87421443293320),(1222,140204712829085),(1223,990909030104211609),(1224,17181515945),(1226,287233222348656069942127542292),(1227,17248010364),(1228,905311496300560529),(1229,88520954478622),(1230,689133215487361054),(1232,103668968123693699798007840),(1233,3137889),(1236,117110136520861),(1237,3416405),(1238,2352999702804366491168061698342932),(1239,128103305773080),(1240,124522938512046053061689376),(1241,1062973770363863209),(1242,720663361822457991),(1244,87421443252359),(1245,3449173),(1246,16510427305),(1247,14093884491596093440062),(1250,17181843657),(1251,689132662241525788),(1252,135802303979668),(1254,16576921686),(1255,1761481),(1256,7379386762146062336052),(1260,8855126288044705611828),(1262,2097367),(1263,2576175540341064627155384631164976),(1265,103366240968851),(1267,7822108620468337147932),(1271,314474552489441286233616810015),(1273,99517748977817),(1275,12618144956902162473030),(1278,87971199090823),(1279,3383655),(1281,1153054008510062752),(1284,99516339658888),(1285,689133764974657566),(1286,7822108621017824526366),(1287,1153060604640207001),(1289,117112082866324),(1291,106389051217826614903808017),(1292,905311496300576913),(1294,117112082432133),(1295,9298113886230101631065),(1298,7822320290747717984280),(1299,141301472280660),(1302,38388006895682650980876319),(1305,3449175),(1308,3449161),(1309,2109610787560546446077945300156424),(1311,2089175),(1313,968361891083722887),(1318,2535603292888878138225496202870864),(1319,15385147574505182036028),(1320,13023964333070359429180),(1321,2535603292888472287334577115463712),(1328,2576168112700238546999185020272672),(1329,3514711),(1330,12617996333166656921670),(1331,103366241001619),(1332,102762273731957281459183645),(1338,14020088509750529450013),(1340,2535603292888472296343975930331168),(1341,314466089824209518745889587232),(1342,1892553),(1346,314474552157359355011298205716),(1347,4706078626515515369947978233716756),(1348,277331515939624790701357154348),(1349,3547447),(1351,812122821504678280811744927752),(1354,16980558056),(1355,3481929),(1356,900799097895395409),(1359,841834289141892124979080306756),(1360,56497301374353818056886856690868830228),(1365,117112081981461),(1366,1044959372659425413),(1367,38388006981251043833643039),(1368,1108003719926767639),(1369,62870636653085369849487502),(1370,12654903335411560087584),(1371,240188780625143531241661005846),(1372,120960574963913),(1375,905316444572688532),(1376,72845455238512379174199438),(1379,1157529018351911047),(1385,3481959),(1386,117110136520837),(1389,314463369556620914147390177311),(1390,2097353),(1391,1843401),(1392,2015433),(1393,7748766872050519959116362566647870),(1395,108203214782563847118676038),(1398,841837009925958029095454613524),(1400,102763306749625409193877524),(1404,4686035993059998212127),(1407,314470925933343368481358725158),(1410,138554102481008),(1411,103366240837765),(1414,1843415),(1416,2393611563733162676467502080507924),(1418,314474552157359355011298205721),(1421,91819959591047),(1422,114362699792520),(1424,76170185763930494244798588),(1425,2097383),(1429,108205022599515166275854434),(1431,124257968619629),(1432,815249399827603589),(1433,1720444885033213983),(1434,17181884657),(1437,1900769),(1438,114852565098911130903347229),(1440,1153060609606951100),(1442,959382179284066437),(1443,17181941941),(1444,8855473099851636269140),(1445,1035945576267300947),(1447,103366241058837),(1449,959382182505652377),(1450,124807187701924),(1453,124806717800596),(1454,968391031027835033),(1455,77380661420849018577494191),(1457,14093884498192559169598),(1458,21104030026474001425656910898033664017),(1461,14020376746176210174044),(1465,2576175539736011340464119670374431),(1471,9445687828371732676624),(1476,2576168112700718175857000131002400),(1478,102763306749625409193877529),(1486,106389641527148872808988745),(1491,2089185),(1495,1108003720128938134),(1496,103366958029716727928627222),(1497,120960574890132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2d1803b068d 0x6ac4c584850e1a 0x20f432887ab0232 0x13bc27b84ff115a) (w 0xb3c1cb88bb005e 0x21741c68223115e 0x1084181852c805f 0x6f440e87d9098a)) (q (w 0x5bc332818f036a 0x123421c81b08403 0x22ac40e84bd0c72 0x32407d80df01b6) (w 0x168c09c84a500c6 0x5ba0d8c8a9027a 0xe3c10342178616 0x65c0ce883d103a))) (q (q (w 0x20f2150c4210a5a 0x271c0778193040e 0x12342f742079156 0x234a15cc4f70c72) (w 0xec405880ad06a6 0x3ec20480470082 0x81c07580ef0a5a 0x4fc06482b91156)) (q (w 0xa843ec84a50df2 0x8040d88101042e 0xb4c45684f70c86 0x5bc454843f116e) (w 0x22ac4e38bb281f7 0x3ec25984bd098a 0x8ea07dc16f1152 0x6c610b85270812)))) (q (q (q (w 0x10dc0d884b31571 0x28cc239847506ce 0x10fc45b852b0f8a 0x19944558a7d1162) (w 0x1fec24a864302de 0x22a456f88af01f6 0x4b414b41b1805e 0x12f421c82b9025b)) (q (w 0x1254321816f0362 0x2b7c45780fb0ff6 0xfea0b7c02f1152 0x5ba0d8c4bd0c72) (w 0x22bc07d87fb0212 0xbe401788a915be 0xbe207dc02f1152 0x2b7c45780fb09ee))) (q (q (w 0x22a207dc02f1152 0xbc07d88bb02be 0x12f45288526805f 0x9d43eb40fb8c72) (w 0x9ac2fa416f8fb6 0x3140a842018b06 0x5461ae8878818b 0x1f9a103c4ff13dd)) (q (w 0x108450b42178ca2 0xa8608c898a8477 0xb2627f81950a5d 0xc6a167c06f08d9) (w 0xd3454f42d3877a 0x13ec205852685f3 0xc2e0778b448607 0x2872186c0ef0e29))))) (q (q (q (q (w 0x2ec1a2431b8886 0x2ee10b817f0912 0x1994262863b0ff1 0x208c0748800842f) (w 0x8d437743399152 0xeac4be433b859a 0x1dc21a3c3fd090e 0x6960d2880d0622)) (q (w 0xd0a140c0730501 0x1e0a188c557155a 0xc440f5835380be 0xd5e02c88808623) (w 0xd6e0f583610ab1 0x38607080f306a5 0x3ce06f80ef0789 0x572173c2c705cd))) (q (q (w 0x57610f828504aa 0x7ac153828f00bd 0x23044404255855a 0x1bec215405980b2) (w 0xd860d5885a850b 0x8921b2c64b0881 0x191412d422581f2 0xa062cf828084b7)) (q (w 0x8fa0d7c1cd035d 0x126417c423f8676 0xb9e2d282e685f3 0x136a0d8c48d0361) (w 0x241a9437d80f2 0xe06262896c86ff 0x5ee27f830f02f5 0x1f140938a3308e9)))) (q (q (q (w 0x190c2e5852b1712 0x70a093c49509ee 0x38c0c0439d81da 0x92c126856c8303) (w 0x25fc3b388a08497 0xbb41d043ab8a4a 0x5c41d543a1952e 0x3b406e87728757)) (q (w 0x20cc1c28852877f 0xf0631688b8870b 0x23c21e2c2c11021 0x2c8c4918581087e) (w 0xf1e45089330da6 0x22841e3857f03a5 0xe1c023851c878f 0x25bc1ff809b04c2))) (q (q (w 0xef400181988137 0x6662a481cf03f6 0x248a0fdc6d30fb5 0x2c8c491426188fa) (w 0x214c0d5809a870f 0x265c36185330332 0x10e4227846914fa 0xe1c130864f091a)) (q (w 0x17642e485490b0a 0xf141d589191246 0x3a455041999142 0x1bc3c742618192) (w 0xdd40888458878b 0x1e4409c43cb8c96 0x189429f81ab1316 0x1cd440885970cbe)))))) (q (q (q (q (q (w 0xf3e15181010782 0x24cc36086d30f35 0x4dc0258a8f0746 0x182c13083a38356) (w 0x1d4c3b28ad30ad6 0xdb42d889390e76 0x40415183cf11e2 0x24642468439110a)) (q (w 0x7c432583c70756 0x1cd440888a10332 0x22141d143cf8782 0x6f409b43a391e2) (w 0x2a3c34e804b0fda 0xc3c49b854b1266 0x4de47883a310a6 0x224a1d1c397126d))) (q (q (w 0x1644381881503d6 0x1b5c56d893310a6 0x1a9c15781370746 0x10e422788f106da) (w 0x204445081f1078e 0x1d9454b83c10e6a 0x12340cc83cf1762 0x24ca09bc3ab1232)) (q (w 0x2b7421f899707ae 0xdb42e88260855f 0x10e415788f1026e 0x22840f8864b078e) (w 0x26ac1e087351022 0x1f243b28ad30ec2 0x6641e78bb114c6 0x4de1d58919091a)))) (q (q (q (w 0xcc433a823502b9 0x1e6c22d812b0a6e 0x265c0d58319004a 0x13e427b8853126e) (w 0x1cd4408813709de 0xeac48c88850782 0x12fc17d8a68804b 0x6f441988530fda)) (q (w 0x10e40c781b50356 0x4de1d58919091a 0x23c20aec54b126d 0x4320ccc9230dae) (w 0x13c4c888f10dae 0xeac48c80251256 0x24ac0278387021b 0x15f41c34261804a))) (q (q (w 0x115a157c99111e2 0x23c41dc839107de 0x250c08081110666 0x1dd44d5894b14ca) (w 0x265c27b852f0eee 0x236c49581370c96 0xeac48c848d0872 0x94157863d004a)) (q (w 0x225a09bc81104c2 0x6a41c242af8df2 0x246424684390366 0xb444341b38756) (w 0x6cc55f83330df2 0x23c403983b5076e 0x1024210841b0fda 0x2464130857b026e))))) (q (q (q (q (w 0xb601288110756 0x4de01686d31265 0xdb415a862b0741 0x22344918765016a) (w 0x15343b1872d0096 0x68c3de825910a6 0x221425a84bf1066 0x2714478859f0872)) (q (w 0x9fc19b82cd060e 0x2464246892b1406 0x2d640880250756 0x24e41b283690395) (w 0x252c22889f7095a 0x14a43bb87751356 0xcdc11f8409016a 0x2214495827f1406))) (q (q (w 0x23c42cf848d0872 0x13dc3218025138a 0x14a205ac3ab1232 0x252c3bb89f7072a) (w 0x13dc24687531356 0xe644d089f68367 0x10e40d984510722 0xda0d9c4f7091a)) (q (w 0x23409081ef0222 0x2b041dd84570502 0x102c1cd83990d82 0x236c4958ab50812) (w 0x12ec25a848d0872 0x13dc14480b50366 0x9409b89c511e2 0x18f4408802d1266)))) (q (q (q (w 0x26ac3b283ab1232 0xe4436840378ec2 0x26ac01b836f06d2 0x10e446d892b0ec2) (w 0x6cc25d84b5091a 0x27144788289016a 0x18f40168933026e 0xe1a01bc3ab1232)) (q (w 0x10e427b80371272 0x271447883ab1232 0x5740168933026e 0x24ca01bc02d1266) (w 0x1a32016c02d0a96 0x6d40d588330546 0xdc408863d091a 0xb449b84f70c86))) (q (q (w 0x1fb2016c3ab1232 0x214c109819704fa 0xe3c1578815008a 0x1fb201bc079031e) (w 0x3fc0ce802b00d2 0xccc37c80371066 0x63c03c85a1157e 0x1162cc8024806f)) (q (w 0x265c36982271265 0x9f40228215035e 0x214c3f6877700e6 0x29a40c9819d1356) (w 0x23c42468439097e 0xa4c408802d006e 0x113c1d58919004a 0x15f402e8922808b))))))) (q (q (q (q (q (q (w 0x1ce4013804f0ee6 0x9f4442892b05d6 0xa7c2994027804a 0x13c4cb857d1246) (w 0x246424684391256 0x68a02ec0250756 0x9c429805d04b2 0x221413e8213042a)) (q (w 0x6842864027804a 0x2054203818680bb 0xac404d81cf018a 0x193c2ec854903c6) (w 0x13c361857d1246 0x11a4442892b00ba 0x23c401283ab089e 0x1cc01340699266))) (q (q (w 0x1a442981970fda 0x9401b88f1031e 0x24cc22783ab1232 0xa043f640279022) (w 0x68c4298259032e 0x9c369827f00ba 0xa4c1d58919110a 0xb40c780251022)) (q (w 0x248a013c0451066 0x167c2c78933021a 0xafc01280270af6 0x944958156804f) (w 0xca41104025804e 0x23fc14a8139004f 0x9c14a402d804a 0x2cc2013c02511fe)))) (q (q (q (w 0x1dca01bc30b0c6a 0x11624583e713fa 0x24cc27b829103a5 0x25fc36989970926) (w 0x9c02288f1052a 0x1dca013c02511fe 0x246202ec11b022a 0xadc44640698756)) (q (w 0x74a046c0f1027e 0x13e4249834b129a 0x2054486815910a6 0xdc478805d0ee6) (w 0x4fc02281010096 0x1a4078813913fa 0xf1201bc08d1142 0x116078813b0916))) (q (q (w 0x8bc03d84a30075 0x2945ae84430046 0x6f40da802d121a 0x4ec01b80690a4a) (w 0x4ea016c04501e2 0xb407882b7111a 0x2d741b1805c805b 0xb40788027121a)) (q (w 0xc2c01084d8804f 0x10f4176402d81e2 0xde22984550876 0x265a022c11b03ad) (w 0x25a449189330a56 0x1dd4304870d0b22 0x67421b852f135a 0x287c25f848709de))))) (q (q (q (q (w 0xfc01d87ed0d82 0xefc02d83c51066 0x4e409e80c901d2 0x17041d589190ca2) (w 0x9448689dd0f66 0x74a046c02711fe 0x5ec499809b8b96 0xeac48c89970da6)) (q (w 0x287c3f686c1032e 0x17442983e7096e 0x277448c808d0232 0x23fc012890d0756) (w 0x273c50f405d804e 0x1d5404d85f2811b 0x108425f823b0ef6 0x1fb430e89331066))) (q (q (w 0x1b4c0da8997119e 0x23fc1cb81ab037a 0x27742bd83ab1232 0x23fc012890d0f66) (w 0x17444888a1004e 0x1760de8a18804f 0xe3c37c804706a5 0x185c527409b827a)) (q (w 0x106c2628142816b 0x3fe2dc8200818b 0x1ae2086c01b0291 0x10042d740cb8196) (w 0x20c4067880e8223 0x4e406e8784819f 0x211c25b89b91416 0x211a09bc1ab02ea)))) (q (q (q (w 0x126425e8a2d1372 0x9c361890f11ea 0x1b4c485841b0d96 0x240c0de886f0fd2) (w 0x6f402d854311ca 0x5260c982068287 0xbd42598a0b104e 0x1bdc25b850f0272)) (q (w 0x5760de886f01e2 0xb6c50584ff01f5 0x1e1406e89e30272 0x23d433281bd096e) (w 0x57447a849902ba 0x1b4c485841b0286 0x243c365802711ca 0x6f443787e90d86))) (q (q (w 0xf7404541439206 0xcec12f87ff0162 0x2352045c7d305e6 0x243c23280270c72) (w 0x12fc06486c30d96 0x211c0c980f111ea 0x2352058c0e9104e 0x11943228a610c12)) (q (w 0x32405887f5121e 0x374033808b060e 0x23d425f886f037a 0x4dc423819301e2) (w 0x3a4413890301da 0x2b401483b08163 0x1f243be852d0812 0xc744858905137e)))))) (q (q (q (q (q (w 0x104023843f14fa 0x4f4472890f08ca 0x64c0588499072e 0x240c09b84bf108e) (w 0x3c447a80e9104e 0x19c0de80ed0f0a 0x1caa014c30701ba 0xa436a833704fa)) (q (w 0x3b4074886f0116 0xa606e8067037a 0x64c10384091639 0x4dc02e8847008e) (w 0x9c4818143098a 0x1b0c36586d5121e 0x6f403380290fd2 0x1e14074882710de))) (q (q (w 0xcc2014c0dd01da 0xcd2020c2f70d96 0x1763698331105a 0x852033c6cd168d) (w 0x30c0f0859500da 0x14dc017408b84fe 0x2c63e9802e815b 0x2c8209bc2f7005d)) (q (w 0x12fc47f414381ca 0x1a8c2e98a8882bb 0x61e49f869f07e2 0x294a0d0c3150fad) (w 0x18e41718a690c2e 0x12f429887771356 0x24d421f88f2835f 0x214421f88428367)))) (q (q (q (w 0x5be0b787bc8397 0x57c0e7c6ff11dd 0x75e187841283a7 0x6d40e5883109fe) (w 0x1b5448b86450356 0x6cc56e86cb1266 0x78e0e7843f03a6 0x40447e84bd0571)) (q (w 0x2afc19980c901d6 0x88603189b48403 0x18b2100c2010c59 0x1bc0a8422f8666) (w 0x884117811306a6 0x20c4209830f10a2 0x273c48584f70402 0x24cc0f1870d0b2e))) (q (q (w 0x2b7436a86cb122e 0x6cc0e7843f0c8a 0x44c1a9415183a6 0x245a100c22103c7) (w 0xe04117cadd0daa 0x10fc08a825f9216 0xd4c022825e84c3 0xbc1f3843f04c2)) (q (w 0xae4117425f861e 0x1144fe890b0192 0x278c47e83530992 0x9861f3843f0dee) (w 0x2044fe81670245 0x80431c88fd13b2 0x20c2040c02f07ce 0x10fc16d82f504be))))) (q (q (q (q (w 0x3a44fe4123805e 0x278c13083531062 0xf9c21f80810246 0x2060e58101005e) (w 0x6cc0318221027a 0xbc2fc893303a6 0x48e0e7843f02a2 0x37409c82010101)) (q (w 0x6cc1f3812306a6 0xbc2fc893303a6 0x2060e7843f02a2 0x183c15d81f10589) (w 0xb943a486850e52 0x74083808f028e 0xc3c27f86650c8a 0x131410384110832))) (q (q (w 0x25443e587071516 0x242a047c94f0f86 0x23c4a38123939e 0x245c3f581cb1062) (w 0x6fc0de81ab036a 0x17e44998081031e 0x5440178a7d1242 0x73c21f8927024a)) (q (w 0x23fa040c1d30366 0x17ba047c90d004a 0x191425e84f7025a 0x10e424881090c72) (w 0xe5c49a822f0246 0x203c01785f91266 0xb6c2da85128247 0xa5c3068a7912ae)))) (q (q (q (w 0x1994324819b098a 0x4b627b84950212 0x18a409689a91061 0x242c160889f137a) (w 0x24d453e8921139e 0x8bc2fc8933072e 0x23bc407812311fa 0x48e040802f0dfe)) (q (w 0x21c2096c4bd08a9 0x26420a3c1230102 0xafc09141518da6 0x54431681228367) (w 0x51c04081b31002 0x51e27b81b08247 0xb7412680350d71 0x33406b8a6105c2))) (q (q (w 0x199412e83d5052e 0x13dc0a3864314f6 0x54625e84390c7a 0xba0d8c54b1025) (w 0x1141a941b3857e 0xd4a0e5c3e70b82 0x9c40841cf93fa 0x7960f2851683a7)) (q (w 0x8be25e84c51049 0xcf212fc14b1205 0x27dc2698943006a 0x98624684f70c86) (w 0x28214fc19d042d 0x123409640a18c72 0x52c01286390872 0xa8e29a802e825b)))))))) (q (q (q (q (q (q (q (w 0x982157c1e30271 0x26ec1b284510036 0x1ec43db894b12d2 0x28421c84bd0c72) (w 0x98605c84f7091a 0x2502158cb3b1205 0x1c843e182bb1562 0x23da15ac645061e)) (q (w 0x290c1a9425f84be 0xd4c01c8184856f 0x168c15085c10866 0x73a162c1ab0232) (w 0x3a417a85c1160e 0x2982166c1b51412 0x191427f830f0326 0x1fd428387e885bb))) (q (q (w 0xbae325888285c3 0xaba153c2a7005d 0x6a60d489b9096e 0xdfa004c0090315) (w 0x238a009c013001e 0x1faa0c5c49b093e 0x3c004425784ae 0x1a04127869e8013)) (q (w 0x191400e87bb0f92 0x25a43ad825b0cca 0x128c009400f8ea6 0x19bc35d84ed0d2a) (w 0x133c26f8012849f 0x69c369816e855f 0xbb615f880082df 0xaea17bc2bf1009)))) (q (q (q (w 0x10fc08142fb8abe 0x15543a383550d16 0x6cc081c1e102f2 0x2b8431289910b42) (w 0x26442d081028367 0xba081cae10c4a 0x39c4cd43158a82 0x1d3417d89de81cf)) (q (w 0x1f0c13384091516 0x141402a83b50f96 0x2c6c023830f0d6e 0x80408087a31092) (w 0x172c07383330df2 0x201c488828900f2 0x7143868439062a 0x2b84237863f0b42))) (q (q (w 0x19944c886d30246 0x14b2073c02f0c76 0x10243f182fb832e 0x1541da877d04fa) (w 0x253c58d80470f92 0x804505835308ca 0x1a6c2d083330df2 0xc5603c89910da6)) (q (w 0x211c3f18421040d 0xc540c781ab037a 0x39c40282b1097a 0x2b8423789cf0b42) (w 0x19fc17d40e78246 0x7542f887e10536 0x154108826704fa 0x98c1da8b1b0812))))) (q (q (q (q (w 0x283455f809b0192 0x10b441289e7036a 0x1bac4a887550efa 0x1f2c3e187c70f92) (w 0x1e4269828909ee 0x200c5a488f511ee 0x1b4c047863b01ce 0x40c01786cb0246)) (q (w 0x273c570846f0366 0x16840e2870d1322 0x10e409380a080ab 0x26e33284bd0936) (w 0x10e424684bd08a1 0x118c313865e81cf 0x92081c3590b2e 0xba093c14b15da))) (q (q (w 0x80c2aa41b385ea 0x2cd42c88625074e 0x1b8c38842038e1a 0xbd636187f484c7) (w 0x5ea14ac295005d 0x185c5c4417b8b96 0x4240cd8272862b 0x149a084c4f7092a)) (q (w 0x1332139c40f09ea 0xdac1fa43198232 0xcee5a7802e863b 0x2acc055803f0b51) (w 0xba041c1110106 0x3a401740ab81ee 0x3de147802e81d3 0x4462308627118d)))) (q (q (q (w 0xbe42b7801b05a1 0x26ac4a580e70896 0x18e421c87770eea 0x25ac216428f891a) (w 0xbfc01742d18e22 0x7660ec802e85f3 0xba17fc9f3005d 0xaa401742a5854a)) (q (w 0xba6174802e8553 0xba179c2f3005d 0xaac01740f181e2 0xab6156802e8557) (w 0xba06ec0dd005d 0x3b401740e581ca 0x3e607c802e81db 0xba14ec29d005d))) (q (q (w 0xbbc017428d851a 0x7860f0802e85df 0xba0f3c1e7005d 0xa4c0f641eb83d6) (w 0xcf64c7802e83db 0xba1aac393005d 0x2d4c0174369960e 0xdfe5ae802e86df)) (q (w 0xba180c301005d 0x1fa401743819662 0xe1e5aa802e870b 0xc121c8cb5b005d) (w 0x1ad401743058526 0xe56245802e8727 0xba1cccb7f005d 0xf9c017439b8f36)))))) (q (q (q (q (q (w 0x5b60b6802e8743 0xba0e0c1c1005d 0xa1401740c7818e 0xde61bc802e850b) (w 0xba16bc2d7005d 0x30c01740a5814a 0xe9e4e4802e8187 0xba0efc1df005d)) (q (w 0x12dc01743ab8b82 0xee62c5802e876b 0xba1dfc747005d 0x224c01743c18d42) (w 0xf1e533802e878b 0xba1e7c7a1005d 0x2d1c01743d18a7e 0xbc614982f087af))) (q (q (w 0xba1eec7a9005d 0xa4c07a4225844a 0xf8645e802e81eb 0xba00ac015005d) (w 0x56401741d183a2 0xd6e1ad802e82b3 0xba188c311005d 0x95401740e181c2)) (q (w 0xf9e56a802e84ab 0xba1cec39d005d 0x13640174027804e 0xb6016802e87d3) (w 0xba0e5c1cb005d 0x17401741d383a6 0x19e033802e80bb 0xba0dbc1b7005d)))) (q (q (q (w 0x22c01740298052 0x106020802e8117 0xba0f2c1e5005d 0x278c01741438286) (w 0xdf61be802e87db 0xba1f7c5f9005d 0xb3401742c5858a 0xb86170802e859b)) (q (w 0x80a0d4c1a9005d 0x4c401742038526 0xbe088802e8263 0x4a088c70d11f1) (w 0x1aca009c4d109c2 0x13543588b41049e 0x21bc48789cd0cde 0x96c11b424f8d96))) (q (q (w 0x241211bc5cb0e22 0x2e32149c1110296 0x56a1f8c4910872 0x18c4509415b894e) (w 0xedc01f83b90622 0x155a188c159075e 0x51421643b98722 0xde409c4145898a)) (q (w 0x6ac1d082210402 0x27c1ad808886f3 0xe440da81bd05e6 0x1bc1ae82ad0062) (w 0x92037c1eb0742 0x18a415440258296 0x27e24782908113 0xd6e31c82e31679))))) (q (q (q (q (w 0xd7610a8821041d 0x118c015823d03d9 0x189431381790aa6 0x77c03685d68057) (w 0x197a061c0f10186 0x18d407883a703a2 0xfd607881ed854e 0x282a19ec4b30679)) (q (w 0x6f409c83b50292 0xca44fe883a87f7 0x242c20d83fb06c6 0xa5436a86d31206) (w 0x30c078833d06de 0x6cc4138397121e 0x30e4728137121a 0x1e140788ac70529))) (q (q (w 0x30c31a844707ce 0xf9423340c387ea 0xb3c09d85d7008e 0x59c0378a130f0a) (w 0x4dc061835902da 0x21bc07883f50366 0x30e044865c80df 0x5b62cc81790cbd)) (q (w 0x149439585990561 0x149c4d185088563 0x64c3ea8690867b 0x283c2f588270b6a) (w 0x1f2413387550efa 0x106c4df86110f8e 0x1c34482857d0b96 0x11944c888e50c46)))) (q (q (q (w 0xc3c15889030c9a 0x21bc365840d108e 0x242a1f2c06b139a 0x6ba1f2c3e50bf6) (w 0x209c47a819d0932 0x36c06f87e31532 0x1b403988e5036e 0x262c09c833300c2)) (q (w 0xac448183e5121a 0x9420d7c2331216 0x282c08b806d03b6 0x1c340ba81af0226) (w 0x6be03587670cae 0x209a0edc46b0b45 0x1b40db80db0826 0x1b609e813900c2))) (q (q (w 0x1264259846111e9 0x2a640cb842f040e 0x1cc09a88e50fc6 0x8cc485862700f2) (w 0x1b44a787c90efa 0x6bc2328847061e 0x27341f2890d0c9a 0xac4481806b0c7e)) (q (w 0x5040cb810681b7 0xc9c13e82d90fc6 0x2c6c109854d0642 0x40406d86f90f0a) (w 0x119418781db00da 0x1d9c32b81af108e 0xac448183e5121a 0x273431f86290c46))))))) (q (q (q (q (q (q (w 0x242a036c06b0c9a 0x104c103808b0842 0x2432045c30f098a 0x211c232808b07ca) (w 0x6f40d588270fc6 0x1934036818f036a 0x240c035863f139a 0x16fc101406d8562)) (q (w 0x22e365806d00ce 0x172c210826d0c21 0x22c48540db8afe 0x1a6c158890301b6) (w 0x1c34482806d112a 0x22c0de87e28117 0xac448184ff061e 0x93c31681368117))) (q (q (w 0x22e486808b00da 0x8ec296841d0245 0x6f441387e3098a 0x5d4232818f036a) (w 0x22c4a787c90efa 0xac44818397121e 0x22c0d588468117 0x271c01788f48117)) (q (w 0x240c25984c5097a 0x87c11540db8562 0xa419b830104a6 0x1b2c0208067026e) (w 0x22c036886f050a 0x1f741df865c80cf 0xcc4014806d043e 0x28b2080c08b066e)))) (q (q (q (w 0x243c423841d0932 0x179c05681fb0246 0xac4481886f0202 0x19c48680db0116) (w 0x3c447a80290fc6 0x126411088e48203 0x10844ef879d08ca 0x19042e5857f04da)) (q (w 0x1b0c369890f1216 0x1f8c47a819d0202 0x24140db802901e2 0x225415889030e1a) (w 0x243406d808b00da 0x27f412a402980ce 0x242c01481018116 0xab414682290da6))) (q (q (w 0xa60458029054e 0x211c33283f3129d 0x21bc18b87af121e 0x1ea083c2db121a) (w 0x27f406180210b2e 0x17ca09ac661027e 0x19942e5868512ea 0x15fc2108397121e)) (q (w 0xe1448582670fc6 0x18e4083805d066a 0x1c34482829511ea 0x1b444a82b11206) (w 0x19c48680db0116 0xbcc43780b105b6 0x9ac11b41078052 0x184c4bb85ed082e))))) (q (q (q (q (w 0x1c4422684f304b6 0x1ec43dc89690eaa 0x240c46289070d0a 0x243433280db0562) (w 0x15fc48785cb00ce 0x1c34482806d112a 0x18e403788f481b7 0x1b0c369890b01b6)) (q (w 0xb6c0588245020e 0x21bc033890d0052 0xcda014c06d0c5a 0xbfc0d9828d04f6) (w 0x21bc485862d0da6 0xa4413808b00da 0x1b6036862c80cf 0x6cc074810100cd))) (q (q (w 0xa60368029104e 0xc2033c68f0b8d 0xc60f485590482 0xaaa036c74b0c59) (w 0x1b40f583dd00ce 0x3cc1a28bb30062 0x18c431a83bd06f6 0xb3c1db85930762)) (q (w 0xc61ac816700b2 0xe2c02380f10275 0xedc2c384430062 0x16416783590762) (w 0xc63a5862d02ce 0x22023c26910ad 0x26cc1d983db07ee 0x111431883590b36)))) (q (q (q (w 0xc40b38059059e 0x3c408140098c5a 0x1e1c57040098012 0xd641d483f7055e) (w 0xc60048ab907b2 0x18c01885970765 0x240d6816706a6 0x165c1db403186b2)) (q (w 0x59c1a980630062 0xc600481ad06b2 0xedc1d780630689 0xecc03c80f480cf) (w 0x59c02c83450692 0x240d6835906de 0x21a2036c0310b26 0x197a037c9910bfa))) (q (q (w 0x19c1b7806f0056 0x2402c8167035a 0x164c03183b30092 0x2603683590062) (w 0x9e2015c0e50551 0x172c1d6403181c6 0x2b9c238404989ee 0x17341b9894b13fe)) (q (w 0x125c148405989ea 0x19e367815280c7 0x92036c3cf0e55 0x1804123406f8172) (w 0x20ca03cc80f0f9a 0x243a045c22f02ba 0x2f206dc9010296 0x250448040bd8842)))))) (q (q (q (q (q (w 0x5a071c8ff108a 0xa417b40e583c2 0x3d618a89ac81e7 0x1c8a080c5990aa9) (w 0xa440282bf0d96 0xba40ad80c68207 0xf840e083430366 0x3c418c837f014a)) (q (w 0xe9c09b84e8818f 0xfc01d8baf0946 0x27f409d83c9037e 0xdfc1ef80f10236) (w 0xd8c063403f814a 0x296014837f007e 0x2772083c215002d 0x4fc0f582ad0652))) (q (q (w 0x254415a414181da 0xaa40f88685050e 0xfa4332870d1222 0x246a044c6390112) (w 0x20a42648089147e 0xb6c09b81b3004e 0x1e240108369002e 0x1418c88490282)) (q (w 0xab2002c8f701da 0xa2044c0ed03d6 0x1caa002c0a5000a 0x1607680050e2e) (w 0x27741f683290755 0xa40028b0d0f46 0x5c2778b64800b 0x16c030803b0fca)))) (q (q (q (w 0x46c022813d11ce 0x107c13685f2808b 0x273c2cc88e7002e 0xc3c1f587c70eaa) (w 0x1144cd81bd0fca 0x246c32089170b96 0x28fc48886d30af6 0x8644ee87b300d2)) (q (w 0x11600280290e1a 0x46c02281bf03f1 0x21da002c029000a 0x3dc1544045812a) (w 0x29617981e480b7 0x24d20a0ca9904ad 0x54e418885105ba 0x56e47184bf1045))) (q (q (w 0x5762d1806106a5 0x31a0b3c5230051 0xed415b403f807e 0x277436981bd0756) (w 0x23cc4a78842818f 0x38c31c89ad0932 0x834296877512d2 0x1172071c1410116)) (q (w 0xb140c280b3043e 0x13bc09880e30f5e 0xec31a84370892 0x4f40648039068e) (w 0xeac1a9811b13fa 0x9c09280450396 0xb6201cc03f059a 0x79c12140b3851a))))) (q (q (q (q (w 0x99404280b30456 0x177c16984ab0952 0x12142da80430a42 0x1a0416a848707fa) (w 0xd1a042c617086e 0x1c34153813b0c6a 0x21209dc7b30ca2 0x38c3bb860d12a2)) (q (w 0x50404585250a5a 0x994098822a810b 0x11e431a80b30086 0x17fc09484830bbe) (w 0x13bc05f81550152 0x11432889cf010a 0x86401381250e1a 0x63c01f80c7059a))) (q (q (w 0x324191832b0356 0xfb41a9811b0276 0xe44ee83290da6 0x1c343d982190ca2) (w 0xe606389dd0da6 0xef416983890e49 0x18cc14e85590b8e 0x22419481cb0702)) (q (w 0x3b405282a30632 0x277436980390006 0xa40b3870d0432 0xa451f80050a4a) (w 0xe60de851e800b 0xc7a01fc0e70049 0x32a021c439091a 0x21631c817314ea)))) (q (q (q (w 0x29631c848d04b9 0xa9a054c1170391 0x2d7c19740b38c5e 0x1b0c0f383130456) (w 0xe9c153828d039a 0x9a059c2ad0166 0x54a05fc3a70986 0x20c43328493098a)) (q (w 0x31e49a89170246 0x32e3868b331095 0x1df411381ed045d 0x1436b80cb0f92) (w 0x1c3457088e88197 0x4a60f8872681c7 0x1314471848d0091 0x210c41181ed0326))) (q (q (w 0x190c1d380e315c2 0x5a024c0cb000a 0xaec0f880cb80d6 0x244414387cb1516) (w 0x43c2828941061e 0x124424870d054e 0x1261d380050c86 0x215441a820b0085)) (q (w 0x31c02480971236 0x2fc05982ad000a 0xfb404481ce8093 0x12602481b50113) (w 0x27f409c8393054d 0x1240df800508d2 0x1240d580888093 0x2a41d083528093))))))))) (q (q (q (q (q (q (q (q (w 0x4fc01083528113 0x22c530402193fa 0x1c0a054c66508ca 0x19aa024c049074e) (w 0xb9c01a869901a6 0x1694118824d058e 0x29453d8297016e 0x1a940a383a507aa)) (q (w 0x30a01ac4bd0872 0x1b540df8b3b10da 0x10744d840a58e56 0x56c18f40b39296) (w 0x113c47388231086 0x21aa05bc5bb0872 0x6443f240bf87c2 0x30e10688491052))) (q (q (w 0x1314343827310bd 0x25a4295811081a7 0x199427b823b0eea 0x209448087e1045e) (w 0x6cc002829501c7 0x23da098c137004e 0x4c6098813b852a 0x1ebc19a83830269)) (q (w 0x13245578849102e 0x14092891b1052 0xba417981b305b6 0x4c431c85e706ae) (w 0x4dc01380a5072e 0x98434241358092 0x12f431c813d8cca 0x13d43988296828f)))) (q (q (q (w 0x16e4096801b0d32 0x101433486670c96 0x1ddc529807d1356 0x1fbc05e8421033a) (w 0x12f40a3892f106a 0x10e431c8135091a 0xb6c002801d0262 0x29409b80270366)) (q (w 0xd5c0588245072e 0x215200dc0490bce 0x2d8a03ec835063e 0x1f4332813187e6) (w 0x11a424684bd08ca 0x2aba09ac6390872 0x246c41488490992 0x238a09ac639026a))) (q (q (w 0x124c09f8075052a 0x54e2bf8128828f 0xa5447c89010732 0x9c00b80050e1a) (w 0x2a20aac0a3026e 0x24041cc81930c96 0x5540ef8173904a 0xc1c09a813b028e)) (q (w 0x28c0de839b070a 0x11a42f383570036 0x9c0d982db000a 0xe5c0528049026e) (w 0x6f4039813e8037 0xa54234817282ab 0xe1409d8307028e 0x6cc00280bf0736))))) (q (q (q (q (w 0x2940248137004e 0x4ee0de80a3072e 0x34442a84bd063d 0x31c21c891b106a) (w 0x12f4232813081a3 0x4c6332863908d2 0x48c48885bb0d4d 0x2124087870d087e)) (q (w 0x55400b80d10262 0x31c1418335060e 0x4dc01381b305b6 0x6c1cb80a50092) (w 0x1409d8439037a 0x3440b1839a81a3 0x24d4037891681a3 0x48c02287af00ba))) (q (q (w 0xbcc00281250e1a 0x6c1cb80a50092 0xa5447e41318356 0x2c43d7833504ea) (w 0xbcc0d58131017e 0x2a205fc01b0092 0x11a423280351186 0x215405982ea806b)) (q (w 0x8bc01a89010fde 0xd623484650926 0x43c35383cf002d 0x244421c848f061e) (w 0xd448d88f71092 0x48c21f864b052a 0x2fc06380c30e1a 0x741cb801b01a2)))) (q (q (q (w 0x4dc01381b3000a 0x2bfa00dc0a50092 0x77c473801703e2 0x31c09a88f70012) (w 0xb6c38686d31222 0x1a6c09b80270366 0x144248505061e 0x2a6052801b0092)) (q (w 0x29405486c31235 0x1b0c00d40a98036 0x1c4c09488e88167 0x28ea05fc5e70aa2) (w 0x28c05f841b0926 0x154403d834b012e 0x12cc1ca815905ae 0xbc00a83930096))) (q (q (w 0x27f409f813903b6 0x9c22781df002e 0x11a405484650652 0x2942f3870d000a) (w 0x12409b80b30036 0x1b5c4cc88e2802b 0x12e48080e30222 0x18e4246813d00f9)) (q (w 0x54117804b0872 0x4dc01381b305b6 0x2cc024801b0652 0x31a00ac0050152) (w 0x6cc00280150da6 0x2940248137004e 0x8ba00ac0b30036 0x1ea017c4b3005e)))))) (q (q (q (q (q (w 0x6a44fe813f005a 0x124194844f06f2 0xb600d86d3002a 0x50407d80e311f9) (w 0x6a409c81130112 0x13dc332832905b6 0x9c00d86d3000a 0x5401681b3026e)) (q (w 0x238a025c0490d36 0x12c249848d06f2 0x543698005005a 0xe740f1404b8036) (w 0x12400d8329099a 0x12c044c01506c2 0x2402025c01b0da6 0x224362892f02ae))) (q (q (w 0x6c052800503be 0x4e41d082008113 0x1ec439885ac8147 0xd341a780d30d7a) (w 0x106c2a3809d051e 0x123412280a311e6 0x2c40f884390c72 0x24bc41a8901126a)) (q (w 0xbc01680451132 0x5c38686c30da6 0x49400e804b0112 0x9c0d982db000a) (w 0x12400d8329026e 0x1a4c3d8402f802a 0x13240ab8685002e 0x77c016404b8c72)))) (q (q (q (w 0x15f41b6804b11ee 0x28c2e5866511ce 0x1b4c488891b122e 0xb6c002870d0d86) (w 0x6c1948137004e 0xbc4148913002a 0x5605280490366 0x1b5400a80f100d9)) (q (w 0x28200dc6d515ba 0xb64248845091a 0xb2017c1ab0441 0xb607880c902a6) (w 0x20d442a822f0085 0xbc016891b1202 0x140af83ef004e 0x17c00d80f101d2))) (q (q (w 0x5c00a80ed01ba 0x2541be838d0102 0x3c41a0802d824a 0xc1c3524043802a) (w 0xe640d5819d00ba 0x22c33282dd108a 0x27643698043004e 0x25407486d709ee)) (q (w 0x124c4e38647024a 0x6c47b802d13a2 0x10e00a80f1000a 0x3c402183971201) (w 0x1cc43a44043802a 0x13c41a6834f0b4e 0x2744ca80590eaa 0x106c3a98759095e))))) (q (q (q (q (w 0x10e4323812d045e 0x15f42f380250c72 0x1d6437387e48093 0x55c09382e1002e) (w 0x12448988291236 0x32400e836d0afa 0x49404a80f101d2 0x10c2dd80250c72)) (q (w 0x5400d8005005a 0x12e3bb80bc8093 0x2bc417089ab0fbe 0xce447988e702b6) (w 0x3c407480c90092 0x940928095002a 0xb402185bb0872 0x61a024c01b000a))) (q (q (w 0x16dc1988969060e 0xb9416f87530a02 0x49c04f86e905b6 0x20a447384c9150a) (w 0x12433280a11226 0x5407480c9003a 0x9431c84390c8e 0x1401680430b76)) (q (w 0x92c0c340498036 0x16dc31089ff12d2 0xb9416f87530a02 0xdb404f857d0dd2) (w 0x239c2648a85024e 0x199405089131052 0x9431c84390c8e 0x29d434b40598b76)))) (q (q (q (w 0xeec00b80ff008e 0x13c3aa87bb069a 0x1d6c04e84f109ea 0x106c257857d0eb2) (w 0x20d410588f3025a 0x1b0c02c891b125e 0x17e01286390872 0x2dc01a80591235)) (q (w 0x63c0d581bd072e 0x32400e805f0092 0x191c00a80f101d2 0x52c012802d0036) (w 0x1b7201ac0050086 0x9431c8049845e 0x1741aa87ae80b3 0x1414424899b00bb))) (q (q (w 0x49c3a9894b0cda 0x32402c8829122e 0x25400a80f101d2 0x9431c8439024a) (w 0x6c01680430b76 0x1401a808106da 0x6c1cb891a80b3 0x6ac1cb846480bf)) (q (w 0x1cba036c00508d2 0x15ec00b87eb0282 0x60c1e082e1015a 0x2a5c1b68125012a) (w 0x252c336806d0eb2 0x54064812d0ea6 0x16ec21c80350102 0x6c002802d0086))))))) (q (q (q (q (q (q (w 0x24d2044c05900be 0x1b4044885500ba 0x1d4c4a5866d09f2 0x32402c805f025a) (w 0x10e40928095002a 0x1401680430b76 0xb601a80810036 0x1b0c48b80491269)) (q (w 0x2041b6802d0da6 0x3c407480c9006a 0x9431c801b002a 0x2442016c0050086) (w 0xbc30f82b915be 0x1e54064815f124a 0x9c26480ed01ba 0x20ac00284690526))) (q (q (w 0x3c438688f901d2 0x23a201ac02d002a 0x9c47c80350172 0x5423480f10526) (w 0xb400d8911000a 0x1b6c32e40058e1a 0xb438680051132 0x26400ac62d000b)) (q (w 0x1b0c272862c8037 0x26400b40278c9a 0xd602b83c2805b 0x26ac39b835101cd) (w 0xdd43e184170242 0x1b5c1e6852b04c6 0x199425e84390c7a 0x123405080d709ee)))) (q (q (q (w 0x13c10485108087 0x1d24398862d132a 0x119404e834d069e 0x15f420d84f109ea) (w 0x1c34022801d095e 0x11a4002863d024a 0x1442024c92f0872 0x20fa02bc0c90c32)) (q (w 0x1661c7877f117e 0xd6c06986150b11 0x1eec02c883505c6 0x26ac3ad89ff0eee) (w 0xbc02b812d0ea6 0x10c246863d0356 0x1fba017c01d000a 0x3240cb813f00ea))) (q (q (w 0x6d40878b11052e 0x18f4232807d10aa 0x192c21c8469000a 0x11bc45f4057891a) (w 0x15fc00b833300d6 0x23cc02b81ab005e 0x1400e80430092 0x802017c4bd0036)) (q (w 0x3243708139071e 0x2840c788e91096 0x24940a880b915f2 0x742f3802f123a) (w 0x123400d870d000a 0x1fbc2048564805f 0x280c19b8281047e 0x14440d181b504b2))))) (q (q (q (q (w 0x26543ba859104fe 0x24e4087894b0c5a 0x494022846510aa 0x10e423480050c7a) (w 0x1c340378925091a 0x7541ae40438da6 0x1bac2cf827f0536 0xc14534875d0c5a)) (q (w 0x1f6c41a851105b6 0x1b4c02181ab02de 0xbc040806f126a 0x1c34022848d097a) (w 0x10e433d863d024a 0xbe00282890036 0x6c01782231235 0x158c2af8ae28037))) (q (q (w 0x298c0b58ad30f92 0xc3c56d87610eca 0xa2421c872d0a0a 0x245a021c36d0c96) (w 0x8240b7804f0afa 0x2324489870d1222 0x71448880431092 0x14092870d008a)) (q (w 0x10e00d8665005e 0x10c0e2805511cd 0x18b400d802f089e 0x1542dd402f800a) (w 0xbc247862d038a 0x6e22780050036 0x14017c5230c59 0x6e00d80290087)))) (q (q (q (w 0x15fc388879906ed 0xe41a940498b96 0x6f4386800b0b46 0xa84005815c8073) (w 0x13e38681ab0232 0x2e38681150015 0x1ea02bc11b0db1 0x6ac15085a30076)) (q (w 0x1f4413680348077 0x120c1b3803b1096 0xd600b838d0e1a 0x5a01dc13306a5) (w 0x8743cb40598a46 0xd430e84ef0be6 0x106c0278039002e 0x1a42f3838d0932))) (q (q (w 0x46438689230b96 0x94014821910a6 0x273c47840358036 0x13e01280290073) (w 0x248c027857d0069 0x1c3401280290432 0x15c01d40358036 0xaf40c980171066)) (q (w 0x126420d800b02f6 0x1c344918005071a 0x86403480350bce 0xe400d80250052) (w 0x6c01280290432 0x35404680f48017 0x6ac419808b119e 0x172c005818f036a)))))) (q (q (q (q (q (w 0x18f4227869b0c82 0x1a43868923000a 0x6c01280290432 0x9401482190746) (w 0x1c0c499400b8036 0xa432882190016 0xa82005c01b004a 0x19443868119068e)) (q (w 0x1b5c00488f08037 0x1c3449186d31266 0xa40478397126e 0x23a01ac0690086) (w 0x2c1201cc0430012 0x198401c88f10dae 0x1a41cb8937006a 0x10c014870d1246))) (q (q (w 0x23f201ac0150de2 0x240201cc00b0dfe 0x1394471864d0dae 0xa401c811115ba) (w 0x166459d88f70a46 0x154471403b8016 0x23dc01d8a270dae 0x148c2cc80291676)) (q (w 0x18b401c800b0222 0x260048039800a 0x210c3ef814105f5 0x4fc08984b300e6) (w 0xf2407587cf08c2 0x10b42a98823036a 0x25443be86250c4e 0x1f0c3e4806b0b32)))) (q (q (q (w 0x1436b84f709a6 0x242e585e70072 0xee0b380350b6a 0xf8c0f985030611) (w 0x25a42b683eb0e22 0x10e2e5864113fe 0x18ec3428aab0535 0x4fc04380c0809f)) (q (w 0x20a41e480eb0042 0x13c16d82e31036 0x77402187b10e32 0x15f41b6828903aa) (w 0x189c47381010aa6 0x1ac2cc86d50c4a 0xec29180290ece 0x16942da85b70b72))) (q (q (w 0x199401c8005003a 0xee00480350bce 0xe4230862700d5 0x20a436a83368087) (w 0x17b420d82671036 0x3ac411857d0bd6 0xb6c17184b30086 0x1ec43cb86830d02)) (q (w 0xe400280350c76 0x13e0e288488087 0x184269899d022e 0x3bc05d83530052) (w 0x494386804501be 0x13a022c039006a 0x27f409c83530226 0x13e09288170386))))) (q (q (q (q (w 0x11402784f702cd 0x25a438884ef0bce 0x172c004803b0086 0xfac18780350cca) (w 0x2401d804312d2 0x542e580350cca 0x110c00d87b28077 0x89c42580290037)) (q (w 0x1eec4b4877d129e 0x1421684c50f62 0x244748039006a 0x2932021c03b0e1a) (w 0xc2c2598631165e 0x13dc249830d0046 0x44c01487950042 0x1994002863b0232))) (q (q (w 0x23a420d80350bce 0x27f409f83c90012 0x10c41581b501d6 0x8601c870d0076) (w 0xd4c24981150051 0x18b43548133025e 0x212c4a787c90efa 0x3ac09f89fd0042)) (q (w 0x10c41581b50792 0x179c01c8035024a 0x1c3400488e9000a 0x88c48840098076) (w 0x26386803b0012 0x2438686ff1241 0x20c40a081448043 0x140c781b5037a)))) (q (q (q (w 0x19040eb80048047 0x1bfc42884ff0042 0x81a010c0350012 0x5040c081970966) (w 0x4cc03983530fd6 0x3ac09f89fd0c5a 0x13fc01180211062 0xe400286ff10a2)) (q (w 0xd40048081071a 0xd4c0e1862c8043 0xf240758113022e 0x840d58039000a) (w 0x6e00d80388047 0x8c3f5829f1061 0xe401a80050e0a 0x6c014849309ee))) (q (q (w 0x1bfc00480810042 0x6c11189168037 0x24d2004c0090dfe 0x6e1cb80090dfe) (w 0x171c10d827706b9 0x5b4312835f0aaa 0x1c3400a859900d6 0x2404b80350cf6)) (q (w 0x179c0058039072e 0x84400b40098036 0x13140cd8a528017 0x16dc2608976802b) (w 0x8637f83528037 0x92011c18b1449 0x2be4012403587e2 0xee39f80248073)))))))) (q (q (q (q (q (q (w 0xf2a021c57f008d 0x190c084404583ea 0x13e2cf8016808f 0x5a02ac277002d) (w 0x9bc00b405783b2 0x17e13e801680bb 0x5a030c27f002d 0x9c400b406b8b42)) (q (w 0x1ce03b801680db 0x5a032c065002d 0x1c400b407583ee 0x5e107801680e3) (w 0x202203bc04f02ed 0x2ba03dc70d0012 0xb04403406d80da 0x206035865e80fb))) (q (q (w 0x239c20a89cf1205 0x2caa043c49d024a 0x1894085408993fe 0xd642cb8ae10622) (w 0x1ecc16086ae811b 0x23447384971206 0x25643985e70cf6 0x13bc24383670091)) (q (w 0x110c328817f023e 0x277424b89028093 0x24644bf83d6812f 0x21e04388f7012a) (w 0x245c09186d3012d 0x201a043c2bf010e 0x21e04380958012 0x197a04bc6af0cc1)))) (q (q (q (w 0x1abc04cc0e5078a 0x41c0fe800a813f 0x28e357865a8017 0x82052c57d10e9) (w 0x6340a6814f02d2 0x15c08340a98312 0x5c03a803d0456 0x8e411e810680af)) (q (w 0x2b62e6831c80eb 0x44003800d0041 0x17c0398106800f 0xcd402e8864801b) (w 0xa3415240118376 0x1361b8804c80bf 0x952039c3870a71 0x1bb2057c1b301c2))) (q (q (w 0x82059c28b087a 0x15f440040b7823a 0x1ac33040b99012 0x2f64d5833e8177) (w 0x1eba05fc0070455 0x1c3de40c1800e 0x2c600380b08187 0x1ff2063c0070fad)) (q (w 0x1c40640d1800e 0x1fe003807e81a7 0xaca06ac0070255 0x1c2f440dd800e) (w 0x38e00381a481bf 0xbd2073c0070341 0x1c1cd40e9800e 0x3b600382e081d7))))) (q (q (q (q (w 0x42054c0070151 0x1c0464011800e 0x1e0038056811b 0xcc202bc4ff0679) (w 0x24405640ef8182 0xc0a048c41b09fa 0x3ba056c44d1346 0x15606181a700aa)) (q (w 0x4602a80e70021 0x39e1b985030799 0xcac02e832501a1 0x10b44a98b9c81a3) (w 0x17406340ef898a 0x1dda02ac0c300aa 0x106c29384af016a 0x2a606080a8816b))) (q (q (w 0x294a049c09301c5 0x30e31d82e3098a 0x20ac41a86d71045 0xafc04a40c79062) (w 0x209c07788e481c7 0x1452077c90b121e 0x23ca078c855020a 0x85c4928935016a)) (q (w 0x3bc06382e3098a 0x2d631d870d005e 0x209c472841b0185 0x3bc27b86651216) (w 0x24ca061c90f121a 0x1c3427b80b50332 0x2d6387802f0186 0x1eb4472849f1009)))) (q (q (q (w 0x2d601780b501df 0x40c36b82bf05e1 0x1c3c1768871005e 0x3c623280f081eb) (w 0x30a07ac0f501c5 0x3bc41388050336 0x2d607a80b48187 0x203c40086d71025)) (q (w 0x31c05a819b0e36 0x3d4386802f0186 0x3ca05ac00901c6 0x9c05a40c3805e) (w 0x2d6004880e804f 0x243f840c7857e 0x3ce00482ec81df 0x1b9207ac6bf0cb1))) (q (q (w 0x2440540fb80d6 0x42600488128203 0x204207dc2bd01f5 0xafc07d810f8012) (w 0x13dc16840fb804e 0x44e15f807b0212 0x44a08ac0091005 0x9c1c6812302be)) (q (w 0x3ba013c0c301f6 0x9e0718027057e 0x1a2071c6d5012d 0x2012033c52500ce) (w 0x88c01340ef8052 0x3ee0168108804f 0x2ea089cba70211 0x40c48641178daa)))))) (q (q (q (w 0xb2437e832e8207 0x13dc42580d1020a 0x1b2c492805501be 0x125417e84e3131a) (w 0x23a4491807b0836 0x346081870d1222 0x37c03185050ed1 0x1a44bf82fd09c6)) (q (w 0x18e08186d7012a 0x6e433181410bc9 0x1b2c06f8695031e 0x125427b82fd09c6) (w 0x18c47388f11002 0x3c2031c0090206 0x138c06f8055031e 0x4244cb88f305fa))) (w 0x40c031891b126e 0xbc013839701a2 0xc7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(2,1253428),(3,70124560519167615516966952),(4,153),(5,8560325168284608544808),(6,1044945625475588136),(7,6916616149398410117705336598773838),(8,1153045210336567336),(9,1080985420899664029),(10,2535603292888472269315779217039385),(11,1044931881714614312),(13,2576175539736601690325922725101645),(14,67),(16,9798992004),(17,954873082366664793),(18,8322211925),(19,16107405365),(20,14362550358),(21,959364588171845684),(22,2089000),(23,1761333),(24,117111478526099),(26,1531271707766267929),(27,56494542842844045061542538519756570630),(28,572005537026842655),(29,4685864854623078293529),(31,12544308441011423191108),(32,139100972908596),(33,13577312601638340780073),(34,31435871780660690543067143),(35,38387453493360439626801177),(36,4361245475301627235753057063854121),(37,125732454640981839823740945),(38,812122821726079750339444416519),(39,16175145000),(41,900803498021822473),(42,140748159950888),(43,38387453493360439694327839),(44,1761320),(45,90169886793780),(46,11879702568),(47,103366643712052),(48,16174686248),(49,594278926562094714688410918952),(50,110510113611816),(51,1843324),(52,16912449632),(53,15638011944),(54,62870599701049876713406504),(55,572010484829167689),(56,110510113595432),(57,70125519857959035557027892),(58,1067480666646577192),(59,16175079464),(60,7464520991307166001646817167876120),(61,835608),(62,123155503644713),(63,855787295776956561),(64,16510427176),(65,569512871704852527901645709457),(66,4237311747681774469810101278292298413587349508),(67,15033172057),(68,124827752619216317428064354),(69,1135023664799686749),(70,1135039061788532788),(71,138552828133500),(72,1022572628404594392124493127697),(73,6530863560755663478919),(74,15033171992),(75,2097192),(76,1044951675204698152),(77,314474553079777631738218061849),(78,2353039319605706712966174352154692),(79,116561654743080),(80,314474553079750605192651513876),(81,17181884456),(82,2576175540341064595613143198580774),(84,67101729389236637372956804),(85,117108525670452),(86,314473646016451014945669767241),(87,1080950231225212980),(88,12685000756),(89,124826092412252981700501523),(90,16107044888),(91,968361341193601156),(92,8486403077402335715352),(93,17181515816),(94,4649875532691151400910569146350176828802514948),(95,12483674284),(96,12819202207),(97,704565),(98,871547570758171728896317431833),(99,16107044917),(101,2015272),(103,8855139800492855173141),(105,12483698833),(106,1153061707238858909),(108,15717068780756244143063044),(109,1144053407936053374),(110,1153024871183392913),(111,1153060607593250976),(112,1080950232232017972),(113,1843240),(114,11073388584),(115,314473646385412915818534682703),(116,140200350318737),(117,140748159852596),(118,1153061703077994548),(119,14362001432),(121,13422362677),(122,1153049062721364169),(123,12013690932),(124,117107988668468),(125,8456044568),(127,111225787599515054718165033),(128,876568),(129,14362312790),(131,1044931881580167208),(132,17046683672),(133,9298240004618700071108),(134,2804229396311583113222),(135,16912449560),(136,14227914836),(137,15100526616),(138,14227767320),(139,15101141032),(145,917576),(155,16980090932),(160,1080973871396167761),(161,9298118361792853803060),(164,38388006895682650443603997),(184,1843241),(188,135805256892580),(190,17114661089),(193,2089192),(197,954873078675611673),(216,132501352726552),(217,12684861492),(227,16510755048),(232,8597142120530619564084),(233,138546787024920),(243,11611185204),(245,11074052148),(255,14020088509750999482428),(258,14093884498194169970750),(273,225),(274,127557644099636),(278,8560063959507563290756),(292,684616420914790424),(303,1139533865390080096),(305,2576175538829538359203331123642448),(326,12550823988),(338,103366039732276),(342,103365100077108),(357,7707625169460289786072603707146268),(372,12685107252),(375,103916399468596),(377,12684992564),(380,103915459944500),(384,1153060604707446836),(397,118211795386501),(413,103365099290645),(416,139104395886792),(434,1540282755513507859),(451,124807187562548),(456,124805576818740),(459,255),(463,314468809833471633322033012780),(476,1044942876696543284),(479,135802303840308),(482,9113736524087724113972),(483,103364630306868),(486,2576168111189302633407583976308806),(488,1044959371853865012),(489,126035128930331057606770765),(501,14093884498193834369086),(503,2072628),(508,1974487),(536,115457101809203891151839319),(550,14093884496543895789647),(575,2292169806060655839924442538180616),(599,279805582297442758076450619465),(600,1153060609606721693),(609,2072822),(617,14093884498193632993367),(652,609136020496080754006604038278),(669,124825944802264998271008806),(670,4706078626516400827190808117182549),(677,2089201),(754,2576168111189302646921681460396064),(768,8855121781692070961176),(819,37783470270965980770877486),(827,1819512527466643500),(846,812122821504678280811744927761),(853,1157541660789178452),(855,1908776),(862,119687567288493311217205314),(875,4685981958111478079561),(889,3547409),(895,241),(896,21104030014093391959346481738845511724),(902,231),(911,5756068777312087449624),(920,1787976885251268612),(935,14647097636781151133702),(938,3481969),(985,1900759),(1084,70126184003803232857030790),(1086,2109610786955935926285395390889992),(1095,76171182117836390177013924),(1102,623994323909315710530799247524),(1192,3416445),(1204,3383679),(1211,2576175539736601708340871393149008),(1222,140204712829085),(1226,287233222348656069942127542292),(1237,3416405),(1239,128103305773080),(1255,1761481),(1302,38388006895682650980876319),(1305,3449175),(1308,3449161),(1321,2535603292888472287334577115463712),(1338,14020088509750529450013),(1347,4706078626515515369947978233716756),(1354,16980558056),(1371,240188780625143531241661005846),(1400,102763306749625409193877524),(1414,1843415),(1418,314474552157359355011298205721),(1444,8855473099851636269140),(1445,1035945576267300947),(1461,14020376746176210174044),(1465,2576175539736011340464119670374431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2ec36582bf021d 0xafc08a406380c6 0x40c01280630177 0xb0c03d4063805e) (w 0xb0c03140d180c6 0x1b5c4c6810881e3 0x3c404a8801021e 0x40c013800901a2)) (q (w 0x26bc07a40d1805e 0x3c408784e30d96 0x3441c680270012 0x344160811481a3) (w 0xbc081802500c6 0x5040828ab680c7 0x37c06e8851031e 0xb0436582fd00aa))) (q (q (w 0x2634339893509ee 0x125c27186cb0962 0x24cc47e838d06da 0x24840918917016a) (w 0x94013870d00c6 0x42a02ac02f0206 0xd641db845f0c62 0x156033805480c7)) (q (w 0x19e03880650041 0xecc43c837b0025 0xd64018806700c6 0x24d2009c06b0e1a) (w 0x1b0c06a4031805a 0x1b5c07d40638fe6 0x24400406780f6 0x254077806700e3)))) (q (q (q (w 0x9c009802f057e 0xaf401780550cf6 0x38c009c2bf016a 0x19c0b8801280cf) (w 0x19e00487f28027 0x1144a8829903fd 0x265423b874f0ec2 0x10e41b6863b0e62)) (q (w 0xd341a786bd0c8e 0x15f421c809d095e 0x1ec20d8493097a 0x3bc03881150202) (w 0xbc15f801d012a 0x11600980550c76 0x1f0c20b83750179 0x33406b8263079a))) (q (q (w 0x28427b80e709a6 0x123421c86650b96 0x40403d80fb097a 0xbc0778013022a) (w 0xaf402a838d003a 0x31c02282bf012a 0x4e00980ba805f 0x4603386d50021)) (q (w 0x4424780390225 0x9c01780130186 0xbc08b80f3057e 0x440b8802e8023) (w 0x4615e80970da6 0x252009c1710129 0x16c010402780ee 0x5c083803d0286))))) (q (q (q (q (w 0x3940278061044a 0x17405f402f8022 0xf607c831a8073 0x3941ac81790101) (w 0x24ca022c0110d5e 0x40c47886d7005e 0x248c0348059008a 0x2440882c10e1a)) (q (w 0xbc0168936805f 0xfbc00488110582 0xefc54a402f8022 0x1552022c011026e) (w 0x3dc015404f870e 0xf6008803c8057 0xfac2f584f30e01 0x19942e585e5089a))) (q (q (w 0x440154055803a 0x12405b85188057 0xba4003404980ce 0x19841df8007864e) (w 0x89401080110cbe 0x4407286af0056 0x19ec04680708057 0x74202dc011005e)) (q (w 0x18600880ab0366 0x1fc402484c50291 0x42420d800500c2 0x1ecc1cb8071016a) (w 0x110c32889cf07f2 0xbc077807b007a 0xb04008802b0e1a 0xe5c084402f8056)))) (q (q (q (w 0x16c05a86d7007b 0xbe017807b0dfe 0xaa003c011000d 0x201a017c02f0582) (w 0xac0b882c1000a 0x13a002c011005e 0x394083823500ea 0xa3408380390022)) (q (w 0x6cc05782a500ca 0xae008806b01ca 0x4415683870a79 0xe63558660805f) (w 0xe401287b301dd 0xd0201cc0050b2e 0xe40e980b5000a 0xe3409140398022))) (q (q (w 0x13e00281148093 0x26202dc06f00e1 0x1860088591000a 0x13c2a5805b0211) (w 0x16443d980290092 0x3bc32881c68053 0x124400859100de 0x6c400280291006)) (q (w 0x17a014c0b50052 0xab202fc01105de 0xb04030406580e6 0x28a030c0290092) (w 0x194449986cb0582 0x1447e80250206 0xee417c888e80d3 0x32406782ad0722)))))) (q (q (q (q (q (w 0x1ce008800511fa 0x10240a0822d00d9 0x294c005801f10a2 0x1c194839116e6) (w 0xb6c0d982f30162 0x1cc332802f150e 0x1abc01883c50cb6 0x126c092870d01ca)) (q (w 0x12f431c867b0092 0x1447e802900d2 0xa4160801100c2 0x394357802e800f) (w 0x20c243400b8022 0x34c31a811f0182 0x17c15280e100fe 0x7e00881b3055a))) (q (q (w 0x84196811f0125 0xf1c0f381eb0182 0x194400f80110366 0x3a449a806f1216) (w 0x1fac41888510366 0x63c0cf819b032a 0x23f402488ef000e 0x1c34002802900c2)) (q (w 0x1403240078022 0x1404f401f8022 0x1abc00f40218022 0x43200fc01101ca) (w 0x28cc1ba803f06ca 0x1f141e689ab07a6 0x13dc05086390f86 0x10e424686650862)))) (q (q (q (w 0x60c0778813004a 0xa61c68597139e 0x4432884c303a5 0x7c5b58812805f) (w 0x2cc06c4031805a 0x158401b86670032 0x1e434e8091014e 0x179c30087cd00a6)) (q (w 0x1bcc3ba86390c92 0x1343bb89ab0f02 0x1d5402187791472 0x106c25e85310ef6) (w 0x6e407640198022 0x146c031403f8022 0xfc00c80670093 0x254431c81610596))) (q (q (w 0x42436180430eee 0x1dec3aa80ff00aa 0x12f4298877512d2 0x40403d870d0172) (w 0x6600880710836 0xdac1a78085006d 0x26ac31c847f10fa 0x12f4298877712a2)) (q (w 0x10f4578403f8836 0xfc0288001010a 0x643f88a750cee 0xc4026804301fe) (w 0x26ac4a88a390eaa 0x14c43bb87790ef6 0x4040178639097a 0x14011870d0172))))) (q (q (q (q (w 0x1ec01480710836 0x15c06080668003 0x37c19b84b30602 0x1b2c09b80410b96) (w 0x4403d81d30492 0x16e41cf82048033 0x25dc4b4844d09e6 0x19942e582630036)) (q (w 0xb401888130f62 0x8c38680b90c92 0x3a4084402f800a 0x63c0cb8a2d0f9a) (w 0x79c19d80368063 0x13bc27980a9001e 0x19942e58263015a 0x6cc25e86390836))) (q (q (w 0x179c05780330006 0x12408440038022 0xc4033811f0006 0x4042f381b3015e) (w 0x106c0c78019097a 0x1ec014802300e2 0x1a12001c011000a 0xdc44a8803702ca)) (q (w 0x3c10280a50f86 0x2b427985b9073e 0x172c131801b12ee 0x3ac36188130cca) (w 0x1fc438f819300ce 0x12f401781f10006 0x40c780190c72 0x1c3405c86490202)))) (q (q (q (w 0x1c420d80050046 0x6008807b0052 0x4077805b0079 0x13c03d80090052) (w 0x40a000c007003a 0x22c0234003804a 0x273c01588f5104a 0x2d2435780e5008a)) (q (w 0x179c002802d1202 0x222007c0110e1a 0x5400b87750c16 0x2c4412805d018a) (w 0x106c2be82db0366 0x3c0c588e3003e 0x240447f8b490cca 0x394357802d008a))) (q (q (w 0x44432485e70e1a 0x3e1608011000a 0x209c3f184210029 0x2c015800d05b6) (w 0x126c2f3809b0cca 0x12f431c86af01ca 0x5600889cf0006 0x12a00cc5e70055)) (q (w 0x3401a87ef1356 0xb424d890f106a 0x12f435780e50032 0x400789cf0006) (w 0x20aa006c011000e 0x2d2c16d81b3162a 0x3433280150016 0x144e78003097a))))))) (q (q (q (q (w 0x1c007849b0e1a 0x6ca003c0110002 0x1c010400d8022 0xa92000c0010582) (w 0x4415640078022 0x5600880f6801f 0xe1a00cc011026d 0x441df401b8022)) (q (w 0x8e00883c4803b 0x392012c01107a1 0x401340118022 0x5e2009c0010026) (w 0x8c013c01d113a 0x14357865f0c4a 0x4c01c867b0022 0x4009891702e2))) (q (q (w 0x437f89168027 0x4435780228053 0x1b541c682c10146 0x4c01480050246) (w 0xa600080948027 0xac035802501f9 0x5400f85e7000a 0x6400d800f000e)) (q (w 0xa409280130022 0xa400089190582 0x7bc29d87b0800f 0x2c5400b86850c36) (w 0x15f441483270992 0x244416d800d0b96 0x194400f86af0cb6 0x444e788e70e1a)))) (q (q (q (w 0x18e401480870c8a 0x1994002800111ee 0xa41608013000e 0xec16d800a800f) (w 0x8401588290992 0x254481808711ee 0x23c33280130bce 0x14003800104be)) (q (w 0x1e00080950582 0x1b2444e400b961a 0x19843128179003a 0x14471806b0196) (w 0x1894013400d8022 0x3e03580110196 0x3c01186d50145 0x34001867b001f))) (q (q (w 0x140b880110d5e 0x2c00380130bce 0x1abc011865e8007 0xc1c681710022) (w 0x246a001c005000e 0x1e0008003005a 0x1640be80db001d 0x1400886af000e)) (w 0xe00180130bce 0xc000800900f9 0x446 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h96 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z994 28),(R u101 Z1997 101),Z2909⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,Z1227,(R Z2217 u108 108),(R Z3179 u64 64)⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1544,Z2394,Z3447⟩,⟨Z763,Z1808,Z2657,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2031,(R u57 Z2929 57)⟩,⟨⟨(R Z349 u69 69),Z4032,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1322,Z2299,(R Z3234 u64 64)⟩,⟨⟨(R Z559 u91 91),Z4150,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u96 Z1641 96),Z2432,Z3574⟩,⟨(R Z798 u32 32),Z1842,(R u124 Z2693 124),Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3968,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1402 27) 28),Z2343,(R u124 Z3296 124)⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R Z2486 u108 108),Z3656⟩,⟨(R u96 Z823 96),(R u101 Z1891 101),(R u114 Z2791 114),Z3881⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,(R u85 Z1170 85),(R (R Z2166 u108 108) u122 122),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z491,Z4102,Z491,Z491⟩,Z1518,Z2373,Z3327⟩,⟨Z671,(R u114 Z1757 114),Z2606,Z3718⟩,⟨(R u114 Z924 114),(R u101 Z1937 101),Z2855,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,Z2011,(R u57 Z2915 57)⟩,⟨⟨(R Z297 u69 69),Z4016,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2221 u108 108),(R Z3184 u64 64)⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1565 27),Z2408,Z3475⟩,⟨Z773,Z1814,(R u114 Z2677 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),Z2050,(R u121 Z2938 121)⟩,⟨⟨Z396,Z4038,Z396,Z396⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2316 101),Z3239⟩,⟨⟨(R u28 Z571 28),Z4155,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u96 Z1648 96),Z2457,Z3583⟩,⟨Z808,Z1850,(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R u21 Z1455 21),Z2348,(R u124 Z3302 124)⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1704 65) 101),(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2806,Z3885⟩⟩,⟨⟨⟨Z179,Z3995,Z179,Z179⟩,Z1189,Z2170,(R u57 Z3112 57)⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,(R u96 Z1527 96),Z2379,Z3333⟩,⟨Z697,Z1770,Z2616,Z3724⟩,⟨(R u114 Z928 114),(R u101 Z1941 101),Z2862,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1039 u92 92),Z2020,(R u57 Z2919 57)⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,(R Z1282 u91 91),Z2227,(R Z3205 u122 122)⟩,⟨⟨(R u27 Z532 27),Z4134,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u96 Z1582 96),Z2415,Z3519⟩,⟨Z779,Z1821,(R u124 (R u114 Z2684 114) 124),Z3810⟩⟩,⟨⟨⟨Z87,Z3957,Z87,Z87⟩,(R u21 Z1085 21),Z2057,(R u121 Z2942 121)⟩,⟨⟨Z404,Z4043,Z404,Z404⟩,(R u28 (R u27 Z1346 27) 28),Z2325,Z3259⟩,⟨⟨(R u28 Z582 28),Z4161,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u96 (R Z1655 u92 92) 96),(R Z2461 u64 64),Z3613⟩,⟨(R u96 Z813 96),(R Z1866 u108 108),(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨Z157,Z3977,Z157,Z157⟩,(R u85 Z1156 85),Z2138,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,(R u85 Z1487 85),Z2362,(R u124 Z3307 124)⟩,⟨Z648,(R Z1735 u50 50),(R u114 Z2586 114),Z3680⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),Z2814,Z3897⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1214,Z2191,(R u121 Z3137 121)⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,Z1533,Z2383,Z3372⟩,⟨Z716,Z1775,Z2630,Z3752⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),(R Z2883 u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3942,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R u57 Z2925 57)⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,(R u28 Z1300 28),Z2234,(R Z3210 u122 122)⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,(R u96 Z1589 96),Z2426,Z3563⟩,⟨Z788,Z1830,(R u124 (R u114 Z2688 114) 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u57 Z2952 57)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1358 27),Z2335,Z3263⟩,⟨(R (R Z614 u92 92) u108 108),Z1659,Z2475,Z3651⟩,⟨(R u96 Z817 96),(R u37 Z1873 37),Z2768,Z3877⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,(R u85 Z1166 85),Z2142,(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,Z1496,Z2369,Z3318⟩,⟨(R Z666 u69 69),(R u114 Z1752 114),(R (R u114 Z2592 114) u122 122),Z3712⟩,⟨Z920,(R u101 Z1933 101),Z2829,Z3901⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,(R u96 Z1222 96),Z2195,Z3155⟩,⟨⟨Z505,Z4117,Z505,Z505⟩,(R u96 Z1540 96),Z2389,Z3432⟩,⟨Z749,Z1796,Z2646,Z3760⟩,⟨Z972,(R u101 Z1986 101),Z2898,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 Z1006 28),(R u101 Z1998 101),Z2910⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u96 Z1228 96),(R Z2218 u108 108),(R Z3180 u64 64)⟩,⟨⟨(R u27 Z518 27),Z4124,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1545,Z2399,Z3451⟩,⟨Z764,Z1809,Z2666,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),Z2045,(R u121 Z2935 121)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1331,(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨⟨(R Z564 u91 91),Z4152,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1642 96),Z2434,Z3577⟩,⟨Z804,Z1843,Z2700,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u121 Z2093 121),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 Z1408 28),Z2344,(R u124 (R u96 Z3297 96) 124)⟩,⟨Z619,(R u101 (R u65 Z1692 65) 101),(R Z2487 u108 108),Z3658⟩,⟨Z830,(R u101 Z1892 101),(R u114 Z2796 114),Z3882⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,(R u85 Z1171 85),(R (R Z2167 u108 108) u122 122),Z3105⟩,⟨⟨Z492,Z4103,Z492,Z492⟩,Z1519,Z2374,Z3328⟩,⟨Z677,(R u114 Z1758 114),Z2607,Z3719⟩,⟨(R u114 Z925 114),(R u101 Z1938 101),Z2856,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z2016,(R u57 Z2916 57)⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),Z2222,Z3199⟩,⟨⟨(R u27 Z528 27),Z4129,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u27 Z1566 27),Z2412,Z3508⟩,⟨Z774,Z1817,(R u124 Z2678 124),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2051,(R u121 Z2939 121)⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3242⟩,⟨⟨(R u28 Z573 28),Z4158,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u96 Z1652 96),(R Z2458 u64 64),Z3586⟩,⟨(R u96 Z809 96),Z1854,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,(R u21 Z1456 21),Z2356,(R u124 (R u96 Z3303 96) 124)⟩,⟨(R Z644 u5 5),Z1712,(R u114 Z2579 114),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2811,Z3886⟩⟩,⟨⟨⟨Z180,Z3996,Z180,Z180⟩,Z1195,Z2179,(R u57 Z3117 57)⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,(R u96 Z1529 96),Z2380,Z3339⟩,⟨Z701,Z1771,Z2618,Z3735⟩,⟨(R u114 Z929 114),(R u37 Z1960 37),(R Z2880 u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1040 u92 92),Z2022,(R u57 Z2921 57)⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,Z1288,Z2228,(R Z3206 u122 122)⟩,⟨⟨Z539,Z4135,Z539,Z539⟩,(R u96 Z1583 96),Z2417,Z3521⟩,⟨Z781,Z1823,(R u114 Z2685 114),Z3820⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u85 Z1103 85),Z2060,(R u121 Z2943 121)⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,(R u28 (R u27 Z1347 27) 28),Z2329,Z3260⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,(R u96 Z1656 96),Z2463,Z3620⟩,⟨Z814,(R Z1868 u108 108),(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,(R u85 Z1157 85),Z2139,(R u121 Z3037 121)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R u85 Z1488 85),Z2366,(R u124 (R u96 Z3308 96) 124)⟩,⟨Z650,Z1749,(R (R u114 Z2588 114) u122 122),Z3707⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2815,Z3898⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,(R u96 Z1216 96),Z2192,(R u121 Z3138 121)⟩,⟨⟨Z502,Z4113,Z502,Z502⟩,(R u96 Z1537 96),Z2385,Z3399⟩,⟨Z718,Z1782,Z2641,Z3756⟩,⟨(R u27 Z954 27),(R u37 Z1974 37),(R Z2884 u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z2028,(R u57 Z2926 57)⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,Z1313,Z2236,Z3211⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1599,Z2427,Z3564⟩,⟨Z790,Z1837,(R u114 Z2689 114),Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z434 65),Z4049,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1367 27),Z2340,(R u124 Z3291 124)⟩,⟨(R (R Z615 u92 92) u108 108),(R u37 (R u1 Z1666 1) 37),Z2481,Z3652⟩,⟨(R u96 Z819 96),(R u37 (R Z1888 u5 5) 37),(R Z2776 u50 50),Z3878⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u85 Z1167 85),Z2143,(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1500,Z2370,Z3321⟩,⟨(R Z668 u69 69),Z1753,(R (R u114 Z2593 114) u122 122),Z3713⟩,⟨Z921,(R u101 Z1934 101),Z2841,Z3904⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,(R u96 Z1223 96),Z2196,Z3158⟩,⟨⟨Z506,Z4119,Z506,Z506⟩,(R u96 Z1541 96),Z2390,Z3433⟩,⟨Z751,Z1798,Z2647,Z3761⟩,⟨(R Z983 u91 91),(R u101 Z1987 101),Z2900,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1007 28),(R u101 Z1999 101),Z2911⟩,⟨⟨(R Z295 u69 69),Z4014,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1231,(R Z2219 u108 108),(R Z3181 u64 64)⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,Z1551,Z2401,Z3458⟩,⟨Z771,Z1811,(R u124 (R u114 Z2675 114) 124),Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3950,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z2046,(R u121 Z2936 121)⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),(R Z3236 u64 64)⟩,⟨⟨Z565,Z4153,Z565,Z565⟩,(R u96 Z1646 96),Z2435,Z3578⟩,⟨Z805,Z1844,(R u37 (R u21 Z2710 21) 37),Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u121 Z2096 121),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u28 Z1420 28) u32 32) u60 60),Z2345,(R u96 Z3299 96)⟩,⟨Z621,(R u101 (R u65 Z1698 65) 101),Z2488,Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u114 Z2797 114),Z3883⟩⟩,⟨⟨⟨Z177,Z3993,Z177,Z177⟩,Z1180,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,Z1520,Z2377,Z3330⟩,⟨Z683,Z1760,Z2610,Z3721⟩,⟨Z926,(R u101 Z1939 101),Z2858,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),Z2017,(R u57 Z2917 57)⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,(R u121 Z1268 121),Z2224,Z3200⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,(R u27 Z1571 27),Z2413,Z3512⟩,⟨Z775,Z1818,(R u124 Z2681 124),Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),Z2054,(R u121 Z2940 121)⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),Z3245⟩,⟨⟨(R u28 Z577 28),Z4159,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u96 (R Z1653 u92 92) 96),(R Z2459 u64 64),Z3587⟩,⟨Z810,Z1860,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨Z151,Z3975,Z151,Z151⟩,(R u21 Z1144 21),Z2112,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,(R u85 Z1475 85),Z2358,(R u96 Z3305 96)⟩,⟨Z645,Z1723,(R u114 Z2580 114),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2812,Z3895⟩⟩,⟨⟨⟨Z181,Z3997,Z181,Z181⟩,Z1201,Z2185,(R u57 Z3118 57)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R u96 Z1530 96),Z2381,Z3341⟩,⟨Z703,Z1773,Z2619,Z3737⟩,⟨Z930,(R u37 Z1962 37),(R Z2881 u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1041 u92 92),Z2023,(R u57 Z2923 57)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1294,Z2230,(R Z3207 u122 122)⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,(R u96 Z1587 96),Z2418,Z3524⟩,⟨Z784,Z1824,(R u114 Z2686 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z2061,(R u121 Z2944 121)⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R u28 (R u27 Z1349 27) 28),Z2330,Z3261⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,(R u96 (R Z1657 u92 92) 96),Z2464,Z3632⟩,⟨(R u96 Z815 96),(R Z1869 u108 108),Z2753,Z3875⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,(R u85 Z1158 85),Z2140,(R u121 Z3039 121)⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,(R u85 Z1490 85),Z2367,(R u124 (R u96 Z3309 96) 124)⟩,⟨Z651,(R u114 Z1750 114),(R (R u114 Z2589 114) u122 122),Z3708⟩,⟨Z883,(R u37 Z1912 37),Z2823,Z3899⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,(R u96 Z1217 96),Z2193,(R u121 Z3143 121)⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u96 Z1538 96),Z2387,Z3412⟩,⟨Z724,Z1785,Z2642,Z3758⟩,⟨(R u27 Z956 27),Z1983,(R Z2885 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨Z61,Z3944,Z61,Z61⟩,(R u85 Z1061 85),Z2029,(R u57 Z2927 57)⟩,⟨⟨Z344,Z4029,Z344,Z344⟩,Z1319,Z2238,(R Z3232 u64 64)⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,(R Z1605 u91 91),Z2429,Z3569⟩,⟨Z792,Z1839,(R u124 Z2690 124),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R u57 Z2956 57)⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2341,(R u96 Z3294 96)⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 (R u1 Z1672 1) 37),(R Z2482 u108 108),Z3653⟩,⟨(R u96 Z820 96),(R u101 Z1889 101),(R Z2778 u50 50),Z3879⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,(R u85 Z1168 85),Z2161,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,Z1507,Z2371,Z3322⟩,⟨(R Z669 u69 69),(R u114 Z1754 114),Z2594,Z3715⟩,⟨(R u114 Z922 114),(R u101 Z1935 101),Z2849,Z3905⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R u96 Z1225 96),Z2209,Z3167⟩,⟨⟨Z507,Z4120,Z507,Z507⟩,(R u96 Z1542 96),Z2391,Z3439⟩,⟨Z754,Z1799,Z2653,Z3762⟩,⟨(R Z988 u91 91),(R u101 Z1995 101),Z2905,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1012,(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R Z2220 u108 108),(R Z3182 u64 64)⟩,⟨⟨(R u27 Z520 27),Z4127,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1553,Z2406,Z3467⟩,⟨Z772,Z1813,(R u114 Z2676 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z2049,(R u121 Z2937 121)⟩,⟨⟨Z379,Z4037,Z379,Z379⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2311 101),Z3237⟩,⟨⟨Z566,Z4154,Z566,Z566⟩,(R u96 Z1647 96),(R Z2456 u64 64),Z3579⟩,⟨(R u96 Z806 96),Z1847,(R u37 (R u21 Z2716 21) 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u57 Z3013 57)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R u21 Z1449 21),Z2346,(R u124 Z3301 124)⟩,⟨Z622,(R u101 (R u65 Z1703 65) 101),(R Z2511 u50 50),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2803,Z3884⟩⟩,⟨⟨⟨Z178,Z3994,Z178,Z178⟩,Z1182,(R (R Z2169 u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z496,Z4105,Z496,Z496⟩,(R Z1521 u32 32),Z2378,Z3331⟩,⟨Z694,Z1765,Z2615,Z3722⟩,⟨(R u114 Z927 114),(R u101 Z1940 101),Z2859,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),Z2019,(R u57 Z2918 57)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u121 Z1271 121),Z2225,Z3204⟩,⟨⟨(R u27 Z531 27),Z4132,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1572 27),Z2414,Z3517⟩,⟨Z777,Z1819,(R u124 Z2682 124),Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),Z2055,(R u121 Z2941 121)⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,(R u28 (R u27 Z1342 27) 28),(R u101 Z2322 101),Z3258⟩,⟨⟨(R u28 Z579 28),Z4160,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u96 (R Z1654 u92 92) 96),(R Z2460 u64 64),Z3598⟩,⟨(R u96 Z811 96),(R Z1865 u108 108),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨Z154,Z3976,Z154,Z154⟩,(R u21 Z1145 21),Z2117,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u85 Z1481 85),Z2361,(R u96 Z3306 96)⟩,⟨Z647,Z1727,(R u114 Z2583 114),Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2813,Z3896⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,(R u96 Z1213 96),Z2188,(R u121 Z3132 121)⟩,⟨⟨Z500,Z4110,Z500,Z500⟩,Z1532,Z2382,Z3345⟩,⟨Z715,Z1774,Z2620,Z3739⟩,⟨Z936,(R u37 Z1971 37),Z2882,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u21 Z1046 21),Z2025,(R u57 Z2924 57)⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u28 Z1299 28),Z2232,(R Z3209 u122 122)⟩,⟨⟨Z543,Z4137,Z543,Z543⟩,(R u96 Z1588 96),Z2425,Z3525⟩,⟨Z786,Z1825,(R u124 (R u114 Z2687 114) 124),Z3826⟩⟩,⟨⟨⟨Z113,Z3961,Z113,Z113⟩,(R u85 Z1105 85),Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1353 27),Z2333,Z3262⟩,⟨⟨(R Z612 u92 92),Z4167,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u96 (R Z1658 u92 92) 96),Z2469,Z3641⟩,⟨Z816,(R Z1870 u108 108),Z2767,Z3876⟩⟩,⟨⟨⟨Z160,Z3981,Z160,Z160⟩,(R u85 Z1159 85),Z2141,(R u124 Z3083 124)⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,(R u85 Z1493 85),Z2368,Z3317⟩,⟨(R Z665 u69 69),Z1751,(R (R u114 Z2591 114) u122 122),Z3710⟩,⟨Z900,(R u101 Z1932 101),Z2824,Z3900⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,(R u96 Z1219 96),Z2194,(R u121 Z3144 121)⟩,⟨⟨Z504,Z4115,Z504,Z504⟩,(R u96 Z1539 96),Z2388,Z3415⟩,⟨Z747,Z1788,Z2644,Z3759⟩,⟨Z968,(R u101 Z1985 101),Z2897,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z346,Z4030,Z346,Z346⟩,Z1320,Z2241,(R Z3233 u64 64)⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,(R u96 Z1636 96),Z2430,Z3570⟩,⟨Z795,Z1840,(R u124 Z2691 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3967,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u57 Z2076 57),Z2999⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 (R u27 Z1397 27) 28),Z2342,(R u124 Z3295 124)⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2484 u108 108),Z3654⟩,⟨(R u96 Z822 96),(R u101 Z1890 101),(R u114 Z2790 114),Z3880⟩⟩,⟨⟨⟨Z174,Z3990,Z174,Z174⟩,(R u85 Z1169 85),(R (R Z2164 u108 108) u122 122),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,Z1510,Z2372,Z3325⟩,⟨(R Z670 u69 69),(R u114 Z1755 114),Z2598,Z3716⟩,⟨Z923,(R u101 Z1936 101),Z2853,Z3906⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1226 96),Z2214,Z3178⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,Z1543,Z2392,Z3446⟩,⟨Z762,Z1800,Z2654,Z3763⟩,⟨Z989,(R u101 Z1996 101),Z2907,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
