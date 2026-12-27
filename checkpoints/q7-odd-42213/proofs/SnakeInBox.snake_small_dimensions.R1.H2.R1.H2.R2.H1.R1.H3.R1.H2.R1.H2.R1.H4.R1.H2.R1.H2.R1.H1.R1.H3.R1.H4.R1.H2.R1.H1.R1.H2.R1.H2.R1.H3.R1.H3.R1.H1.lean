import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2695339 : Store4 := (node (node (node (node (node (lf 155653) (lf 1384489) (lf 16040730831) (lf 679987)) (node (lf 1171471) (lf 106114751783081) (lf 6376087579) (lf 8255299647)) (node (lf 14429708423) (lf 35738221977645) (lf 12986944728738600517664) (lf 3326269)) (node (lf 53328528777241) (lf 15369609413) (lf 62129722662989) (lf 3539313))) (node (node (lf 11074117765) (lf 1044931881915941000) (lf 14027432081) (lf 1728691)) (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 68725718556749) (lf 3187075)) (node (lf 10404369013426366930962) (lf 106115557138605) (lf 1153045214430625952) (lf 3260747)) (node (lf 106113677893785) (lf 15503909063) (lf 1135037413527748780) (lf 3383707))) (node (node (lf 1122313) (lf 12684992677) (lf 51133264076869) (lf 974951)) (node (lf 46732801122309) (lf 1098981675319574692) (lf 123709890863261) (lf 3522835)) (node (lf 121506840682637) (lf 4228243487) (lf 8707908163813707907236) (lf 3539287)) (node (lf 55528894341157) (lf 181425459019852) (lf 62129856946257) (lf 1474612))) (node (node (lf 10268778629) (lf 12819243183) (lf 52232775721031) (lf 14020088513050675347548)) (node (lf 117110136283269) (lf 171528109326376) (lf 6510338127) (lf 3408169)) (node (lf 10671579279) (lf 141300197744817) (lf 62129454243941) (lf 3391845)) (node (lf 1026919682631049348) (lf 14832738501) (lf 9445818464107210014896) (lf 1026919682631049348)))) (node (node (node (lf 1204357) (lf 3288670245) (lf 16040845519) (lf 2007267)) (node (lf 87420906365063) (lf 132504104607919) (lf 9224371956933029675162) (lf 1720442135247568958)) (node (lf 1253401) (lf 68723839311917) (lf 141302345490653) (lf 3408193)) (node (lf 53328528744465) (lf 15369543813) (lf 68726792429645) (lf 3252619))) (node (node (lf 7231862348606289805445) (lf 1532079) (lf 16174948497) (lf 8389566549)) (node (lf 1269907) (lf 1482931) (lf 105180088500219139439820828) (lf 3326211)) (node (lf 837756402579759250) (lf 139101174472877) (lf 15504023779) (lf 3211601)) (node (lf 123708011454621) (lf 1035945575865442438) (lf 7584210991) (lf 3506559))) (node (node (lf 22541666164741) (lf 15906218125) (lf 102762974708232082422267924) (lf 2023655)) (node (lf 99516339626131) (lf 1098981675319459988) (lf 139103053717661) (lf 3522841)) (node (lf 6936696433977169445004) (lf 12953575599) (lf 1892455) (lf 3178845)) (node (lf 95119098552453) (lf 14631420108) (lf 13577312605488510992464) (lf 125358553464916))) (node (node (lf 11342585993) (lf 16040452263) (lf 12618104419557713788998) (lf 114852565098911132447113276)) (node (lf 7822230220957683957892) (lf 4228341811) (lf 6376087583) (lf 3244331)) (node (lf 18144022470681) (lf 141300197728417) (lf 15638257893) (lf 3359079)) (node (lf 1324083581899038726) (lf 14832738445) (lf 9445818463007429755056) (lf 1324083581899038726)))) (node (node (node (lf 4630585349) (lf 89464347790445215167578120) (lf 62128917192721) (lf 2023651)) (node (lf 927837191354310790) (lf 132503030833321) (lf 53332555816989) (lf 141304224686273)) (node (lf 10805780629) (lf 68723570745373) (lf 123709890896033) (lf 3547567)) (node (lf 88521357631633) (lf 1630279) (lf 132507057823917) (lf 3375485))) (node (node (lf 4765048839) (lf 3288702989) (lf 6107619411) (lf 7852433461)) (node (lf 29138736029715) (lf 1466515) (lf 139103322218715) (lf 3514795)) (node (lf 51129237069845) (lf 139100905971869) (lf 59930162274341) (lf 3473749)) (node (lf 123708011454609) (lf 15638077637) (lf 13503521126143398363182) (lf 98966515908636))) (node (node (lf 9731907719) (lf 4228259887) (lf 121510330671253) (lf 8389615707)) (node (lf 99516339658901) (lf 16577454247) (lf 9298154428528259072156) (lf 3359007)) (node (lf 8117414155484147122316) (lf 12819226783) (lf 108203214755541699262988326) (lf 3408225)) (node (lf 125905424130181) (lf 5436448781) (lf 13577312605488242360368) (lf 1753174))) (node (node (lf 24740957921293) (lf 1450033) (lf 1108007568553951430) (lf 139104664395965)) (node (lf 10671562887) (lf 12819325083) (lf 123710025195679) (lf 3227955)) (node (lf 18144022437905) (lf 1153027620231053472) (lf 15638257833) (lf 3506535)) (node (lf 11342766215) (lf 5436465223) (lf 1007735) (lf 11342766215)))) (node (node (node (lf 10000343173) (lf 1044931881915957412) (lf 14027448465) (lf 2056403)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 68725987057749) (lf 141304157569216)) (node (lf 1269787) (lf 139101174472891) (lf 1013431976714698912) (lf 3227975)) (node (lf 123705863954585) (lf 1468229558850871302) (lf 139104127590573) (lf 3473789))) (node (node (lf 1171591) (lf 11879686309) (lf 14295916691) (lf 16443547861)) (node (lf 46731190542357) (lf 4094074917) (lf 123709890928845) (lf 3326221)) (node (lf 85837127663781805736280084) (lf 4362592315) (lf 130307766132901) (lf 3408215)) (node (lf 8265006124671624773776) (lf 127556637982856) (lf 131957436235982) (lf 117658348077086))) (node (node (lf 84122371432581) (lf 7449468967) (lf 1098995421161226388) (lf 16980599003)) (node (lf 117110136316053) (lf 4362510377) (lf 6510338139) (lf 3178789)) (node (lf 10551960966121102983182) (lf 4362575921) (lf 9076843046387410583718) (lf 3514795)) (node (lf 125906229436549) (lf 7315628109) (lf 141303419347121) (lf 1966192))) (node (node (lf 95118293082253) (lf 35737416572945) (lf 53332287332377) (lf 9445872513900345000124)) (node (lf 1302675) (lf 35738222026781) (lf 1843297) (lf 3506485)) (node (lf 53328528793617) (lf 55531042021381) (lf 16175145129) (lf 3408241)) (node (lf 15503581351) (lf 7449731143) (lf 1007699) (lf 15503581351))))) (node (node (node (node (lf 155655) (lf 2751782949) (lf 14966972615) (lf 111830139851395718072385586)) (node (lf 17043571204103) (lf 97318524493969) (lf 104576584825608357357961242) (lf 1720442135784570974)) (node (lf 1761439) (lf 35738221977629) (lf 12986944728738600452128) (lf 3211583)) (node (lf 53328528777233) (lf 13758931077) (lf 62129722662957) (lf 3359091))) (node (node (lf 11074183301) (lf 163831125229612) (lf 123709085556881) (lf 9224480056518695862450)) (node (lf 10109185075051814354963) (lf 1466419) (lf 51132995575837) (lf 3227907)) (node (lf 102815008792731) (lf 106115557138589) (lf 1859683) (lf 3293515)) (node (lf 123705863938201) (lf 15503777927) (lf 1957999) (lf 3408255))) (node (node (lf 13745036271623) (lf 11611185293) (lf 102762974726248130400632900) (lf 974935)) (node (lf 86321931657363) (lf 1098981675319574676) (lf 139103322218653) (lf 3375385)) (node (lf 121508719763613) (lf 11732417495893935505438) (lf 9003056068993060733092) (lf 3359067)) (node (lf 55528894275589) (lf 1695949) (lf 62129856913457) (lf 116561118134336))) (node (node (lf 11342520453) (lf 16040468655) (lf 103367511432038939215151174) (lf 14020088513050675347516)) (node (lf 6641530511650192507012) (lf 1531963) (lf 6510338079) (lf 3522857)) (node (lf 12819095707) (lf 141300197744801) (lf 57731273498665) (lf 3424613)) (node (lf 1368103) (lf 15906480325) (lf 8892402629997261095088) (lf 1368103)))) (node (node (node (lf 1204359) (lf 2751766537) (lf 1712209) (lf 2007251)) (node (lf 96217938927759) (lf 132503030849681) (lf 1810525) (lf 1720439936224313406)) (node (lf 1677893641) (lf 68723839311901) (lf 123710025212065) (lf 3440961)) (node (lf 53330676293657) (lf 125908377247941) (lf 68726792429613) (lf 3449251))) (node (node (lf 1105927) (lf 12483674284) (lf 1728595) (lf 8389566517)) (node (lf 1466515) (lf 12550840499) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 981871590655615122) (lf 139101174472861) (lf 15436906723) (lf 3375445)) (node (lf 106113677861009) (lf 14027382981) (lf 7449927759) (lf 3539327))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 2023639)) (node (lf 117108525670547) (lf 1564851) (lf 139103053652125) (lf 3326235)) (node (lf 8117288054694580748428) (lf 12953575583) (lf 61029808365639) (lf 3277149)) (node (lf 125905692598437) (lf 1679437) (lf 13577312605488510992432) (lf 1736788))) (node (node (lf 11342651529) (lf 12819226767) (lf 12618104422856315822150) (lf 139105067180253)) (node (lf 7822230220957885309060) (lf 12819341499) (lf 6376054863) (lf 3309867)) (node (lf 18144022470673) (lf 869299194305052832) (lf 128108608659625) (lf 3408231)) (node (lf 11745435815) (lf 15906480269) (lf 974965) (lf 11745435815)))) (node (node (node (lf 2483134469) (lf 128104447402149) (lf 12396716465226540220432) (lf 2023635)) (node (lf 1187857) (lf 106114751766673) (lf 68725718605909) (lf 141304224555201)) (node (lf 10805780617) (lf 95507501207548606221221916) (lf 141302345474209) (lf 3178821)) (node (lf 106113677910173) (lf 56630687948871) (lf 139104396091597) (lf 3391869))) (node (node (lf 1122439) (lf 7315267629) (lf 5839151123) (lf 16980549861)) (node (lf 46730922074131) (lf 1482805) (lf 123709890977949) (lf 3547567)) (node (lf 51131384569883) (lf 139100905906333) (lf 107598678076773038304280644) (lf 3490133)) (node (lf 7084274890716363292816) (lf 127557309087940) (lf 132507192058063) (lf 116558702215196))) (node (node (lf 92919001325703) (lf 7449485359) (lf 1098999269653364932) (lf 8389615675)) (node (lf 117108525703317) (lf 2023615) (lf 9298167940976408625308) (lf 3440927)) (node (lf 8117414157133615890572) (lf 1581121) (lf 108203214782563847118569510) (lf 3440993)) (node (lf 99517413499013) (lf 6241755205) (lf 13577312604388730732592) (lf 1835104))) (node (node (lf 42333143965709) (lf 62126769446959) (lf 53332287348821) (lf 139104127525053)) (node (lf 1302681) (lf 9224227824150620029082) (lf 123710025162959) (lf 3391797)) (node (lf 35736342749209) (lf 1153027620096835744) (lf 16175145189) (lf 3211631)) (node (lf 15503532199) (lf 7449747535) (lf 974931) (lf 15503532199)))) (node (node (node (lf 11074084997) (lf 8560081976655523119240) (lf 123709085573265) (lf 2056371)) (node (lf 7674638247921714299016) (lf 132504104607913) (lf 53332555767837) (lf 141304157438144)) (node (lf 17044376608787) (lf 103916399665309) (lf 1153045214564941984) (lf 3162443)) (node (lf 106113677910161) (lf 14430101703) (lf 130307497500845) (lf 3506557))) (node (node (lf 1368199) (lf 12685025453) (lf 14698602707) (lf 16443547829)) (node (lf 29138736029701) (lf 3557072917) (lf 139103322218709) (lf 3408145)) (node (lf 85837127663781805736230924) (lf 4362592303) (lf 130307497435301) (lf 3424599)) (node (lf 1351717) (lf 127557309087880) (lf 131957436039342) (lf 1294366))) (node (node (lf 92918464454789) (lf 7449600047) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 99516339626117) (lf 4362510361) (lf 53332690001999) (lf 3227943)) (node (lf 10551960982613844549658) (lf 11806208975238779502624) (lf 9076870068535266164902) (lf 3539297)) (node (lf 810742502202318980) (lf 14027432133) (lf 132507057660081) (lf 2064508))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 1794139) (lf 9445872513899808129212)) (node (lf 14429708435) (lf 68723839311931) (lf 53332690051153) (lf 3522869)) (node (lf 53330676293663) (lf 1459212463857246212) (lf 1080992019110461608) (lf 3441009)) (node (lf 127005338427527) (lf 7449731087) (lf 1007667) (lf 127005338427527))))) (node (node (node (node (lf 141838207991812) (lf 3288670247) (lf 16040714439) (lf 2023669)) (node (lf 25840603766799) (lf 132503030849705) (lf 14967087323) (lf 1720442135784570942)) (node (lf 1761415) (lf 68723839311925) (lf 12986944728738332016672) (lf 3350935)) (node (lf 53330676293661) (lf 15369674949) (lf 68727060930637) (lf 3391859))) (node (node (lf 13221666949) (lf 1433773) (lf 16175079633) (lf 2007157)) (node (lf 1220755) (lf 3557187603) (lf 68725718556701) (lf 3252619)) (node (lf 120407194837147) (lf 139101174472885) (lf 6913040483) (lf 3342667)) (node (lf 106113677893777) (lf 127008023109831) (lf 7584211047) (lf 3441023))) (node (node (lf 22541666164743) (lf 15906218149) (lf 102762089264516544363790356) (lf 7986798679)) (node (lf 99516071190675) (lf 1098977826827436180) (lf 139103053717709) (lf 3408153)) (node (lf 121506572181645) (lf 12953575611) (lf 9003074083391570215076) (lf 3391835)) (node (lf 10773132750418941878276) (lf 1794253) (lf 62129856716849) (lf 1572928))) (node (node (lf 92919001391241) (lf 12819226791) (lf 12617996333166656897094) (lf 14020088513050675216444)) (node (lf 7822122132367603810436) (lf 4228358203) (lf 6376087639) (lf 3162411)) (node (lf 8191210140627843104910) (lf 106115557105825) (lf 62129454243881) (lf 3457381)) (node (lf 56628003282983) (lf 13758931085) (lf 9445818464107209818288) (lf 56628003282983)))) (node (node (node (lf 9798992004) (lf 7046832169) (lf 62128917192783) (lf 2007219)) (node (lf 113810124972175) (lf 106114751766697) (lf 53332555817045) (lf 14093861976347205419070)) (node (lf 5972893705) (lf 68723570810925) (lf 141302345490641) (lf 3506497)) (node (lf 53330676293649) (lf 125908377182341) (lf 139104396091621) (lf 3187075))) (node (node (lf 1006706695) (lf 1417261) (lf 5839167571) (lf 7852564565)) (node (lf 1728659) (lf 12148170899) (lf 105181121517887267174711324) (lf 3416479)) (node (lf 981886983818403986) (lf 103915996946589) (lf 1876069) (lf 3391829)) (node (lf 123705863905425) (lf 15638077639) (lf 7449927727) (lf 1179664))) (node (node (lf 9740061023700435124228) (lf 1433647) (lf 102762974726248130400518164) (lf 2056315)) (node (lf 117110136283283) (lf 1466535) (lf 9298167940976811344028) (lf 3440925)) (node (lf 8117414157133615939732) (lf 106115691307167) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 99517145063557) (lf 5436448837) (lf 111225344864161882050265136) (lf 138552693194836))) (node (node (lf 6198790635083801870468) (lf 16040583343) (lf 12618104422856248672326) (lf 141304224653533)) (node (lf 10671562899) (lf 12685107355) (lf 6376054815) (lf 3326251)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 16175145191) (lf 3424615)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 1007733) (lf 96218610196615)))) (node (node (node (lf 4630814725) (lf 97318121808009) (lf 15101206735) (lf 2023603)) (node (lf 82208726765350394861289480) (lf 132504104607917) (lf 51133398294557) (lf 141303419248833)) (node (lf 88520954912905) (lf 106115557187765) (lf 141302345375905) (lf 3227973)) (node (lf 123705863954589) (lf 56630687883271) (lf 139104396091565) (lf 3416479))) (node (node (lf 11208302727) (lf 3020201997) (lf 14430150867) (lf 16980549845)) (node (lf 46732801122323) (lf 4094074931) (lf 139103053766869) (lf 3383707)) (node (lf 51131384602653) (lf 9298010295745849426076) (lf 107598678076773038304280612) (lf 3539285)) (node (lf 8264866511433774596240) (lf 114362498449544) (lf 132507192058031) (lf 1277980))) (node (node (lf 10268778631) (lf 4228243495) (lf 990909030104334484) (lf 1007707)) (node (lf 99516071190661) (lf 2023591) (lf 1826911) (lf 3473695)) (node (lf 1302559) (lf 35738356260897) (lf 9076870068535266394310) (lf 3473761)) (node (lf 125906229502117) (lf 7315497029) (lf 132507192107241) (lf 1867876))) (node (node (lf 9887797121270329483268) (lf 35737416605713) (lf 48934106603545) (lf 9445872513900345131228)) (node (lf 1253511) (lf 1548349) (lf 123710025097375) (lf 3424565)) (node (lf 53328528793625) (lf 1613893) (lf 132506789388457) (lf 3285391)) (node (lf 127004935774343) (lf 5436465167) (lf 974899) (lf 127004935774343)))) (node (node (node (lf 13221568645) (lf 1044928033423917192) (lf 15101206733) (lf 1859795)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 68725987057741) (lf 141303352131776)) (node (lf 32437673631771) (lf 139100906021045) (lf 9445746397716005126304) (lf 3195211)) (node (lf 123708011454623) (lf 15503843527) (lf 1080994217999302828) (lf 3539325))) (node (node (lf 1630343) (lf 11879686285) (lf 981902380739747986) (lf 16443416757)) (node (lf 46732801155093) (lf 93091568025196665124454420) (lf 123709890928797) (lf 3522833)) (node (lf 88521223397525) (lf 4362592287) (lf 9003074085041039229124) (lf 3473751)) (node (lf 29140078370853) (lf 127557309071496) (lf 131407076245678) (lf 1376296))) (node (node (lf 9731907717) (lf 7449468943) (lf 1098999269653250196) (lf 138555311210682)) (node (lf 117108525670533) (lf 3557105689) (lf 6510338135) (lf 3326247)) (node (lf 10551960982613844549646) (lf 106115691421857) (lf 9076870067985174806694) (lf 3228003)) (node (lf 1026919682631073957) (lf 14832771277) (lf 141303419314353) (lf 1026919682631073957))) (node (node (lf 918828891648401540) (lf 62125695639569) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 1761427) (lf 68723570860085) (lf 12986944728738600517712) (lf 3326265)) (node (lf 18143888220177) (lf 1459221259950268420) (lf 1941613) (lf 3457393)) (node (lf 15503515783) (lf 14027448519) (lf 811091) (lf 15503515783))))) (node (node (node (node (lf 1106053) (lf 2751782921) (lf 13893165199) (lf 2056437)) (node (lf 43432789811215) (lf 106114751783057) (lf 14832853203) (lf 1720442135784439870)) (node (lf 963857191877623942) (lf 35738221912093) (lf 12986944727638820388896) (lf 3375425)) (node (lf 35736342700049) (lf 14295801989) (lf 68727060930605) (lf 3506547))) (node (node (lf 13221798021) (lf 1532077) (lf 15101206673) (lf 8389566565)) (node (lf 10403094675) (lf 1378133375302656018) (lf 68725718491165) (lf 3293443)) (node (lf 102814874558611) (lf 106115557073053) (lf 194620404039779) (lf 3178833)) (node (lf 123705863938193) (lf 127008023044231) (lf 7584211023) (lf 3473791))) (node (node (lf 13745036271621) (lf 15906349229) (lf 102762974726248130400632852) (lf 16577781975)) (node (lf 117108257235091) (lf 9002857884217955877012) (lf 121510330736797) (lf 3424537)) (node (lf 121508719730837) (lf 106115691405471) (lf 9003074085041038983332) (lf 3490139)) (node (lf 99517413531813) (lf 1794255) (lf 62129722499121) (lf 123159530176596))) (node (node (lf 10268844169) (lf 11745419407) (lf 12618104422856315822162) (lf 14020088513050138345532)) (node (lf 7822230220957885309074) (lf 4094124059) (lf 52232909938719) (lf 3195179)) (node (lf 1318945) (lf 141300197728433) (lf 62129454227497) (lf 3539301)) (node (lf 56627600613383) (lf 15906611405) (lf 9445818464106941382832) (lf 56627600613383)))) (node (node (node (lf 1089541) (lf 7046766601) (lf 62128917192781) (lf 2056439)) (node (lf 927828394321764486) (lf 97318390276241) (lf 68725987057755) (lf 141304224686305)) (node (lf 10330573015638421438472) (lf 68723570810909) (lf 141302345474257) (lf 3522881)) (node (lf 88521357631641) (lf 1026937276964839556) (lf 132507057823949) (lf 3219847))) (node (node (lf 2617319431) (lf 3288703013) (lf 6107603027) (lf 7852564533)) (node (lf 1220629) (lf 1532083) (lf 123709890978005) (lf 3449251)) (node (lf 1286173) (lf 139100905971885) (lf 59930430971973) (lf 3424597)) (node (lf 123708011454617) (lf 14027382921) (lf 7449731119) (lf 1245208))) (node (node (lf 84122371432583) (lf 3288719399) (lf 134705007206597) (lf 1024123)) (node (lf 86321931657349) (lf 1564839) (lf 9298167940976811278492) (lf 3522845)) (node (lf 8117414157133615939724) (lf 12819325087) (lf 108203214782563847118798886) (lf 3375457)) (node (lf 125906229469349) (lf 6241787981) (lf 13577312605488510795824) (lf 123159664394326))) (node (node (lf 1155085) (lf 8781505959783715618958) (lf 14967038151) (lf 141304224522429)) (node (lf 1253523) (lf 16845873339) (lf 123710025195735) (lf 3391789)) (node (lf 53328528793629) (lf 1153027620231151776) (lf 132506789404841) (lf 3457383)) (node (lf 127005338443943) (lf 1695823) (lf 958547) (lf 127005338443943)))) (node (node (node (lf 9463472261) (lf 792726454291169416) (lf 16174948559) (lf 2056419)) (node (lf 82209907429036952849055752) (lf 132503030833297) (lf 53332555767885) (lf 141304157569248)) (node (lf 87971199090824) (lf 106115557187741) (lf 1153045214564942032) (lf 3211591)) (node (lf 106113677910169) (lf 1468220762757849094) (lf 139104127590605) (lf 3441021))) (node (node (lf 13355786375) (lf 90673421238059478307602444) (lf 14698586323) (lf 16980549813)) (node (lf 29139004497941) (lf 3557187621) (lf 121510733455517) (lf 3227913)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 107598678058756990325784612) (lf 3359063)) (node (lf 8265006124671624773784) (lf 1044949476048404616) (lf 132507191861423) (lf 138548935098396))) (node (node (lf 11342520455) (lf 3154436111) (lf 1098999269653364884) (lf 1007675)) (node (lf 117108257235077) (lf 135252682358950) (lf 53332690034775) (lf 3522847)) (node (lf 34636696870927) (lf 4362592305) (lf 9076870068535266394278) (lf 3490145)) (node (lf 125905692565637) (lf 5167947789) (lf 141303419347177) (lf 1884262))) (node (node (lf 86321394720901) (lf 62126769446957) (lf 53332287348761) (lf 9445872513900345131196)) (node (lf 1761433) (lf 35738222026805) (lf 1004422578034032798) (lf 3473717)) (node (lf 35736342749201) (lf 55531042086981) (lf 15638241449) (lf 3375473)) (node (lf 11745419399) (lf 6375989319) (lf 1007715) (lf 11745419399)))) (node (node (node (lf 10000375941) (lf 1044931881915957384) (lf 16174948557) (lf 1859763)) (node (lf 7674638256168252850312) (lf 132504104607889) (lf 68725987057693) (lf 3162371)) (node (lf 50029859676187) (lf 139100906021021) (lf 1153045214564843680) (lf 3244363)) (node (lf 88521223381137) (lf 13893165191) (lf 1135039063399170220) (lf 3359103))) (node (node (lf 13356032135) (lf 15906250925) (lf 1744981) (lf 2023543)) (node (lf 46732801187861) (lf 846776247694688404) (lf 139103322218701) (lf 3391763)) (node (lf 103914654638235) (lf 4228341791) (lf 9003074085041039229092) (lf 3490135)) (node (lf 55528894308389) (lf 745551) (lf 1974385) (lf 116560312827956))) (node (node (lf 92919001325701) (lf 11879702695) (lf 1761367) (lf 2072701)) (node (lf 117110136348821) (lf 4362412057) (lf 53332690001951) (lf 3375401)) (node (lf 10805829787) (lf 106115691323553) (lf 1908841) (lf 3375461)) (node (lf 1026915284316102788) (lf 15906513101) (lf 9445818464107210014928) (lf 1026915284316102788))) (node (node (lf 918828892453707908) (lf 62126769446929) (lf 6241869851) (lf 9445872510601273245884)) (node (lf 1302663) (lf 68723570860061) (lf 106389051217826615441096736) (lf 3178813)) (node (lf 35736342732825) (lf 14295867589) (lf 68727060930661) (lf 3482023)) (node (lf 1035923583082487942) (lf 14966989007) (lf 811059) (lf 1035923583082487942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f761c984db08c5 0xc0c33e84c90f69 0x16400647df85ea 0x1834164404f809e) (w 0x74c19682bf857e 0x73415f47e181b6 0x193c34347e381b6 0x1f9e21684668fcb)) (q (w 0x1fa612082430291 0x1fae2f985f90d0d 0x18c43f6c2c30f81 0x15c41db47ef8c4a) (w 0x154030800c8fe3 0x1fd63ca87608fe7 0x17cc23247f78ef2 0x181c33d446588d6))) (q (q (w 0x11dc232446b8cfe 0xc8c161467b89be 0x1fe63d087368cff 0x1d443fdc7950f25) (w 0x1ffe28086610ffb 0x151a400c589093a 0x1a122a0c5410c12 0x29c09445478b4a)) (q (w 0x1fe436140a7827a 0x17d43008466827b 0x117430584549007 0x117630c845688ab) (w 0x32402c6350cea 0x1e7a403c0c501aa 0x202e3c888098f42 0x190c27686650d0e)))) (q (q (q (w 0x1814161480d8c9e 0x3841c38458901f 0x19843fd87789023 0x1e7c34548138b92) (w 0x18dc3ed48158d6a 0x1f143498674902f 0x8aa40cc7d30fb6 0x15321a3c347069a)) (q (w 0x2054383434d8a4a 0x1cdc3d0872a902b 0x1eec0ce87c49037 0x1e843a7481d8fa6) (w 0x1414410c79f103f 0x118c40d84489047 0x1ad43c18602904b 0x1dbc3bf873c8f07))) (q (q (w 0x1abc3d2868c904f 0x1e5439648298eda 0x14f2416c7511057 0x207c39b482f8aee) (w 0x1d5e3ac8756903f 0x1cba418c64f0d05 0x112c36688338f16 0x17e434148358276)) (q (w 0x20e61bf8452906f 0x1eca41dc7a10f21 0x8aa41ec7b101b2 0xdfc22a483f851a) (w 0x210e14d83729083 0x1dda422c4250a41 0x21263b488478f42 0x212e3e080d90f95))))) (q (q (q (q (w 0x1f2a426c58d08d5 0x1d34391484f8c6a 0x88c1e088518dd6 0x215631b87c090a7) (w 0x33442bc2ad0585 0x216e066800c90b3 0x18dc42ec3250cf1 0x11142f7844c90bf)) (q (w 0x88c35586ec888b 0x1bb621a8456889b 0x218619886370cf1 0x1efa431c65b0455) (w 0x1efe41e80d101a6 0x20f6264863508ad 0xeea432c2a90585 0x8aa433c3b907b6))) (q (q (w 0x1e5437948698472 0x21ae30586788de7 0x21b6265859308d5 0xb0a437c6490ab5) (w 0x158440948718662 0x21ce327857f0b4a 0xf2243ac7590e65 0x1e843b44877882a)) (q (w 0x1a1a43dc75f10f3 0x17ec343487d8caa 0x220643d855090ff 0x88a441c6590911) (w 0x211c3cf46eb8dd6 0x87a442c685108f 0xf22443c57103ea 0x1484201848507c2)))) (q (q (q (w 0x183433a48898a3e 0xa340e382209117 0x223e14d8370911b 0x22462ca82910bd1) (w 0x21c6154863710e1 0x3d4449c0ef0019 0x15e414d821e912b 0x6841958372912f)) (q (w 0x226e3c587969133 0x199242dc0e110b5 0x131c420489d893e 0x227e32786649083) (w 0x198a450c1830a05 0x97c1b548a39016 0x33c08b48a584ca 0x3bc44a87f3114f))) (q (q (w 0x22ae1c285429153 0x1cea456c4dd08c5 0x22c63d288af8f16 0x22ce19f83410445) (w 0x1ba445ac7890d45 0x9142cf48b7800a 0x88245cc53d0a86 0x22ee2cf823f048a)) (q (w 0x22f618e832f0455 0xf0400288b50e3d 0x1ab43c98664916b 0x23063fe8664917f) (w 0x1e2438f48c38a0e 0x231e2fb8534918b 0x22b2464c2a90589 0x165c29e48cb8c86)))))) (q (q (q (q (q (w 0xc7c199822a919b 0x233e4108686863f 0x234619e84e30a0a 0x1e42354c6ab0d51) (w 0x1d6439f46ab8ff2 0x215e06488568e7f 0x21c2469c0c910e1 0xd543f248d581b6)) (q (w 0x1e443d285010cca 0x1cec35a86af0e9e 0x10b432184630e6e 0xd5624c86290c9e) (w 0x111a35ac64f0cc1 0x235e318849b017e 0x140246cc34506dd 0x10b422348db905a))) (q (q (w 0x2306460850091bb 0x1b2246fc81f0a01 0xc9c1a346c98d66 0x23860c9837306e2) (w 0x1ec2471c4110a09 0x20cc3cb47b18172 0x19942fc844691cb 0x1ac43cb873311cf)) (q (w 0x1abe37a86f90d5e 0x1a8e35286a30009 0x22b2352c6290d5d 0x10b432184471036) (w 0x99412f836c8d5f 0x137427187b88d63 0x1cce05784448deb 0x1b8a3dcc2a90581)))) (q (q (q (w 0x7bc11546e38d66 0x1ace35986fa83df 0x198237dc8b70445 0x7543dc48ad8afa) (w 0x1ba63748222916f 0x23a633088e5088d 0x14ca475c5f90cc1 0x1c7c1e048ed8bee)) (q (w 0x23be18a822a8e3f 0xcb6196831b0455 0x1df2478c5f90cc9 0x23d63aa88f38efe) (w 0xb0a47bc5070ba6 0x90416148f98046 0x1ec605e87b091f7 0x1ab6356872d0889))) (q (q (w 0x1247ec5990a7d 0xdaa34fc6a10d3e 0x60428046a18696 0xd5626e835491ff) (w 0xbca363c78b0d8d 0x237c4654901855e 0x102c1de48cb89ba 0x24161c685429207)) (q (w 0x1412483c0270019 0x1152484c465103e 0xac4311490b871a 0x193c333490d8872) (w 0x243e26484568ccf 0x18ac187816f1181 0x244e2bf86609223 0x24562c3830d0cc5))))) (q (q (q (q (w 0xd6a48bc06b022d 0x17e4231491984fe 0x23be19088ee9237 0x247634188470b95) (w 0x1a1a48fc7a10ebd 0x1992490c4ed067a 0x8e40ef492391ca 0xb0c160837301b6)) (q (w 0x172a492c1a90646 0x24940724885910a 0x1ee401180a503aa 0xaa4477822b0586) (w 0x11a42fe854c924b 0x186c11c82c0924f 0x43a494c23f0cee 0x9c22c413d827a))) (q (q (w 0x3442d892b858a 0x248e4918446925b 0x24c6327892f894a 0xc943ed89338c52) (w 0x203a49ac0b905ea 0x181415487b90046 0xc8c49a87b4926f 0x10b423a8937126b)) (q (w 0x184c006892d0f96 0xb5c07c80ff0c0a 0x119a49cc2a90696 0x1cb43ca84ed0e72) (w 0x18a425280b9088e 0xc9419187db0f6a 0x1a0a49dc475085a 0x1f64327893d8b4a)))) (q (q (q (w 0x1a4c34a87a50fb6 0x6a439d836f0f16 0x29427680e508ce 0xaa416b880f126e) (w 0x129422349378c8a 0x205c3498924927f 0x1e2c3d287e50fb6 0xd2427684670e76)) (q (w 0x24ec49b8337068a 0x80421f842d08ea 0x24e43dd86450212 0x109c04d49378f8a) (w 0x10402580810f5a 0x1b0c369810f02ba 0x1cdc39d87a10f16 0x250621285e48103))) (q (q (w 0x1eb44a1c4270769 0x14dc020804b06ea 0x1e84361875f021e 0x119c2f787eb0f3e) (w 0x149427686450102 0x1a544a049458ac6 0x25062d185a50fb2 0x251e08e811f10a5)) (q (w 0x14d40ad81e507aa 0x1d7c36b82110a6e 0x1eac3d087110dbe 0x193c313868d0f3e) (w 0x102428b84bb0fb6 0x158c29285bd07de 0x247c3cf41e58fae 0x189c346891f8a6e))))))) (q (q (q (q (q (q (w 0x114423587db0c9e 0x17942bd83b306ea 0x158c292820103ca 0x172a0f2c7d70faa) (w 0x1e7c2bf87a10eee 0x1a5434587db0fb2 0x211c2e849498d26 0x11ac3ed87e5108f)) (q (w 0x102c21285110fb2 0x25044a4837303ca 0x1f542b18945021a 0x8e40ea824309da) (w 0xd24115822d048a 0x1f5c3228337068a 0x5a405787b90376 0xaa416180df0f6a))) (q (q (w 0x79616e87c10c7a 0x114c1c2857b0775 0xdac34a85130a2a 0x21da288c20106da) (w 0x114c1da84b9095e 0x8e40ef8513870a 0xb5c01986130a22 0xb0c42d80e103ca)) (q (w 0x1eec15482010f72 0xb743e0863d1272 0xcc42d84588a23 0x145631e8513070a) (w 0xed41dc84250af5 0x211e423868290ef 0x102c21287d90b4a 0x214445949458c9e)))) (q (q (q (w 0x1cc03888518782 0x4dc0ab80949167 0x1e2c35d86cd1166 0x14dc3b087630f2a) (w 0x153c34683930406 0x19143b4879f0a9a 0x2562b1852509da 0x1db43c587a50d05)) (q (w 0x1d7c29b82030a9e 0x12c23d80950f42 0x26c2db87ad0792 0x1a5414485e51282) (w 0x168403f83bb0af6 0xe443b837506fe 0x2bc42d80e10066 0x5a416e87c10402))) (q (q (w 0x189c292864f0f6a 0x13b43ea8563128a 0x12e3eb86450fb6 0x25622c838703bd) (w 0x184c28a804b058a 0x23bc190834905ae 0x144417a83250646 0x1eec49b87cb0c7a)) (q (w 0x1f5c3e282011272 0x12e16e87c10552 0x18ec00c802510ed 0x8ac0e987b9057e) (w 0xd141a4800d11de 0x192c16b810501fa 0x1f04154804b0fa2 0x12e16e82010f8a))))) (q (q (q (q (w 0x4de14a85d50495 0x16ec0abc4150769 0x942ac855d026e 0xafc304801f0032) (w 0x3f400681d30f72 0xd2411588ef020a 0xaa432482d7068a 0x14463c587a4826f)) (q (w 0x11d43f388b10d19 0x157432787cb0b46 0x190c30488170c7a 0xed422885168bab) (w 0x16ec49284150812 0x168c2af856d1292 0x105421285ba8d77 0x1aee3ea86bb0776))) (q (q (w 0x20623a80810fcd 0x2064313891f0fc9 0x5c404087cb08a2 0x26c1da87ad06ea) (w 0x2bc276864309f2 0x1f2c25784528d9b 0x1eb41e481710102 0x109c20a841d0762)) (q (w 0x185c30e85230d9a 0x1aec2ad855d0abe 0x29408380330072 0x6ec3218109015e) (w 0x1ee41218239048a 0xd2c3dd84ed0baa 0xcdc10081370fa2 0xd141a4822b11de)))) (q (q (q (w 0x1f14154864905ae 0x1ee416181d50faa 0x4dc3e884ed0baa 0xd243dd88ef0456) (w 0xb5c19b834b068a 0x1f143e082a90c92 0x240038106826f 0x148e30682d68763)) (q (w 0x198c2adc89b0ec5 0xb7409b804a8bab 0x4de47c87b88097 0x764013801b10ed) (w 0x7dc0fc80fd001a 0x80416282c311de 0x13bc23846bb8552 0x10741e486cd8876))) (q (q (w 0x226e1da8761882a 0x192c47cc019004a 0x3235dc7c10d76 0x3248fc0fd0076) (w 0x1aec48f492581fa 0x9c00d889a8d77 0x16ac4a34949857e 0x153c09d8139046a)) (q (w 0x1b843b586cf0422 0x1e4c3ce87950e22 0x1a542f2857d0cd2 0xecc43b857b0082) (w 0x19044a283cb0706 0x13bc27983c90c9e 0x1eec0b4847109aa 0x1f5c08185250ac6)))))) (q (q (q (q (q (w 0x97c0fc80b9094a 0x23bc3da824d04d2 0x78c10082f50646 0x205c312860b0c96) (w 0x18f43e5863b0faa 0x1aee3e086bb123e 0x247c35d88f91291 0x1f143e087d10c96)) (q (w 0x1f9235dc04b05ba 0x23e639d878b0f4a 0x1f2c23a89458fce 0x252632188170c7a) (w 0xb0c0f281fd10b5 0xd2c3dd84ed1292 0x99447782a9066e 0x1f6a0f2c2dd0f82))) (q (q (w 0xdcc3d286930fca 0x20439d81670f16 0x7943e584750fce 0xb0c1218239015e) (w 0x190c27689490f72 0xd1447787bb0456 0xaa419b82650696 0x23a2040c2dd0f82)) (q (w 0x193c0f2c0b9094a 0x6a43ec87b50afe 0x1f541b6836b0d2a 0x205c31d81df0472) (w 0x29416182bf0fde 0x99608483b1020e 0xbcc09181e50f69 0x74c3ea822b0afe)))) (q (q (q (w 0xb0c15f86070c76 0x15fc47441e58c52 0x1ed431d84a50faa 0x2bc01180db0f72) (w 0x1f64314864f03ca 0x3434986950fb6 0x67407c836f114a 0x79601d82a904ca)) (q (w 0x99631480b91261 0x10b423a893503c9 0x144a0f2c7c508be 0x41c03681df0872) (w 0x8040ce81b10762 0x9043e2845f0212 0x1fbe21c800c8a27 0x24d622a8457004e))) (q (q (w 0x10e428a494b8a12 0x904100800d03be 0xaa442d82c3058a 0x10dc096494d8c7a) (w 0x241d8892d02ca 0x144c1b8894b129a 0x23bc18a825f04ce 0x216c16282c30646)) (q (w 0xec0f287cb0c7a 0x1f1422f81090402 0x206c22345138552 0x18a4252881b8fce) (w 0x20743ed87b509da 0x229405786930352 0x1f1427c82c30d62 0x1f9a452c475085a))))) (q (q (q (q (w 0x204289492d89da 0x12c16e87c50f82 0xc9c115404b8d76 0x1b240874081862e) (w 0xc9e41d8768862f 0x14942bf854f0cc6 0x77c16046bb8c4e 0xdca41dc2270556)) (q (w 0x100c27b494b8352 0x216c161494d890a 0x294011800c929f 0x254615482c30f72) (w 0x25224a9c4050b75 0x240c409494989da 0x16fc2bf85a50af6 0x80c29a49038c9e))) (q (q (w 0x1e2c3b587630aa2 0x14943c987970f2a 0x16b442942038ac6 0x80c33045ad8b56) (w 0x1f6414a824b0afa 0x9425285631206 0xafc3da801f0032 0x3432081d30fc2)) (q (w 0x1f441d080fd0fae 0x193c3ea87cb1292 0x189440b863b0c7a 0x1eec11588ef12a2) (w 0xcdc1a583450692 0xf41c8820105ae 0x11a43e849038552 0x1164086842b086a)))) (q (q (q (w 0x6ec0ef80270422 0x80431e885b058a 0x19842bf87d89293 0x227c17a86b10d2a) (w 0xdaa4aac6270c9e 0x12943da81a90646 0x1cf44a487cb12aa 0x1e843bf87910dbe)) (q (w 0x97c2a887690ede 0x14942b182250692 0x8043eb81ff0c82 0x1b7e29681e30552) (w 0x1eec27688f908d1 0x10b423a83370696 0x253a234c64303ca 0x1f4423487cb0c7a))) (q (q (w 0xe440fc83a111de 0x1fba234c2a9007a 0xe14162845903b2 0x15423f7c63b10b6) (w 0x43c223820f0bfa 0xef421287d8841f 0x112a47cc55f0aca 0x17f42d6894987ae)) (q (w 0x8442a88553046a 0x47c107810d11f2 0x4ec09c8019023a 0x1b843b586cf0e5e) (w 0x1e2c0b482c50d8a 0xe240ec87950e22 0x1e4c3ce87970f76 0x1f4444f8103123e)))))))) (q (q (q (q (q (q (q (w 0x18a40f284a50172 0xc8c3da87ef0f96 0x1f5431d895105ea 0x7fc36f86410692) (w 0xe4410084690fae 0x240c0f182a9007a 0xc944a8410d8096 0xf408687db102e)) (q (w 0x24cc3da410d8096 0xbd419283230fb6 0x11d401f81ff114a 0xaa41008937085a) (w 0x2bc42d87cb0fae 0xb143f78094841f 0x83c19087cb012b 0xb5401e8951126e))) (q (q (w 0x192432587d70fa2 0x43430286130c7e 0x1f0402582010552 0x14a42ab404b85ba) (w 0x172c3c5877a821b 0x12c3e2420f8eda 0x83e107854e8097 0x11a632785a50d75)) (q (w 0x35408b801b0589 0x1b7e2d2854c8d77 0xdc41b983490101 0x8ac04088d88dc3) (w 0x1dee37082950512 0x14823f7c5f70a99 0x19a2452c4bf083a 0x1e2c3b1466991ca)))) (q (q (q (w 0x239608f813891b3 0x211a288c5110ed9 0x1dfc3b748478c9e 0x13bc259851a8edf) (w 0xed423783a891f3 0x3a41e18383000e 0x1214052814709a2 0x19c28f8521022e)) (q (w 0x1844534147884e 0x240e042894688df 0x46c04180850df5 0x5ac0ad815d023a) (w 0x1bee2bf8662810b 0x45c48fc0ef0fe5 0x1d963bf8764926f 0xb0a4a7c25f06e1))) (q (q (w 0xa5411549578c36 0xdbc1b983450692 0x1b84144808092b3 0x25760fc82d692b7) (w 0x8aa4afc38503bd 0x48c1794961868a 0x25961ba83b492c7 0x259e00c801b057d)) (q (w 0x2252025c04b0f5d 0x163433b49698d76 0x21a6130886892d7 0xdcc16182c90556) (w 0x25b606c84588593 0x13424b7c01d0a85 0x14841da848507c2 0xb02268c4250a3e))))) (q (q (q (q (w 0x24b24b8c6090c3e 0x1cb639687950e72 0x24b6304861f0589 0x124b9c26306e1) (w 0x1c44a346a98d52 0x25d60b581390276 0x1cb6216872d127d 0xb5a4bbc28911dd)) (q (w 0x22524a7c349129e 0x6bc49b897981aa 0xc841a4822a926f 0x25ee1b98371062a) (w 0x3bc403804f022d 0x20343dd497d81ea 0x2606213809e92ff 0x24824c1c089013d))) (q (q (w 0x3dc3e849858c86 0x1e843cf8985130f 0x193c19e835b0e0e 0x59c3cfc7bb0f8a) (w 0x68c3da830b0332 0x20324c4c9370f8a 0x1294332498b867a 0x263e08f88b4931b)) (q (w 0x264631d81d90589 0x13c3d681770f3d 0x3bc3dd8807022e 0xbd43e280f301ea) (w 0x201c4b38116809f 0x262402780f5112a 0x46c4c7404f926e 0x5740ad83770106)))) (q (q (q (w 0x1e2c3af86d30a6e 0x1cec29283ef0f42 0x11b43eb83a90e6e 0xed41de83910ada) (w 0x18b43e8842d084a 0x20c2af83bc8107 0x12ec49a4083884a 0x160c03882368f3f)) (q (w 0x1e5436886ef010a 0xd6c38387090f42 0x190c27680830fb2 0xb5a041c7d1067a) (w 0x20c3e5423784d2 0x6ec013879f0faa 0x2254162800f1322 0x44408980f501ee))) (q (q (w 0x6643dd81670552 0x6b43d681a30f6a 0x169440a835a8107 0x1f1417a80828ddf) (w 0x13c40b87db126e 0x20c08882c28107 0x25a402788170552 0x13e154804f102e)) (q (w 0x9e43d681ad12f9 0x13e49b87c5009e 0x2572041c5250a9d 0x23ec16242798c92) (w 0x1ea439f846c8f3f 0x13b419e86ee902b 0x1294314898a91f7 0x1c4438749358616)))))) (q (q (q (q (q (w 0x25a63d5835b0e1f 0x119a4bec33705ad 0x13b449089899162 0x1eec4c7c6430c9e) (w 0x914235499381e6 0x39411584bb132b 0xd141a48023014a 0xdb416182c10352)) (q (w 0x1a4c31b832512f6 0x6740b249978552 0x100c056812d020e 0x18f442d8095078e) (w 0x79428987cb0752 0x80401d81f904ce 0x2561a4845f0552 0x4b6162895f08b1))) (q (q (w 0x189c292887b0a6d 0x168c3ea83750106 0xcc137851510ee 0x4b442d8039007a) (w 0xec43eb893b0f96 0x181430986490f76 0xd2404a82d71272 0xc9415487db11de)) (q (w 0x1ebc19083150646 0x256321845f0402 0xe442f2857d0405 0x1a544aa8877084a) (w 0x9c3ea84690fb2 0x80416289910036 0x1f5c320826905ea 0xc8c3da84a50c52)))) (q (q (q (w 0x251a096c3250fb6 0x16ac2fe82311292 0x154c2a8813b0272 0x1e2c3b586cf0e5e) (w 0x1e5c1c887950e22 0x227c44d87930f3a 0x6425286290c82 0x9c405c812d004a)) (q (w 0x1f6c17a8205041a 0x1ed40b4824d064a 0xb5c0fc87d70646 0x4b61a482a90c96) (w 0x1f2c07084351255 0x14d2096c2a9025a 0x17943c5857d0ec6 0x1a5444f84250f2e))) (q (q (w 0x11a429284a50fb2 0x18ec31e87d50f96 0x1f5c320812d0c4a 0x1eec00681f904d2) (w 0x41408180fd05ae 0x23bc3e883490c96 0x8243ed87b5012a 0xc9417a82a9041a)) (q (w 0x8143e287af0646 0x256027804b04e2 0x4b615481e505ad 0xd2c3dd84ed1289) (w 0x1ebc23a812d066e 0x20a4041412d8c86 0x15b41dd41e59282 0x6c44c04203884a))))) (q (q (q (q (w 0x80c3ec827d0f5a 0x1f5413881e50fae 0x13b4115824503aa 0x1eec19b83450692) (w 0xe401e803305ae 0xb044a8803b01fe 0x190c09687cb0c7a 0x1f6c32782a90402)) (q (w 0x1f62096c271132e 0x6c434a87ad04fa 0x796138836b06da 0x190429288810a69) (w 0x226c1c883a10fae 0x9400f824b0afa 0x259c3ea81d3057e 0x254400686250c76))) (q (q (w 0x4b43e8810501fa 0xd141a4822b04e2 0x2540f282d303ca 0x12c102820d0412) (w 0x24ca025c7c5009e 0x25605c8475085a 0x4b60ce834706e1 0x12c16f804f0f5d)) (q (w 0x13e3c5876c8097 0x74e19483190455 0x79606b8061022d 0x21dc1e483fd0779) (w 0x20642a284b10af6 0x212101c7db09f2 0x82c0de80971166 0x1af423682bd0726)))) (q (q (q (w 0x1c4439e86d50dee 0x1df43c0847b0efe 0x102c1ff85cd09ee 0x15f4339851b0a42) (w 0x8043eb85a50406 0x190c216863108be 0x22940b580bf09da 0x1f1419587b50fb2)) (q (w 0x1f043dd82f505b2 0x13da0dec7db0096 0xe74290851f0962 0x6f42ae8557075a) (w 0x6bc08b8023004a 0x1f143ed800f08be 0x18402587c105b2 0xa2413182870f5a))) (q (q (w 0x183430f82cd04e2 0x253c1b882a30c36 0x6bc3ed81d30692 0x1f0444a82d90f8a) (w 0x24fa102c0f30096 0xcd2104c631017e 0x1342105c2250452 0x1fcc290851f129a)) (q (w 0x117c0d7895b084a 0x197c079843f01de 0xa841c88942841b 0x1ce411d802508da) (w 0x1fcc3ca8371022e 0x19944068793066e 0x22a43da820b094a 0x225407781af041a))))))) (q (q (q (q (q (q (w 0x190c21687c10c62 0xbd407987bb09da 0x804102864f0cbe 0x12c3e082d90f8a) (w 0x155c2b287d6840b 0xb3414482630fb2 0xd244a783710c3e 0xf7c2cf42318abe)) (q (w 0x15041de824704cf 0x45c3ea8023004a 0x8343ec87f30ace 0x157c11881d30fb6) (w 0xb643e281af040a 0x2254077804b0f82 0xe443f98156840b 0x1cec225846d06ea))) (q (q (w 0x1b4c3d0878b0e56 0xf2405f80850da2 0x130c25f84b10f6a 0x10b4318846b0916) (w 0x8c645487b482af 0x1eac38886d7010a 0x1eb40ab87db0fca 0x8ac1168293047e)) (q (w 0xdbc19b83450692 0x190c276820506e6 0x1f0416c87c5035e 0x3cc3dd80ef0096) (w 0x2142042c895001e 0x128424985870b4e 0x227c33187e50d06 0x1e843c587910f4a)))) (q (q (q (w 0x1a543ec87370e76 0x55e34987db0c9e 0x161c2c285a7128d 0x5ac2e985d10272) (w 0x1eb43bc86cf04fa 0x109c2af87950e22 0x1e4c3ce83410816 0x227c40683b50772)) (q (w 0x45c05f84a5004a 0xe4445487f30f6a 0x3bc0d7815708da 0x1f6c2168631112a) (w 0x190c34a87d90d26 0x55e07987bb09da 0x1f6c0ab830f0461 0x6bc04281578d26))) (q (q (w 0x12c3e082d90f8a 0x2140f287ca810b 0xb643e281af112a 0x25fa042c04b0f82) (w 0x206a0f2c3370696 0x81c04b4205885a 0x1a342a783931166 0x1e9c35e876908da)) (q (w 0x1dfc38887a10e7a 0x1df43c0877708f6 0x102c1ff85cd0792 0x15f4339851b0a42) (w 0x6f410185fb0bfe 0x229408b8023004a 0x1f140d782010fe6 0x3c02587c105b2))))) (q (q (q (q (w 0x15943ed842d09da 0x5ac3eb87d90b4a 0xa2414387ad0f76 0xb643e287db03a6) (w 0x6f6138804b0f82 0x83410581470541 0x8043da81bd0cbe 0x18fc308860f0c0a)) (q (w 0x225407780f30c92 0x6bc1b783710476 0x21416982d90f8a 0x22a402587c1087e) (w 0x1f0416c87c5035e 0x7422c41478096 0x184c30280d7022e 0x1f2c0ab8146803b))) (q (q (w 0x1f140d78895003a 0x21402587c105b2 0x25a4490401d930e 0x216321833d0c9e) (w 0x1b5a0a3c0bf1265 0x228c3f241578e22 0x80e16e87ae837b 0x12c00e820b8f82)) (q (w 0x12e3278920803b 0xdf41e088c50e29 0x25ec4bb8958841b 0xc8414a83728463) (w 0xb4e30b854484d3 0xb2619282c906dd 0x77a19ac4ed0fc9 0x19fa1d6c0210486)))) (q (q (q (w 0x1854407444b81a2 0x144e02b888689a3 0x23f228ac6391155 0x18e448245518c66) (w 0x161e31e896c8aa7 0x148a2e6c6450fb9 0x18a449f45238c0a 0x12e321804a8c23)) (q (w 0xcd2312c32f1251 0x11cc35743358c86 0xd5623983548c7f 0x2002234c56108d1) (w 0x18d43ef467f8c4e 0x1b5624f89108d5f 0x23ea36bc62911d1 0x190437746f78c8a))) (q (q (w 0x1635380048ddf 0x28a353c6bf0145 0x1b9411140a38d82 0x88e37382228d7f) (w 0xf02153c6f1054d 0x1c741e046c18e36 0x1b9e39083c08dcb 0xf02378c7230781)) (q (w 0x1d0c24143c18e4a 0x1c763a284828e37 0x149a241c7470905 0x1e1430145278eba) (w 0x180e3c386028e43 0x1c6a368c7a10da1 0x1e54353471b8f42 0x1c763ca871c8d4f)))))) (q (q (q (q (q (w 0x120a390c7950e41 0x1c4436744838eb2 0x1af638886bc8d9f 0x1afa051c7110145) (w 0x1e3436046bf8f1a 0x88e3c782228d83 0x1ada372c78f0dc9 0x1e2436d46b78f12)) (q (w 0x1c463c487148db7 0xa9a38ac7890e31 0x1e2429342a78f12 0x1b9e3ba86e68a4f) (w 0x1bc2002c74d0009 0x1c1436546f18e9a 0x1b7638286dc8d97 0x1ae2380c7050e01))) (q (q (w 0x1c1437e46b98e0a 0x189631b86248dfb 0x2342234c64108d1 0xe1c006470582f6) (w 0x12ec22b84550872 0xe141de47198c6a 0x77a391c4250ae6 0x1c96162879f0036)) (q (w 0x15cc21283890779 0x1bee31386fa8e5f 0x1cde0f986490ab1 0x1cee2ce82470cf1) (w 0x115c22a83e30c32 0xf8e25d88050c6a 0x144c10e823903c1 0xb123a1c1f50ae2)))) (q (q (q (w 0xeea3a2c1cf055a 0x214a3a3c4250af2 0x14d429b823307aa 0x1d3607a800c8467) (w 0xaa43acc1cd0589 0x19d23b1c6370ebb 0x240c0ae473b8e76 0x1da60ae808702b6)) (q (w 0xdbc143829312c1 0xd241b8476d86e6 0x1db40e982870eeb 0x1dfe23c87ca8efb) (w 0x20ec15580230581 0x1894130822b0f0b 0x1e1e164837306de 0x54a3c4c71306f5))) (q (q (w 0x218a3c5c2bf075a 0x1e362358679047e 0x1e1e19286370f0d 0xb0c011824503bd) (w 0x11ac33c861b0582 0xaac3c282c28f1f 0xa4c143822a8f0b 0x1e5619b836a8f27)) (q (w 0xf023d0c4d910f9 0x17223eec40d081e 0x1e4c3d647df8b02 0x203e41085009003) (w 0x206624684d90f42 0x1f5240dc1030f75 0x123422148298ace 0x214626c85009077))))) (q (q (q (q (w 0x20ac40487eb088d 0x218e28087510e9e 0x19e243bc5a30ba1 0x1244428487b8cb6) (w 0x22062d2808290a3 0x20e2443c39f0769 0x38422b4839898a 0x1694320854c9137)) (q (w 0xe441d087d70a4a 0x1dc02e80a09147 0x22ce02889829157 0x28236fc5250dbd) (w 0xcfc34348c58832 0x23a640486c291a3 0x1bea47dc57f0a65 0x1bfc18948fd8c9e))) (q (q (w 0x240e34b83728dff 0x32482c3870779 0x2042459c8ab1166 0x15fc35a48118c7a) (w 0x40400646b58c4e 0x41449240fb81f6 0x104c36087268203 0xba415386e88e4f)) (q (w 0x94c1278082854f 0x18dc19288648107 0xba62928532849f 0x244631b83250f71) (w 0x1f32490c3d90a65 0xe842aa49298c7a 0x24ae47686628aab 0x24a249cc4e30a01)))) (q (q (q (w 0x7e42ab49298c6e 0xd241b6493b8b6a 0x1a2432085b0927f 0x64445945b18d0e) (w 0x22ce17a889e8323 0x1dcc19c86570b61 0x1a222d8c6e510a6 0x2024344c68b0be2)) (q (w 0x1dce28886888d17 0x18f419180df10c9 0x19842ad85329283 0xf363138589079a) (w 0x107e20b841f0791 0x19da2adc86d0791 0x203c3f245898cb6 0x22f42ca8676901f))) (q (q (w 0x193c460486d8456 0x1c7a4a2c4e31287 0x218a26cc4e109b2 0x20ea4a4c49b0172) (w 0x1a2c3a7483b885e 0x25362bf85d28d17 0x8aa4aac4990a01 0xdca4adc2950512)) (q (w 0xe6c1e44969834a 0x25de47a850292db 0x10d4408497b8ba6 0x26061c183bc92ff) (w 0x219e433838f0771 0x111a4c1c0cd08b1 0x265e280882d905a 0x208628088210d05))))))))) (q (q (q (q (q (q (q (q (w 0x140a4ccc5a50c82 0x266e1da848b0816 0xb0a4aec35112b9 0x16ea4cec0df065a) (w 0x2e4308499f8802 0xe5e01883969343 0xfc61f983f10a99 0x27604f80170139)) (q (w 0x23024d1c1eb05ad 0x13324d2c47709be 0x21c2266c4d3078a 0xe1422c44d381a2) (w 0x60424f87fe934f 0x26ae20a851e9353 0x193c40949ad89ea 0x193c48e49af8b4a))) (q (q (w 0x1fa48ec6410b4a 0x8f400f83e9028a 0xea24d8c099013e 0x193c44249b38806) (w 0x35408b48858afe 0x18dc16449b580c2 0x26de2c686748593 0xc640e9895b0ee9)) (q (w 0xd2c1b7495992b2 0x26ee00d85529373 0x26f63fc864308cd 0x119a4dfc7fd0a05) (w 0x207c23349c18bf2 0x1fe423349c38a02 0x271e1c38454938b 0x1b56271864f0da9)))) (q (q (q (w 0x1f9432788bf0f45 0x4ea4e4c49f061e 0x17e446043d787ae 0x20ac3188209061e) (w 0x272e24c85010ea2 0x45a4acc69112b1 0x1ae43ee405980b2 0x27362d286888d73)) (q (w 0x270a4e7c33d09c6 0x2bc43249d1885a 0x275624589c293a7 0x270a4ebc033022d) (w 0x257a4ecc8c10bf2 0x24b42a1495f870e 0x1a7c389837c925b 0x1a7e3cf81de86fb))) (q (q (w 0xfe42d4865710a5 0x202423186890d0e 0x18f416147138ff2 0x22c205809e93b7) (w 0x5ec26f850493bb 0x278632187e493bf 0x8da4aac47912a9 0x17e44d2423784da)) (q (w 0xcd22f7c9c30bde 0x19143f349a5866e 0x1d3c2fc89c493c7 0x271632185050e0a) (w 0x27962be840b0bc9 0x14020ffc03b03fd 0x209c2a648cf919e 0x190449e482788ca))))) (q (q (q (q (w 0x149431388fa927b 0x279e21a845291f7 0x114a4f4c6430409 0x21e449349eb870a) (w 0x12ec23549278ff2 0x27be21285e893db 0x56a4f8c03d08e1 0x22c449e49f38266)) (q (w 0x6c43be49f588ce 0x27de06d89908efb 0x27e629285610a69 0x135c4fdc4311385) (w 0xbc4434448f891e 0x115a178c37306de 0x229a4fec453004a 0x13b440a48a780be))) (q (q (w 0x126c0c28500902b 0x238a4ffc47309ba 0x5bc4e14a0182f2 0x109428b4a0389be) (w 0x271e06e89c6940b 0x281e0d181990255 0x282627984150a31 0x1d122aac6470aa9)) (q (w 0x9140ed47458c76 0x283619586789417 0x19da178c2f1057d 0xcdc1b84a0f8652) (w 0x14cc3fb85c89423 0x188433782c28a67 0x161e06c858708aa 0x20e2337c639134d)))) (q (q (q (w 0x238a3fbc4350c6a 0x34c48748398312 0x105c1de490f8c6a 0x21ae30c886a934f) (w 0x26da509c1750a01 0x107428c49b78c66 0x285e1c28454942b 0x10e422b4a1981b2)) (q (w 0x16262c685889437 0x19ba50ec2490b3d 0x13bc4414a1f8872 0x2176349885c9107) (w 0xeea4b5c63312d5 0x186433a4a2180d6 0x28960cc84f69447 0x154236fc5610dbd))) (q (q (w 0x208c3444a278472 0x17a420085e09453 0x15cc1c283b29457 0xeea516c39b082e) (w 0x3440a64a2f873a 0xe144f34a318342 0x28ce30e853c93cf 0x18742a18a0b0a79)) (q (w 0x10941de4a0b8c16 0x28de0f9821c946b 0x254a51cc0c7143d 0x114a51dc737046e) (w 0xb1251ec4bb0c6a 0xb1251fc0d90c7a 0x2252520c2a90c76 0x90c0ed4a438712)))))) (q (q (q (q (q (w 0x291e0e78a40948b 0xed2093c12705e5 0x98c2dd4a4980ba 0x73c15582c08b77) (w 0x20fe140883e9497 0xea2526c64905ad 0xecc1de8405006e 0x94228838e949f)) (q (w 0x235c0b788da88a3 0x193c3ff4a518936 0x76a529c6290932 0x193c4104a55804e) (w 0x1aa252cc49914af 0x220a060c0b50182 0xf22441c4b10876 0x297620a8a5b883a))) (q (q (w 0x5e0108017042d 0x297e0118019042d 0x22724f3c63913cd 0x151244ec64f061e) (w 0x1cfc3f3459b8b36 0x127c18588c094c3 0x299606a899094c7 0x1d6631e80e10eb1)) (q (w 0x882533c0d50ec5 0x6410e4a6980d6 0x7e40864a6b839a 0x20de41b8466821b) (w 0x19da536c6210589 0x1542537c4bf0b3a 0x65c1b74a7183aa 0x29d621a866e94e7)))) (q (q (q (w 0x24f23b9c7730a9d 0x13743414a7789aa 0x126446e4a798c9e 0x18ec18a8a4a91bb) (w 0x29ee0e48220862b 0x87a53ec2af05ad 0x9242ce4a7f8532 0x137427e4a8187d6)) (q (w 0x2a1626186789507 0x12b2543c3ff0a41 0x19240864a89879e 0x17a420085bc821b) (w 0x144449e44018bc2 0xfae1f58a1c9517 0x2572228c3e108a1 0x18e44f5495d8c92))) (q (q (w 0x1626319858893d7 0x226a42ec63710b9 0xc8c518489b8c7a 0x28c631d8a4a943b) (w 0x1d0a44ec62b1139 0xf3c1e64743800e 0x267631e899c879b 0x161a3c7c6370f1d)) (q (w 0x1a4c3be45878c7a 0x249e32289268efb 0x24aa436c63710d9 0x190c41b492b8c4e) (w 0x25260c08948906f 0x3aa4e2c4dd1389 0x1b7a073c0e70012 0x190c53c40eb8c82))))) (q (q (q (q (w 0x1d0e02b87428dbf 0x25224e4c62b1391 0x94433494988f2 0x1a43d648678772) (w 0x15c0064a4b8f7a 0x53a546c7bd14f3 0x24421f0c3e107ca 0x19043b943e5838e)) (q (w 0x6fc31785368ee7 0x255c4304a8f8a4a 0x18d426480df0662 0x2a06540815292af) (w 0xa5c2f44a9188d6 0x109c2904a938b2a 0x1476212851c952b 0x267a54bc6450fad))) (q (q (w 0xcbc2354a9984c6 0xbc0f44a9b8b2a 0x2a762188466805f 0x28fa02cc0d500b1) (w 0x1a7e06c863d0d3e 0x45a3acc2a90eb1 0x13743e84a9f835e 0x231e46386fa9543)) (q (w 0x146a3acc7591129 0x207c3f34a87950e 0x12642398aa389fa 0x208e411893c954b) (w 0x14d41ea858310a5 0xe843664aa78a6e 0xe1c52446478c8e 0x195427286829493)))) (q (q (q (w 0x139e27384669553 0x108e211841b0791 0x2aae304861d08b5 0x2ab628283cf0a01) (w 0x21fa557c40b0bd1 0x9d420945f58bea 0xfcc37288530e52 0x94c2828aad0b8a)) (q (w 0x165401381e084eb 0x178c11083bd0b1a 0x11cc4c344138af2 0x27f4063800c8e53) (w 0x7c425a843708ae 0x15e4209821f083e 0x104e3ec863500d6 0x14c43fc1f1043d))) (q (q (w 0x87c2b5873a9563 0x1940f9848b0796 0x1eb43eb850310a6 0x273c2e285a70d3a) (w 0x104c2df827704fe 0x1f6c39487cb0c6a 0x5ec27c83530f5e 0x19343d087e50b46)) (q (w 0x94c13886870cae 0xf2e271833d0d12 0x1d5c384835b04ea 0x1a240bd86f90de6) (w 0x138c34386570f42 0x15c43eb4275867a 0x15e43ec45c58dde 0x85a2e2c5c50ddf))))))) (q (q (q (q (q (q (w 0x1eb43eb806503e6 0x9c4377827f139e 0x9d415e81bb0b8a 0x1ebc15982d90f7a) (w 0x17d434385ed05b6 0x171619e817b09c6 0x1bbe3d7827114d1 0x30e06180cf0019)) (q (w 0xe443e583870771 0x2254233846d08e6 0x1ebc271806b130e 0x1bbc1ad87070ff2) (w 0x9d415e81bb0b8a 0xacc16d82d90f7a 0x17b42fa87eb02f6 0x9d619e84e30d0e))) (q (q (w 0x2a242e2c6e70e95 0xaee15d82748ddf 0x56a098c13102b5 0x4c454480b50242) (w 0xf0436086cb0e92 0x14042828aad07e6 0x1d5c38386d1016b 0x266c22a41218e1a)) (q (w 0x11b43e58391070e 0x3dc44a87d108e6 0x1c343ab806b0242 0x15ac10f4121815e) (w 0x1f5c3ea806503e6 0x273c2d38aa70f5a 0x17b43d0827f0b86 0x9c434386570bee)))) (q (q (q (w 0x138c19e868904a6 0x104c39487ca80cb 0x3dc23387d08263 0xd6c13880650262) (w 0x23643d787db0242 0x1fac0bd82b3115e 0x1e843f286890b46 0xaec16d82750cae)) (q (w 0x19619e84e30d0e 0x1d4c1ad83cb0169 0xb6c032870b0da6 0x1f94344817b0566) (w 0x138c34386570f42 0x1ef2032c275067a 0x19603280b585b2 0x1f44090c0f70f5d))) (q (q (w 0x196032864305b6 0x2252098c1e3042d 0x34c22a8275870e 0x1ed424584990f96) (w 0x1ebc315889d113e 0x11cc13a87ca8577 0xe6c1fe87d1077a 0x3bc48343cb80d6)) (q (w 0x1ac1e583f38772 0xfcc07b83a88797 0x88410f81f30796 0x9c43d78ab100d6) (w 0x3dc1d483ba8797 0x28843d743f38f5e 0xe6c23287d08827 0x7cc1f984130722))))) (q (q (q (q (w 0x1ebc558806b043e 0x138c1e585050816 0x1ea43ab87a5115e 0xb6c05a835b04e2) (w 0xcf403287ab0e1e 0x171c4fc43cb82f6 0x15c42bc87d70fb2 0x1f5431787a30fea)) (q (w 0x78c44043f38aee 0x1f5c10b87d90c82 0x157c2b8806b0af2 0x1f541f981bb0827) (w 0x9c43d2804f0aee 0x201452f81e087e7 0x110423587cb0482 0x84c29a85370afa))) (q (q (w 0x18bc20985250376 0x15e43ea87d70d3a 0x122c3ed85770ae2 0xfcc28285030576) (w 0x2d43d783cb0abe 0x1d5c1ad827105b6 0x1c3c3fa87fb009e 0x1eac3d187a50f52)) (q (w 0xcf4159835300ca 0x1960bd84e309f2 0x84e12282390bc5 0x14942d285610ee5) (w 0x1ba436d81e88577 0xfce26e86888797 0x252a209c8a71129 0x16342f444418102)))) (q (q (q (w 0x171e1ee83b48b87 0x1b2e10f801b0431 0x1ef2369c61b1115 0x11d43f346f98416) (w 0x1b043a484a88e1b 0x1ca60eb85408953 0x1d261c380d708a9 0xe1c22a80190769)) (q (w 0x190c27684668ea7 0x201605281168ee7 0x22122a3c64f0a8d 0x13a42d648818b4a) (w 0xb5a442c6850fca 0x222e15481ff83fe 0x2a7a34fc8110d3d 0x35c08b494b81ae))) (q (q (w 0x273e00e87bc9337 0x12ec31a843513f9 0x29a601e83a89443 0x214a544c5830795) (w 0x7c0a64a9f84b6 0x15844404ab1829e 0x194424986609103 0x126423985008ca3)) (q (w 0x151e32085469567 0x2ad62c1858110a5 0x1a0a55bc041043d 0x1bb2270c4e10b56) (w 0xbf433145ab8c6a 0x193c49e46538ca6 0x23fe24f88fe8ddb 0x2ae619d83390dd5)))))) (q (q (q (q (q (w 0x242a55dc34b06e1 0x17dc2a7490b81ba 0x141255ec5a5127a 0x96c2a74abf82de) (w 0xcc45424ac184aa 0x24842214a858d1e 0xfe4418492186ee 0x12aa231c4eb08c6)) (q (w 0x198a255c6e70e96 0xddc22146e78b16 0x244401180e48e97 0x1a4c3c74ac3849e) (w 0xc8c3c54ac5864a 0x15cc2f4478b81a2 0x1a4c1b94ac78b1a 0x6843c54ac9864a))) (q (q (w 0x2b2e0fe85588f17 0x1502468c65711a1 0x174a566c58d0ae6 0x8452243d587aa) (w 0x1f741ea83c0948b 0x8c634a823087ab 0x1bfa225c63b0895 0xa6c55d46ff8d7e)) (q (w 0x28e08d80a2959f 0x1a5414d82690259 0x1ac2bc8a34825b 0x24b631d892c84d3) (w 0x2b461a3883f06d5 0x29ba569c319107d 0x20fc3c683150cb6 0x2b2442182810c4a)))) (q (q (q (w 0x20fa312c637064a 0x1e361b9836f068a 0xc640e9883f0ee9 0x149429a47758f1a) (w 0x73c2bb892c9087 0x29be0d18916925b 0x872564c06b0e8d 0x15e44f74ad583da)) (q (w 0x102c138887695af 0x15c43f886cb10de 0xa44115487783e6 0x73c3dc4ad9850a) (w 0xd3c1154adb8c76 0xcac3c6434f86a2 0x2b4c55d4add8352 0x258e306896295a7))) (q (q (w 0xeda56fc1c70f71 0x15e42f34ae187be 0xa940514ae3884a 0xa960e9836c8147) (w 0x534568c12315a1 0x1892572c36b051a 0x293c57146258d26 0x1e32573c29b0af2)) (q (w 0x2ba6349819d15a6 0x43c0f58285156d 0x2b763498adc956f 0xc542bb883f0441) (w 0xa341a34315839e 0x29ce539837315d7 0x268a4b0c34912c1 0xb14196834f0c0a))))) (q (q (q (q (w 0xaa40e687e30fc2 0x2bbe2d4868495db 0x1fd441585251241 0x1dee34a877a9243) (w 0x223e1a58695111d 0x54a578c0af122d 0x78410c4af3863e 0x1a441b64af58d96)) (q (w 0x1b6c38f4af78536 0x3445374af983d2 0x1b84140808095f7 0x2bfe0d08afd8f1a) (w 0x824252830f0cd1 0x2c0607987ba8cd3 0x2c0e07f80f90019 0x254c2ab4aed95da))) (q (q (w 0x1ed405c87ae92a7 0x2c1e1f58028960b 0x23d42e84b098a82 0x1f6c216898e9617) (w 0x1eea586c0af10e2 0x2bc5868b0f95da 0x299c4c787da961b 0x10b407988950f76)) (q (w 0x2c365868b051623 0x1f02530c64314c1 0xe0c1da4b0d961a 0x3cc5824383883a) (w 0x13b405787bb15da 0x8ac093810695db 0xcdc16b81eb03e2 0x1f9c39f87a913c2)))) (q (q (q (w 0x181c0e388951606 0x219415f84d10fc6 0xaa4321845f0646 0x245a093c24f0fb6) (w 0x5bc3dd4b13835e 0x2c4c3e980f31386 0x49c3da8b05094a 0x10b43e2824f0fb6)) (q (w 0x1f045768643015e 0x263c5874aed961a 0x2c3621688710fb6 0x13b4587cb030f75) (w 0x11fc1e984aa9627 0x56c224868907f6 0x55c41587a902ba 0x1cfc4c7833d02e6))) (q (q (w 0x1c343dd87410e72 0x190c2168b03040a 0xd3c1968ade88ff 0x2c4c23f44ab86a2) (w 0x112223fc12f09f2 0x2714415840b12ca 0xf438687bb0e72 0x190c2168b030066)) (q (w 0x11fc3e9818b09ba 0x32406d87af001a 0x11fe5768b0d01a2 0x10b44ff849b1059) (w 0x1f6c17a8930905b 0x2c0c0e68763057e 0xfec2fb82328ec7 0x5744c288d10d12)))))))) (q (q (q (q (q (q (q (w 0x55c3fa87a906b6 0xbd40dd824d0e1e 0x12543a087390e7e 0x1c3416182c5117a) (w 0x24d440b87db040a 0x1d8c3dd84ed067a 0x1f5458887af02fe 0x190c154842d148e)) (q (w 0xc2c49742338f6a 0xbc08747638c9e 0x1c2c43c86c70a9e 0xbc18b46c78e0e) (w 0x160c2e5820f0f02 0x1494363835b1572 0x1c7c37886db0b4a 0xddc0398834805f))) (q (q (w 0x13ac017420f8946 0xba18bc64309ca 0x81441384950726 0x1f54292820f062e) (w 0x1f643d685a50aee 0x1f5c1388ad90506 0x7ac4ae8a6b14be 0xbd445e831d049a)) (q (w 0xaa41008b03026e 0x2c443d7817f0c86 0x10b43b187db102e 0xb445a402f8f6a) (w 0x1a24008811b07f6 0x43c0ad815d0892 0x1b240ab882b0f52 0x12543a087390e7e)))) (q (q (q (w 0xcf4102870d0946 0x5fc01787bb09da 0x1ed41198b110f5e 0x2bb4216864308fe) (w 0x1c07a80e4805b 0x13b4093402f814a 0x205c4d282d681cb 0x2a2208dc2a90c0a)) (q (w 0x273455e89f90682 0x71c4b08a4d0fae 0x1f6408d82c10376 0x1dbc3d488d1112e) (w 0x1ce439e873f0fea 0xcc32184ed0e1a 0x324006802b03e2 0x2c0c3d787bb01ca))) (q (q (w 0x1f8c1548201112a 0x1f141918adb0faa 0x2a417940e5805a 0x7ac0f8822b001a) (w 0x71c0e6896105ae 0x219415f84d10c0e 0x184443a879b1166 0xaa412787db094a)) (q (w 0x1f6448987d48237 0x2074459812d15b6 0x21d426e879b0fa6 0x193c2528611040a) (w 0x2b0c0aa86430fb6 0xbc00680d50762 0x46c22f843f014a 0x39421687c50f6a))))) (q (q (q (q (w 0x812016caed005a 0x1ea455e402f8932 0x39639e873f0ede 0x2252016c02d0f81) (w 0x24d43ed811b94ce 0x2bec3da80f30f76 0x49c49b87c4824f 0x11d423987af0fa6)) (q (w 0x2a32016c02d0f82 0x15dc535821d014a 0x7ac0e78a470402 0x1f6c3ea8adb117a) (w 0x1f04314862d024f 0x3c4006402d805a 0x292c10f40ed81da 0x3c6100827104fe))) (q (q (w 0x882096c4b30791 0x270a107c579050a 0x156a119c4df02f6 0xf2218bc65909ea) (w 0xc5c28e43fb89ea 0xcc440b8a850d1e 0x179218bc1950fb6 0x21843da447f8b6e)) (q (w 0x1f5a268c48b0936 0x6243d6451d93f2 0x184604f87ac8ab7 0x26da363c9d30409) (w 0x16943f746f18d1e 0x16342ba853e8e17 0x1e062a8822a8ec7 0x18923f7c9350f69)))) (q (q (q (w 0xf1427b4625835e 0x145c1c78403106b 0x1a3c1348ac9084a 0x225e1c8846c90c3) (w 0x9a443084bf071d 0x28c44b8878090c3 0x874110825f117a 0x73c03585770f03)) (q (w 0x24c60b389c2925f 0x341158a8d15a9 0x150c2a882ad004a 0x28c415f89710582) (w 0x15462bb81cf0402 0x244a49bc1a506d5 0x289428b48ed91da 0xf0c1e283df0a42))) (q (q (w 0x1e024b2c73b0cea 0x8bc2e54781839e 0xf0c1c787f0845f 0x21bc13185bb133e) (w 0x15c0fa85130746 0x10341c989088a27 0x5d44e144db89b6 0x17dc55347f189be)) (q (w 0xf242db8ae2933f 0x19642c98ad90456 0x224433c846b0cb6 0x26963478579084a) (w 0x1eb218bc4c3062d 0x6a457e49d38822 0x6bc212888893ff 0x4b2512c2691592)))))) (q (q (q (q (q (w 0xb6c3d7412d8982 0x3b2523c02d1463 0x6641348117004a 0x263c3dd8a4700d6) (w 0x940064a47885a 0x6641348117100a 0x20544c24a6780d6 0xe4401e8a670f76)) (q (w 0x291c23a87af1592 0x20563278643085a 0x1a62523c1a30825 0x20561a987db102a) (w 0x7cc39b895d12a5 0xef41fe83a88e6f 0xe4c4134a678772 0xb2535c64309d6))) (q (q (w 0x118449e4a8585b6 0x2a2632185a5069a 0x15dc0e883890a81 0x7441c48b071573) (w 0xe2451b8a669587 0x15dc44a80f503a2 0xd4c34d4ad580d6 0x17c4460469b902a)) (q (w 0x227c35587e68be3 0x6ec4fc46ab89ba 0x2b7e01e800c902b 0x2bb631880bf1059) (w 0x2bee43383910c7d 0x20ac10488a70f69 0x1eec27687e70e72 0x190c21680f3112a)))) (q (q (q (w 0xb43e987c5035e 0x2b940b1814c8413 0x82634d820882c7 0x214a453c56b146d) (w 0x23441a08ae58b4e 0x1ea448a83350d06 0x1cfc25084930ff6 0x13b438682050e72)) (q (w 0x2c1e32780bd0c62 0x23640dd85710a39 0x7ac3cb82170d96 0xbd41b380810cc6) (w 0x1b5c3da848b02c6 0x2b0c3ea857f0cd2 0x2c0c03187d90c62 0xd9c568814e82c7))) (q (q (w 0x7ac040414f851a 0xed228eca5f06d6 0x143c0968165080e 0xd9c0a78ad10a12) (w 0x9400f851d051a 0x2c0c031816301ce 0x1a54159843f0696 0x207432787af017a)) (q (w 0x1f643218b070f76 0x10b43e287af0d2a 0x53e104869b005a 0x58e250849310a5) (w 0x9920a7c14f0fa5 0x53c3ed4209861e 0x1f9417a8794829f 0x1cfc3fd87a90cca))))) (q (q (q (q (w 0x1f9c14d81670e72 0x193c26e86971386 0x13e4318842d0c86 0x9963ed84990f8a) (w 0x2254249c5710d95 0x99401644a183e6 0x320a7c14f0d36 0x170436b42658562)) (q (w 0x1264216864f0dbe 0x20ac404875109fa 0x126421684470e56 0x1044283450989ba) (w 0x60446d450f8312 0x29f228ec8d70936 0x1f5a331c83f06c2 0x11b4544839110ee))) (q (q (w 0x1fe443c880911e6 0x129433087910f32 0x1f543da84ed0afe 0x2b5420980250f76) (w 0x10b422f889501e6 0x11d43d7806b122e 0x1f64209c6430c9e 0x1f143d78695035e)) (q (w 0xb431887db0fa6 0x1a6c0a7847508e6 0x1f6c2168992829f 0x2b2444482688d37) (w 0x1a6c3e24795884a 0x1a6e3e28a850f5e 0x1f4a3f2caff0f69 0x2aea43bc7af144a)))) (q (q (q (w 0x1b543f248db832e 0x1f963d788db0f76 0x51a46dc29b10ee 0x27fc3c687b505ea) (w 0x10b43e981af0fb6 0x104455241478f5e 0x13743f282990f5a 0x236c3ec81470c86)) (q (w 0x1a6c3ed814f005a 0x13f42d189e4828f 0x193c26e86df0cc2 0x20ac3a888750f36) (w 0x2f4223872b1012 0x1f963e98499085a 0x19a43da81a9159d 0x10b4318857d0c9e))) (q (q (w 0x1ea4508868c91b7 0x1eec276870d0e7e 0x19a43da81a911b6 0x18c421686430c9e) (w 0x27bc2d1857d0536 0x1f942bc829b15c6 0x53c14d86310fb6 0x1f9601681470d36)) (q (w 0x10b41048afd0f69 0x1f6c0a7819d005a 0x2c1a104c1470d36 0x1a6e3ed87d90c86) (w 0x1eea46dc1bb146d 0xb40a382090d36 0x14243e942098fca 0x2f43f287d90412))))))) (q (q (q (q (q (w 0x1f6c0168631028e 0x11d407987ae828f 0x1eec52387ee8413 0x1f4c3ed87c50412) (w 0x51c23a87af08e6 0xb431884128413 0x53c43b87d90fb6 0x82423987d3035e)) (q (w 0x51e0a384750f5e 0xaf20a7c48b13d1 0x207c38642098376 0xe4c45a441391c6) (w 0x236c5534509872a 0x19542d385a90ae2 0x234434487d70bee 0x1fd43d489cd130a))) (q (q (w 0x13b432187390e7e 0x13b43f3869b867a 0xb431880f30f76 0x1f963ec864300d6) (w 0x51c349868f0f8a 0xfd412e85b08fdf 0x55c3d4815d0d12 0x1f9c1e787410e7e)) (q (w 0x137421689c50466 0x190c19e817b1032 0xfd6032825d8602 0x1f4c2d8c0f30f76) (w 0xd4c34e85bf005a 0x95457c481f8fde 0x2af45358aa9072a 0x169449080eb139a)))) (q (q (q (w 0x18c4100842d0a4a 0x1cf43b78739005a 0x190c3f3873f0f52 0x7cc33184a084ab) (w 0x137412a87d70c92 0x1f4c0a386910fb2 0x128640f87c50fde 0x2b523f7c4110ba1)) (q (w 0xdd4412481f88be 0x207c3ea48258722 0x2bca250c4a1116b 0x67c455828300ee) (w 0x277c20584110f5a 0x1f9c24587f90e9e 0x33c26f842d0466 0xa0e25087ae8467))) (q (q (w 0x1f1434984dd0fa5 0xa0c0a382db0943 0xb6c3e248db805a 0x51c3e9869311c7) (w 0xa0a490c02d0506 0x43a4c9c02d05b6 0x27160208a4b0312 0x15c44efc663043d)) (q (w 0x9543eb864903e6 0x27143e286910fb2 0x190c38687410d92 0x248446d81471326) (w 0x804141802d017a 0x1eec14c86a084ab 0x59c0c481750f5a 0x44206820c9327))))) (q (q (q (q (w 0x11244c9810f0a0a 0x1fe4364882b0e9e 0x125c24687410e72 0x190c4f487d90e1a) (w 0xb6c3e286910656 0x14743da80bd0c62 0x248412a820d885a 0x51c016828311b6)) (q (w 0x3cc27687ba84ab 0xf2246dc7af0507 0x229428d89ad0962 0x1ed40d18af09243) (w 0x1ebc3e9802d017e 0xdd413487e49327 0x1f9c39c882b0892 0xb4318842d0c86))) (q (q (w 0x279645287d28fcb 0x1f92508c571146d 0x1f4c46d87af1326 0xcac14d8a908fcb) (w 0x2fc3da88990986 0x74a4c9c1af015e 0x1814306878d129e 0x2a1c1e4865912ca)) (q (w 0x814245887713ca 0x1f140d786431326 0xb4318845f0fca 0x14b43d78255028e) (w 0xf22306c7d311b6 0x9723c6c9ad09e2 0x1eec02f80650d36 0xb431880f3112a)))) (q (q (q (w 0x1eec20883f484bb 0x67c0c785050f5a 0x1d3c57687b502ce 0x63e32187e70ff2) (w 0x67e321825d0fcd 0x1eb43ec8a010f75 0xcac14c829b14e6 0x235c3da81a11132)) (q (w 0x1ce43fc882b0e9e 0x1f1421686430fce 0x9540a3802d033e 0x67e30688db0f5e) (w 0x9760cb8ad314e5 0x1f4c3d781991241 0x1bc430b87628c1b 0x2bc08b469b8c66))) (q (w 0xcf44e647638f5e 0x122c34d87d90fcb 0x1f9c39f87a9040a 0x1d8c0d187b48d37) (w 0x2a5c3eb869b017e 0x1eec02f81d1114e 0x1f4c31880f3112a 0x69b8f5e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222652312633348),(11,792726454290980997),(14,1843241),(22,761165517469425716),(23,2535593389368158013299577647177748),(37,1720443782971269151),(39,3449191),(44,815239503753126021),(50,436884902009806879),(64,106115557081245),(65,108203214755541699464142895),(66,37782141889192951520952351),(74,4612077878328240087065),(78,7674638256168252850309),(81,130869245478019521155596307),(83,837758051981418645),(90,11274821685),(96,1842018980395655174),(97,86321931657350),(114,103669742972519786595729446),(115,954862087519273109),(117,1612350795918647366),(118,10671562884),(120,8560050449805306503217),(125,14429708420),(128,1761412),(134,1071984270167023791),(141,139100369002649),(144,1761304),(147,99517144727652),(150,123709890871453),(152,792726454156722215),(155,1098981675319574661),(158,12654862768925824942088),(163,1135000021809946709),(167,66797431601720111842107412),(171,3547423),(177,37782363340203724858834988),(199,3265846785159859774524843140587573),(200,7674638255619302375569),(207,51080953256397360933281816),(222,309521886412797393246775394364),(233,139101174472878),(242,58337718015655745998741564),(247,1040433780048076967),(255,9076834016644946051240),(257,10200981545),(258,292188911588520834529724375060),(260,93093376058321316285399060),(261,12080840745),(262,349852313458066278749738566945420930883609),(263,1085463728806461576),(265,8892402627796626940069),(273,216057927548972),(279,111225344864161882049978405),(280,1085491218207908000),(281,23111879266986928841372633047265787770071109083167),(283,135255970693295),(295,139101174407316),(298,9482387619404246081621),(302,9445872482559229943961),(306,12013584516),(307,1135039063399211180),(308,1085491218409136281),(314,14295802009),(316,127006345150639),(321,10268434519),(338,9445872482560639369390),(339,2324523968508660645906),(349,4169428086951623770150),(351,103366241058964),(356,9445872482560035258516),(361,9261364533069014925476),(372,107598678076773038438522948),(376,77378373745324965554774164),(394,1031430429688012936),(395,76473450434678255936315516),(399,139100905914525),(403,3121511),(406,103915996954781),(410,1720443782971244575),(419,106115691282591),(422,108203214782563847118823494),(423,12819202207),(426,4612122915425703477313),(446,3689691126247949647876),(449,1013422629388877957),(459,1468220762757849127),(470,125355601207437),(472,117658348617861),(480,224306412503116),(485,2140029502325107515398),(486,37783433336941040001228877),(490,8276134276314787336632057165553712),(491,703177750449056501326776868884),(496,7564052382712339865754),(497,77380587588826834210037908),(498,1139516820744937641),(501,138554573168781),(504,108203214755541699263078479),(505,1720435537305329726),(506,277327888498069653208959459359),(509,1013432526336262303),(512,77380144848956866029813934),(521,19608405090301502389232594166420283409),(527,16175022289),(529,123709689569425),(544,9445746381770133455005),(546,12544200349672429617172),(549,8449478080004806123673),(550,224854020571180),(552,125359158239381),(554,120960574849172),(558,1130537661654278292),(561,945889557783825072385136672847),(562,1540282755513507910),(564,4612194981816908087334),(565,1153060608667254972),(567,87971467567237),(575,77380144848943670346776751),(577,129661795582611912733114394),(583,37783285731457754704044064),(585,1040428282288586885),(592,1157564198831185984),(596,29017651170518961356374044),(597,9002871395016233967773),(614,1135030266232471708),(616,77380587633836983369572437),(617,139100368904345),(620,217709812637772),(621,34155954870290006558760992),(624,14093861976346735681615),(627,103367511418528140333039647),(644,31133160660864922755940356),(647,106389641527147773028409361),(648,3137895),(649,594281345077942879772140953732),(650,1044961022799683748),(654,240188780625134525140777017369),(657,16443228326),(659,218259904036963),(665,2353039321721917269672125079879748),(672,1062977070777794724),(675,1720443784716410942),(680,9335151505512810848425),(681,8560320698775009263749),(682,1071984270166999255),(685,79171347030041),(707,9482765981703577444505),(708,9445872508951535780027),(717,73752924623204367514050724),(725,1139531666433941652),(726,4095641104608263618604),(728,378843505523340288637345996853),(733,131957436039345),(737,77380587593332633129058480),(738,191870819483724),(739,995408230879887496),(742,103366958043227526810714191),(746,13171538285660035973180),(759,170160791541033551330951187424186628038681),(760,2535595865248236584062326535585824),(762,210013029646387),(769,129359564235807841105625138),(774,9445872498501476941848),(776,7674638256168051474448),(786,9335065917328211648665),(799,35062427851553545898213396),(803,127008694296791),(808,14020088509751603454037),(809,14020088509751603191861),(817,9482734445509794406566),(819,1711436585126035516),(820,2535603292888878097688151082835997),(823,125908377288852),(829,12618009843414641926169),(831,309521885785522518650746675232),(836,210014103650366),(837,194071185047614),(845,344403807903334004159475848618575728648216),(847,68916630976864702724112537),(848,869298093987987615),(849,218254266122244),(850,93394131665628081068408852),(851,15384953880132746117139),(852,224851335888900),(853,2535593389368158004292378392436796),(854,15384998937023700566036),(855,76473782525628764486344757),(856,1153027620096827559),(857,3547445),(858,1711436585461653596),(859,3252489),(860,1211530428679929937),(861,9002826357370088792197),(862,3547409),(863,213858904293420),(864,213861052039244),(867,40545267412615382450660122544959053909),(868,3547417),(869,1044931881915957381),(870,1108009218089869510),(871,3547421),(872,3383583),(873,1153060608667254963),(874,4612122915973311488029),(875,309521886043754414385807376404),(877,3252519),(878,3350823),(879,1720443784515035223),(880,1153027619291398301),(881,3547433),(882,216060075294796),(883,114852565098911131977089069),(884,217707194990636),(885,222105241501740),(886,1720443784716410974),(887,307037240588872628475169177628),(888,9335178533710396661980),(889,3416373),(890,117658348167263),(891,279805581928377254618262143007),(892,12080971928),(893,14020088513050473963580),(894,3350841),(895,19345063877848428137775132),(896,3350845),(898,36876591366745133018521631),(901,108203399286038329102753862),(902,12618104422856248696857),(903,3547457),(904,3252549),(905,562166078558473214294722552173522621808684),(906,3252551),(908,1139534415078260870),(909,124826092304153396034289690),(910,126035018123768025208995866),(911,217709342736460),(912,126035018231867610875183154),(913,1085493419378909320),(914,73752887527039391577047177),(915,4132476041012858945552),(916,8707908163811694452869),(918,2535593389367825940379400457658388),(919,1085493419378278533),(921,12544457057050414456900),(923,609139043437913678972766724255),(925,633901773896676373164203933900),(927,3514711),(929,1040456870329131143),(930,1031423831812767891),(931,1085491218543353992),(932,120960574496901),(933,841834289289484093616735010893),(934,10268852356),(937,990909029970133125),(939,3514721),(940,117110136447129),(942,1098977826223325317),(944,1108009217821384902),(946,3481957),(948,5801001902343641559859667077931025),(950,1153027620096704657),(951,3481959),(953,1540279456911474719),(954,1153060605781156000),(957,1085491218207735965),(958,139103321989265),(959,116554742833177),(960,9335097462316812542088),(961,124826092412252981700476978),(962,9003038032051945513128),(963,77380587534764394274947232),(964,1747442840008957956),(965,68916889154720540321357977),(966,9445746398264686805151),(967,77380587534779238151790760),(969,106115355779217),(970,9445818456955887550617),(975,1098977826827509908),(976,1720439935351873598),(984,810733700538114069),(988,134153036538020),(991,689132662241525788),(1006,1837530776884428881),(1007,111225344864159682825683021),(1008,99517413433477),(1009,846776247090651269),(1010,14093821435703147896863),(1011,12618104422856315822165),(1012,6383316631413488566420),(1013,210013029818430),(1014,1098981675118002228),(1015,111225344864159682556985361),(1016,292183169117072673797705031705),(1017,10268852361),(1018,3416421),(1019,139102651064525),(1020,3383639),(1021,3416445),(1022,3121505),(1023,2535603292888878138225496202870816),(1024,106115355779088),(1025,1540282755513507891),(1026,87971199082632),(1027,99516071190662),(1028,3383679),(1029,3137917),(1030,37783211921961260960677919),(1031,309520676712115439533501693984),(1032,117112082702469),(1033,2535603292889062664220725840937040),(1034,107600485893726007131431013),(1035,16443154556),(1036,35666890756857810613944352),(1037,1761310),(1038,88517129011230),(1039,125905424031831),(1040,302093036956032015699217678368),(1041,302091525540503080380547072032),(1042,33068542322030613306058537814301753364),(1043,2393596711475411674350242604179526),(1044,125351909728297),(1045,3416405),(1046,287231408812352695408152256532),(1047,9003074083391570215081),(1048,1720443785052012638),(1049,3449173),(1050,1004420378473898142),(1051,14094852763866106626135),(1052,106389641527148872540037137),(1053,102762974748767778006278212),(1054,1139527817807241364),(1055,106115355779241),(1056,117111746961556),(1057,107598678076773038438522916),(1058,1153054010859290784),(1059,309520677302483314083717840944),(1060,3023207),(1061,84122639433780),(1062,9445872508951536042172),(1063,16980549716),(1064,12986944727089064181789),(1065,3320765255823988736044),(1066,16980549684),(1067,1098981675319402643),(1068,1098995419684708499),(1069,117110136283270),(1070,9335178524913699397813),(1071,9445872513898734166197),(1072,42041723991981112420803117402031333508),(1073,2352999702804366491168060356165652),(1074,134153036538004),(1075,8560316187477793742984),(1076,105015844151461),(1077,1153060607593439420),(1078,77380587633869974691815598),(1079,1071984270166769830),(1080,139100368904340),(1081,37783212016545651845988432),(1082,3514709),(1083,9445818439363700981784),(1084,3383655),(1085,9445872510600199241915),(1086,1720439935150547006),(1087,1044931881915711623),(1088,37783285803521946683949104),(1089,1139534415481462938),(1090,63473172402023226087642786015438274591),(1091,936862535100989575),(1092,9445746390018014355616),(1093,9076834016645147377832),(1094,8560158544446727987336),(1095,8892344059558377029791),(1096,77380587593332631719485609),(1097,10268754052),(1098,1253508),(1099,12618469227620675018834),(1100,9445872482559699689625),(1101,990909030104211589),(1102,1711436584387518493),(1103,1711436585662906428),(1104,106389051217826614903808017),(1105,13208837140104914731109),(1106,1153060607928934560),(1108,10738704537),(1109,7674638256169058181253),(1110,14020592917858611003484),(1111,3449175),(1112,3137879),(1113,1711471770639171676),(1114,92919001022551),(1115,1099004215777730733),(1116,623995533130310267332200071364),(1117,76171182140357687318487176),(1118,139100905971886),(1119,15385147574505182036028),(1120,2535603292888472296343975930331168),(1121,2535603292888472287334577115463712),(1122,7637744768020833730696),(1123,63145550647122476797166260155119534116),(1124,134152566636692),(1125,29319845722928921512034336),(1126,76473561146694288360972484),(1127,302093036476403157884106948640),(1128,1720439935150284831),(1129,139100368904339),(1130,139100368904325),(1131,102762273731957281459183645),(1132,3449189),(1133,6376054808),(1134,841837009926003066741935742996),(1135,12654903335411828588576),(1136,1153027619291390109),(1137,12885336089),(1138,703177750965524787600768081940),(1139,7708157486397560741648699153154068),(1140,3137817),(1141,14020088509751603462227),(1142,63145550647122476797166260155119796292),(1143,106115557138606),(1144,14020088509750529646652),(1145,3481969),(1146,3023201),(1147,2292179711696774792755625400336416),(1148,9445746396066401747101),(1149,107599010140684363347304516),(1150,1711436585461653564),(1151,106390084249006641569308697),(1152,1126004373065261210),(1153,76171182081789450612244640),(1154,1044952225498071173),(1155,108312969494662),(1156,29319919509905216216023072),(1157,1031445275242373253),(1158,9224480056518695886995),(1159,1139527817807241369),(1160,139101174407332),(1161,114852565098911132782731356),(1162,114852565098911132782338093),(1163,92919471218836),(1164,96718234826099057001496593),(1165,103367696007569365969592390),(1166,37783101313563761341874224),(1167,1253513),(1169,2535603292888287801877792377241620),(1170,14429503620),(1171,124825649627337670391423046),(1172,134702322122836),(1173,940942028867007175288410374204),(1174,1031432078955454612),(1175,1139536611954204825),(1176,398652359540662819326238842962),(1177,37782178872765186920652820),(1178,4612077878328575647773),(1179,7121298999746992775313),(1180,12986944727638819995679),(1181,9076883579334148505775),(1182,1720442135448969310),(1183,1153027620096835759),(1184,117110941851805),(1185,309520072249205632218914324512),(1186,309520072249196622818757050399),(1187,23576857594774246954082331),(1188,35062427860559644097486873),(1189,8301994206003068993669),(1190,111225787599528250737033264),(1192,134153036537990),(1193,609139043437913678974176051366),(1194,106390084249006641368006681),(1195,1153060607123431581),(1196,139104395731104),(1197,132504104681649),(1198,127005539819679),(1199,959375034069352613),(1200,12953575596),(1201,75566903486297736943493277),(1203,103366240837765),(1204,9445602263833278390417),(1205,9445872513900143747260),(1206,119861197504711),(1207,73753035317191151377784965),(1208,124807187701924),(1209,9445809432165856174240),(1210,47189460025189667374672626098035130385),(1211,13614134027244725207072),(1212,12147957909),(1213,2292179711696774801765023678332960),(1214,135251876954175),(1215,118211795656837),(1216,1044949476517675141),(1217,9002970490152766840979),(1218,1720442133703827487),(1219,1253462),(1220,14130737436900499054674),(1221,37783211921961261162004511),(1222,114852565098911130903347229),(1223,4612082383028855775263),(1224,1031423832416747653),(1226,9445872497403912102053),(1227,2352999702804366491168061698342932),(1228,302091525540503080380815573024),(1229,959354691828908165),(1230,959366238379032733),(1231,484582529728890884961661559786497275969572),(1232,102763306749625409193877529),(1233,1107989973884592297),(1234,76473561187224485581258921),(1235,1085495067438252168),(1236,2535603292888878138225495933952025),(1237,1153045214564835488),(1239,309520072839564499570479824976),(1240,66800826099900788803485832),(1241,1035950524204638342),(1242,99516540985477),(1243,9445872513900143747292),(1244,1153027620096704671),(1245,8560320698775009042565),(1246,1860038329056813138),(1247,14056855885013754445856),(1248,12618126954048994869335),(1249,292183169190877665041144496160),(1250,84629862217797783697694740),(1251,120960574529669),(1252,37783285731459402226376733),(1253,309514329740854972839673200669),(1254,1720437186975481918),(1255,1843368),(1256,292183169190877665041144520736),(1257,79172421296209),(1258,547205164254908450115043344416),(1259,87971199090823),(1260,20771581045703950444968155034079952928),(1261,959370086871089300),(1262,53199193144132843315724369),(1263,77682560753265417339060360),(1264,1720443783441211454),(1265,12618036868861905264725),(1266,1153060606586388576),(1267,125908847091925),(1268,35062317171089653531058196),(1269,125908847075538),(1270,9445872506202488479932),(1271,9445818463007429894320),(1272,1108007568553951367),(1273,708130115659372115452030607389),(1274,302093037066739501738970767442),(1275,1031423832416821381),(1276,107598678099293235598630948),(1277,292183169190877666690479087648),(1278,1098999269653364869),(1279,1153045212618367133),(1280,106389641527148872540086289),(1281,292183169117072673797705031709),(1282,1153054010859307228),(1283,8302016706409154158738),(1284,1013430876867518624),(1285,70126147096801536703266948),(1286,77380587633871626241056925),(1287,77380587633871627314798765),(1288,127004935749768),(1289,106389051217826615440695321),(1290,1013431976714674336),(1291,125908847075476),(1292,1031445275242569881),(1293,1098999269652856979),(1294,8117436686676624883865),(1295,125908376780947),(1296,1139534415213011077),(1297,9445872510601273245907),(1299,9335097462319832506541),(1300,33249039131139350811099168),(1301,9445818463007429746864),(1302,1085493418707820751),(1303,1044962121103302792),(1304,10201079861),(1305,9003074085041039106244),(1306,1085495068646211720),(1307,1044962118485704840),(1308,125908376821907),(1309,609139043696172602356328186025),(1310,1139534415078768836),(1311,959366238378950809),(1312,125906229428372),(1313,15369543833),(1314,98967322140813),(1316,959381083127947397),(1317,9194242064),(1318,127006345150630),(1319,8818588628804915822788),(1320,240188780625134525140777033757),(1321,37782916796577929780437024),(1322,887308094182588581),(1323,309520677191744297348612423712),(1324,309520677191744297348343963680),(1325,123709689569486),(1326,15101280465),(1328,1932095923094741077),(1329,2535603292888472296341775363342365),(1330,1031423832416788613),(1331,8560325195776425787526),(1332,126458200178887),(1333,33249297426094277486370895),(1334,1098994319703179412),(1335,1013402835428253844),(1336,9335097462319832539309),(1338,125908511531156),(1339,1720497661390233703),(1340,92918531563652),(1341,8560081978854747472005),(1343,8560158537849188262024),(1344,594282856124500891624589729940),(1345,12986944727638820446288),(1349,1616859344019447902),(1350,80273543823400),(1351,107598235332395619655786537),(1353,77380587593332631719485585),(1354,1153045214430232721),(1355,15436013655),(1356,131957436063921),(1357,9445872508950931742893),(1358,12618104422856517156951),(1359,33551012259561783922475052),(1360,14362091615),(1361,292183169190877665041144520784),(1364,1720439936224288855),(1365,1022438075987951764),(1366,12986944728738331992096),(1367,9445818463007429492817),(1368,8117414157133615939717),(1369,106390084249006641502658592),(1370,34156176249234388490338350),(1371,5679671446245557931228739898908692),(1372,129757741392005),(1374,945894393228826604668931784742),(1375,106389051217824415880568861),(1376,108203214755541699262930991),(1378,76472970819353782246613160),(1379,9445872508951535943856),(1380,1085491218543354009),(1381,9076843046387410583687),(1382,1139543212245418148),(1387,9445818463006959730857),(1388,132503634845865),(1389,125906699329705),(1390,1139534413736255645),(1391,13355860100),(1392,8744801638765108428936),(1394,34156249986663389503799340),(1395,5192893615155299808382027172421801),(1396,1139534413736255647),(1397,869299743322611871),(1398,29319698144471631555633181),(1399,14093861976347406483503),(1402,70126110063690805182537894),(1403,9335137974922853712041),(1405,315819923800750547410008515818875886673940),(1407,1153027618821611673),(1408,1253406),(1409,1302660),(1410,85772108210197),(1412,5111761501465224958596606862622853),(1413,13023910283276955811888),(1415,1081374),(1417,8859148375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695339,get4 s2695339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66430689e50f19 0x1a6a306c7d30f5e 0x67c3ea802d11b6 0x4d44f9469b828e) (w 0x1f140d78774826b 0x9540a387d30d36 0x1d8e26e869b8f5e 0x8ac3ee824d0899)) (q (w 0x196c3ec85990e0a 0x19e4426846b0c9a 0xc0417b89d50c66 0x19419e881905ea) (w 0x190c07987bb02f6 0x9540a3802d085a 0x1d8c34d819f0faa 0xa6c2e142f78f5e))) (q (q (w 0x102c2bb84110fb2 0x20ac26f875109fe 0x235c24d87bb0f5a 0x1ed40b381970356) (w 0xc062168aff0eea 0x1f5434d82f70f8a 0x51c01687af033e 0xb416d819f84aa)) (q (w 0x1f641b28ad685ef 0x14d42be858308d6 0x1bac0e082bd0bfe 0x56419f83410266) (w 0x141e0808702ba 0x43c02180470d52 0x55c35980a30fea 0x12543a087390d92)))) (q (q (q (w 0x190c4f4870d0946 0xb405e8631085a 0x1df43d68add0f6a 0x67c12a877502ce) (w 0x1f1457487bb09da 0xdf2002c14705ee 0x43c2248043008e 0x1ce436480a31056)) (q (w 0x27a438684a30e82 0x2f4318842d0c86 0x67c01680050087 0x1df43d68add0f6a) (w 0x13b412a877502ce 0xbdc3e28ae90f76 0x1eec276814f028e 0x2f40a3863115d2))) (q (q (w 0xbdc3e2802d033e 0x25841b640058fa6 0x28e14d8595010f 0x11aa099c6430825) (w 0x4cc24587d90146 0x6943d68643040a 0x13743ba81670656 0xdf624d89e882b3)) (q (w 0x18c426e81590f6a 0x1f140028159817a 0xb412a819f05ee 0x1a41104005828e) (w 0x172447a8504805b 0x67e575836e828f 0x95626e842d0a39 0x67e0ce819f06e5))))) (q (q (q (q (w 0x13fa209c87511ad 0x7fa224c37102ce 0x21ba226c2d70d62 0x25f42fa45c38b66) (w 0x9040ed42a38546 0x16ce2d985e68483 0x196c1e4841f12b6 0xe0452a8a0f0cb2)) (q (w 0x18cc2c6853d0a7e 0x54a2fac5690a52 0x150c29e80210cda 0x19360cb89b88bff) (w 0x122c415874b0e25 0x141423587510e9e 0x1044116823f1032 0x1eb419b896102f2))) (q (q (w 0x25643b6836f0fb2 0x18b421681a11132 0x19343dd864309ba 0x1a6e52887b48cdb) (w 0x193433686b18f76 0x812375c4dd085a 0xcac3da80bf0936 0x18b432186eb0e0b)) (q (w 0x93a375c7af09ba 0x1bac3e087870222 0x1d2e29687af000a 0x1d2c3b1c01d0fa5) (w 0x25823a5c0050f7a 0x22641b7878d944e 0x1eec52887b50342 0x10b431887050c9a)))) (q (q (q (w 0x137432185290f5e 0x1f5c3a587d50ad2 0x68406882c89033 0xaa453288948593) (w 0x1ebc40c88a78f82 0xdca3a5c74b0faa 0x4323c6c36f0f1a 0xca40e9896112e6)) (q (w 0x1d8a3c6c5290f1a 0x1d2e00287bd0e96 0xddc20685a910a5 0x13f446887a10d12) (w 0x20ac3a787a90886 0x103639c87f90e7e 0x1a1c2d485a7133d 0xa22d3c8d10d12))) (q (q (w 0x1eb4149807703ba 0x270c221817906ea 0x29443da86310566 0x1f9c39c882b085a) (w 0x206650087ac83bb 0x774245815300ee 0x18406787f90e9e 0x190c1b588950fce)) (q (w 0x3cc3dd8a510f6a 0x1e842d341dd885a 0x1cac39888090eca 0x10b420684668e63) (w 0x169a206c6310c86 0x1234389875f1312 0x2584116840d092e 0x3cc3dd81dd066e)))))) (q (q (q (q (q (w 0x18c432187d3085a 0x143de81bf0a5a 0x6840cb86b083bb 0x1a4c38287d2881b) (w 0x33c2ff44978c62 0x22542ffc6330712 0x15a452887b50d63 0x3cc3ea87bb0a52)) (q (w 0x10b4206849703ba 0x1f6425087d70f5e 0x190c34987d30d22 0x190c55141dd8e96) (w 0x126c3c587b4892f 0x104424b47058916 0x111a389c801092f 0x244405781bb0e62))) (q (q (w 0xcdc35087bb049e 0x18b4321842d06d6 0x1f4c2968705064a 0x125c3d681ab000a) (w 0x14b43c287050e26 0x125e19287d3000a 0x14a419285ff01d9 0x97c43747058ad2)) (q (w 0x17440ea85a30542 0xe442be88f30a7e 0x13f446588f70eaa 0x14a404984110306) (w 0x4dc076409384e2 0x1ed404988010556 0x1f4c34887d90e0a 0x24e2b483250d26)))) (q (q (q (w 0x1eec2698a030f69 0x190c34987d30126 0x2584498832506d6 0x190c34987d3085a) (w 0x24e294856914e2 0x8ac1d181fb0ab1 0x17fc30a82ab001a 0x1ed422581a110ae)) (q (w 0x15a453880930936 0xc9424b87d50a52 0x140ee88550f82 0x1f6425087d70f5e) (w 0x1d2c34987d30d22 0x1f5418085f48127 0xacc3eb87af0dd6 0x159c3ba87bc83bb))) (q (q (w 0x10b43d784dd081a 0x7ec3c687d483f7 0x10b40ee87d9081a 0x1f5c3d780930abe) (w 0x2fc10241dd89ba 0x7ee26e86430c62 0x1ac32481f313bd 0x1f5c2af85670f7a)) (q (w 0x7ea150c6910fb2 0xcac35841fb8936 0x1f5429481fb0f6a 0x13740ee840d0542) (w 0x1ebc049855f085a 0x21dc4e741dd8fae 0x1f4a0fdc7d30d26 0x6bc3ba82a1939e))))) (q (q (q (q (w 0x1ebc0ee87d30d26 0x125e0d787d283bb 0x93c057811515f5 0x93c088878c8beb) (w 0x1f5431686c68223 0x157c26e849b0222 0x190c16487b5064a 0x1f4c31282a08223)) (q (w 0x150a088c7af0222 0x2254164c38903b2 0x1f6441487d70a52 0x322ffc55f0d22) (w 0x35406286258a26 0x17fc3de892f049e 0x157c21f81110d22 0x1f0442a87d70126))) (q (q (w 0x2932049c7af03ba 0xf2206ac9610562 0x19644ad83811456 0x20fc10f41118a7a) (w 0x162430b811083bb 0x4462c6863312d6 0x93a2ffc4dd1385 0x1d4427e46b1815e)) (q (w 0x1ed405f837c8d8f 0x1ebc0fd84dd0cda 0x17d43e9437d8c5a 0x1e1c3c781af0916) (w 0x1ebc21f837d0f82 0x4443ea862d000a 0x15cc1be87d48beb 0x107c1da437d8bea)))) (q (q (q (w 0x18fc32c83910dd7 0x2bc08a845110da 0x122c3e9824f127e 0x1e1c3c7895b035e) (w 0xdf442a87c10f0a 0x17d42b987d50c5a 0x1a6a08ac0050f5e 0x1ef43b1842d0cda)) (q (w 0x19343dd84ed000a 0x1fbc3d6437d8f5e 0xdcc3b6877704e2 0x1694216840d137a) (w 0x185c52185448beb 0x258443485990cee 0x6bc1b78373068a 0x1f5431985f50fa6))) (q (q (w 0x13b408a87d906fa 0x4563d7864d0f76 0xdf63e08979049d 0x1f5208ac7af022a) (w 0x15942b187d90222 0x28c55741118abe 0x235c415875109fe 0x9743dd84df085a)) (q (w 0x1ed424d837302ce 0x258212ec29b1132 0xdb412e87c1111a 0x1ebc03588770536) (w 0x1dd4180849684bb 0x15843ea892f0f82 0x4443de825d0fb2 0x1ebc04981150abe))))))) (q (q (q (q (q (q (w 0x45658087ae8223 0x27a422180c107a9 0xdac535848b04e2 0x79c19b85f702a6) (w 0x2aa434180cf00ee 0x1ea444a8abd139a 0x1f9c39e873f0ede 0x143de85a50c8a)) (q (w 0x1ed43bb840d0c62 0x10b44de872b11ae 0x1d3c08a8a010f5a 0x1f4c3d7842d137a) (w 0x30634887d90d26 0x33e43c88091579 0x3063d780c106f9 0xdac3dd82991031))) (q (q (w 0x1ea44e6833701e6 0x10343fc873f0e9e 0x1f04233842d0fa6 0x15843de87d5125e) (w 0x12843ec80c10aca 0x1ebc08886910d26 0x3060498645085a 0x1eec2768a510541)) (q (w 0x143d7842d01e6 0xc943e0832b0f6a 0x1d4422441118182 0x17a4415826d0816) (w 0x137424d88d70bc2 0x1f544ad81fb0b1a 0x10b42b285630fb2 0x7ac0ee41158abe)))) (q (q (q (w 0x4543de806b03cf 0x24c088855f0f5e 0xcac3da81d30632 0x24e06083250f82) (w 0x1eb427e806713b9 0x265c41581830ea2 0x294424d88d70f76 0x12841b383690fa6)) (q (w 0x2fc31880930d26 0x1ebc3da87c103a6 0x304192832b085a 0x4ec03989748127) (w 0x4460f381d28183 0x1562086c2630219 0x424101411592a6 0xd140ee41e78126))) (q (q (w 0x41c0558041149a 0x14b43648743021e 0x1eb43f380430e82 0x67c0d884ed0f6a) (w 0x1f4c0b3881d0352 0x190c0ac877503e6 0x2f4159810908be 0x79c3de85710126)) (q (w 0xd2c3dd40ab8fae 0x1e3c316814e833f 0xec4a841e78faa 0x79c0ea8961149a) (w 0x1f4c154891109ba 0x21543eb86b1139e 0xee10080ab0f82 0x7cc1f289611499))))) (q (q (q (q (w 0xec3de81fb8552 0xee3eb80ab0f82 0x42401d83250415 0x35454640ab8126) (w 0x7bc41f81dd0d96 0xc6405587bd0ae2 0xee3eb803b0652 0x24c055c1090415)) (q (w 0xe3c08c83e081ab 0xed415186a70ad2 0xe8c0fe86a90776 0x124022840b0fba) (w 0x43c282800d0082 0x1d3c3d488d3034a 0x1cfc3da87ad0d92 0x4cc3a087390ff2))) (q (q (w 0x5d4233849b091a 0x8c58187bb0fe2 0x1ac412789110c92 0x12843eb842d01aa) (w 0x1a4c3e986910fb2 0xec3218093087e 0x7cc4e289de808b 0x1a4c3e980bd0c92)) (q (w 0x119c3a086c90ae2 0x1f02099c42d0f7a 0x24c3de813303f6 0x1f02099c6430942) (w 0xcac19287b504aa 0x1a4c3e98133008a 0xee04987d70076 0x183c3a784d10a01)))) (q (q (q (w 0xdbc22689bd02ce 0x13740f381d512c2 0x1ac43e982a91222 0x8042a4842d139e) (w 0xf944b0404581aa 0x1f6414d836d0267 0x79e2a887d50ac2 0x11ac2b080a30fb1)) (q (w 0x1ed43d6814f0086 0x59c56e877d09da 0x5643ba87d3103a 0x140498631017a) (w 0x21540f387c08087 0x1143de80050086 0x43c0ba87ba8087 0x278c07282071606))) (q (q (w 0x15944de86c30c8a 0x18dc1548137085a 0x128404980d50d62 0x1a4c3e986910fb2) (w 0x154410687c0808b 0x142b087d50c66 0x1f643e980450f7a 0x10c34886930942)) (q (w 0x2b1a021c03b0126 0xc940554045884a 0x278a055c0430126 0x87c2768041027a) (w 0x1dd40f58167103a 0x1441f855f02b2 0xc6401d80ab0f7a 0x24c19587b103a6)))))) (q (q (q (q (q (w 0xee02183250f82 0x1a4c250851d0fa5 0xc943da87c10076 0x24c21680430656) (w 0x10e0f58af48077 0x170a049c58912b5 0xe0446640ab873a 0x4f620b85b281ab)) (q (w 0x8aa01dc03b0f89 0x24ec235814f8b2a 0x56633c86170cb6 0x210a0f3c2d90075) (w 0x79c3de41ef8ac6 0x16a457241e78f82 0x82e2be85ce83f7 0x83633a83df0e75))) (q (q (w 0x132c210807b07d9 0x2a5212ac5970702 0x5dc3da87ad0986 0x9763e9816702da) (w 0x2aa136c2a914c9 0x158c54740ab8ada 0xc063218aa885b3 0x112164c63b0591)) (q (w 0x10c427340458d1e 0xda6320888086cf 0x13821bec62b1229 0x6a43bd438f8c82) (w 0xf86313891287ab 0x20b21f2c4e31401 0x18ac33443ed88e6 0x28e34880a2881b)))) (q (q (q (w 0x33a072c64101c9 0x191441340cf8c82 0x112623b87f08887 0x1cda226c16b0ed1) (w 0x188422b448d8c92 0x37c31b84c90586 0x15c424644978662 0x11ac32d814e891b)) (q (w 0xc7e18f814f8cf2 0x41a250c2db0075 0x235446984ab0a26 0x130e27687e48957) (w 0x12821fdc4f107f5 0x12863e087af08ea 0x16fc1fa44cb81e6 0x30c0c78a8087eb))) (q (q (w 0x158423587d70e86 0x122c1fa87d90d3a 0x1944cb87b505ea 0x10b43e9817b15da) (w 0xbdc1a987c10c62 0x132c3dd84ed0076 0x63e0f384a10a5a 0x10b4564882504d1)) (q (w 0xd6c09a87b487eb 0x59c0d1870f02ae 0x81423389170e82 0x28dc07888950046) (w 0x1f642b087d703e6 0x10b40c7806b07ea 0x157c25087c10c62 0x13b432181e705ee))))) (q (q (q (q (w 0xec26587bb067a 0x4d625081e7116a 0xec0c7c2df0f5d 0x126c0c289c28943) (w 0x132e21684d30f6a 0xec26e8643026a 0x3401e886689a3 0x21c43f18857151a)) (q (w 0x18b41f687b50662 0x10fc32f81270a5a 0xbdc2af81350c6e 0x1344250803b0f7a) (w 0x197c18b43ed8fa6 0x12864e783ec862f 0x26943648ab71179 0x814233848b0e82))) (q (q (w 0x15e409a8637085a 0x18b41f686430942 0xc5c3da44d18f5e 0x1ebc0b9817f0f76) (w 0xa143658b02862f 0x3fc4a888bd03d6 0x13b43dd84a10af2 0x18dc01d831709a2)) (q (w 0xeea18bc3ed026a 0xfd44e744d180aa 0x42430687bb09da 0x13e4321862d062e) (w 0x29c218bc3ed0d1e 0x16244b5822b0c2e 0x15cc2ef8263117a 0xc5c3ea80450b1a)))) (q (q (q (w 0xfb43478135084a 0xbe418381fa808b 0x1c3c3d4835b0d12 0x1d0439f84a3092a) (w 0x7ee2168467040a 0x2c0c45e81cd12e1 0x13b43dd895d091a 0x12ac3da817f03f6)) (q (w 0x7cc0788a4d066e 0xbdc2af85610fae 0xec21f845f0942 0x4d415486430c6e) (w 0x14b43d780450fb2 0xb7c3de40458c5a 0x197c09389ce81e3 0x11602283ed026a))) (q (q (w 0xfb4022811b139d 0x215c3124045826a 0x49e31b83310fc6 0x4d602284730541) (w 0x7ee08b84510769 0x1bdc15d82710261 0x4c61818a110fae 0xcf412e87b50046)) (q (w 0x20143e280c301d2 0x1ac3ba80f5022e 0x1e543ec84ed0f82 0x1ebc09a843f0fa6) (w 0x11d4239860d0f76 0x19c43114205808a 0x281c21e851705e6 0x8ac1e384030cb6)))))))) (q (q (q (q (q (q (q (w 0xea416682d5059e 0x284410e820f0a56 0x22440138009000e 0x1d1c212826910c2) (w 0x822004c06b0af2 0x28dc40486f30546 0x1c242b881f30c92 0x1bdc1ad87d70e0e)) (q (w 0x243ec820984fe 0x1eb43e28303067a 0x68c0d681af0f6a 0x1eec276820502ce) (w 0x1f4c21f845f0c1a 0x1ebc09a806b08e6 0x1f04318804508ea 0x5b409840098a5a))) (q (q (w 0x30c07487b50046 0x1ac07a8117100a 0x1eec19e84ed0f82 0xc0c10440c381e6) (w 0x68c0d687b50f5a 0x13b419e80c302ce 0x1f0403580f30f76 0x1a3c34987d90f8a)) (q (w 0x11d43d7843f0012 0x4d402284730fa6 0x4d2004c7c10c62 0x11423a87af103e) (w 0x1ebc08d80090faa 0x2609a804508ea 0x11cc01d818f0f79 0x30e23981e6808b)))) (q (q (q (w 0x11cc01d84dd0995 0x1f4c32180450186 0xe2453c4045939e 0x30e49687450f02) (w 0x1f4c01d85bf0b61 0x243e080bd0f5e 0x225411987ba81d3 0x3a43ec864301e6)) (q (w 0x2fc05e87b50f5e 0x11401d80090f82 0x21c458240e98fa6 0x87a08dc009015e) (w 0xc7445e8ad903d6 0x46c035863710ca 0x142af8009015e 0x49a08dc0e9008a))) (q (q (w 0x190c2ff41278186 0x126c0c28131885a 0x15843eb81270f6a 0x46c3ec80c30faa) (w 0x24057843f01d2 0x114002855f0076 0x29bc3da40058fa6 0x1405e87af017e)) (q (w 0x1f0400480af008a 0x240578870800b 0x73444a403b800a 0xec58280c39192) (w 0x2405780050c6e 0x21540614005808a 0x68c3da80bf0f82 0x11cc3d787d3122e))))) (q (q (q (q (w 0x2bc022800508ea 0x21ec11540058012 0x19e2004c637117a 0xf2201dc6170c12) (w 0x106c28c4045886e 0x3a658585048187 0x46e06584391079 0x1152093c5b50bcd)) (q (w 0xe342a981358046 0x74c1b2812682db 0x1094422856d02b2 0x49e34984bb0c92) (w 0x1eec45283fb0a35 0x1f143e98693103a 0x5c421387ac82b3 0x1a4c25d81590a42))) (q (q (w 0x5660b387c50fa6 0x2620b8c3f9153d 0x58609281610846 0x6b629485690a29) (w 0x79e25a84c50791 0x20da102c2610455 0x21bc3fc88090b46 0x242428283910e9e)) (q (w 0xb6c3e0420989ba 0x20fc249420f8f8a 0xd2c16b8b03055e 0x17a2119c1f30c92) (w 0x29fa051c29b0146 0x1f6420887ad1496 0x804104840b0146 0x1a40ee40a383e6)))) (q (q (q (w 0x28c1958319036a 0x8cc3e981f30eea 0x87c2088a4a8147 0x1a4433187d90412) (w 0x7cc32482010146 0x1eec0ba85710fa6 0x28e3e984770466 0xec30d8a3b0aad)) (q (w 0xee0f986490cf2 0xb5c365803304c9 0xc641ae836503ba 0x7cc32481270076) (w 0x15c434987750976 0x1442787cb0146 0x58201dc6f9041e 0x2702051c077032a))) (q (q (w 0x2932093c98509da 0x168c19b855d0c3e 0x119441b87eb0722 0x19243fc880908ce) (w 0xee01d87ae82c3 0x186421c8a0d01c5 0x1a4c25d89eb08aa 0x32c0064195870a)) (q (w 0x83e1e188348413 0x172a119c38b0791 0x139454e425d956a 0x226044809884c7) (w 0x9a630986150d3d 0xe142b98a330cdd 0x114a13fc6350b1a 0xa8631a84b5086e)))))) (q (q (q (q (q (w 0xb5a151c2b30df1 0xf22166c6130c42 0x186422942d58b2e 0x74c4ad847e85ef) (w 0x74c0a742f98632 0xa6c2bc8042829f 0x105428b4043844a 0xc5e05280e2860f)) (q (w 0xc1e4f583070089 0x8cc16a8a231479 0x2052119c4bb0c6a 0x2a6c00442d58fea) (w 0x4f62b6813c863b 0xcc649e85f91379 0x19e21c5c1fd1499 0xcc217bc63505ee))) (q (q (w 0x171425643319012 0xfd630e854487db 0x141428084910fb9 0xc062d283008837) (w 0xef221ec3410d11 0x11461c2806b0aee 0x11fe2bb8385076d 0x2bda246c5770f01)) (q (w 0x1452249c3250266 0xf6c29e44a18aee 0x33422b43db87be 0x35c50544a38872) (w 0xef401b83b28957 0x74c1ae89a2806f 0xbdc256c6210c26 0x1dd431a802513fa)))) (q (q (q (w 0x124c0214025862e 0x11844e644cb829e 0x118643c880901d6 0x119a270c39508c9) (w 0xe5449344e78866 0x13fe13b85ca89fb 0x221a2c3451201 0x1512289c8bd132a)) (q (w 0x1f1228ac1d9071a 0xb7c3e2451d8d22 0x154619e8b008a5b 0x169a2a9c3371499) (w 0x15c42ac455d90fa 0x3844c845898742 0x169e2bf8a528b2f 0x114a2d4c30f1181))) (q (q (w 0x30a255c4550956 0x181c4b140c389ea 0xbb409f812889eb 0xa209fc15f0152) (w 0x89c1248245014e 0x16741d583af001a 0x1814319847113e2 0x57c09f867908d6)) (q (w 0x27ac10640a78152 0x4fe2588659084a 0xf1421d80a71105 0x145c212851b0cb2) (w 0x10dc09f40a78962 0x1f4209fc7cb109e 0x145c09f8005014e 0x1b2c4e740a78962))))) (q (q (q (q (w 0x1654194846a827f 0x1a4c27780a682bf 0x1f4400287ca814f 0x782176c635041b) (w 0xeae10f82170a72 0x9bc2dc86f10085 0xec41d58057011e 0xd741b281d303d6)) (q (w 0x192433c86750652 0x12c442f83c70c0a 0x67405386930cb2 0x41a021c1af0362) (w 0xec415883ab00ae 0xd940e981eb05ae 0x19e433a832906ba 0x273c02182ed10be))) (q (q (w 0x29c34986590962 0x273a021c1af033a 0x10c053c6930eea 0x12ec34984ca8087) (w 0x14ec17b42ed8c6a 0x1a4c488832513da 0x100c3a942f78976 0x1a4c1838195082a)) (q (w 0x8cc1e186350976 0x656021869305ee 0x273c176802507c5 0x6540d484bb0d26) (w 0x20fc1b64025814e 0xc94099865b0467 0x654012885d158a 0x963e586930976)))) (q (q (q (w 0x8ca099c39b08e1 0x20fa0cac2af0596 0x32119c36d05e6 0xb2e122821700c6) (w 0x8cc4b0835f059e 0x27fc09587750cee 0x654082804315d2 0x5c12542ed8d26)) (q (w 0x19ac00bc00d0392 0xbcc165846a85e7 0x20fc1b68961059e 0x41434982ed0cb6) (w 0xb3c165801685db 0x181c119896106be 0x4ac3ba819505da 0x2ba434989ff01fa))) (q (q (w 0x9ba00bc1050086 0x11c41e48407080a 0xf22095c4bf0a16 0x145c0cac3fd07be) (w 0x16242dc423388e2 0x23c1e4826f0b26 0x1b4c095823309e6 0x7ac16b861f0256)) (q (w 0xd741b281d3095a 0x1dd43be8105002e 0x192c021869315d2 0x10e20285e4802f) (w 0x5c01280050fa1 0x962798132802f 0x273a047c4f31355 0x6bc0534017802e))))))) (q (q (q (q (q (q (w 0x15dc4e74017802e 0x10a414b80a0814f 0x116424384ce8257 0x1f7a099c63d08aa) (w 0x1efc1614233881e 0x9be15982f50616 0x19214bc30300c9 0x2041b742c3860a)) (q (w 0x29408342cb8352 0x6760ce888e820f 0x14c422a848b0ccd 0x130450a42ed86ea) (w 0xbde1fb885285e7 0xc1e2a783970a99 0xdca194c6990a35 0x114a1aec36f10d2))) (q (q (w 0x6c1db435f8c7a 0x14f412283df03b6 0x35c22c43659172 0xeae06c89da872f) (w 0x248a044c0510111 0x1a9415e85fb0c02 0x91420043af8c52 0x4d21d8c2250472)) (q (w 0xe145054135804e 0xfde0d288c487c7 0x19ba143c2870101 0x17ec37d43e387c6) (w 0x131c25b83c88803 0x10e431e8982880f 0x1e6420082bc882b 0x27e43b387650d66)))) (q (q (q (w 0xe5a200c57f0c56 0x12dc22b4397870e 0x11ae31e84a28877 0x121e1e183c7099d) (w 0x171a251c4dd1285 0x195449e44ad8752 0x1c5c38a86e509b2 0x12fe00380e28963)) (q (w 0x265a174c56105d1 0x132e24c8629085a 0x2024183c4b1060d 0xa1c3b644b190f2) (w 0x74c04942878dc2 0x104445040938512 0x24e348809289b3 0x17f423883910a99))) (q (q (w 0xe1c1da450b8856 0x15c1cf847e8a37 0x10e4065845a8a73 0x112222dc639070a) (w 0x45a29dc499085a 0x21242e4454d8342 0x164e2718a128b13 0x12fa2cec64b0049)) (q (w 0x13cc1e4400b8016 0x2041b544bf89de 0x127c31585a889e7 0x1fec49545a98c9e) (w 0x2a40a545b18fea 0x1f9428880ea8297 0x16ce019800c8a23 0x8122dcc0a50032))))) (q (q (q (q (w 0x222102c2eb0476 0x61453140898842 0x46008837a830b 0x69e0d384bd1529) (w 0x8ee32483a31595 0x75429f82470581 0xbbc052886485d7 0x14a432480ad0c46)) (q (w 0x8aa056c63b0552 0xaa429481f905d6 0xb1a0fcc0ad0c76 0x18ec0ea853f048e) (w 0xbac11b822a85d7 0x2b40fc8557014a 0x2b615485290c92 0x2b7c2ac81fd0019))) (q (q (w 0x2b429486490592 0x19241d38aca815b 0x2b62b480ac83f3 0x166a11bc4c50cf9) (w 0x22da175c63b03aa 0xbbe31d896111de 0xdee06480db0019 0x116422984b70015)) (q (w 0x35c00643a7886e 0x96c4184421818e 0x12e41e4425b93c2 0x48c0b2459b895e) (w 0x170e31e885882cb 0x145206ac63301a9 0x18ac32945158c76 0x8de31a82368b8b)))) (q (q (q (w 0x1942177c34905dd 0x1a440a745c78c52 0xbe634882f8829f 0x49a265c4730995) (w 0xf3c37741278c86 0x12ae31c84aa8b93 0x2982285c5f30a15 0x5ac06045cb88e6)) (q (w 0x58632181608183 0x27d20b5c49f1019 0x173e23b84dd0c86 0x2222efc96105ad) (w 0x32c50d407b80f6 0xe3455585428113 0xb21c6c63903a2 0x1c041e0402d8532))) (q (q (w 0x150e40486ec8783 0x271a2f2c8891469 0x12cc24445f5897a 0x12bc4f54125824a) (w 0x18c53d44b3886e 0x17ee0e882208bef 0xd922fec5ed119d 0x18e429481ad070a)) (q (w 0xe04570853c86cb 0x18063058a6c8bff 0x45a0fdc57303f5 0x1b043c4460581a6) (w 0x118e32184628c1b 0x233a30ac0631301 0x186e19e817b09c6 0x188e30e89bb1415)))))) (q (q (q (q (q (w 0x189629e83e71171 0xd922fdc0630bf5 0x1e144ad43658ad2 0xa6c19286370126) (w 0x18de426878e8127 0x1f0217cc2f90ced 0x1094573463f91de 0x193619287c08c8b)) (q (w 0x1b1a328c49b0f99 0x111c36b882b0b82 0xd1c0b245c18932 0x24f20b2c7930526) (w 0xaa451f42938e16 0x235c2fc88c28ca7 0x1d444158629061e 0x1b52331c4990a0e))) (q (q (w 0x1264223466988e6 0x6f632781bc8cd7 0x4c2336c4dd0995 0x17e446741318932) (w 0x492338c4dd1386 0xe7c1d9412589e2 0xfc01a83b489e3 0xfe0f58522806b)) (q (w 0x17ec30a85f70b41 0x273c14d857913de 0x16822fbc4250d2a 0x6744e745fb87ce) (w 0x17162e28852833b 0x18da30ac9410f81 0xc963488493064a 0x124e23581350019)))) (q (q (q (w 0x18de24c849f0f65 0x88e11187030685 0x23721a1c8090dbd 0x19d623b862b017a) (w 0x140233bc0050f9d 0x237c23246798d16 0x271c044800c88cb 0x1a261a482788d07)) (q (w 0x2f439585c10685 0x10b431884730cea 0x231a1a1c64f09ba 0x15fc31387f50ff6) (w 0x1a2e45f87388b83 0x1f222f2c4250bc9 0x1682349c6290c4e 0x1fec4764247848e))) (q (q (w 0x1a6e2bf86270fea 0x1f1a1bec37d0b89 0x10dc21d45c58cee 0x16c417685c08877) (w 0x186a176c7fb0afe 0x2e436b45b18c9e 0xc2c04a40b9894a 0x38409a8a6c8b83)) (q (w 0x8f403f41359136 0x27ea03fc09f0132 0x25a226bc4d70922 0x202c47e46778532) (w 0x222352c6ed0d3f 0x103c25846a7897a 0x15841f088130f22 0x149432085a50afe))))) (q (q (q (q (w 0x162418344b18c9e 0xe3c258849d09f6 0x158429286410dda 0x173a183c57f0c9e) (w 0xc1a258c64f085a 0xe1c53343078b4a 0x173e26489c689f7 0x1f02358c23f0e51)) (q (w 0x158447d43238646 0xc1c40586b48d67 0x17e441043078c4e 0x1b1e06988408d83) (w 0x116209bc1370f81 0x14d2365c6070c32 0x12aa117c583045e 0x37c3e044ab870a))) (q (q (w 0x34606887c081bf 0x1f022d8c6410b61 0x181c16942ad855a 0x57e348815e85a7) (w 0x18a439a879d11cd 0x1b4c367813a8da7 0x71c3e046e5894a 0xb0616087c0838f)) (q (w 0x1f02162c2c50f81 0xc843e046ef8fc2 0x36606c87c08643 0x1f02163c2c70f81) (w 0x1f8c3e042bf857e 0x38e15980e28de3 0x1f0206dc0db0f81 0x3143e040c98192)))) (q (q (q (w 0x33606687c0818b 0x1f02070c0e10f81 0x18ec3e0463d8c7a 0x7360e687c08c77) (w 0x1f02154c2a90f81 0xc6c3e042ab8556 0x73e0e787c08637 0x1f020eac1d50f81)) (q (w 0xacc0ed41d983b2 0x78615981e083b7 0x1f02197c32f0f81 0x1ee43e046f9902e) (w 0x1c0646a87c08df7 0x1f02196c32d0f81 0x1e7c3e0470392ce 0x1c2e45e87c08e0b))) (q (q (w 0x1f02389c9510f81 0x26443e046bb8d76 0x1ca64b887c08e2f 0x1f02392c7250f81) (w 0x93c3e047319252 0x1cd648887c0849f 0x1f0239bc8650f81 0x26743e0473b9022)) (q (w 0x1d0e4da87c08e7b 0x1f023a2ca190f81 0xbc43e045878b0e 0x1d1e4fb87c085e3) (w 0x1f023a5c8070f81 0xacc5054763943a 0x1d9e4bf87c08ecb 0x1f023b4ca410f81))))))))) (q (q (q (q (q (q (q (q (w 0x1d643e0476d9536 0x16602c87c08eb3 0x1f023b7c9570f81 0xacc073477590b6) (w 0x1dee44587c081cf 0x1f02136c26d0f81 0x112c3e044d389a6 0xc5618a87c08897)) (q (w 0x1f023becadb0f81 0x125c3e042318462 0x1e0646987c0892f 0x1f02164c2c90f81) (w 0xacc01d43ab8756 0x2600487c08077 0x1f02134c2690f81 0x144c3e0448d891a))) (q (q (w 0x145628a87c08a27 0x1f0218ec31d0f81 0xacc18b426f84de 0x4ce09987c0862f) (w 0x1f02235c46b0f81 0xacc120435f86be 0x105620a87c08483 0x29122e1c5c30f81)) (q (w 0xbbc3e047858566 0xbae17587c085df 0x1f021d3c2b3074d 0xacc005437b86f6) (w 0x165e2cb87c08017 0xd92056c0ad0f81 0xacc31143658566 0x180630087c08c47)))) (q (q (q (w 0x1f023aec75d0f81 0x124c3e046538ca6 0x24e04987c08927 0xf8a192c3250f81) (w 0x4d43e043e38566 0xace15984aa826b 0x1a5442281fb0775 0x320fdc1af084a)) (q (w 0x1a6a255c0511492 0x171c0b1885306ee 0x1ed20b1c57f0ff6 0x296c29045c78352) (w 0x23e047812d11f2 0x122c25289e70f95 0x193c47e86650faa 0xfae1f583f4825b))) (q (q (w 0x764070802908b2 0x18421fac415001a 0x33a22cc40b0822 0xf741e4461189ba) (w 0x26fc44e4485890a 0x271c104469b893e 0x35c12085448f0f 0x90622984550c3a)) (q (w 0x1fe458181270f75 0x17d43da41279012 0x1d4a3c4c105001a 0x5c3ed47618ec2) (w 0x4b419380ea8f17 0xe843eb83910c4e 0x4b42fb87d8825b 0xc3c4f387d5002e))))) (q (q (q (q (w 0x343c587890ece 0x192c0068761020a 0x1eba096c0fd020a 0x343a4832791c6) (w 0x10d4082837f06be 0x1a621afc0fd025a 0xef40d9809b0bba 0xca204dc5170a32)) (q (w 0x26c21284270366 0x7c09482290122 0x115427784890032 0xe1c51083c90c0e) (w 0x40c2fa874913fa 0x10d43258025020a 0x341af80fd025a 0x221200fc0fd020a))) (q (q (w 0x16741e440918c9e 0x7c25c84af086a 0x26e00287da803f 0x4a6314830f1319) (w 0x24e2096c1af0461 0x15cc29e41b382de 0x1502114c3810b1e 0xef2194c577039e)) (q (w 0x151a1afc573083e 0x19cc2cf44898d3e 0x15141248028895f 0x394236402983ae) (w 0x114405a87c483af 0x1eec27681d68493 0xb5c54b81e30fae 0x1f6407989610fa2)))) (q (q (q (w 0x10ac31086130492 0x15a42b9855f086a 0x340148391077a 0x1fcc1da839f0842) (w 0x18e41c2861d1472 0x145425782c683af 0x285c01481d703b2 0xf0c1cf8421001a)) (q (w 0xed430e86210c72 0x28e43f983bd0ae6 0xed42b48a69070a 0x1fcc21a8385077a) (w 0x18ac4d740299472 0x1eec19b816a83af 0x76c11280f303fe 0x127c0eb857d0a8a))) (q (q (w 0x1f5c3ec862b061e 0x15cc3ed87d30f6a 0xe1431c80d70eca 0x102c30e86210c26) (w 0x1f4421b802914ba 0xf74267416b886a 0xacc2b4816a83af 0xa452e81d7142e)) (q (w 0x107c133416b886e 0x18e4250882f0396 0xa421b861d070a 0x2d42a687c483b3) (w 0x28e43f9816b01a6 0xff41e440b583b2 0xacc1dc83dd02d7 0xe140ec80b50abe)))))) (q (q (q (q (q (w 0xa451c87f3086e 0x20bc0ca83b8816b 0x18741c286390aee 0xa451c87f3086e) (w 0xee406a816a832b 0x90411b40d58c3a 0x18e41e481e707be 0x19f20b5c4370c32)) (q (w 0x17420ecc6390482 0x7fe2d284dd12ee 0x1eb43da818304fa 0x1ef43e987d90fae) (w 0x8de24584c90fa2 0x76621a861903b2 0x18441f981e312f9 0x202431086130b4a))) (q (q (w 0x1eb413e85d30eee 0x1ef43e987d90fae 0x10640ec857d0fa2 0x157c2b9856902d6) (w 0x10d41c280b501aa 0xa452e840b0fe6 0x2d60ca8a39086e 0x112c3e2818d03fd)) (q (w 0x122c205823703ae 0x9f43eb87d30fa2 0x15a43de87d90f5a 0x10641fe83b90abe) (w 0x1d141ee83c9082e 0xa452e8195016a 0x188421b84350fe6 0xf22014ca39070a)))) (q (q (q (w 0x12cc25c8a5d110e 0x3402a89eb070a 0x18e401483971472 0x3561cb8894816b) (w 0xc5a014c0290c72 0xf2421b866f0032 0xee41d983dd082e 0x5ae2b98029070a)) (q (w 0xe143fb82a10791 0x1a54322418d945a 0x19bc00c806c832b 0x65428f86230362) (w 0x15cc01483851366 0x1b634a8723084a 0x18c00c86230cdd 0x8540ed4195870a))) (q (q (w 0x75e271881a8363 0x1f4c3da81810d36 0xef420587af0fb6 0x15cc01483850032) (w 0x634492801f14ea 0x121c03688e2831b 0x6340b5806d8752 0x128a0ecc0290f5e)) (q (w 0x166c3e984770302 0x18ac18781d9073a 0x1ebc0b5848b0fb6 0x6343e887b50052) (w 0x84c0d885e283b3 0x107c011840514ce 0x9fc2c681e70076 0x15cc1c281d90542))))) (q (q (q (q (w 0x6343e8802902d6 0x6b4566806c8047 0xa41c287af0046 0x133a011c18d02d6) (w 0x187402b82290e46 0xe9c337827f07c6 0x18e401180070016 0x2e2b98029070a)) (q (w 0x187421c816d01c5 0x18e4005845308aa 0x2e2b98029070a 0x8a402b89a70791) (w 0x187421b8765001a 0x18e4229890b0112 0x8e0058573070a 0x1d9400684170a71))) (q (q (w 0x15cc1c284390792 0xf2420b84f080db 0x1b4104866e8113 0x8c26384b70112) (w 0x1b61c285730016 0x12dc036819506bd 0x15cc1c2800b0046 0xb2430e873a8017)) (q (w 0x10542b98adf0047 0xee2036c3850016 0x8c006806d0066 0xe142b9800b082a) (w 0x16440ea85408017 0x1dec0fb85de8047 0x127c251406d8552 0x34546887e8113)))) (q (q (q (w 0x63622d816b8402 0x30c1e482550d31 0x1eec25984bd034e 0x5cc3e987b50f5a) (w 0x1f140c5817f030e 0x59c01487af0016 0x340538036832b 0xe1431c85f50d4e)) (q (w 0xde3e984b314ba 0x3417580350bbd 0x2974014838501c6 0x15a41d440358966) (w 0xd4003816d0ea6 0x188430e843907f6 0x115428c80c30c26 0x59c1c2863908a6))) (q (q (w 0x1f4c2598a5d003e 0x1eb40b487bb032a 0x1ebc01b87b502fa 0x1e141f540358052) (w 0x26c404c82990cde 0x1c02e809d07ea 0x5640b383850c72 0x12cc52e819506a6)) (q (w 0xd42cd808d0016 0x1eec0be87ad0fa6 0x1ebc01b87b502d2 0x29450f405d8052) (w 0x1fc028800d014b 0x12e42cd808d00ba 0x5f43dd87ad006a 0x297401b87b502d2))))))) (q (q (q (q (q (q (w 0xa43d787d30966 0x32c50f403582ce 0x100c25583b4806f 0x1064046819102ca) (w 0x1a0c03d804480bb 0xdc02e840708a6 0x6540b383850c72 0x5d43dd81890f5a)) (q (w 0x1ebc01a81810f6a 0x202441b40358052 0x180433740378ff2 0x18c00d80190546) (w 0x17601480a50b66 0xbd43ed849f0bdd 0x11dc15487ed049e 0x139c354407b89be))) (q (q (w 0x106c103804901ca 0xdc361874f021e 0x334006802b0b4a 0x2a5c26f807b015e) (w 0x159430a87b508ee 0x273c3e98b0f0fae 0x1ef415485970c72 0x165c08087d1015a)) (q (w 0x1ebc00587d90552 0x17418a80350052 0x14a42b486248093 0x1dd422a407b8fae) (w 0x3c201ec385007a 0x1ebc02487c50aee 0xf7c45d407f8052 0x2c1c28329091a)))) (q (q (q (w 0x23429687bc811b 0x1ebc1c2807f076e 0xf4024805d0052 0x1f14014818e807b) (w 0xf9c45d40498092 0x1ef42bb8329091a 0x2c1c2803d0092 0x169452b403d80ba)) (q (w 0xa8a024c47709ba 0x29741de807f8aee 0xa41c287d30966 0x1eb2046c03d00ba) (w 0x296138827d07ee 0x29e005839d06c9 0x211a024c6410091 0x3ec20587bb09c6))) (q (q (w 0x51406e83b5014a 0x1243e88a750736 0x1f5c2b286410b4a 0x1f641c287bd014e) (w 0x17401a80290f5e 0x122c3ed808d007a 0xee2052c00b080e 0x1f5c02487d10736)) (q (w 0xe1431c88b90a52 0xd401487af0fb2 0x122c3ed808d00ba 0x29e263800b080e) (w 0x29c2bb80a5064d 0x1f42052c03d0052 0x1ec02486ed03ae 0x1ed444e87911012))))) (q (q (q (q (w 0xe1431c848b014a 0xa43d7800b0fb2 0x1f6c046803d006a 0x193c26e87fe8093) (w 0x1ebc23b87db0c56 0x3741c682a280f7 0x127c3da845b001a 0x17fc2be83a300f6)) (q (w 0x14a42b488b90a7a 0x17401a83850c72 0x1f4401e87db0016 0xa4046804913ce) (w 0xa4151803c80f7 0xf7c1d4847e814b 0x15dc00588bb0786 0x29c55c8b02814f))) (q (q (w 0x1244f3805d01fe 0x1122052c0a500f6 0x30e24e858511d6 0x43c50086b70099) (w 0x1274364874f0e3e 0x139c4e187410ff2 0x400184330162 0x623b848f09be)) (q (w 0x11dc55687fd0185 0x150c3a7400389be 0x1f5c00587d90fb6 0x2943dd84df00f6) (w 0x1244f387d1011a 0x1ed414c818c8163 0x2c450088ff0f5a 0x2c3ec87db001e)))) (q (q (q (w 0x2943dd84df08ee 0x1244f387d1011a 0xf4151857711c6 0x32058c0290f5e) (w 0x29c3da8ab908b6 0x1a8c232802b093e 0xa8c26f805d0a12 0xc38f82dd0002)) (q (w 0x1f5c26d803d0c56 0x1f6c05287bb091e 0x23423b800b0fb2 0x1ec54b80290f5e) (w 0xd402489e70fa2 0xc6408840018162 0x7ac0e5822a8007 0xd641f81dd0442))) (q (q (w 0x79c1cd807f0771 0x174014838513ce 0x5aa024c001007a 0x1eb4016829903a2) (w 0x169401b874f1072 0x196c1a280a909ba 0xa8c2bb8003006a 0x23423b805d11c6)) (q (w 0xec3eb800b0fb2 0x401e80490fa2 0x2342001c0290f5e 0xc41e5402d89c6) (w 0xd649a809a8063 0xb1a01bc5c10135 0x29dc285403d8e66 0x58a024c5a50bf2)))))) (q (q (q (q (q (w 0x9cc13b805d85f6 0x2a2c075407b8f46 0x1d7401f832c80ff 0xfe58180db0de2) (w 0x12a046c64b0d99 0x1ef2025c8fd1016 0x19443db40a58efa 0x60c28340a78c6e)) (q (w 0x1b044cb40b18822 0x37611087bc8187 0x1fb2071c323057d 0x1ef2072c6090c3e) (w 0xa241b940eb839e 0x34407140f18d2a 0x31415682c481a3 0xdbc1558868818b))) (q (q (w 0x684068844b06e6 0x16602c87ac81a3 0x24c2071c24f0fb5 0x190c239842d0932) (w 0x11cc2d340fb89ba 0x1f2c3ea84dd02de 0x1f4c3ec87bb0f6a 0xaa439b83ab0c76)) (q (w 0x1f2088c0e3130e 0x841d683e90cee 0xbc411387630292 0x68415f80d106ba) (w 0x8612781110d2e 0x275c08b801b1125 0x3cc01081af057e 0x1f4c07d87ca8043)))) (q (q (q (w 0x34624c89d080fb 0xa7c21488ab1129 0x5bc0bc87b50f5a 0x1f43e586f501a2) (w 0xaa41d587d30f76 0x3cc4c3864308be 0x11cc3e5407d8042 0xaa41d587d301a3)) (q (w 0x4b4071807d130e 0x257c30040218042 0x1f631e845508ae 0x3b2071c0030fa9) (w 0x5bc25140fb8e86 0x18a417a80f30f76 0x261c239864d0fb6 0x18dc01083230f6a))) (q (q (w 0xc8c32687db0fa6 0x12b2088c7cb0042 0x4cc392806d090e 0xa4134807d12be) (w 0xc8c326898708be 0x258432987590c7a 0x44431f86890642 0x1a92014c2a90042)) (q (w 0x1f5c45387d50506 0x18fc11886890fb2 0x19343ed82f5130e 0xa40d782a90042) (w 0x8407a874a8043 0xa602987bc8043 0x1a6a029c64f0251 0x13744c3406d89c6))))) (q (q (q (q (w 0xc3c24f866680fb 0x4b610e87bc8223 0x32099c6291289 0xc2c499405980b2) (w 0x1eec0bb8058828b 0x3cc07a80ef02ce 0x1c0c051814880b3 0x62c3e940a380ee)) (q (w 0x27207ac0590f5e 0x97c581808b084e 0x1dc3928098813b 0x108c01f80db0e2e) (w 0xb3430781251606 0x22c04e82d70a46 0x28a01fc2a906a2 0xfc1968b0301b6))) (q (q (w 0x1eec0b987ae807f 0x3d402c8167007e 0x1de02c87ae807f 0xfc03b81870f59) (w 0x1ed40bf87ae807f 0x19f201fc059007e 0x15e43de405985a6 0x2661ff848480ef)) (q (w 0x26a04ec3550135 0x19b404d40a38cea 0x3d631e813481b7 0x26a04ac0950135) (w 0x69414341259566 0x526265809a826b 0x26a0acc64304b5 0xaa42ef41638a76)))) (q (q (q (w 0x5ae1a1809a82cb 0x26a0b6c6290cd5 0x127c0d941738cd2 0x5fe182826e82ef) (w 0x26a0c1c4dd0b95 0x190c33841318262 0x63634882f8830f 0x104a0c8c6410525)) (q (w 0x4a43cd842d08e6 0x1ef2094c09b0c9e 0xa3c3de4195851a 0x6b614887bc834f) (w 0x1ef20d8c1c90f79 0xa043de41b3838e 0x72614c87bc838f 0x1ef20e7c29b0f79))) (q (q (w 0x15ac3de41d58aea 0x76e2bb87bc83b3 0x1ef20eec56f0f79 0xa743de41f78ae2) (w 0x81e14287bc83ff 0x1ef2034c0690f79 0x17c3de406b80d6 0x16e02d87bc80bf)) (q (w 0x1ef202bc0570f79 0x7ac3de41cd839a 0x7b60f687bc83d7 0x1ef20fac1f50f79) (w 0x72c3de41f383e6 0x7460e887bc8397 0x1ef2031c0630f79 0x8643de41f183e2)))))))) (q (q (q (q (q (q (q (w 0x84e10b87bc8413 0x1ef210ac21f0f79 0x8040ef42178436 0x806100857a83bf) (w 0x852048c6410121 0x7cc2ac4219839e 0x8764b084f28437 0x86a10fc2a90755)) (q (w 0x7ac040421b8c92 0x8a600d89248443 0x4b452681b112c1 0x8de2ed82668463) (w 0x9063da8b0511c9 0x6b60d682070455 0x6463d487710321 0x9260e883891611))) (q (q (w 0x1e1a127c00709f5 0x10d4264883d020a 0x9c437b87ba84ab 0x7c401982131606) (w 0x17e02f894a84b7 0x87212fc8050e99 0x84c05081eb00f2 0x7cc0b0421d8392)) (q (w 0x97c014800c84cf 0x9a60e882088053 0x21ba137c407138d 0x85213bc3a303ea) (w 0x734329427f83e2 0x7fe0ff80dc8503 0x1002141c9fd062d 0x1e0a142c2b7056a)))) (q (q (q (w 0x190443c88090092 0x8ac15782308093 0x4b40ca81c703c2 0x8c60fb81f3042a) (w 0x1de2143c99b04bd 0x3ac3b4428985da 0x7cc0ee8214851b 0xb5c1028208851f)) (q (w 0x7fe02d81fe8523 0xd344188ac105ed 0x190429285ad0d0a 0x70429a42938c9e) (w 0x162c2ea862b0b16 0x10a14cc62b061a 0x7ac0b2404387fa 0x8620b2c3210c7e))) (q (q (w 0xa6e02b807703e2 0xa214ec0170f85 0xa60d780ef00be 0x72c03c81a70495) (w 0x8fc12280dc80bf 0xcbc0d986fa834f 0x11bc12f41b390aa 0x17a0d1c1a300d6)) (q (w 0x76c124405f8b32 0xdd430f803c8397 0xf631d85410a7e 0x20ac3fd88f102d9) (w 0x66407d416d8932 0xb3c102821281f7 0x8160e489368333 0x1a410282210429))))) (q (q (q (q (w 0x1a406e42218392 0x71c165423f8392 0x7ea124c1a906e2 0x1dc03581af0bca) (w 0x10b40bc89c2835f 0xaac16041fb89be 0x76c0e880dc84bf 0x90c4b042a380c6)) (q (w 0x72410e82050142 0x16b421e8852843b 0x16dc1ed83c8855b 0xabe2f485e10c2e) (w 0x38e3eb856101c5 0x85a02fc33300bd 0x3408681d112de 0x76429481f9022a))) (q (q (w 0x4360f9864b0c66 0x115a10bc0f71461 0x7c3e542b38506 0x163415742b7894a) (w 0xc40c842af936e 0xa0c2d542c1819e 0x24fa141c635086a 0x3f408642c7838e)) (q (w 0x75432c82ae821b 0x14740a781cf136e 0x7cc06787d6829f 0x122c14140cf83c6) (w 0x23cc10542af84aa 0x7443aa827100b2 0x10441f282a30712 0xcac11087ad0202)))) (q (q (q (w 0x169408187bb0c66 0x76c3ec810d0fae 0x28a402f89d280b3 0x169402c833712c2) (w 0x1eec3eb84e302ea 0x1f142458103021a 0x1ed43d7877f042e 0x1f6415787cb0936)) (q (w 0x69410e40598fa6 0x102c20887ad1496 0x82e0318a8c80bf 0x886118821d81fa) (w 0x195c2c182510581 0x3a4514874f0eae 0x16942828823028e 0x1f5c02f80e98ac2))) (q (q (w 0x17e3ea87d90442 0x75c08187bb02ea 0xcac3d7877f00b2 0xabc3e5849b0f6a) (w 0x80c10b87c50fa6 0xcac0e7808680b3 0x16428e820302be 0x1f2c24d87b50916)) (q (w 0x85c3e287d3055e 0x122c4e3810080b3 0x12643e5849f0f6a 0x16602c87d30fb6) (w 0xa8c2a08195046d 0x3f400681d10712 0x21e0ed81050a32 0xe9400685bb04d1)))))) (q (q (q (q (q (w 0x86c0fc80fd0aae 0x51e325852903e6 0x7e61c0821d0779 0x5c3ed82b70f69) (w 0x86e02c82170f8a 0x21a0a3c1d9028d 0x1f140d480170916 0x16244514087842e)) (q (w 0x102c04685a50ac2 0x88428c83c90fae 0x1f542bf8a0905e6 0x1f6c3ec848b010e) (w 0x85c3e281a9002e 0x76c20e81f8810f 0x27e2046c087097e 0x24f415c87a30fea))) (q (q (w 0x15fc11087d70d4a 0x21c26a808d0faa 0x1f6c315864f0436 0x16410b87c5002e) (w 0x171a043c2030fb2 0x10943e58521094a 0x5c3ed848b003e 0x85c3e280870d2a)) (q (w 0x6544b0405980b2 0x3dc02c40878dc2 0x2364f387d480b3 0x882086c10d0441) (w 0x75c06141d9828e 0x1f6402c86410b4a 0x1f4c3bf80b70302 0x30e3e586310f5e)))) (q (q (q (w 0x7643eb87b50506 0x117c183808c842f 0x1f643eb87cb00b2 0x1d424086b8811b) (w 0x104411a80130272 0x272c1d786cf081e 0x11e436986630dca 0x85c3ed830f011a)) (q (w 0x6043ec805903b2 0x1ebc3da80b70fa6 0x264031851a8027 0x192c4b684710202) (w 0x30c21a84b5098a 0x43400987b50fae 0xc18387d480eb 0x16422f87d7011b))) (q (q (w 0x1d426687db03b2 0x4e3ec87d30026 0x17e4404893d0fad 0x17c4cb874f028e) (w 0x1f6402c84e30b26 0x1eec0ba80bd0c62 0x9543e5877f0206 0x4c3e987af0656)) (q (w 0x193c27189988027 0x16422f808c80bf 0x17a03ac7d70fb2 0x1643eb80750efe) (w 0x40c3dd81750fb2 0x1ebc00987db03b2 0x28ac0f340138fa6 0x73c0a781d50b1a))))) (q (q (q (q (w 0x17e31a83530a3a 0x2a4c0f589610549 0x1dc21480690432 0x40c034c1b5039e) (w 0x1d61a9851d12b2 0x47c1e880c10e4d 0xd0409c813b071e 0x1a6c4e486cf1012)) (q (w 0x1904271879d0f22 0x1eec187889d0c9e 0x1f5c03a87db0206 0x60400985bf00b2) (w 0x1ebc3da80b70fa6 0x824082822880eb 0x7740f9828f011b 0x1d600981cf00ea))) (q (q (w 0x50412581b10201 0xdb44b0815f0b2a 0xd4c195851d12b2 0x26603a8013039e) (w 0x30e17e830d0dd1 0x168c23d841f0bc5 0x19041c78821055a 0x1f54110867f0fae)) (q (w 0x251418682fd039e 0x193c31587ff0afa 0x43603b84e300b2 0x73c08682a30201) (w 0x5d42c9874f1012 0x43602c81030f76 0xe1c1e3839b0dd5 0x1dfc080826f00c6)))) (q (q (q (w 0x1d404c87db021a 0x238c3e987af0026 0x167a009c2030f5e 0x76c15185410d62) (w 0x3403ac38903a2 0x266179810501fa 0xa4a086c0630395 0x27e42b083770382)) (q (w 0x8842bf87d705d2 0x4020a0c62b0faa 0x90408e8141021a 0x21e440488d90272) (w 0x1e743c887970d9e 0x39c187805302d2 0x5c3ed80590f6a 0x7c3e580bd0fb2))) (q (q (w 0x4c08187bb0f5e 0x1494142804881cf 0x1ad43eb87910ac2 0x18ac02c87d50442) (w 0x7e2024c64b0c9e 0x76c04c84bf0a1a 0x39c0d4808f0092 0x1f643e280170fb6)) (q (w 0x4c00f87cb017a 0x4fa00fc2030f5e 0x28d2024c1dd03e6 0x3403180dd120e) (w 0x23e07e805980ee 0x7c04cc1cf0536 0xb6c10180130f8a 0x5bc03640138f5e))))))) (q (q (q (w 0x4e07b8012803f 0x64c0ca834706dd 0x21c124406d91c2 0xf4c29940878352) (w 0x39e1f685c907b2 0x6442fc873f0b99 0x43626e839300fe 0x11641b5808b03a5)) (q (w 0x5c3e9834b0336 0x1340e185368117 0x110c08783950022 0x60405b86b70e22) (w 0x18bc04d80e70e3e 0x1d7c361810d0a4a 0x20e42d287770466 0x11dc26e83310e9e))) (q (q (w 0x1f443ed80170fa6 0xd9c0cf40118026 0x1e9419588af040a 0x4424883010f6a) (w 0xcc43a788390f5a 0x83400187d50c86 0x5c3e984dd08ee 0x80c00987d10fb6)) (w 0xec10687d701c6 0x4c3e887af0fb6 0x118f8a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16913309909),(1,1876181),(2,16979255381),(4,9445872497402972569652),(5,16175112405),(8,5608368706890146250805),(9,1761333),(11,16980385985),(14,1843241),(15,4612122911575264976925),(16,12953264180),(17,8892375604548789968948),(18,1108009217821393103),(20,1013427027099983912),(22,1720439935351611423),(23,2535593389368158013299577647177748),(24,2619698892536864374823),(26,391859901187743773),(27,391859901187727385),(29,1139537709519003701),(30,56496977043998782560935649323785035828),(31,4362502177),(33,9445818463005751959728),(34,117112150016204),(36,8892371098748796837928),(37,37783101282029215551029279),(39,3449191),(41,1711436583582212125),(43,9195020328),(44,8892344050210984476712),(45,79723788017704),(46,567611759503729303636746327263151112175660),(47,9335137994715606556712),(49,9195003944),(50,436884902009806879),(52,42540427911501837708159175182490206248),(53,10268778536),(54,9445602263832137539624),(58,9298240002967955611688),(59,16175145000),(61,63639325879209188550503830646048661553),(62,10268450911),(63,4501514517374651056198),(64,106115557081245),(65,108203214755541699464142895),(66,37782141889192951520952351),(67,1153045212618268712),(68,309520072249178607870491754525),(69,626455997043168890966871253073),(70,8560257620889281044520),(71,8892344071653474484264),(72,945823972746265074029241401375),(73,1139543209829343284),(74,391859900852183065),(76,1085491219684401192),(77,8322211925),(78,436896998315573313),(81,12544222867120810532889),(82,125906698272808),(83,1135023664799686749),(85,132506654990502),(86,15504023604),(88,106389641527147773028442129),(90,125909182619801),(92,309521886043736398337828691993),(96,5760432131980570209328342092644369),(97,1783494176009527342),(98,1098968479300739124),(100,86321663205428),(102,117107988783156),(103,15237762768151247568936),(104,116554742833239),(106,134154714497177),(108,117108257234996),(109,436896998315261972),(110,1044931881580167208),(111,117108525670452),(112,117107988668468),(113,126458132308073),(114,124807187431476),(116,2292167331389687583249103782740000),(117,125905154768936),(118,10671562884),(120,8892344059559652221088),(122,120960574332980),(125,123705729687604),(128,1761412),(131,963857191877648518),(134,279805884750290118564496728143),(136,14020088505352818434077),(138,74357793388417197140197542),(141,139102516387987),(144,1761304),(146,12986944728738264948768),(147,1860059219777740865),(148,436896998315434013),(149,8892109854234201129096),(150,1044926384022028328),(152,436897548205727776),(153,309514329667067996545304756255),(154,140750441652369),(155,1098981675117879348),(158,1153054011261837488),(162,37782178872765187256197140),(164,3579091736499086163988),(165,8117288054694178087052),(171,3547423),(172,1720443783441211439),(176,15238051027663786278999),(177,4353868498393769435161),(178,1107991623889223720),(181,4169401057656674099225),(182,1032479775975951629076266450964),(184,33551012250551835888664620),(185,3579060210200035450909),(187,12987070831177165430813),(191,73751042726502088359551037),(193,235851754430549),(194,309521886338924840862033125405),(195,3579082729849721700384),(198,626473226745224938659165888705),(199,10201079849),(200,15790921891034786676806),(202,106114751766568),(204,860291443683557416),(206,132506252222623),(209,123705595469864),(211,1067480666646577192),(214,132503634845736),(215,9445818456957498105896),(217,139099831173160),(222,37783285817035493875367996),(227,106114751782952),(228,106114751537192),(230,90718635196456),(231,132504104607784),(233,139101174472878),(234,132506789388328),(235,14429200479),(237,15638241320),(238,132506789404712),(239,1026915284114505769),(240,1026915284114505781),(242,58337718015655745998741564),(243,139103053717710),(245,11745419304),(246,96218475716648),(247,107598678076772488547999780),(248,11208286248),(249,15503515688),(250,127004801294376),(251,15638257704),(253,292183169117072673797906358289),(255,8892375568811239186472),(256,1080992019110461481),(257,10200981545),(259,132503030849576),(260,1044931881714614312),(261,9799016488),(262,16980295892),(263,122609909473438),(265,792724804889280552),(266,1044931881714384936),(268,8892375584755567099944),(271,117110606078004),(273,2361467000100271521822),(279,7464808182514804135206361469042733),(280,8523422688880852639784),(285,127558852821127),(287,1044941227429077032),(291,1135037413527748797),(295,8560325195777566638213),(301,27251912365737594696200911552128548896),(302,61146779990769587233074341389279821870),(303,1098981675722113076),(305,1540295949854376023),(306,12013584516),(307,15238050988080965017640),(310,125904350126132),(314,14295802009),(315,1071984270166253608),(316,127006345150639),(319,1044931879701110824),(320,959350842195345448),(322,37783101291044110581784596),(323,117108727029896),(324,913664129753304379779942490172),(326,125904013918248),(327,1085494515601571880),(328,74357498046828092725690408),(329,63477898210884285922307801557326315564),(331,436884901539864605),(332,37783433336941040000999469),(333,132504104263720),(334,1139534415010627648),(336,139102919499972),(337,125905893629992),(339,2324523968508660645906),(340,1466420),(341,12550823988),(342,7748135512656108416484088805163039),(345,73752592523266991680847925),(349,4169428086951623770150),(351,103365100077108),(353,563003284097769503),(354,1098976176620339252),(355,1153027620096827432),(358,14161526950),(362,126036604642849102045700197),(364,13134545706772720951337),(375,125907034955828),(384,1720437186975457367),(397,103916399468596),(398,9445872508950931685428),(399,77380587606848379209236637),(400,106115557072948),(401,106115556941876),(402,1139543211641413684),(406,103915527053364),(408,15237519568273140285527),(410,1720443782971244575),(423,12819202207),(435,12618104421207048380447),(436,4612194981816908103728),(445,86321663098932),(446,63140865403075486146672815893079564334),(449,1013422629388877957),(453,127006345150599),(459,1098995421160874117),(471,309512818362206001125912772628),(472,9445818460808271995045),(480,174278633439308),(486,37783433336941040001228877),(490,132506252222621),(491,703177750449056501326776868884),(496,14020088513050473963612),(504,108203214755541699263078479),(515,121510330744989),(518,309521886043736398337828888605),(525,1010265461698397453190225461277),(527,16175022289),(541,1098998719897116820),(542,1720435537103675423),(544,9445746381770133455005),(545,272378244514564324466952429638),(546,12544200349672429617172),(550,708130115032182807599989891089),(554,120960574849172),(556,53198639660733192204984401),(558,1130537661654278292),(560,124825760303297413576843326),(561,115465033909141841289822287),(562,29319919527920164951080992),(564,4612194981816908087334),(565,120960574447668),(567,87971467567237),(577,129661795582611912733114394),(580,4612194981816908103740),(583,37783285731457754704044064),(585,990909027083927604),(587,139102516387892),(593,309520072249196622820569219104),(596,29017651170518961356374044),(600,37783101291041913840508953),(609,14093821435702678134815),(616,1044949476048052359),(617,139098758258740),(619,35666890756857810747916317),(620,106389641527148872808505361),(624,12618036868861905264647),(627,12618104422856315822099),(633,7121298993149788815517),(634,9039760383413524357277),(638,124825649627337670391422983),(639,111225344864161882050142253),(644,31133160660864922755940356),(647,106389641527147773028409361),(648,34155954888307702462160927),(649,9445872497402972512308),(654,141304224686144),(657,16443228326),(659,218259904036963),(662,12885237785),(665,2353039321721917269672125079879748),(669,37783285731455555479003161),(675,1720443784716410942),(680,10268188735),(681,127005539745855),(682,1071984270166999255),(685,79171347030041),(686,520010609694617970404383719615325895163935),(707,9482765981703577215028),(713,12986944727638819987481),(717,123709890928846),(724,37782510954694208404062237),(726,4095641104608263618604),(728,37782732329136093173129247),(732,1220745),(737,117110606028852),(738,1139533865390080096),(743,139102516387973),(760,2535595865248236584062326535585824),(765,1135037413527888044),(766,292189213930665212027620278304),(769,129359564235807841105625138),(770,959354692097482888),(774,3320792278522472734724),(778,117110941655092),(781,36876591366747332578648095),(797,16443547700),(798,16443416628),(799,106115557081140),(803,127008694296791),(806,139101174472756),(809,117108995465268),(828,33249039131141550371225632),(829,12618009843414641926169),(831,309521885785522518650746675232),(836,127006546477231),(837,12655029451596168396860),(841,125358553669749),(848,869298093987987615),(850,4612194981816908365884),(853,2535593389368158004292378392436796),(854,15384998937023700566036),(855,76473782525628764486344757),(857,13134644792563942072388),(858,1711436585461653596),(861,9002812836675132104756),(862,3547409),(863,213858904293420),(867,117111746961561),(868,3547417),(869,138003005079700),(871,3547421),(872,3383583),(873,130568600618777928190623764),(874,4612122915973311488029),(875,309521886043754414385807376404),(877,3252519),(878,3350823),(879,1720443784515035223),(881,3547433),(882,309511609325593316669022961676),(883,114852565098911131977089069),(885,1085487370252877960),(886,1720443784716410974),(887,95118292983860),(889,3416373),(892,16442687540),(893,134153036398644),(894,3350841),(895,19345063877848428137775132),(896,139098758094900),(897,103363288014900),(898,1098976177224319028),(901,139100905914420),(902,12618104422856248696857),(903,3547457),(905,134153036152884),(906,3252551),(908,1139534415078260870),(909,124826092304153396034289690),(910,126035018123768025208995866),(911,217709342736460),(912,126035018231867610875183154),(916,124807187562548),(918,2535593389367825940379400457658388),(919,1085493419378278533),(920,134698496589876),(922,139101174267956),(926,959364588843016244),(927,3514711),(931,1031422181739896884),(932,120960574496901),(939,3514721),(947,118211795263540),(950,9445872508950931677236),(951,1153060607123234868),(953,1540279456911474719),(959,116554742833177),(960,139098758209588),(961,124826092412252981700476978),(963,990909026547179654),(1006,1837530776884428881),(1011,12618104422856315822165),(1012,6383316631413488566420),(1014,1098981675118002228),(1017,10268852361),(1018,3416421),(1020,3383639),(1021,3416445),(1023,2535603292888878138225496202870816),(1025,1540282755513507891),(1028,3383679),(1030,37783211921961260960677919),(1031,309520676712115439533501693984),(1037,1761310),(1038,88517129011230),(1040,302093036956032015699217678368),(1044,125351909728297),(1045,3416405),(1048,1720443785052012638),(1049,3449173),(1052,106389641527148872540037137),(1053,102762974748767778006278212),(1061,84122639433780),(1063,16980549716),(1064,12986944727089064181789),(1065,3320765255823988736044),(1066,16980549684),(1073,2352999702804366491168060356165652),(1077,1153060607593439420),(1081,37783212016545651845988432),(1082,3514709),(1084,3383655),(1098,1253508),(1099,12618469227620675018834),(1102,1711436584387518493),(1103,1711436585662906428),(1108,10738704537),(1110,14020592917858611003484),(1111,3449175),(1112,3137879),(1113,1711471770639171676),(1120,2535603292888472296343975930331168),(1128,1720439935150284831),(1131,102762273731957281459183645),(1132,3449189),(1136,1153027619291390109),(1140,3137817),(1145,3481969),(1150,1711436585461653564),(1153,76171182081789450612244640),(1154,1044952225498071173),(1158,9224480056518695886995),(1159,1139527817807241369),(1164,96718234826099057001496593),(1165,103367696007569365969592390),(1166,37783101313563761341874224),(1167,1253513),(1170,14429503620),(1182,1720442135448969310),(1186,309520072249196622818757050399),(1187,23576857594774246954082331),(1188,35062427860559644097486873),(1190,111225787599528250737033264),(1194,106390084249006641368006681),(1196,139104395731104),(1197,132504104681649),(1198,127005539819679),(1200,12953575596),(1213,2292179711696774801765023678332960),(1221,37783211921961261162004511),(1223,4612082383028855775263),(1232,102763306749625409193877529),(1236,2535603292888878138225495933952025),(1247,14056855885013754445856),(1249,292183169190877665041144496160),(1252,37783285731459402226376733),(1254,1720437186975481918),(1260,20771581045703950444968155034079952928),(1264,1720443783441211454),(1265,12618036868861905264725),(1271,9445818463007429894320),(1276,107598678099293235598630948),(1280,106389641527148872540086289),(1282,1153054010859307228),(1303,1044962121103302792),(1306,1085495068646211720),(1317,9194242064),(1318,127006345150630),(1319,8818588628804915822788),(1321,37782916796577929780437024),(1324,309520677191744297348343963680),(1345,12986944727638820446288),(1350,80273543823400),(1355,15436013655),(1356,131957436063921),(1360,14362091615),(1366,12986944728738331992096),(1368,8117414157133615939717),(1370,34156176249234388490338350),(1375,106389051217824415880568861),(1376,108203214755541699262930991),(1399,14093861976347406483503),(1408,1253406),(1409,1302660),(1410,85772108210197),(1417,8859148375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8c43a788391495 0xc26e847704ce 0x4c3e8816b0f96 0x13f40f4854e809b) (w 0x1b6c1be879110f2 0x48c55840e78e3e 0xdac0ca822b1606 0x2c0a091c34b0102)) (q (w 0x1eec09181c70546 0xf3c299412389da 0x13ac03f413987a6 0x82209fc64f0726) (w 0xd8408380a90fd2 0x15c526834b12c2 0x8c40318a8d0562 0x7dc00981f3010e))) (q (q (w 0x22bc4f140878352 0x6a409186ed0f4a 0x11d425287d30f6a 0x1f4400087cb02d6) (w 0x41e32f848b0026 0x24743d2804f0105 0x11dc26e86df01ce 0x15842bf85a50c9e)) (q (w 0xaca027c13f0a4a 0x78c19b82cd0a46 0x4bc18784690912 0x4fc24587cb0952) (w 0x149409c80130fa2 0x18ac2d2857f0ac2 0x1e8c5608aee8107 0xa1439080e70ed6)))) (q (q (q (w 0x20c05e842d08ea 0x1ebc3278643009e 0x4e400987d1027e 0x16942bf85610a4a) (w 0xad4390404f8c56 0x11f418086a50f46 0x1f54292804f09ca 0x4c3e88643020e)) (q (w 0x13e3d7864f0c56 0x71c13c82a304c9 0x14a411d81150692 0x20e32481f303ee) (w 0x10e408a86090565 0x129415887cb0d12 0x8c43da8063151a 0x19243e98083010e))) (q (q (w 0x1f5c0fb804d03e6 0x1f1424587af009e 0x1bb2008c7d90022 0x10b427687731162) (w 0x80c008404f88ea 0x22a008c7af05b6 0x1eb452587bb0392 0x1d3c28785931506)) (q (w 0x11dc26e82030662 0x1ebc3e280170fa6 0x1f6c01d87d70022 0x20e3ec80130fa2) (w 0x64403f873f1235 0x1ebc16d808280ff 0x149c15a87828107 0x1343e9408b8e3e))))) (q (q (q (q (w 0x79416b404d810e 0x8c40318a8d0562 0x4c3e881f30c92 0x80c32f80010c56) (w 0x13602687ae810f 0x21c18787b50406 0x1992073c65f0002 0x20243cd84630116)) (q (w 0x15fc39588750ff2 0x10b423a86d7088e 0x1ebc07387cb017a 0x4400987d10c86) (w 0x20c32787d90c56 0x5f409d408b8fae 0x1ed452580b700e6 0x1b3c3d7804d0462))) (q (q (w 0x1f642c286610f3a 0x4008864f0c56 0x1ce10180830cbe 0x197c000804d0fb1) (w 0xc3c3da82030106 0x1f1404587d700e6 0x11d436b404d8106 0x1343e580bd085a)) (q (w 0x4c3e8808b0b0a 0x193c3ec80110f5e 0x98a026c7c50106 0x4c3e887910ff2) (w 0x27840ac822280e7 0x13943fc880906ce 0x1cc23a87ca8117 0x190c3d78665010e)))) (q (q (q (w 0x193c31580130fa2 0xe6423640878f8a 0x53438a87870056 0x4640d484bd0186) (w 0x1c6c23b87d302b2 0x1e4403987f91012 0x197c00087d507c2 0x13941df87c50c9e)) (q (w 0xbd400987d10862 0x1caa015c30f0f6a 0x2f423a84470116 0xbf4186802b0f96) (w 0x1f5c0268431010e 0x4c3e886430f5e 0x1f64041862b0022 0xf3400a860c8057))) (q (q (w 0x149443986b313f2 0x407187d50afe 0x1524327865f087e 0x13623a8446802b) (w 0x543e580bd085a 0x20cc46c86ed09d6 0x1f443c887971012 0x2c0a00ac62b0026)) (q (w 0x80c09184c100ea 0x207439588090dda 0x13c22387d30f76 0x2f40b5842d08ea) (w 0xc3c00087b50f96 0x5435a86650faa 0x193c315865f0f5e 0x44041802b0f8a)))))) (q (q (q (q (q (w 0x563ec80130fa2 0x43e580bd0099 0x20ac3fd86b50faa 0x5421883010f46) (w 0x4c3e887af0056 0x20c315865f0022 0x63d782db0fb2 0x852008c60708b9)) (q (w 0x7dc0f98a4b0392 0x6743e940158f5a 0x1360c984f28057 0x862039c29f06d5) (w 0x2c0c03ac1eb00c6 0x20e03b87c503a6 0xbd404180890fb5 0xd2c00987d106da))) (q (q (w 0x1f5431787c5039e 0x16a2041c7b50016 0x20c34887db09ba 0x1f1400087b50302) (w 0x4c3e887af08ee 0x13403a800c8107 0x1dc1a5808301f2 0x1f14000829b039e)) (q (w 0x1f4409487b4809b 0xdaa03ac0130f96 0x1e6c03a81931166 0x26c24c80a310ea) (w 0x73c02687cb0c62 0x43d780130fa2 0xac10187c50696 0xc7a015c7c50002)))) (q (q (q (w 0x147419584c9058e 0x1a44ac404d909e 0x26c106851d009a 0x1363e287d10fb6) (w 0xaf4016830d0559 0x14240e183930c56 0x4c3e884df155a 0x139c55685090176)) (q (w 0x1d6c33d880306ce 0x1b2437987f91012 0x5d423b86c50d86 0x1f5c3dd84df0f5e) (w 0x13e402687d1152e 0x1f5400980010056 0x11dc2d487b480d3 0x1eec26f87af02ea))) (q (q (w 0xac27c804d0fa2 0x4aa03ac0010026 0x1eb40f081a50486 0x43c020804701ba) (w 0x19fc284800f0176 0x139c23385f900ea 0x5d423b867b06ce 0x1dc3dd84df0f5e)) (q (w 0x1f4454b87d7039e 0xac27c804d0f8a 0x2c03487d50026 0xc34373400f8002) (w 0x193c36f802d0b5a 0x1ea42478aad0c56 0x1fe439f87fb0e9e 0x2c3ea800f0e72))))) (q (q (q (q (w 0x137c3d7817508ee 0x1f4454b87d70f76 0x401584f9009a 0x2f4017400f8026) (w 0x134315800f0f96 0x11dc27c8001152e 0xac3dd84df0f5e 0x542007c0130fa2)) (q (w 0x2044b080a90486 0x1a2452680cb080e 0x1b5415887cb0f6a 0x8240318a8d0262) (w 0x1f6c0f9828f0156 0x1dc0e7800f0076 0x1f4423b87c50002 0x1eec3d781750026))) (q (q (w 0x1032007c2030056 0x23a4346402d885a 0xdb40208337021e 0xdfc2d08247034e) (w 0xb43e5800b149e 0x5c3ed864f09da 0x15f400987d1152e 0x1dc2f385a313de)) (q (w 0x2dc0e78695084a 0x41ea87b502d2 0x1eec00787d30f8a 0xbe10187af0056) (w 0x2c104824503c1 0xb43e581f30092 0x1f4400b87db0c9e 0x73c4f7857d0026)))) (q (q (q (w 0x1f4c34a802f0ada 0xb600087c5001e 0x16d401684410f69 0x109434a81cf0bce) (w 0x43e2802f0ada 0xb6101800f0fa6 0x1974502844f1219 0xb442de83c70812)) (q (w 0xa6c1b6820900b2 0x91c1128227048a 0x293c295837f0b42 0x11d43e5800b002e) (w 0x10940e785e713de 0x1f1400787d30d2a 0x1f44016800100ee 0x822017c7af0026))) (q (q (w 0xf142d0824503e6 0x4f42cd8a0509ee 0x1dc0e789ef005e 0x1f2c00586950056) (w 0x1f44016800108ea 0x1f4c00b87af0026 0xb6c10187c5001e 0x35c07640018f5e)) (q (w 0xed2007c197022e 0x110c205839104ea 0x1f54292806b01d2 0x352015c5a50006) (w 0x11840678337059a 0x2252016c0030faa 0x1364245802f8e92 0x6840d587b50f5a))))))) (q (q (q (q (q (q (w 0xb4015403b8e9e 0xa1c0b384dd0076 0x8c43eb80e300d6 0x26c42787c500d6) (w 0xc00087d90fa2 0xae00987db041a 0x214c4a384310e39 0x234422683410d02)) (q (w 0x1d3c32186d11012 0x160c2c088f30ba2 0x25ec1f787510eaa 0xbc24581e70a06) (w 0x1ed43d6841104fa 0x1eec0b381a10356 0x1f542b380f3050e 0x1f4448f807d0006))) (q (q (w 0x4c3ed820d0fb2 0xae3e2802b0002 0xa3c12783b103c1 0x1474035807701ba) (w 0x1f1402f8001039e 0x1baa016c013041a 0xe1c2158437112e 0x190c3fc8895072e)) (q (w 0xea4365818c8077 0xed444a800701ae 0xdd42be82a1083e 0xec3af82d903de) (w 0x1f540df862f0fa2 0x4009820d0016 0x44ac81130fae 0x79c20b8a2e800f)))) (q (q (q (w 0x1c089856d005e 0x43e884dd12b2 0xac0168013041a 0x1f443ed809b109e) (w 0x202003c7c50026 0x2e470806d038e 0x127c0888411137d 0x6840d587b50f5a)) (q (w 0x137c143800102ce 0x3c3ea87bb0afe 0x4c3e880010006 0x8fc0ed87d4805b) (w 0x2c408887ad0afe 0x21d43a881bb0f36 0x2fc46b816d075e 0x1f44239842d0c56))) (q (q (w 0xb43e584990026 0x2a01dc00100d6 0x1ed432f84f90d2e 0x1f1400387d90076) (w 0x7ec09a87ac8017 0x11cc27c86430d2e 0x2c3dd87d10f96 0x1f2c24c803b0f6a)) (q (w 0x4c3ec806b005a 0x4003865f0f8a 0xee00787ca8017 0x11cc24c868b0fcd) (w 0x1374327803b008f 0x9d41de40498c86 0x5cc00f87cb0816 0x1dc000806b0f6a))))) (q (q (q (q (w 0x1f2a026c0130fa2 0x1340d08605008e 0x1eec26f86430c9e 0x4315806b0092) (w 0x2762023c0130fa2 0x11c00540498be2 0x2005c0070f8a 0x190c355403b8076)) (q (w 0xec023c49908e6 0xee00987d10c56 0x3b2023c0470f95 0x401d804d80c2) (w 0x18ac01680468077 0x52a016c0130fa2 0x25c06981a100de 0x127c35e87cb0f6a))) (q (q (w 0x1243ad848b0932 0x5e420884df1402 0x20a4144894c808f 0x1f2c00180c70faa) (w 0x104413e804708e6 0x18402a87ad001a 0x1eec016804100ce 0x4c3e887d90076)) (q (w 0x1c31587c50002 0x4c550402d8016 0x1ed40d088a88083 0x1eec00086d5008f) (w 0x134007403b8076 0x251c2188482801f 0x21e440483f10526 0x1e443cd8341067e)))) (q (q (q (w 0x7c44e89c9079a 0x149414c84df093e 0x1f542b180470c9e 0x1f2c00787bb0006) (w 0x1f44321800108e6 0x184482404d8026 0x1eec00f840b112a 0x15b40238001001e)) (q (w 0x11cc3e5804d0fae 0x4c3e880010076 0x1f14003800b005a 0x1e44b0836a8017) (w 0x3cc000400f853e 0x122c0698152803f 0x1d5c09285030f96 0x5e44f0823d0f52))) (q (q (w 0x1eb419b89610822 0x1a5c481813506de 0x1f443ec82f509f2 0x7c3dd80410026) (w 0xc3c3da81a10cbe 0x43e2800b0056 0x3bc3f982868057 0xa7c00780a0805b)) (q (w 0x5e43d680670852 0xb43e584730262 0x4c3e880f30f76 0x1ed40d0802b05ea) (w 0x1f140058007061e 0x173c44a40078002 0x4c43ed87b50f96 0x1eec0bd82c3052e)))))) (q (q (q (q (q (w 0x400987d1003e 0x175c268400b800e 0x1c14b8b00801f 0x107c007401f8002) (w 0x3434e86af073e 0x21ac21d8011008a 0x1324487811b0b9e 0x1943ed82f5109e)) (q (w 0x1b1c06987bb0586 0x1f2c00f87b501e6 0x4c3e8800b08e6 0x1c1a984f90002) (w 0xeec54c8214800f 0x1f6c25d802e8017 0x1f1418187bb0096 0x2d401480f30faa))) (q (q (w 0x1ed43ec80130fa2 0x400387d30346 0x1f5c0608014801f 0x11b4376883107f2) (w 0xd0436787f91012 0x13b4406879d0f22 0x18c43ec864300a6 0xc3c25280bf085a)) (q (w 0x1f4400787cb0136 0x1eec0d187b50026 0x400387d301e6 0x5601a87ba8023) (w 0x1f4c0d187b501e6 0x4c3e88001000e 0x3c3e580110f8a 0x4634a81ae801f)))) (q (q (q (w 0x22541c380350f95 0x1ed43dd80110f8a 0x1dc0d180f3146a 0x4c3e8800f00d6) (w 0x7400387d30002 0x832000c0070fa6 0x5c3e240078976 0x11dc3e9400f8fb6)) (q (w 0x1414e85c48023 0x73c0468218800b 0x10f2009c1f303ba 0x129c1eb401789c6) (w 0xa62718abe803f 0x4b2015c0010159 0xf2016c1f10066 0x18a441587fb115a))) (q (q (w 0xc6c12f402f8002 0xa9c30140358002 0x60c184854b0676 0x2744078a590166) (w 0x193c26e80db0946 0x10b40c5862908f2 0x4162403b8002 0x10600086ee807b)) (q (w 0xc82022c0010fd9 0x415f40478002 0x14e00080de809b 0x38202ac0010199) (w 0x4189405f8002 0x19600081c480c3 0x2152033c00105c1 0x431e40698002))))) (q (q (q (q (w 0x1b6000863a80d7 0xaaa037c0010551 0x418d40758002 0x1f6000864c80f3) (w 0x212a040c0010df1 0x437d40838002 0x2260008700810f 0x18fa045c0010659)) (q (w 0x4381408d8002 0x2760008704812f 0x1c4a050c0010e15 0x435d40a38002) (w 0x2ae00087288153 0x1cd2056c0010e61 0x439e40b18002 0x2d600081368167))) (q (q (w 0x1d1a05bc0010b0d 0x43b340bb8002 0x2fe000876c817b 0x9b2060c0010edd) (w 0x426940c38002 0x32e00086fe818f 0x22066c0010f01 0x428940098002)) (q (w 0x34e000831c819f 0x11aa06ac001092d 0x42e140d78002 0x37e00082ee81bb) (w 0x124a070c0010ca5 0x404940e78002 0x3b600083248127 0x322077c0010c29)))) (q (q (q (w 0x406c40c98002 0x3d600080f481b3 0xdea07cc0010645 0x401141078002) (w 0x3ae00080ea8047 0x392010c0010041 0x40e640e58002 0xfe000803e821f)) (q (w 0x292062c0010189 0x414640a58002 0x44e000821e8223 0x3ea08bc0010365) (w 0x40b240fb8002 0x600082808233 0x193c3fd88b3005d 0x47c38e402f8c52))) (q (q (w 0x19542748495085e 0x1ebc07d87ba8237 0x48e10687da81f7 0xa42092c1d50059) (w 0x1f6c0ea80a103d6 0x294075806f0fb2 0x4a600181230c96 0x1b406180c50019)) (q (w 0x1f6409280c581d6 0x1cba092c0eb0f5e 0x1f2a031c10100c6 0x18c3ec412b8006) (w 0x4ac09284790fa6 0x24403887ac80c7 0x4043dd81ff067a 0x8c11582e30206)))))))) (q (q (q (q (q (q (q (w 0x20cc2228375003e 0x1b4c3cb87a30d9e 0xbd444f802f0dca 0x18a401f8111015e) (w 0x1ed4252802b0fae 0x75414881eb0116 0x294325806f01d6 0x4ac09480630fb2)) (q (w 0x8e23c87d2803f 0x32017c4750fa1 0x44403780bb0192 0x1c60a287b480c7) (w 0x10b40ea802d00c6 0x2bc07587d10fb2 0x7c01781290222 0x82200fc1250256))) (q (q (w 0x1f140e7808d03d6 0x7c05280eb03aa 0x640cc401f8fb2 0xb60f582d70202) (w 0x3ac03787db0142 0xbe3258111014a 0x151c048c33d1035 0x129444f87911012)) (q (w 0xbc31487d70f6a 0xac08280630256 0xbe00f80a505ea 0x3ac061825b0189) (w 0xfc00f80a505ea 0xbc3e8802b0fae 0x2ec12d810680c7 0x3ac03780370f6a)))) (q (q (q (w 0x7c05282f50222 0xac3eb812b007e 0x18c3d7802f0fa2 0x192c037802c803f) (w 0x192c08c87c4805b 0x84a017c01f014a 0x2340e381eb0b72 0x29407580030f86)) (q (w 0x1f4a01bc01f0222 0x2543da40638962 0x8407c87d10f5e 0x7c05282f50f8a) (w 0x225200fc037005e 0x7c0c7802f8186 0x23600e801e806f 0x25643185eb0bf9))) (q (q (w 0x230405782f50089 0x1b426e80db0932 0x29604d864f00de 0x292038cb0500e1) (w 0x29604d862908e6 0x1f12017c02f0f5d 0x4ca061c7af0042 0xbd403e87db014e)) (q (w 0x41408080a30176 0x1f443dd87d302ea 0xc03680230f8a 0x4ac017803700de) (w 0x14ec3e9406d811a 0xc3e587bb0246 0x1b454b845f005e 0x1b600f801d0056))))) (q (q (q (q (w 0x1b40aa881b0fa1 0xde01b87c4811b 0x1ed43d680f900e5 0x2940b381810312) (w 0x1b4017819d0fa6 0x1f2c01b80df011a 0x7403140378006 0x1f5c00f80370fb2)) (q (w 0xbc22f81230056 0xe04680030f96 0x1ac06e80b50019 0xae05a81de803f) (w 0xbe02a805f0019 0x17c01bc10f0079 0x18e080805580d6 0x1f2c07b87af05be))) (q (q (w 0x18a036c7d100de 0x1b43e2406380de 0x1d4015803480db 0x224006402b8006) (w 0x7742aa4035819a 0x15fc3eb80e50fb2 0x16c42d180af05ea 0x19e404a88c114a6)) (q (w 0xcf4271864f0932 0x40c01a87bb0fb6 0x4143ea862d007e 0x75c4a440358006) (w 0xb7c01a87b50122 0x1f4c31681210046 0xc03687c50faa 0x43c02640238fa2)))) (q (q (q (w 0x7a036c00d006b 0x1bc32581050232 0x3402f803480e7 0x17e083806c806b) (w 0x1b6082810f1249 0x1ab201ac0dd0069 0x14043ff87510a5e 0x1dfc05e810080eb)) (q (w 0x843d787d10fa6 0x4c3eb40898046 0x202417f87d90526 0x1d43da811b10f2) (w 0x1d3c4a2858b0afe 0x294c05781070ea2 0x13433f89550932 0x5d427181190f96))) (q (q (w 0x192c082807300da 0x193c01087af1036 0x1f4c3ed87d50c4e 0x16bc1e040138006) (w 0x1860658061002e 0x5d419f82e702b5 0x42c108408d89c6 0x94c12c852f0a62)) (q (w 0xd0400b883b012a 0x202404680cb00c2 0x1d3c37181571056 0x25142c5875b0ea2) (w 0x1f2c24c8a5312aa 0x189c1a9812f01de 0x1ebc0ba84e30cfe 0xc32787d50042)))))) (q (q (q (q (q (w 0x15b43048554802f 0x29643eb80a30b46 0x268403a85f30526 0x7c3e58b050236) (w 0x21e440487d9020a 0xc4417f857f1056 0x1ffc3a8874f05ea 0x1ed424f8177128a)) (q (w 0x5d4271867f002e 0x224009881b00de 0x1f543ed864f0c4e 0x843d787d10fa6) (w 0x402009c0030046 0x1f400bc06f016a 0x8c3e8801300d2 0x600088948027))) (q (q (w 0x4c04d87af0f96 0x126423989c28047 0x190c00087cb085a 0x1f1401f87af09ba) (w 0x852000c0130046 0xd433e80570bb2 0x8e03b80a101a6 0x7ac0f880a10069)) (q (w 0x8ac32d802280c3 0x85406b820a8047 0x8e03b8023040e 0x49c3a785010916) (w 0x1f140c5801109ba 0x1840378055022e 0x1f6c009845f041a 0x404d80ad0fb2)))) (q (q (q (w 0x15c07340758026 0x1ac01e8077042a 0x122c10381eb00de 0x2cc02282f50946) (w 0x1bc009806b00a6 0x1d3c13387d68113 0x1f2c24c89550076 0x62c0c287b50112)) (q (w 0x1f543ec87c50c4e 0x400880750c9e 0xc00984dd0c86 0x6e414580428003) (w 0x1bac07981e70ce6 0x115405482a1016e 0x44c05080c700de 0x77c070801b004e))) (q (q (w 0x20c03780e1013a 0x43ed87d90f5e 0xc009809b015a 0x26c3e580010a5a) (w 0x50c07a40278026 0x38404e81df08de 0x20c035806f0226 0x2c0201dc003087e)) (q (w 0x1ed424f830b1316 0x1f543d786270076 0x43e280030026 0xee000852d004e) (w 0x1264239861b1601 0x4c32187cb0f5e 0xec3e282df0c9e 0x61a000c001004e))))) (q (q (q (q (w 0x59c245836d066e 0x1a444ac80ed0126 0x443ec87db00fa 0x4c00080210f5e) (w 0xb941888170804f 0x19fc407882108ca 0x60424f84d70092 0x189c32784dd0c86)) (q (w 0x10e01087ae8077 0x1f54077803b0f69 0x401380430022 0x522013c0030026) (w 0xee3da8b050302 0x256c14a84f50055 0x3e40c986a1039e 0x58c3dd834b0076))) (q (q (w 0x9c02187d90f96 0x8400984dd0c86 0x22543d740018002 0x1f52013c06f00aa) (w 0x22bc270402b8006 0xaec4e681e90f4a 0xce41ab825c8077 0x122c004824d0076)) (q (w 0x106c42885010dba 0xcc4086874f0eee 0xfc26e85610b4a 0x292c04f403b822e) (w 0x102c004826104d6 0x14140db87ad0916 0x1d3c1a788390a02 0xec3eb8267149a)))) (q (q (q (w 0x30403081170f6a 0x9c08480110fb6 0x42df869d09ba 0x1f1401f802b00de) (w 0x80412740098026 0xc2df845f0a92 0x1a1c2f6855c8077 0x1c1c38488090fea)) (q (w 0x15444ae835b0f76 0x77c00d803b0fae 0x27417a80a10376 0x1f6c06c811301c2) (w 0x2b426e86430f5e 0xfc015806f0136 0xb7c001827b1052 0x4c00087c50012))) (q (q (w 0x26009809b0f96 0x1a940de85530fad 0x14c0f5804505ea 0x61403787b50166) (w 0xac313857f0f8a 0x137432180270022 0x2432780010026 0x5fc0de401b80d6)) (q (w 0x1f143d7806f0aa2 0x189c2bf806b087e 0x14b426e86430056 0x2400080130036) (w 0x1f2c01f8a528037 0x344015857f0f8a 0x4c26e80090036 0x190c03f40098002))))))) (q (q (q (q (q (q (w 0x1bf43ee401b8ac2 0x1f5c26b80e900ce 0x18408b8961149a 0x3543da818100de) (w 0x1ebc01587db0022 0x400984dd0c86 0x9e004802106a6 0x1eb420580510775)) (q (w 0xe443a788390a0a 0x152400d83310402 0x6e00185bf09ba 0xa4067836308b1) (w 0x61c3dd874f0916 0xd2c019803902c2 0x13741c581fd066e 0x1f5a014c0b100de))) (q (q (w 0x89411c80290036 0x7c3da81df0302 0x1f6c03e80b1016a 0xac008806f01de) (w 0x8400080130f5e 0xc013806b0012 0x3bc4d487b48037 0x4401586270afe)) (q (w 0x400984dd0086 0x6e00d864f0012 0x6c009809b0f95 0x294c09a855a803f) (w 0x15fc4d487cb0f6a 0x16fc26e86970056 0x44349864f0cbe 0x2400d801f0086)))) (q (q (q (w 0x1f4c00180130002 0x2603480168003 0x6b408780790099 0x3f40838059001a) (w 0x1102006c001020a 0x1a540d480f901e2 0xbc38c4011839e 0x5e04c80008027)) (q (w 0x36000801d0019 0x43c01e80190425 0x28410381eb0202 0x1bc3ed80810012) (w 0xd6c138808e8033 0x1294332879d0e1e 0xcf43e5862d0616 0x1ed40b487c500c6))) (q (q (w 0x7400c864f020a 0x743dd80170002 0x484081800d0002 0x363ec87d10056) (w 0x34c00981ed0045 0x1ed200bc68f017e 0xbd4185804500a6 0x43c581401980d6)) (q (w 0x6e07f8107009a 0x7ac5818523006d 0x3fc00d81070116 0x104581401b80de) (w 0x281200fc01b069e 0x17a42fd85a1041e 0xc000842500ee 0x8c02380348047))))) (q (q (q (q (w 0x40ce86950536 0x1c00b4023839e 0x154581400780d6 0x82c13f401780de) (w 0x122c13880d700b2 0x5c3dd898b010a 0x1c3ed86270032 0x7422f802b00ee)) (q (w 0x4006803f00de 0x3cc00a87ca800f 0x7400681a30f6a 0x563d780070002) (w 0x1c44c7801f0f75 0x1f2c04d842d08ea 0x3400380150212 0x1f12003c001003a))) (q (q (w 0x117c007865f0046 0x1c000801d001a 0x11d4582872c802b 0x1ed406187cb0f76) (w 0x84008819d0c4e 0x5400287c50fb6 0x190c22f802b09f2 0x1c000801d001a)) (q (w 0xd6424440058fb2 0xf2003c00506d2 0x284080810f005a 0x1f6c00e806f0012) (w 0x263e880810002 0xbd4185805f0f69 0x1eb402d8212801b 0x1c3c1ad891904e2)))) (q (q (q (w 0x43c00688fd0f3a 0x1f5c0f980fd0202 0x1f5401f8105000e 0x400e80050122) (w 0x1e00487d10006 0x3635f86d900c9 0x182c1c180250791 0xe8408080b5012e)) (q (w 0x192c03780010c8e 0xde4117800c8023 0x14942b0833f1582 0x1acc4fc86410b4a) (w 0x236447987d70a8e 0x1e6400888791012 0x129435a87910f2e 0x1f2c02681070f6a))) (q (q (w 0x206c039806d0232 0x189c32581050f8a 0x14003802b0afe 0x1f44000801d0012) (w 0xe8c0058276800f 0x142df81f703ea 0x13fc018400980ae 0x47c08e8257156a)) (q (w 0x55c479815b02ba 0xaec3d587a70726 0x38c2d284c30a22 0xfc3ea80050fae) (w 0xcf427680d50f6a 0x15458187bb001e 0x1f6c04d87cb00de 0x2e00180070002)))))) (q (q (q (q (w 0x2c00080090025 0x1c04d87cb0fb6 0x1eea005c001003a 0x1400c804b002e) (w 0x1bc00587d5000e 0xb54043400d8006 0x1a9449e82f50f46 0x2c2bf86270c9e)) (q (w 0x3e00187d5000a 0x192400481190069 0x1f5c589800e8013 0x1c00687c50012) (w 0x26037805500d6 0x24f448e807b0185 0x193c276804f0d4a 0x2c003813f0afe))) (q (q (w 0xc00287d50ac2 0x1e8c139805c801b 0x12241b487c5045a 0xcdc1a5834f0a8e) (w 0x11d405c87b50036 0x158400687bb01f6 0x15fc3278001027e 0x10b43ea80050016)) (q (w 0xc00380090f96 0x1ebc0d187b4801b 0x22bc35a870d094a 0xcd43d187a50ff6) (w 0x1c321800109da 0x1f2c002800b0faa 0x7cc16b83370012 0x343eb864900de)))) (q (w 0xa4405540038006 0x25745818115021e 0x7cc0fb80030f76 0x16fc00687d70c92) (w 0x400e806f000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h60 h63 h64 h75 h91 h100 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695339 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z989,(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨Z300,Z1213,(R u37 Z2291 37),(R u63 Z3226 63)⟩,⟨(R u75 Z556 75),Z1511,(R Z2458 u64 64),Z3604⟩,⟨Z790,(R u100 Z1750 100),Z2765,Z3832⟩⟩,⟨⟨(R u65 Z67 65),(R Z1041 u92 92),(R u100 Z2050 100),(R u121 Z2944 121)⟩,⟨Z405,Z1231,Z2346,Z3318⟩,⟨(R Z643 u5 5),Z1537,(R Z2487 u108 108),Z3666⟩,⟨Z815,(R u100 Z1799 100),(R Z2804 u117 117),Z3881⟩⟩,⟨⟨Z141,(R u85 Z1107 85),Z2128,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z479,(R Z1336 u92 92),Z2370,Z3410⟩,⟨Z712,(R u63 Z1573 63),Z2590,Z3724⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2862,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1157 85),Z2175,(R Z3179 u64 64)⟩,⟨Z505,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R u63 Z2390 63),Z3509⟩,⟨(R u75 Z761 75),Z1641,Z2648,Z3776⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2907,(R Z934 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u28 Z1000 28),(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨Z331,Z1217,Z2325,(R (R u63 Z3235 63) u64 64)⟩,⟨Z565,Z1515,Z2464,Z3615⟩,⟨Z795,(R u100 Z1754 100),Z2770,Z3854⟩⟩,⟨⟨Z87,(R u85 Z1066 85),(R u100 Z2056 100),(R u57 Z2952 57)⟩,⟨(R u75 (R u65 Z443 65) 75),(R u121 (R u91 Z1265 91) 121),Z2351,Z3327⟩,⟨(R Z665 u69 69),Z1541,(R u121 Z2516 121),Z3690⟩,⟨Z819,(R Z1817 u97 97),(R u63 Z2815 63),Z3885⟩⟩,⟨⟨Z155,(R u85 Z1112 85),Z2141,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z491,(R Z1340 u92 92),Z2374,Z3439⟩,⟨Z718,(R u91 Z1584 91),Z2594,Z3742⟩,⟨Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2880 u64 64),Z4116⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1168 85),(R Z2194 u11 11),Z3183⟩,⟨Z510,(R u21 Z1458 21),(R u63 Z2398 63),Z3521⟩,⟨Z778,Z1648,(R u100 Z2676 100),Z3784⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1940 101),Z2911,(R (R Z957 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1012,Z2031,(R u121 Z2936 121)⟩,⟨(R Z352 u69 69),Z1221,Z2333,Z3305⟩,⟨(R u75 Z592 75),Z1520,Z2476,Z3620⟩,⟨Z805,Z1765,Z2792,Z3873⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1079 21),(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨Z462,(R u121 (R u91 Z1277 91) 121),Z2358,Z3337⟩,⟨Z678,Z1545,Z2560,Z3712⟩,⟨Z823,(R u100 Z1856 100),(R Z2829 u53 53),Z3944⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1131 21),Z2161,(R u57 Z3111 57)⟩,⟨Z497,(R u91 Z1385 91),Z2380,Z3460⟩,⟨Z722,(R u91 Z1596 91),Z2618,Z3759⟩,⟨Z925,(R u37 Z1909 37),(R Z2884 u64 64),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z1182,(R Z2217 u108 108),Z3203⟩,⟨(R u75 Z543 75),(R u85 Z1487 85),Z2412,Z3557⟩,⟨Z782,(R Z1657 u92 92),(R u100 Z2683 100),Z3791⟩,⟨(R u91 Z970 91),(R u37 Z1959 37),(R u57 Z2919 57),(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1037 u92 92),(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨Z401,Z1225,Z2341,(R (R Z3312 u124 124) u127 127)⟩,⟨Z618,Z1530,(R Z2483 u108 108),Z3645⟩,⟨Z810,(R (R Z1788 u33 33) u36 36),Z2797,Z3877⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨Z472,(R u28 Z1299 28),Z2366,Z3380⟩,⟨Z694,(R u63 Z1557 63),Z2580,Z3718⟩,⟨Z827,(R (R u100 Z1868 100) u108 108),(R (R Z2853 u117 117) u127 127),Z3971⟩⟩,⟨⟨Z178,(R u21 Z1142 21),(R Z2167 u108 108),(R u121 Z3137 121)⟩,⟨Z501,(R u28 Z1405 28),(R u63 Z2385 63),Z3488⟩,⟨(R Z746 u11 11),(R u28 Z1617 28),Z2644,Z3763⟩,⟨Z929,(R u37 Z1913 37),Z2900,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z1199,Z2236,Z3207⟩,⟨(R u91 (R u75 Z550 75) 91),Z1503,Z2435,Z3569⟩,⟨Z786,Z1732,(R u100 Z2692 100),Z3827⟩,⟨(R u91 Z980 91),(R u37 Z1970 37),(R u57 Z2924 57),(R u91 Z980 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u28 Z991 28),(R u101 Z1995 101),(R u57 Z2929 57)⟩,⟨Z305,Z1214,Z2299,(R (R u63 Z3232 63) u64 64)⟩,⟨(R u91 (R u75 Z557 75) 91),Z1512,(R Z2459 u64 64),Z3608⟩,⟨Z792,(R u100 Z1751 100),Z2766,Z3833⟩⟩,⟨⟨(R u65 Z69 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2052,(R u121 Z2945 121)⟩,⟨(R Z429 u11 11),Z1235,Z2347,Z3321⟩,⟨Z647,Z1538,Z2488,Z3668⟩,⟨Z816,(R u100 Z1801 100),Z2806,Z3882⟩⟩,⟨⟨Z146,(R u85 Z1108 85),Z2138,(R u63 (R u57 Z3011 57) 63)⟩,⟨Z486,(R Z1337 u92 92),Z2371,Z3432⟩,⟨Z713,(R Z1574 u27 27),Z2591,Z3733⟩,⟨Z903,(R u101 Z1889 101),Z2866,Z4068⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1159 85),Z2191,(R Z3180 u64 64)⟩,⟨Z506,Z1447,(R u63 Z2392 63),Z3515⟩,⟨(R u75 Z762 75),Z1642,Z2651,Z3778⟩,⟨Z936,(R u101 Z1937 101),Z2908,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1003 28),Z2011,(R u121 Z2933 121)⟩,⟨Z334,Z1218,Z2329,(R (R u63 Z3236 63) u64 64)⟩,⟨(R u28 Z579 28),Z1516,Z2465,Z3616⟩,⟨Z796,Z1755,Z2771,Z3861⟩⟩,⟨⟨Z88,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u57 Z2953 57)⟩,⟨(R u75 (R u65 Z446 65) 75),(R u121 Z1268 121),Z2353,Z3328⟩,⟨(R Z666 u69 69),Z1542,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3707⟩,⟨Z820,(R u100 Z1845 100),(R u63 Z2823 63),Z3886⟩⟩,⟨⟨Z158,Z1128,Z2142,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z492,(R u91 (R u75 Z1379 75) 91),Z2375,Z3449⟩,⟨Z719,(R u91 Z1585 91),Z2606,Z3746⟩,⟨Z922,Z1905,(R Z2881 u64 64),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1169 85),(R Z2195 u11 11),Z3192⟩,⟨Z511,(R u85 Z1475 85),(R u63 Z2399 63),Z3524⟩,⟨Z779,(R Z1653 u92 92),Z2677,Z3786⟩,⟨(R u91 Z967 91),(R u101 Z1941 101),(R u57 Z2914 57),(R u91 Z967 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1019,(R Z2034 u36 36),(R u121 Z2937 121)⟩,⟨Z353,Z1222,Z2335,Z3306⟩,⟨(R u75 Z596 75),Z1521,Z2477,Z3632⟩,⟨Z806,Z1782,Z2793,Z3874⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u21 Z1080 21),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨Z463,Z1288,Z2359,Z3339⟩,⟨Z681,Z1546,Z2562,Z3713⟩,⟨Z824,(R (R u100 Z1865 100) u108 108),Z2838,Z3950⟩⟩,⟨⟨Z175,(R u21 Z1133 21),(R Z2164 u108 108),(R u57 Z3112 57)⟩,⟨Z498,(R u91 (R u75 Z1386 75) 91),Z2381,Z3463⟩,⟨Z723,Z1606,Z2619,Z3760⟩,⟨Z926,(R u37 Z1910 37),(R Z2885 u64 64),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z262,Z1191,Z2224,Z3204⟩,⟨(R u91 (R u75 Z544 75) 91),Z1496,Z2413,Z3564⟩,⟨Z783,(R Z1658 u92 92),(R u100 Z2685 100),Z3820⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),(R u57 Z2921 57),(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1038,Z2046,(R u121 Z2941 121)⟩,⟨Z402,Z1226,Z2342,(R (R Z3313 u124 124) u127 127)⟩,⟨Z619,Z1532,(R Z2484 u108 108),Z3661⟩,⟨Z811,(R u100 Z1796 100),Z2798,Z3878⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨Z473,(R u28 Z1302 28),Z2367,Z3393⟩,⟨Z697,(R u63 Z1562 63),Z2586,Z3719⟩,⟨Z883,(R (R u100 Z1869 100) u108 108),(R (R Z2856 u117 117) u127 127),(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨Z179,(R u21 Z1144 21),Z2168,(R u121 Z3138 121)⟩,⟨Z502,(R u28 Z1406 28),Z2387,Z3501⟩,⟨(R Z747 u11 11),(R Z1630 u64 64),Z2645,Z3764⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z2901,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z288,Z1200,Z2276,Z3208⟩,⟨(R u75 Z551 75),Z1504,Z2437,Z3570⟩,⟨Z787,(R (R Z1734 u33 33) u36 36),(R Z2695 u124 124),Z3828⟩,⟨Z981,(R u37 Z1974 37),(R u57 Z2925 57),Z981⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u28 Z994 28),(R u101 Z1996 101),(R u121 Z2930 121)⟩,⟨Z308,Z1215,(R u101 Z2304 101),(R (R u63 Z3233 63) u64 64)⟩,⟨(R u91 (R u75 Z558 75) 91),Z1513,(R Z2460 u64 64),Z3613⟩,⟨Z793,(R u100 Z1752 100),Z2767,Z3835⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1060 85),(R u100 Z2054 100),Z2946⟩,⟨(R u75 (R u65 Z434 65) 75),(R u57 Z1245 57),Z2348,Z3322⟩,⟨Z648,Z1539,(R u57 Z2490 57),Z3670⟩,⟨Z817,Z1808,(R u63 Z2811 63),Z3883⟩⟩,⟨⟨Z149,(R u85 Z1109 85),Z2139,(R u57 Z3013 57)⟩,⟨Z488,(R Z1338 u92 92),Z2372,Z3433⟩,⟨Z715,(R u91 Z1580 91),Z2592,Z3735⟩,⟨(R Z904 u17 17),(R u101 Z1891 101),Z2869,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z184,(R u85 Z1166 85),(R Z2192 u11 11),(R Z3181 u64 64)⟩,⟨Z507,(R u21 Z1449 21),(R u63 Z2394 63),Z3517⟩,⟨Z774,Z1646,Z2654,Z3780⟩,⟨Z943,(R u101 Z1938 101),Z2909,Z943⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u28 Z1007 28),Z2019,(R u121 Z2934 121)⟩,⟨Z335,Z1219,Z2330,(R u63 Z3237 63)⟩,⟨(R u28 Z585 28),Z1518,Z2469,Z3618⟩,⟨Z797,Z1758,Z2790,Z3866⟩⟩,⟨⟨(R u1 Z89 1),Z1076,(R u57 Z2067 57),(R u57 Z2954 57)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u121 Z1271 121),Z2354,Z3331⟩,⟨(R Z669 u69 69),Z1543,Z2541,Z3708⟩,⟨Z821,(R u100 Z1850 100),(R u63 Z2824 63),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u36 36),Z1129,Z2143,Z3105⟩,⟨Z495,(R u91 (R u75 Z1381 75) 91),Z2378,Z3454⟩,⟨Z720,Z1587,Z2615,Z3756⟩,⟨Z923,(R u37 Z1906 37),Z2882,Z4122⟩⟩,⟨⟨Z188,(R u85 Z1170 85),(R Z2196 u11 11),Z3198⟩,⟨(R u75 Z539 75),(R u85 Z1481 85),(R u63 Z2401 63),Z3525⟩,⟨Z780,(R Z1654 u92 92),(R u100 Z2679 100),Z3787⟩,⟨Z968,Z1957,(R u57 Z2915 57),Z968⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1027,(R u100 Z2042 100),(R u121 Z2938 121)⟩,⟨Z374,Z1223,Z2336,Z3310⟩,⟨Z602,Z1527,Z2481,Z3635⟩,⟨Z807,Z1785,Z2794,Z3875⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1082 21),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨Z469,(R u28 Z1289 28),Z2361,Z3341⟩,⟨Z687,Z1551,Z2563,Z3715⟩,⟨Z825,(R (R u100 Z1866 100) u108 108),Z2839,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1140 21),(R Z2165 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z499,(R u91 (R u75 Z1387 75) 91),Z2382,Z3464⟩,⟨Z724,Z1609,Z2641,Z3761⟩,⟨Z927,(R u37 Z1911 37),Z2886,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),Z1196,Z2227,Z3205⟩,⟨(R u91 (R u75 Z546 75) 91),Z1500,Z2417,Z3566⟩,⟨Z784,Z1712,Z2686,Z3823⟩,⟨Z972,(R u37 Z1962 37),(R u57 Z2922 57),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1039 u92 92),(R u100 Z2048 100),(R u121 Z2942 121)⟩,⟨Z403,Z1227,Z2343,(R (R Z3315 u124 124) u127 127)⟩,⟨Z621,Z1533,Z2485,Z3663⟩,⟨Z813,(R u100 Z1797 100),(R Z2802 u117 117),Z3879⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u85 Z1105 85),(R Z2112 u97 97),(R u121 Z2982 121)⟩,⟨Z475,Z1313,Z2368,Z3399⟩,⟨Z698,(R u63 Z1563 63),Z2588,Z3721⟩,⟨Z894,(R (R u100 Z1870 100) u108 108),(R (R Z2858 u117 117) u127 127),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1145 21),(R Z2169 u108 108),(R (R Z3155 u117 117) u127 127)⟩,⟨Z503,(R u28 Z1408 28),(R u63 Z2388 63),Z3506⟩,⟨(R Z749 u11 11),Z1635,Z2646,Z3769⟩,⟨(R Z931 u81 81),(R u101 Z1933 101),Z2903,(R Z931 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),Z1201,(R u37 Z2281 37),Z3209⟩,⟨(R u91 (R u75 Z554 75) 91),Z1507,(R Z2456 u64 64),Z3587⟩,⟨Z788,(R (R Z1735 u33 33) u36 36),Z2753,Z3829⟩,⟨(R u91 Z982 91),(R u101 Z1985 101),(R u57 Z2926 57),(R u91 Z982 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z997 28),(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨Z309,Z1216,(R u101 Z2307 101),(R (R u63 Z3234 63) u64 64)⟩,⟨(R u75 Z560 75),Z1514,(R Z2461 u64 64),Z3614⟩,⟨Z794,(R u100 Z1753 100),Z2768,Z3840⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1062 85),(R u100 Z2055 100),(R u57 Z2951 57)⟩,⟨(R u65 Z437 65),(R (R Z1256 u17 17) u27 27),Z2349,Z3325⟩,⟨Z650,Z1540,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3689⟩,⟨Z818,Z1811,(R u63 Z2814 63),Z3884⟩⟩,⟨⟨Z152,(R u85 Z1111 85),Z2140,(R u121 Z3039 121)⟩,⟨Z489,Z1339,Z2373,Z3434⟩,⟨Z716,Z1582,Z2593,Z3739⟩,⟨Z920,(R u101 Z1895 101),Z2875,Z4115⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1167 85),(R Z2193 u11 11),(R Z3182 u64 64)⟩,⟨Z508,(R u21 Z1455 21),Z2395,Z3519⟩,⟨Z777,Z1647,Z2660,Z3783⟩,⟨Z946,(R u101 Z1939 101),Z2910,Z946⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1009 28),Z2025,(R u121 Z2935 121)⟩,⟨(R Z348 u69 69),Z1220,Z2332,Z3304⟩,⟨(R Z587 u11 11),Z1519,Z2475,Z3619⟩,⟨Z804,(R Z1763 u97 97),Z2791,Z3868⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1077 21),(R u57 Z2070 57),(R u57 Z2955 57)⟩,⟨Z459,(R u121 (R u91 Z1274 91) 121),Z2356,Z3333⟩,⟨Z671,Z1544,Z2553,Z3710⟩,⟨Z822,(R u100 Z1851 100),(R u63 Z2826 63),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2160,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z496,(R u91 (R u75 Z1384 75) 91),Z2379,Z3458⟩,⟨Z721,(R u91 Z1591 91),Z2616,Z3758⟩,⟨Z924,(R u37 Z1907 37),(R Z2883 u64 64),Z4124⟩⟩,⟨⟨Z247,Z1180,(R u75 Z2214 75),Z3200⟩,⟨(R u91 (R u75 Z541 75) 91),(R u85 Z1482 85),Z2409,Z3528⟩,⟨Z781,(R Z1655 u92 92),Z2680,Z3789⟩,⟨Z969,Z1958,(R u57 Z2917 57),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1036 u92 92),(R u100 Z2043 100),(R u121 Z2939 121)⟩,⟨Z379,Z1224,Z2340,(R (R Z3311 u124 124) u127 127)⟩,⟨(R (R Z617 u92 92) u108 108),Z1529,(R Z2482 u108 108),Z3644⟩,⟨Z809,(R (R Z1787 u33 33) u36 36),Z2796,Z3876⟩⟩,⟨⟨(R u65 Z118 65),Z1102,(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨Z471,(R u28 Z1290 28),Z2362,Z3353⟩,⟨Z692,Z1553,Z2565,Z3716⟩,⟨Z826,(R u100 Z1867 100),Z2842,Z3959⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1141 21),(R Z2166 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z500,(R (R u91 Z1389 91) u92 92),Z2383,Z3467⟩,⟨Z738,(R u28 Z1611 28),Z2642,Z3762⟩,⟨Z928,(R u37 Z1912 37),Z2896,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z284,Z1197,Z2230,Z3206⟩,⟨(R u91 (R u75 Z548 75) 91),Z1501,(R Z2434 u127 127),Z3568⟩,⟨Z785,Z1729,(R u100 Z2689 100),Z3826⟩,⟨(R u91 Z979 91),(R u37 Z1969 37),(R u57 Z2923 57),(R u91 Z979 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1040 u92 92),(R u100 Z2049 100),(R u121 Z2943 121)⟩,⟨Z404,Z1228,Z2345,Z3317⟩,⟨Z622,Z1536,(R Z2486 u108 108),Z3665⟩,⟨Z814,(R u100 Z1798 100),(R Z2803 u117 117),Z3880⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),Z2117,Z2999⟩,⟨Z478,(R Z1335 u92 92),Z2369,Z3403⟩,⟨Z700,(R u63 Z1569 63),Z2589,Z3722⟩,⟨Z898,(R u37 Z1879 37),Z2859,Z4039⟩⟩,⟨⟨Z181,(R u85 Z1156 85),Z2170,Z3158⟩,⟨Z504,(R u28 Z1411 28),Z2389,Z3508⟩,⟨(R u75 Z751 75),Z1640,Z2647,Z3775⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z2906,(R Z932 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),Z1202,(R u37 Z2285 37),Z3210⟩,⟨(R u91 (R u75 Z555 75) 91),Z1510,Z2457,Z3598⟩,⟨Z789,(R u100 Z1749 100),Z2764,Z3830⟩,⟨(R Z985 u81 81),(R u101 Z1986 101),(R u57 Z2927 57),(R Z985 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
