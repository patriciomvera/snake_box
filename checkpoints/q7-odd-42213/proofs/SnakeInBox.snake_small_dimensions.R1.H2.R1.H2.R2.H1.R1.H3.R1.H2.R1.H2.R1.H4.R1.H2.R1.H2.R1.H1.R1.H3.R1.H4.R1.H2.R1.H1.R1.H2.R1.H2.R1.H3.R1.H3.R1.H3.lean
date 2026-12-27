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
private def s2691014 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15033172003) (lf 286727) (lf 286727)) (lf 132504104607919) (lf 14967038151) (lf 16577781975)) (node (node (lf 10537345173) (lf 125359358771296) (lf 10537345173) (lf 10537345173)) (lf 68723570810909) (lf 53332689936415) (lf 3522841)) (node (lf 53328528793625) (lf 1613893) (lf 9076843046387410583718) (lf 3440987)) (node (lf 97318121824393) (lf 7449862223) (lf 110620845065368920025317422) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 14832853203) (lf 68727732019293)) (node (node (lf 1253401) (lf 16108052592) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 1008928926440472734) (lf 3277107)) (node (lf 106113677910169) (lf 12027664488512300269574) (lf 128108608659625) (lf 3539301)) (node (lf 1925293) (lf 15101206735) (lf 132507057660081) (lf 92369177608216))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 1098977826827436180) (lf 68725718556749) (lf 9445872513900345000124)) (node (lf 119857371906203) (lf 12953575599) (lf 1153045214564942032) (lf 3522881)) (node (lf 303139) (lf 127557309071496) (lf 1925347) (lf 3457393)) (node (lf 12684992677) (lf 6107603027) (lf 2023669) (lf 98966515908636))) (node (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 139103322218653) (lf 141303352131776)) (node (lf 8117414157133615939724) (lf 141300197744817) (lf 107598678076773038304034852) (lf 3342667)) (node (lf 125906229502117) (lf 7315628109) (lf 139104396091597) (lf 3375485)) (node (lf 12819226791) (lf 102762974726248130400518164) (lf 2007157) (lf 10603749406)))) (node (node (node (node (lf 1220745) (lf 1925155) (lf 1220745) (lf 1220745)) (lf 132504104607917) (lf 48934106603545) (lf 860249)) (node (node (lf 14295441557) (lf 131956428636256) (lf 14295441557) (lf 14295441557)) (lf 106115557187765) (lf 6376054863) (lf 3260709)) (node (lf 18143888220177) (lf 14295867589) (lf 62129454243941) (lf 3375457)) (node (lf 1044931881915957412) (lf 14027448463) (lf 1080995317913796814) (lf 105562780467216))) (node (node (node (lf 1187977) (lf 12080144436) (lf 1187977) (lf 1187977)) (lf 3557187621) (lf 1810525) (lf 14020088513050138345532)) (node (lf 10268876937) (lf 7084401006900703232156) (lf 53332690051105) (lf 3391797)) (node (lf 88521223381137) (lf 15503909063) (lf 16175145189) (lf 3457383)) (node (lf 128655344124076) (lf 123709085573265) (lf 8892402629997261095088) (lf 116558433779736))) (node (node (node (lf 25840603766799) (lf 12885778496) (lf 25840603766799) (lf 25840603766799)) (lf 1466535) (lf 105180088500219139439820828) (lf 7449862207)) (node (lf 33537051025429) (lf 12819226783) (lf 1153045214564843680) (lf 3260741)) (node (lf 1351717) (lf 1925325) (lf 62129722662989) (lf 3391859)) (node (lf 8707709976289488437388) (lf 14430150867) (lf 2007219) (lf 117658213859356))) (node (node (node (lf 3422724115) (lf 126458065109076) (lf 3422724115) (lf 3422724115)) (lf 12685107355) (lf 139103053652125) (lf 3326211)) (node (lf 34636831121435) (lf 141300197728417) (lf 8707908163813707907236) (lf 3375445)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 9298240007368016167084) (lf 3473789)) (node (lf 1450033) (lf 1098999269653364884) (lf 958517) (lf 125354929586206)))) (node (node (node (node (lf 1351821) (lf 105564391079976) (lf 1351821) (lf 1351821)) (lf 132504104607889) (lf 6510288981) (lf 8389615707)) (node (node (lf 117110136348821) (lf 15772450916) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021045) (lf 123710025195735) (lf 3326247)) (node (lf 53330676293661) (lf 1745093) (lf 62129454243881) (lf 3490145)) (node (lf 1044931881915941000) (lf 1712209) (lf 62129856946281) (lf 125353990062096))) (node (node (node (lf 92919001391241) (lf 125356405981236) (lf 92919001391241) (lf 92919001391241)) (lf 3557072917) (lf 68725718605909) (lf 139105067180253)) (node (lf 17044376608787) (lf 4362592315) (lf 12986944728738600517664) (lf 3211577)) (node (lf 123708011454621) (lf 15638077639) (lf 1080992019110461608) (lf 3309933)) (node (lf 7315267629) (lf 132506252353741) (lf 1007733) (lf 126454038577176))) (node (node (node (lf 113260302041231) (lf 14227767363) (lf 113260302041231) (lf 113260302041231)) (lf 532533) (lf 123709890977949) (lf 210014103650366)) (node (lf 85837127537679366701088780) (lf 35738356260897) (lf 15504023779) (lf 3211591)) (node (lf 10773132750418941878306) (lf 128657491869900) (lf 68726792429645) (lf 3408249)) (node (lf 7449485359) (lf 1744981) (lf 2023603) (lf 10469859356))) (node (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 1548349) (lf 9298154428528259072156) (lf 3514795)) (node (lf 10551960982613844549646) (lf 1153027620231151776) (lf 1892455) (lf 3539285)) (node (lf 15503581351) (lf 15906480269) (lf 1957999) (lf 3383707)) (node (lf 62125695639569) (lf 1761367) (lf 7852564565) (lf 131951999451166)))) (node (node (node (node (lf 1613989) (lf 123156577386536) (lf 1613989) (lf 1613989)) (lf 3557187603) (lf 1794139) (lf 16980599003)) (node (node (lf 14429708441) (lf 15772467302) (lf 14429708441) (lf 14429708441)) (lf 139101174472885) (lf 122610245099679) (lf 3309867)) (node (lf 88521357631641) (lf 1630279) (lf 7047258153) (lf 3391845)) (node (lf 876603) (lf 62128917192781) (lf 13577312605488510992432) (lf 138548129792016))) (node (node (node (lf 24740957921293) (lf 131953475846196) (lf 24740957921293) (lf 24740957921293)) (lf 134702322458773) (lf 68725987057749) (lf 139104664395965)) (node (lf 120407194837147) (lf 4228243487) (lf 123710025212065) (lf 3211583)) (node (lf 123708011454609) (lf 114362498449544) (lf 876643) (lf 3342703)) (node (lf 11879686309) (lf 16174948497) (lf 1007667) (lf 138548666662936))) (node (node (node (lf 44531361882121) (lf 15435874371) (lf 44531361882121) (lf 44531361882121)) (lf 532521) (lf 123709890928845) (lf 141303419248833)) (node (lf 103914654638235) (lf 106115691421873) (lf 59930430971973) (lf 3195211)) (node (lf 12148088997) (lf 7315529805) (lf 110016824868412175078228012) (lf 3506553)) (node (lf 11879702695) (lf 102762974726248130400632900) (lf 1859795) (lf 10603487262))) (node (node (node (lf 46731190542357) (lf 14362173526) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311925) (lf 53332690034719) (lf 3522835)) (node (lf 18144022470681) (lf 565315) (lf 13208337187768711561254) (lf 3473751)) (node (lf 3288670247) (lf 6376005711) (lf 7584211023) (lf 3506559)) (node (lf 106114751783081) (lf 1540282755513507922) (lf 16980549813) (lf 12885426211))))) (node (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 106114751766697) (lf 1108007568553951430) (lf 2023655)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 68723570745373) (lf 6510338079) (lf 3522845)) (node (lf 35736342749201) (lf 55531042086981) (lf 9076870068535266164902) (lf 3277149)) (node (lf 128104984289447) (lf 14027448519) (lf 132507192058063) (lf 9663963152))) (node (node (node (lf 13745036271623) (lf 131952670539816) (lf 13745036271623) (lf 13745036271623)) (lf 1532083) (lf 14832853147) (lf 14020088513050675347548)) (node (node (lf 2214797333) (lf 16912449643) (lf 2214797333) (lf 2214797333)) (lf 139100905971885) (lf 1004422578034032798) (lf 3309875)) (node (lf 123705863954585) (lf 12027736546106338197510) (lf 16175145191) (lf 3359079)) (node (lf 1532079) (lf 16174948559) (lf 141303419314353) (lf 98966247473176))) (node (node (node (lf 11611119757) (lf 123158187999296) (lf 11611119757) (lf 11611119757)) (lf 9002857884217955877012) (lf 51132995575837) (lf 9445872513899808129212)) (node (lf 119859250970779) (lf 12953575583) (lf 1013431976714698912) (lf 3547567)) (node (lf 319523) (lf 12175328519692063703106) (lf 2056427) (lf 3482023)) (node (lf 15906218149) (lf 5704933395) (lf 2056437) (lf 105563585773596))) (node (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124083) (lf 139103053717709) (lf 3227907)) (node (lf 8117414155484147122316) (lf 141300197744801) (lf 125909316706469) (lf 3178833)) (node (lf 15369347237) (lf 7315496973) (lf 139104396091565) (lf 3391869)) (node (lf 16040452263) (lf 121510330785941) (lf 1024117) (lf 116558836432926)))) (node (node (node (node (lf 1351817) (lf 16107044899) (lf 1351817) (lf 1351817)) (lf 106114751733905) (lf 6510288983) (lf 206715971502168)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187741) (lf 6376054815) (lf 3309861)) (node (lf 53328528777241) (lf 15369609413) (lf 7047274597) (lf 3408225)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1080995317913600174) (lf 116557896908816))) (node (node (node (lf 11342651529) (lf 116560312827956) (lf 11342651529) (lf 11342651529)) (lf 33538661834773) (lf 53332555817045) (lf 114852565098911132447113276)) (node (lf 10805780617) (lf 9298023808194401632412) (lf 53332689952801) (lf 3424565)) (node (lf 106113677893785) (lf 127008023109831) (lf 132506789388457) (lf 3506535)) (node (lf 1417261) (lf 15101206733) (lf 9445818464107209818288) (lf 117657945423896))) (node (node (node (lf 96217938927759) (lf 15772155968) (lf 96217938927759) (lf 96217938927759)) (lf 1564839) (lf 105181121531399715726917660) (lf 210014909087838)) (node (lf 51131384569883) (lf 1581121) (lf 1153045214430625952) (lf 3293509)) (node (lf 55528357437477) (lf 1794255) (lf 62129722662957) (lf 3506547)) (node (lf 1433647) (lf 14698586323) (lf 2056439) (lf 123155772080156))) (node (node (node (lf 10109185075051814354963) (lf 14227955796) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 16845873339) (lf 9298167940976811344076) (lf 3350935)) (node (lf 34636696870927) (lf 141300197630113) (lf 9003056068993060733092) (lf 3391829)) (node (lf 11745435815) (lf 14832738501) (lf 8855504637150434525356) (lf 3506557)) (node (lf 62125695688721) (lf 1098995421161226388) (lf 8389566565) (lf 126454441230366)))) (node (node (node (node (lf 1613965) (lf 11274838056) (lf 1613965) (lf 1613965)) (lf 8855301943827497320616) (lf 53332287332377) (lf 8389615675)) (node (node (lf 14295670933) (lf 131956697071716) (lf 14295670933) (lf 14295670933)) (lf 139100906021021) (lf 123710025195679) (lf 3162411)) (node (lf 53328528744465) (lf 1876165) (lf 7047274537) (lf 3514795)) (node (lf 368675) (lf 62128917192783) (lf 62129856946257) (lf 126453501706256))) (node (node (node (lf 10268844169) (lf 126455917625396) (lf 10268844169) (lf 10268844169)) (lf 93091568025196665124454420) (lf 51133398294557) (lf 141304224653533)) (node (lf 32437673631771) (lf 4362592303) (lf 12986944728738600452128) (lf 3178813)) (node (lf 106113677861009) (lf 14027382921) (lf 1925227) (lf 3211631)) (node (lf 4094009381) (lf 123709085556881) (lf 958547) (lf 10201423896))) (node (node (node (lf 113261375783055) (lf 14362001475) (lf 113261375783055) (lf 113261375783055)) (lf 434217) (lf 139103053766869) (lf 141304224686305)) (node (lf 85837127663781805736280084) (lf 4362592305) (lf 128658297356515) (lf 3227975)) (node (lf 99517413531813) (lf 1679437) (lf 68726792429613) (lf 3424633)) (node (lf 4228243495) (lf 51133264076869) (lf 2056419) (lf 15771861020))) (node (node (node (lf 46731190509587) (lf 123159664394326) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311931) (lf 1826911) (lf 3547567)) (node (lf 10805829787) (lf 9445602264933595480224) (lf 61029942616135) (lf 3359063)) (node (lf 126455515512999) (lf 8707854109071898083468) (lf 7584211047) (lf 3408255)) (node (lf 62126769446929) (lf 48934106587207) (lf 7852433461) (lf 138549069316126)))) (node (node (node (node (lf 882795696851353736) (lf 125355600674856) (lf 882795696851353736) (lf 882795696851353736)) (lf 3959840787) (lf 6376104027) (lf 16980598971)) (node (node (lf 1761433) (lf 131956831289446) (lf 1761433) (lf 1761433)) (lf 106115557073053) (lf 122609976598687) (lf 3326251)) (node (lf 106113677910173) (lf 56630687948871) (lf 7584161833) (lf 3424613)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 13577312605488242360368) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 138550545711156) (lf 42333143965709) (lf 42333143965709)) (lf 846776247694688404) (lf 53332555767837) (lf 139104127525053)) (node (lf 120409073885339) (lf 11732417495893935505438) (lf 141302345474257) (lf 3309887)) (node (lf 7084274890716363292816) (lf 1044949476048404616) (lf 1007723) (lf 3375473)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 811091) (lf 86871887822876))) (node (node (node (lf 82209907429036952849072140) (lf 876611) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 532505) (lf 139103322218709) (lf 141304157569248)) (node (lf 121506572181645) (lf 106115691421857) (lf 107598678076773038304280644) (lf 3244363)) (node (lf 125906229469349) (lf 5436448781) (lf 139104396091621) (lf 3539321)) (node (lf 12819243183) (lf 102762089264516544363790356) (lf 1859763) (lf 92369580261406))) (node (node (node (lf 46732801155093) (lf 15772336214) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311917) (lf 6510338135) (lf 3293461)) (node (lf 18144022470673) (lf 581699) (lf 13208364209916567142438) (lf 3490135)) (node (lf 3288670245) (lf 7449747535) (lf 7584210991) (lf 3539327)) (node (lf 97318524493969) (lf 1540279456911474758) (lf 16443547861) (lf 548899))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15435874339) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 132503030833321) (lf 53332287348821) (lf 2023639)) (node (node (lf 117108525703317) (lf 15033262176) (lf 117108525703317) (lf 117108525703317)) (lf 95507501207548606221221916) (lf 6376087639) (lf 3522847)) (node (lf 53328528793617) (lf 1459212463857246274) (lf 9076870067985174806694) (lf 3211615)) (node (lf 128104984289445) (lf 14966989007) (lf 132507192058031) (lf 92368640737296))) (node (node (node (lf 10268844169) (lf 138549740404776) (lf 10268844169) (lf 10268844169)) (lf 1482805) (lf 14698569883) (lf 14020088513050675347516)) (node (node (lf 10330573015638421438472) (lf 16913358972) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100905971869) (lf 1843297) (lf 3326259)) (node (lf 106113677910161) (lf 14430101703) (lf 132506789404841) (lf 3408231)) (node (lf 1925295) (lf 14027448465) (lf 9445818464107210014928) (lf 105563317338136))) (node (node (node (lf 918828892453732493) (lf 125357211287616) (lf 918828892453732493) (lf 918828892453732493)) (lf 1098981675319459988) (lf 68725718556701) (lf 9335178535360133824700)) (node (lf 1286173) (lf 106115691307167) (lf 1153045214564941984) (lf 3178821)) (node (lf 417827) (lf 1695949) (lf 1941613) (lf 3506545)) (node (lf 15906349229) (lf 6107619411) (lf 2007267) (lf 10469531676))) (node (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819341499) (lf 121510330736797) (lf 3252619)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 9003074085041039229124) (lf 3211601)) (node (lf 15369412773) (lf 14027432133) (lf 139104127590605) (lf 3416479)) (node (lf 16040583343) (lf 1098999269653364932) (lf 958565) (lf 117658348077086)))) (node (node (node (node (lf 1613961) (lf 16912449571) (lf 1613961) (lf 1613961)) (lf 132504104607913) (lf 53332287348761) (lf 2056315)) (node (node (lf 12147990677) (lf 126459138850916) (lf 12147990677) (lf 12147990677)) (lf 139101174472891) (lf 6375989279) (lf 3227943)) (node (lf 35736342732817) (lf 1679557) (lf 57731273498665) (lf 3440993)) (node (lf 1044928033423917192) (lf 16040714439) (lf 1076488969238724782) (lf 117657408552976))) (node (node (node (lf 1253513) (lf 117659824472116) (lf 1253513) (lf 1253513)) (lf 4094074917) (lf 68725987057755) (lf 14020088509751603462204)) (node (lf 87971199090824) (lf 9298010295745849426076) (lf 53332555800657) (lf 3506485)) (node (lf 123705863938201) (lf 126458200178887) (lf 15638241449) (lf 3539303)) (node (lf 3288703013) (lf 16174948557) (lf 9445818464106941382832) (lf 123155503644696))) (node (node (node (lf 113810124972175) (lf 131954281152576) (lf 113810124972175) (lf 113810124972175)) (lf 2023591) (lf 123709890978005) (lf 210014909087806)) (node (lf 51131384602653) (lf 4362592317) (lf 1859683) (lf 3342661)) (node (lf 55528894308389) (lf 1925327) (lf 68727060930637) (lf 3252619)) (node (lf 3288719399) (lf 14698602707) (lf 2023651) (lf 125354795368476))) (node (node (node (lf 1220629) (lf 15772319828) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 8265136760400524181660) (lf 3416479)) (node (lf 10551960966121102983182) (lf 869299194305052832) (lf 9003074083391570215076) (lf 3424597)) (node (lf 127005338443943) (lf 15906480325) (lf 9298240007368015970476) (lf 3539325)) (node (lf 62125695672361) (lf 9003002017000365523092) (lf 8389566549) (lf 10604077086)))) (node (node (node (node (lf 1351829) (lf 116559507521576) (lf 1351829) (lf 1351829)) (lf 8855234388183685070992) (lf 5973385241) (lf 1007707)) (node (node (lf 954862087519273109) (lf 138553766936676) (lf 954862087519273109) (lf 954862087519273109)) (lf 106115557138605) (lf 123710025162959) (lf 3195179)) (node (lf 53330676293657) (lf 15369609413) (lf 7584161893) (lf 3539297)) (node (lf 876589) (lf 53331750412305) (lf 62129722695761) (lf 15771762704))) (node (node (node (lf 11342585993) (lf 12080472116) (lf 11342585993) (lf 11342585993)) (lf 103915996881045) (lf 68725718605853) (lf 141304224653501)) (node (lf 50029859676187) (lf 4362592287) (lf 12986944728738332016672) (lf 3277117)) (node (lf 123705863905425) (lf 14027366537) (lf 893035) (lf 3285391)) (node (lf 7315234853) (lf 16175079633) (lf 1007715) (lf 15771828248))) (node (node (node (lf 113261375897743) (lf 15033172035) (lf 113261375897743) (lf 113261375897743)) (lf 434201) (lf 121510733455517) (lf 141304224686273)) (node (lf 85837127663781805736230924) (lf 4362575921) (lf 1876069) (lf 3293511)) (node (lf 11611218085) (lf 5436448837) (lf 110016382146554406048989228) (lf 3449251)) (node (lf 7449468967) (lf 48933972254741) (lf 2056403) (lf 131951865233436))) (node (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 68723570860085) (lf 53332690034775) (lf 3383707)) (node (lf 8191210140627843104910) (lf 1153027620231053472) (lf 13208364209916567371846) (lf 3408215)) (node (lf 1384489) (lf 1695823) (lf 62129856897103) (lf 3441023)) (node (lf 91880723694654925561987088) (lf 52232775721031) (lf 16980549861) (lf 11274616867)))) (node (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 11289668610479358230546) (lf 104576584825608357357961242) (lf 1135045110511911098)) (node (node (lf 1761439) (lf 138553901154406) (lf 1761439) (lf 1761439)) (lf 139101174472877) (lf 1008928926708973726) (lf 3178801)) (node (lf 123705863954589) (lf 47834057990151) (lf 132506789404901) (lf 3457381)) (node (lf 1433773) (lf 62128917192721) (lf 13577312604388730732592) (lf 86871619387416))) (node (node (node (lf 10537279629) (lf 12885450816) (lf 10537279629) (lf 10537279629)) (lf 1098981675319574692) (lf 68725987057741) (lf 9445872513900345131228)) (node (lf 120409073901723) (lf 12953575611) (lf 123709890896033) (lf 3350935)) (node (lf 8264866511433774596240) (lf 127556637982856) (lf 1941739) (lf 3408241)) (node (lf 11879686285) (lf 1728595) (lf 679987) (lf 10469269532))) (node (node (node (lf 114910844559501) (lf 1925187) (lf 114910844559501) (lf 114910844559501)) (lf 335897) (lf 123709890928797) (lf 141304157569216)) (node (lf 6936696433977169445004) (lf 141300197744829) (lf 107598678076773038304280612) (lf 3260747)) (node (lf 15369314469) (lf 6241755205) (lf 132507057823949) (lf 3187075)) (node (lf 11879702671) (lf 102762974726248130400632852) (lf 1728691) (lf 98966650126366))) (node (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311901) (lf 53332690001951) (lf 3326229)) (node (lf 35736342749213) (lf 680003) (lf 9076870068535266394310) (lf 3539287)) (node (lf 7046832169) (lf 6375989319) (lf 7449927759) (lf 83572547584016)) (node (lf 132503030849705) (lf 1540282755513507910) (lf 16443547829) (lf 14227767331))))) (node (node (node (node (node (lf 1155209) (lf 876579) (lf 1155209) (lf 1155209)) (lf 106114751766673) (lf 5973401685) (lf 958553)) (node (node (lf 12147957909) (lf 15772418144) (lf 12147957909) (lf 12147957909)) (lf 95509714830349899919622172) (lf 6376087583) (lf 3178789)) (node (lf 53330676293663) (lf 1459221259950268482) (lf 1908841) (lf 3318163)) (node (lf 792726454291169416) (lf 16040730831) (lf 132507191861423) (lf 98965710602256))) (node (node (node (lf 11342585993) (lf 105565196386356) (lf 11342585993) (lf 11342585993)) (lf 4094074931) (lf 9224371956933029675162) (lf 14020088513050675216444)) (node (node (lf 10805780629) (lf 138554572243056) (lf 10805780629) (lf 10805780629)) (lf 139100905906333) (lf 53332690051153) (lf 3375413)) (node (lf 123708011454623) (lf 15503843527) (lf 15638257833) (lf 3424615)) (node (lf 1925307) (lf 132506252353743) (lf 9445818464107210014896) (lf 10201096216))) (node (node (node (lf 17043571204103) (lf 126456722931776) (lf 17043571204103) (lf 17043571204103)) (lf 1564851) (lf 68725718491165) (lf 9445872510601273245884)) (node (lf 33537319477275) (lf 12819325087) (lf 9445746397716005126304) (lf 3227973)) (node (lf 811043) (lf 1794253) (lf 68727060930661) (lf 3359091)) (node (lf 15906218125) (lf 5839151123) (lf 2007251) (lf 116558702215196))) (node (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107379) (lf 139103053717661) (lf 3293443)) (node (lf 1302559) (lf 141300197728433) (lf 9003074085041039229092) (lf 3293521)) (node (lf 1368103) (lf 14832771277) (lf 139104127590573) (lf 3441021)) (node (lf 8781505959783715618958) (lf 990909030104334484) (lf 958549) (lf 123155906297886)))) (node (node (node (node (lf 1220749) (lf 98967321215016) (lf 1220749) (lf 1220749)) (lf 132503030800529) (lf 5973401625) (lf 1024123)) (node (node (lf 14295474325) (lf 15301697636) (lf 14295474325) (lf 14295474325)) (lf 103916399665309) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 53328528777233) (lf 15369674949) (lf 7584161895) (lf 3473761)) (node (lf 1044931881915957384) (lf 13893165199) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 1384585) (lf 123157382692916) (lf 1384585) (lf 1384585)) (lf 4094074901) (lf 53332555816989) (lf 141304224768221)) (node (lf 1269787) (lf 1564735) (lf 12986944728738600517712) (lf 3522869)) (node (lf 106113677893777) (lf 14027382981) (lf 16175145129) (lf 3178861)) (node (lf 4094042157) (lf 14027432081) (lf 9445818463007429755056) (lf 125354526933016))) (node (node (node (lf 113811198713999) (lf 138551351017536) (lf 113811198713999) (lf 113811198713999)) (lf 135252682358950) (lf 139103322218715) (lf 210014908956734)) (node (lf 85835946946058649289785356) (lf 35738356260913) (lf 6913040483) (lf 3162439)) (node (lf 55528894341157) (lf 1925339) (lf 68727060930605) (lf 3375481)) (node (lf 4228259887) (lf 119861130461395) (lf 2023635) (lf 126454307012636))) (node (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3449251)) (node (lf 10551960982613844549658) (lf 1153027620231151792) (lf 9003074085041038983332) (lf 3490133)) (node (lf 15503532199) (lf 15906611405) (lf 9298226494919463764140) (lf 3359103)) (node (lf 35737416605713) (lf 1098999269653250196) (lf 8389566517) (lf 15771877406)))) (node (node (node (node (lf 1613973) (lf 117659019165736) (lf 1613973) (lf 1613973)) (lf 8855301943827497320592) (lf 6510288921) (lf 1007675)) (node (node (lf 1302681) (lf 15435915366) (lf 1302681) (lf 1302681)) (lf 106115557138589) (lf 123710025097375) (lf 3244331)) (node (lf 53330676293649) (lf 15369674949) (lf 62129454227497) (lf 3375461)) (node (lf 483363) (lf 62127843434513) (lf 13577312605488510992464) (lf 131951059927056))) (node (node (node (lf 11342651529) (lf 15772057652) (lf 11342651529) (lf 11342651529)) (lf 134702859460757) (lf 53332555767885) (lf 141304224522429)) (node (lf 102815008792731) (lf 4228341791) (lf 12986944727638820388896) (lf 3309885)) (node (lf 123708011454617) (lf 127557309087940) (lf 909419) (lf 3309935)) (node (lf 7315365933) (lf 15101206673) (lf 1007699) (lf 131951596797976))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 4362412057) (lf 139103053766813) (lf 141304224555201)) (node (lf 88521223397525) (lf 11806208975238779502624) (lf 59930162520133) (lf 3162443)) (node (lf 125905692598437) (lf 6241787981) (lf 110016824881924623630434348) (lf 3473785)) (node (lf 7449600047) (lf 51132995510293) (lf 2056371) (lf 138548935098396))) (node (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860061) (lf 6510338139) (lf 3522833)) (node (lf 1318945) (lf 1153027620096835744) (lf 13208364209916567371814) (lf 3424599)) (node (lf 2751782949) (lf 5436465223) (lf 62129856897071) (lf 3473791)) (node (lf 91882494649641645491191848) (lf 12617996333166656897094) (lf 16980549845) (lf 12080021539)))) (node (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 1482931) (lf 14967087323) (lf 2072701)) (node (node (lf 14362591384) (lf 16107044971) (lf 14362591384) (lf 14362591384)) (lf 139101174472861) (lf 1008928926708908190) (lf 3211569)) (node (lf 88521357598865) (lf 56630687883271) (lf 15638257893) (lf 3506533)) (node (lf 1532077) (lf 12396716465226540220432) (lf 141303419363561) (lf 10200834072))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 1098981675319574676) (lf 68725987057693) (lf 9445872513900345131196)) (node (lf 102265185861787) (lf 106115691405471) (lf 141302345474209) (lf 3408193)) (node (lf 8265006124671624773776) (lf 127557309087880) (lf 1958123) (lf 3441009)) (node (lf 15906250925) (lf 5839167571) (lf 13651140117477859147826) (lf 92369446043676))) (node (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1405158271601672216) (lf 139103322218701) (lf 141304157438144)) (node (lf 8117414157133615939732) (lf 106115691323553) (lf 107598678058756990325784612) (lf 3293515)) (node (lf 12148121765) (lf 7315497029) (lf 132507057823917) (lf 3219847)) (node (lf 16040468655) (lf 102762974708232082422267924) (lf 9224480056518695862450) (lf 105563719991326))) (node (node (node (lf 10182836931263069331474) (lf 138552827412566) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 68723570810925) (lf 6510338127) (lf 3375385)) (node (lf 53328528793629) (lf 811075) (lf 9076870068535266394278) (lf 3391835)) (node (lf 97318121824421) (lf 7449731143) (lf 7449927727) (lf 85771570872336)) (node (lf 106114751783057) (lf 1540282755446358086) (lf 16443416757) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a6420840b1085 0x22ae431840b10c9 0x22ac208840710e5 0x8ec2e482449157) (w 0x2340af82a10477 0x22be0ac823a915b 0x183c32748b1811a 0x22d61df83f89167)) (q (w 0x22de31185b707b1 0xcea45cc5b70c9d 0x1d9438c48bb8a4e 0x190a45fc73d117b) (w 0xff2321c6470b86 0x8fa323c47d081a 0x1dc437948c1852e 0x23163b287629187))) (q (q (w 0x12c431188c78e16 0x13a42e284ee9193 0x17442ed84fe89d3 0x232e2b9864c89df) (w 0xf9a06bc0d7017d 0xfa21f3c3ef0b8e 0xfbe2fb863d0baa 0x1d84466c7710edd)) (q (w 0x122c313864f119f 0x170411f48d18c1e 0x235618883ea91a7 0x231439e48d78126) (w 0x236e2cb862311b3 0x20e441d855b1061 0x213c09387f291bb 0xb140d448df9116)))) (q (q (q (w 0x133c27a42bf857e 0x1dbc3b8874e858b 0x238e04583e891c3 0x239637987710dd1) (w 0x1b6235fc7650d7d 0x4843f348e78ebe 0x1dc438448e9826e 0xf7a476c76f11d7)) (q (w 0x179c20383f711ca 0x1d1c2df48ef877e 0x143c2cd47478cea 0x23ce3b286ea91e3) (w 0x14b442248f58e16 0x14b427248f79022 0x23ae47586f291f3 0x5bc28048fb87ee))) (q (q (w 0x211c47ec3290c02 0x1e8247fc8411022 0x24063d887ab11fa 0x211a388c7130e21) (w 0x23fe40888ff0a4e 0x1ec43d085271201 0x240e307864a9203 0x192a376c7550dd9)) (q (w 0x1c2c25b49058b6e 0xf92483c6eb0cda 0x17fc47149098612 0x56c44881a891c7) (w 0x142c440490b82a6 0x243e09587ba921b 0x1f1a488c7710ec1 0x6a2489c7c10116))))) (q (q (q (q (w 0xc241f349158406 0x246610682f6922f 0x1cea48dc3b50995 0x247e391891d8ee2) (w 0x20aa490c55b0c85 0x12d2491c5f90bee 0x1c1c36f49258e12 0x249e0cd83430d32)) (q (w 0x1902494c20d05dd 0x24b62fc892b8532 0xf6e1ed85b307c1 0x1a6e0cd866b0d35) (w 0x1902497c3c907d1 0x6a2498c2a50bf2 0x21441549338c36 0x8fa489c9130106))) (q (q (w 0x6e40d44935843e 0x1aa63b286a8926f 0x24e623485610c85 0x24ee3db85150f5d) (w 0x5bc49ec6030a05 0x2506152823e927f 0x1bba1f0c90707c1 0x10e43dc49438e26)) (q (w 0x20bc09b8826928b 0x219409b883e928f 0x21cc09b88409293 0x4b408c87e69297) (w 0x253e3aa8752929b 0x1c8a4a8c8f30ea1 0x185432749538ee2 0x255e30c842692ab)))) (q (q (q (w 0x132a34cc6990335 0x24743b749598852 0x24c24adc64d123b 0xdac1a8495d88c2) (w 0x1324265838b083e 0x25862e4863c92bf 0x6424b1c9510c15 0xbd24b2c20302a6)) (q (w 0x8142d74967841a 0x17e44a049698ac6 0x102c1fe4941843e 0x14bc106818e92d7) (w 0x4ac14f82f692db 0x25c63aa876692df 0x189a4b9c43f0c4d 0x92c17649758c1e))) (q (q (w 0x25e6307862492ef 0xfaa4bdc4290c4d 0x1afc3b1497d862e 0x25fe04080ac8d7f) (w 0xc3c2754981805a 0x261623d83f69307 0x16041a188e70e65 0x26263aa86f6930f)) (q (w 0x26361fb898b8eea 0x1a5c4c7c74d0cc5 0x70c2b64991800a 0x6424c9c4e509d6) (w 0x26562b681bf0386 0x265e14882a30351 0xd0c002898f0db5 0x19b43b18626931f)))))) (q (q (q (q (q (w 0x266e46386269333 0x1b6a4cec15f0481 0x16d426e499f8e9a 0x19d437989849343) (w 0x269601381909347 0x269e05c8457084d 0x6a24d4c56509c9 0xa9c0d449ab82e2)) (q (w 0x23b432742938526 0x19a63358668854f 0x1c641ec85bb09b5 0x1bea335c66d0dd6) (w 0x183432746fb8e26 0x2344a04713855e 0x189c16888b28e33 0x1c243b087750962))) (q (q (w 0x1bcc37b86750cde 0x17b430783bf07ee 0x183c31142d18872 0x1bde10f85de8ceb) (w 0x17cc21d807d07b9 0x26be15e82f0935b 0x12c247dc8fb0961 0x266c25849b191ea)) (q (w 0x16b40df85a49337 0x18924d9c5a50ade 0x19cc34049b58a9e 0xbd414d82be8d03) (w 0x12d24dbc11b05ee 0x1e43e049b9873a 0x26f637687669377 0x1bbc31385b707b9)))) (q (q (q (w 0x1ab433786710ece 0x198c002466f8d56 0x17b433746638cca 0xf7447289848ccb) (w 0x764177466f877e 0xda42b7467183c2 0x1f92355c5a70b5a 0x188a356c47b0906)) (q (w 0x87c11e46ef86be 0x270610f8836937f 0x19324e1c16d0351 0x19cc35749c5855e) (w 0x1abe4c8819a8ce7 0x66a4c8c161137d 0x26f41ee46978d2e 0x1b6c1a149c78c46))) (q (q (w 0x272614481a88db7 0x8ea4e5c2971269 0xa3c0d449cd8292 0x212c3e182a18542) (w 0x1afe35f862c939f 0x1d8c1ec85b70c4d 0x1d024e8c66d0dd6 0x274e38787418e86)) (q (w 0x8fa05cc0b9084d 0x1ec4dd49d5802a 0x275e2b384e69377 0x276608a810b0f85) (w 0xbb24edc2c30fe5 0x10ec1ee49dd8586 0x27861df898493bf 0x12c24f1c43b0961))))) (q (q (q (q (w 0x11ec16849e58216 0x19b43b1897485a3 0x279e111826e8cdb 0xd0247dc47b11f5) (w 0x4bc07249e98722 0xff447584b493d7 0x27be18b83e693db 0x20424f8c47b102d)) (q (w 0x183c31449f382de 0x17cc21d866e8c53 0x27d6012805e8cdf 0xfa2337c07d0cdd) (w 0x241c4d649f788ce 0x392483c3bf0876 0x3fc4cd49f9800e 0x188a4fdc5ef0502))) (q (q (w 0x25c3f249fd8a8e 0x153c13f862493ff 0x26264c483f69403 0x1c161a188e70e09) (w 0x2b2473c03d13e9 0xa043e149f5806e 0x272614a89c89407 0x26aa0e0c1c10555)) (q (w 0xfaa4d5c2950512 0x15140e44a058792 0x122c15a864e940f 0x282e4de86269413) (w 0x177a4adc95b0b31 0x150c1a78541079e 0x283e24583fc941b 0x28461fd85bb09e9)))) (q (q (q (w 0x18fc2eb81b90479 0x641f54a13837e 0x285e50583dc942b 0x17b450cc60f088a) (w 0x26fc00a88d29437 0x192a469c5c1043e 0x11141ee4a1d8ae6 0x2cc05a8926943f)) (q (w 0x288e48e859a9443 0xce419e83b50a61 0x289e511864a944b 0x93a514c7550ee9) (w 0x25c438d4a2b8b92 0x26fa517c625145b 0x124420149d593aa 0xeac1a88a31879a))) (q (q (w 0x188a519c3390742 0x23941ee4a358b6a 0x122c45a48e5916a 0xa6445289c8946f) (w 0xa2c14d81a89473 0x244648887228517 0x133c2a384f70c4a 0xe342c54a3b8bd6)) (q (w 0x14c44f488da947b 0x183c2c785470ae6 0x13e40bb84dc8a63 0x1d943aa87250e36) (w 0x143426787630ece 0x15f42bf89268a1b 0x28fe22289748aff 0x13fa520c4290981))))))) (q (q (q (q (q (q (w 0x1d5439f4a4389a2 0x1f7a522c7270b32 0x29262458a47812e 0x151c522ca4509ed) (w 0x293604d88409497 0x293e30785731475 0x292e26785731495 0x2b4528c00b0481)) (q (w 0x22fc2cc4a53810e 0x15cc27a48bf89ba 0xbdc160828a94ab 0xa2c4d74a5785ea) (w 0x295c10482010352 0x296e2b9859894b3 0x1eda52ec5b509e9 0xeac2654a5f8ae6))) (q (q (w 0x26f43154a6188be 0x298e3aa871a937b 0x52c3158a2d09b9 0x22fa315c5eb0aa6) (w 0x292c2f5854702ee 0x1c9a0bbc573099e 0x183c51348bf9452 0x1ca63a18728944f)) (q (w 0x28a6140844511a1 0x2c402380490d5d 0x3ec07780f10166 0x3c62a386248093) (w 0x29962b883190a09 0x299e43f848b0fe5 0x70238ec7430e39 0x706120823f04ca)))) (q (q (q (w 0x79a3a1c1d905e9 0x175c11f4a698096 0xb0410481a894d7 0x29b617882f7057a) (w 0x1d4a537c171049d 0x182c313897192e2 0x29ce2f1860f14e3 0xfa253ac8c30e9d)) (q (w 0x14a42b74a778126 0x196410085ad0b56 0x1ed42b885730f6e 0x94c46b87a294f3) (w 0x29ca53dc5cf0b82 0x29fe2038a7d888a 0x144c53f8a7b0f51 0x180c30287b10f56))) (q (q (w 0xfd427d4a7b8f72 0x49c04f4a818c96 0x15cc3db865905ea 0x1d9439287731502) (w 0x178c53986270ec6 0xf9a540c3f10c1e 0x138c2694a838032 0x1eac1e485df07d6)) (q (w 0x10a42268a810c3a 0x17fc04982411506 0x138e3d887b90f6a 0x2894267831909f1) (w 0x59400c800b0f5e 0x14a4275461d8f62 0x133c2b987af0f6e 0xc6427c84fb099a))))) (q (q (q (q (w 0x90400b80091466 0xf540694a258f6a 0x15141a984db1442 0xbd42d58a7901ee) (w 0x1edc2be8659076a 0x133c0bb862b09ee 0x187451285fd0f5e 0x1e7439286830e36)) (q (w 0x2743b286c30eaa 0x1eac3b1876d0ece 0x111453f8a730c4e 0x1ec428984e30f52) (w 0x59c0b881e303b2 0x5d43078a7b049e 0x87c3cf87b30f4e 0x1e6c14a828904e2))) (q (q (w 0x272416081cb052e 0xa643dc85e30f6a 0x182a1eac2530f46 0x5944df462b91c2) (w 0x1edc0bb87af0bfa 0x195c32c85130f72 0x1e8c0b886710f62 0x29d41fc48e184a6)) (q (w 0x101c1df8a758c16 0x29ee469824e94f3 0x1e8c10f82c111c2 0xaf40d448e184a6) (w 0x2a1605b826e9503 0x2a1e203898b1169 0x22ca53dc21f14f5 0x195c31f4a898c56)))) (q (q (q (w 0x17942038a890f72 0x144c24587af0f52 0x1eac0b081c30126 0x18144df823f0f62) (w 0x87c2e085cb0c06 0x2a361f8809e9517 0x1df40e482110f6d 0x188c02485450a8e)) (q (w 0x1dc436187610d0a 0x1e9c459876f0ef6 0x183c0d5879f0f66 0x16741c884c88edf) (w 0x188c3b187650e7a 0xb7c10487b70a8e 0x14343d84a8f85c2 0x188c20183190652))) (q (q (w 0x11cc54781c90a8a 0x183c22285190ede 0x3c3dc87af0f52 0x17842fc85fd0bfe) (w 0x1e6c4df823b0b8e 0x2a343d588ad02be 0xaf43ce81a91516 0x1ed453d82af0586)) (q (w 0x57e47082530f46 0x8ea286c3d50496 0x28ca3b7c0090016 0x124424a8351061a) (w 0x13f253dc7b50806 0xca453d4a8b8ae2 0x17040b985c70ede 0x23840ba82530f46)))))) (q (q (q (q (q (w 0x37a0afc3d502be 0x22b404681a9016e 0x188c21484450f36 0xbc432c87b70a8e) (w 0x22d4245879d024e 0x1d543b887670de6 0x183c30587530e9e 0x57c3d584070f6a)) (q (w 0x1ee43d787a90a32 0x17842fc85fd0bfe 0xf5447082530f46 0x87c1ea89d50a1a) (w 0x9743d282530f46 0x182c4a883dc82bf 0x87c09b8a5287ab 0x1bce3a8860a8a1b))) (q (q (w 0x21a23a9c55b0c7d 0x13da470c86f0ae6 0x29fc3e649518ae6 0x21a253dc867112a) (w 0x2a3644e87cf14fe 0x88449bc1db126d 0x91617b823f048a 0x29e2547c08b07d5)) (q (w 0x27342704a918bce 0x2a562458a789527 0x2a5e2e285db0479 0x1bd451b4a9989ce) (w 0x902375c6eb0eca 0xbd251bc5c50bb6 0xed42d64a9b83be 0x19a40024a9d8a52)))) (q (q (q (w 0x35401c8a208cd3 0x287a510c0fb01a6 0x1bae20383bf0dd6 0xbc254fc9710c15) (w 0x2a8e1388aa1855e 0x93a552c2011391 0x1704553c2c10e86 0x2b43b78a531392)) (q (w 0x17042864aa9843e 0x8ec15e89369557 0x2a9c4e482f105ee 0x21c10f81371556) (w 0x1fbc54a887a9557 0x1464556c0970136 0x178c555886d1122 0x2aae28685ff0bfa))) (q (q (w 0x2a3453f81770fa9 0x21da53dc61f14f6 0x29ec43a887d02ee 0x146c28c889294f7) (w 0x27245378a7a951b 0x87c138829705ba 0x29ee04d876f151a 0x21a416e8a6f1391)) (q (w 0x219c43781770ede 0x2a3410f80ad14f6 0x29ee556886c82ef 0x1964546808702ee) (w 0x17042fe85ff1556 0x5de2f181370a1a 0x17e445280871551 0x2aa609b81770a1a))))) (q (q (q (q (w 0x26c5338a7910fd 0x17fc4388a67812e 0x229c28d850d0bc2 0x5dc55486570cb2) (w 0x143601280ac82ef 0xb044e44aa9810e 0x29ea555c2f705ea 0x178c5298a7b8bfe)) (q (w 0xbdc5558299114a 0x1f52557c21f026e 0x1e42558c87d14fe 0x2ac40f88793149e) (w 0x21bc52788688f23 0x26aa3c8c79110ce 0xb74127879114f6 0x1dbc0128271052e))) (q (q (w 0x17fc04380ad0136 0x178c10f85c10bfa 0x87c0bc813714a6 0x7a40be8aaf0cb2) (w 0x2aa43cc42dd82ee 0x196416e88a703e2 0x7a409b8aaf0cae 0x1f8a0bbc17702fa)) (q (w 0xad446842dd8916 0x26ae22286268f23 0x29ee2fe81650481 0x93a557c45b1505) (w 0x29fc41f4ab183c6 0x2ace2fc85ff109e 0x93c0b983270671 0x11342e784bd06a2)))) (q (q (q (w 0x9941f58a8308b2 0x29fc155883f0346 0x9c43e1884b0c3e 0xed42a285aa9507) (w 0x29e653c883e956b 0x64541884f155e 0x9c45598241133a 0x21142f2851902ea)) (q (w 0x122c3e1821f14f6 0x17fc53c4a839082 0x21042458a83047e 0x29ec42285e50a32) (w 0x133c27b4a79843e 0x2abe3018a6e9507 0x1f7c09680ab14f1 0x5dc043809b012e))) (q (q (w 0x2a5441f4a7984b2 0x179453c8a530bfe 0x210453d88450a32 0x25c04d87df010e) (w 0x5de0bb8259043e 0x287a53cc74f0c15 0x179c1df840712c6 0x273613889cc9567)) (q (w 0x1b0255bc4bf0159 0x1dec16b86c18d86 0x2aee15a82d69573 0x16aa55ec4cf09f1) (w 0x18343224abf8c76 0x262c1fc4ac18a8a 0x262e307848b1412 0x2752561c0150479)))))))) (q (q (q (q (q (q (q (w 0x87c562c5f90532 0x1d94392861c958f 0x1ea422286270ec6 0x87c127817109c6) (w 0x2b1c3dc860f0bc6 0x28543d444e38582 0x173c30287ab14fe 0xa244e4879b09c6)) (q (w 0x90411f8271052e 0x1ed456387b9043e 0xa5c53f879a89c7 0x49c16182ed04e2) (w 0x2b262f18a950f3a 0x1edc26e86591569 0x1d542678a4f0e36 0x5c40f187670f62))) (q (q (w 0xb04222824f0c4e 0x9c414b89c90f36 0x183c2f1821f0f6a 0x16ac160858c8e37) (w 0x1edc32c83b505de 0x1c5c26e85450a8e 0x187426787230ee2 0x28cc19283290f62)) (q (w 0x8ec00c876f0f6a 0x1ea456487ab0e36 0x17042fe85ff0f5e 0x2b1c3dc85e309c6) (w 0x2892271c1e902ea 0x189c3b187650e4a 0x1ea456484450f56 0x93c0b880930f62)))) (q (q (q (w 0x272411a879b0582 0x178c10f8271052e 0x1ed456387b90c1e 0x1ea230ec21f1586) (w 0x18143d58ac90126 0x6a238bcac70f72 0xaf41608623140e 0x19643b882ef0ec2)) (q (w 0x14c427c87b70e46 0xc6419487b1099e 0x1ebc30787b51466 0x24007879b088a) (w 0x2b243d5808d002e 0x17fc11b82390f52 0x5d438b861d0bfa 0x138c56387b90bc6))) (q (q (w 0x5ec12e87a503d2 0x5dc0af817902fa 0x10241df8a1a82bf 0xafc17a417780f2) (w 0x9640af4179824e 0x5f63aa872682bf 0x178c20383bf143d 0x22422d83e8846f)) (q (w 0x8e62458a911056 0x25c3ee824f0bba 0x10242e782388813 0x20e428d80970fba) (w 0xb0417a820103b2 0x195c14e828d0352 0x9642528947104e 0x8e60af8253106e))))) (q (q (q (q (w 0x178c04b8a950fb9 0x157418584e48813 0x132c264841f08e2 0x20c41da84d11302) (w 0x144c28c88391066 0x12944a385070a36 0x10240af825304b2 0x94c0af82391076)) (q (w 0x146c20444e387a2 0x138c32c85319072 0x8e441d8259104e 0x2b211cc25302be) (w 0x187604484e3805a 0x251c11c87179056 0x94c0af8259094a 0xa7414681a88473))) (q (q (w 0x192c18c8a8a8e37 0x1bd43b9847307ee 0x1d8c1da87650992 0x144c31388391066) (w 0x102422285070a36 0x1f0438d883b0c1e 0x251c4138aa70516 0x94c41b8259094a)) (q (w 0x17142e0827102be 0x101c11c85e10b92 0x14c441d4239877e 0x8e4204c6570cb2) (w 0x57c12c8253104e 0x96425289470e2e 0x20b211cc15f04a6 0x94c11c85318136)))) (q (q (q (w 0x178c544423982be 0x122c54887168e47 0xb0c41c87dd0a36 0x251c41382f114da) (w 0x94c41b8259094a 0x209c204823902be 0x1c5c0af825304b2 0x94c12c84a5128e)) (q (w 0x57c129853102be 0x17cc03e8a1e8473 0x1c5e1df88e48813 0xfaa393c5ef1451) (w 0x122c4c44755801a 0x1afc16b47638eea 0x2ae450446bf8a8e 0x1a123b8c2b50c1e))) (q (q (w 0x25c3ee46858d86 0x94c12e87a291cb 0x57e0af8239128f 0xce211cc60f1411) (w 0x262605583fb0632 0xc1c1a1899f0d8d 0x267e2a3854d0d8f 0x281e5558aa514d9)) (q (w 0x282614a820905ed 0x9142eb853d0c7d 0x91614c82f1047e 0x28963ea8a1f114d) (w 0x1632514c48b1165 0x14fc2c4458d8a7e 0x162e29f858a8b13 0x15b22b5c53d0ad5)))))) (q (q (q (q (q (w 0x14f42b4456d8a7a 0x15be29e856e8ad3 0x2302519c53f1479 0x14d42ac48c18106) (w 0x155e29a85568ab3 0x5a22aac5350aa9 0x51410e41698286 0xc1e17c8306843b)) (q (w 0xc8a190c2fb0641 0x5040a8432385f6 0xc1617c830482a3 0x260a2c0c5370b01) (w 0x17d44eb49838bf6 0x278620289e093af 0x2a3a473c12911cd 0x17045154a3d8bfe))) (q (q (w 0x287e2f68a1e9457 0xb42509c2a31425 0x14f44ca42d1880a 0x241e2028906932b) (w 0x293a525c5091495 0x179c54a4a4f8a12 0x27ee21f89fa9513 0x1afa4e3c5ed138d)) (q (w 0x179c55646bf8bd6 0x267e29a899e9517 0x28ea2bfc5370afd 0x179c5334a3b8a12) (w 0x16333800494cf 0x66a035c67900d5 0x1a540cd46678d26 0x19e6350821c8337)))) (q (q (q (w 0x872349c6a30439 0x1b5c1a1421d8d4a 0x1a8636c83428d2b 0xd0a351c6dd0685) (w 0x1b841a146a58dbe 0x1b5e37f841c8687 0x16fa20ec7010839 0x1d2c2df46d98e92)) (q (w 0x1b5e3b286d68b7f 0x1a0a36cc7650db1 0x1b0c33b46838d86 0x1ae361806a8cef) (w 0x199a361c75d0d9d 0x1d7434a46678eba 0x66e3af819a8d2b 0x1a32350c75f0d41))) (q (q (w 0x1d34369468d8e9a 0x1a2639a86888d9f 0x1a8a364c7350d91 0x1c1c33d46a38e6a) (w 0x1b2e38386ca8cf7 0x1b9a369c7070da9 0x1c1c00246d58e0e 0x1a9638386a4800b)) (q (w 0x19f2348c6bd0d21 0x1af410e467d8d7a 0x1af62fc8a12843b 0x267a337c4050cdd) (w 0xc441f346dd85f2 0x1372370c45b0dbf 0xc4c1a046e7917a 0x3c237fc529076a))))) (q (q (q (q (w 0x180c28040f18bd6 0x1902383c16f0e03 0x175439ac56b038a 0x17dc1f483e706da) (w 0x85a1b6c45b07de 0xaac11f474983b6 0xed4297833e8557 0x179c2f288668e97)) (q (w 0x20e42b988328e9b 0x1d7e0ac82408ebb 0x267e2fc8765843e 0x284e41c85151061) (w 0x2a3e44a8515114d 0x21ba54ac4071169 0x226a552c8670a2a 0x1f02555c50b0a2a))) (q (q (w 0x18f2556c27904fa 0x179444a47358e6a 0x17a44184ab58bc6 0x5bc27f4ac98bca) (w 0x7fc1038a809597 0xbd2540c2f705e2 0x1c6c0ff8acd8582 0x8845614acf9502)) (q (w 0x1af40ed81a91587 0x2b4612282f705e2 0x392569c6c50609 0x137256ac23b0022) (w 0x17ac45e88c5146a 0xf0c1e0898e946b 0x10ec03c83e0931f 0x19040df893287c3)))) (q (q (q (w 0x17e456849338c86 0x175c4ea4ad18532 0x2b0c11f4ad78c82 0x7fc0d44ac38442) (w 0xabc1764207840e 0x2b6e23b895495b3 0x2b761c983990685 0x269a56fc4790961)) (q (w 0x269e30c8499079a 0x156635287310ab1 0x12c2398c8ed0961 0x2b7a570c42b08ee) (w 0x22e41ee4adf8856 0x1c2c38488f3119a 0x15c42cd4ae38962 0x2b9e26b874695cb))) (q (q (w 0xfa2574c61b0c81 0x118c4844aeb8122 0x165c560864a9213 0x2bb601e80669583) (w 0x19e01e802900cd 0x2952577c5450b2d 0xe6425b4a55899e 0x2bce15b864e95e3)) (q (w 0x5040a384dd1005 0x2bde04e87de95eb 0x215c430854709b5 0x12da57cc2f905fe) (w 0x183c0784afb8872 0x2bfe359828495fb 0x189a580c65b05ed 0x2c1613b8b038c26))))))) (q (q (q (q (q (q (w 0x19d246bc5ff11ad 0x1932583c5eb0a8e 0xf62584c1cf03a2 0x1942585c2fd05f2) (w 0x16aa0e7c1cf03a2 0x155a0e8c64d0ae2 0x155e29a86950e5e 0x1b8e1cf86950dc5)) (q (w 0x100a586c89f10be 0x29a2587c6010652 0x14e426e4a698592 0x14fc0f189969623) (w 0x1544181866a9627 0x2c0e1398b02962b 0x263a58bc71d0ead 0x2c2c1ee83db0606))) (q (q (w 0xdf41c084f4931f 0xa6414b87d68703 0x17e414c89349633 0x2c761aa83049637) (w 0x26fa58fc4cf09b5 0x192a590c5f90532 0x136a591c53b0a6e 0x17fc4384b2586c2)) (q (w 0x2ca619484fc964f 0x11fc25a837b0c95 0x2c4629a8b109657 0x2cb62a981af0c49) (w 0x2bae2ff83c915d5 0x26862a989a11659 0x2c9a596c4830961 0x11cc3914b278bf2)))) (q (q (q (w 0x2cc64258350965f 0x19aa599c27114e5 0x1932335c35506b2 0x1ca43ab4b358c2e) (w 0x27162b889c4966f 0x13fa39cc7390b01 0xd4259cc58502e2 0xb041774b3b90f6)) (q (w 0x2cfe16182ee967b 0x24d25a0c8bf0ca1 0x2d0e2ff82970122 0xd543118a2d09b5) (w 0x2c3a5a2c5eb0aa2 0xabc1774b0f8792 0x148c194833e968f 0x9ae1358ac29693))) (q (q (w 0x22ca5a5c61b0c7d 0x120c3f947318e62 0x2d3e307899a969b 0x11dc36d4b518906) (w 0x1e45714b5388fe 0x8040d44b558876 0x4bc17b4b578412 0x2d6e1e488d696b3)) (q (w 0x188a5aec30d0681 0x15042694b5f8c22 0xcfc006833689a7 0x2d8e47a83dc96c3) (w 0x23343264b658962 0x2da638884b096cf 0x2dae25888ed0c95 0x8fa5b6c2c914dd))))) (q (q (q (q (w 0x21425b7c0910542 0xe0425a4b719616 0x2dce00f83208703 0x16dc38f894307b1) (w 0xd542a88b4509b6 0x154418188b68e3f 0x22de46288f30bd6 0xdde1bd837709e9)) (q (w 0x1c03143818702 0x17ac38f406380ca 0x2dd60b5824e8e3f 0x1c5a5bbc1590321) (w 0x16dc5384b798bce 0x2dee4a7860a94e3 0x2dfe2588b7d8e1a 0x8fa5c0c7110eb1))) (q (q (w 0x20c4a04b838116 0x278e20889e2970b 0x2e1e24b83a10991 0x2e262b9860f11b5) (w 0x151c07882d50b31 0x2e364c087be9717 0xcb25c7c00f00bd 0x183c4ad4b918716)) (q (w 0xefc1ea495b8a8e 0x26c40b43d5880e 0x205403e83d51727 0x10a4230845b0f7e) (w 0x208c0df85150c86 0x1c6c0d48a6d05ee 0x2b4440782c1057a 0x2e5640d85e51042)))) (q (q (q (w 0x203c10f85f914a5 0xc4c2764b9784a2 0x6e45ccc63f0ba6 0x1c6c0d482f70ace) (w 0x2e542fa82c1057a 0x20845cb88110cae 0x1c9c0448814972b 0x26c0168817015a)) (q (w 0x1c9e15789810f7e 0xb45cdc0870159 0x2094393880f173b 0x912393c7db172a) (w 0x2e5632b82458bf2 0x22440b86eb1029 0x1efc2f1806d0136 0x1bae27187db1302))) (q (q (w 0x207440d86031485 0x2a24283850f0a2a 0x26c0448817102a 0x2d5c0ec81df1046) (w 0xbc417a828d0e36 0x20945cb88110cae 0x1f6c39384e30dd6 0x205a271c0971042)) (q (w 0x111415a809b11a2 0x17fc412881504fa 0x4dc40885e10bf2 0x48c3ed812d0f7e) (w 0xf9c54488148dd7 0x187c2b785ab097e 0x194c55f84c0897f 0xe2c1c684bf104a)))))) (q (q (q (q (q (w 0x141c291832d068a 0x208c1da83410672 0x12fe40b81e903e6 0x262437e86c11575) (w 0x6425f8271076a 0x267411f8a7b0482 0x101c05586eb043e 0x4d43c281371022)) (q (w 0xefc07b81230fb6 0x205c05386e1102a 0x145454447278136 0x1b8440a87271046) (w 0x26c40b81230fb6 0x29c10f8a7b1036 0x1c9c3b888248e4f 0x205c00c8271097e))) (q (q (w 0x9044ce823f14f6 0x2044053809b0156 0x1f6c09a8785026e 0x1bac10f80f70246) (w 0x4dc4088251101e 0x156c31e44bf89c6 0x1c6c5ab8acc89c7 0xbc2375ca6d051a)) (q (w 0x15742d747278586 0x234600589828abb 0x1c244c4c8c307f1 0x231e46384b29577) (w 0x206404c84830fb5 0x12c255fc9f1097e 0x11f45c94abb9576 0x17a421f8b7e972f)))) (q (q (q (w 0x182c5c084b4973f 0x206c28a88229743 0x2aec21486de9747 0x102c1de80f7014e) (w 0x1f6c1e4881708fa 0x183c4fd4ba58242 0x29c1f54ba78906 0x205a5d2cba50622)) (q (w 0x209404d8ba70816 0x4843ed8ba50bee 0x1dca5d2c12b0f7e 0xa04459860f1332) (w 0x2e944084999887e 0x12fc40c861d04a2 0x10242db89fa974b 0x4ac09087bf0fb6))) (q (q (w 0xa042db899a93f7 0x1c2c47985f30812 0x27ec5c684390962 0x1044258870b11e6) (w 0x12fc40c8abf0872 0x2e4a4fdcba5102a 0x1c2c47989ad077e 0x104409587bf13c6)) (q (w 0x2e325c9c819157e 0x1baa5c6c39d120e 0x2e344118ba98caa 0x20945c9809b102e) (w 0x12fc40c882113f6 0x2de24fdcba5102a 0x2b43df806d0876 0x104455f80331302))))) (q (q (q (q (w 0x1e14099809b102e 0x205425f881913f6 0x20428649fb974a 0x3fc08287bf0f0a) (w 0x2afe07b80970fb6 0x27ee25f881913f6 0x205c1df84051575 0x25c3ed8b970136)) (q (w 0x27ec1288810971b 0x2e4e1ce859c93f7 0x1f6c1df847d1575 0x26c04b8abf102e) (w 0x10e44124abf8822 0x12fc40c8941157e 0x27ec4078083102a 0x47e08f850c957f))) (q (q (w 0x47a286c5730ca1 0x2df44f1411f810e 0x1f6c08f8784972f 0x2e3208fc0ff021e) (w 0x1efc08f88150876 0x203c25f8819157e 0x22c49a411f93f6 0x177400c8240957f)) (q (w 0x18b25c6c8e307ce 0x10a45c64ba5945a 0x203c08f85ff0116 0x235c08f4b8d93f6) (w 0x2aea5d5c9fb101e 0x102c52980f713e2 0x17741de83c9102e 0x47c2ff8b8d1756)))) (q (q (q (w 0x12fc40c89fb101e 0x15ec30b8926823f 0xfdc328864f06fe 0x8fa4fdc8c3119a) (w 0x96c3d04b8d8bfe 0x7945584bab823e 0x2eb61578a289563 0x1e8412a8b43101d)) (q (w 0x14545be4baf823e 0x2ebc3df4b7d8bd6 0x2ebe21c843f102a 0x27525d8c2a70961) (w 0x203c5d9c21f0bf2 0x2ed608f87a104aa 0x1f6c3bc810116d1 0x2da615782c31166))) (q (q (w 0xbb43c282111045 0x12bc07b81130b2a 0x1c44311860b0962 0x1dd43bc88c5129e) (w 0x2da42f1860f0ee6 0x105c5da8825175e 0x47c3d08bab1022 0x1e14108865a8b2b)) (q (w 0x3dc08982f105da 0x20945d78b69094a 0x2eac4088417176a 0x16025dbc11f0f42) (w 0xe6c1ca85550a16 0x17fc40a43958b22 0x1e8426c8ac307c2 0x3ac068439b823e))))))))) (q (q (q (q (q (q (q (q (w 0xd8c49a805b00da 0xe6c40d85550bfa 0x8445ab8785072a 0x95440784171042) (w 0x208c0eb811f0f42 0xee409e405b8b22 0x16c068c2ed0b52 0x39c062882303ee)) (q (w 0xaec14285070b22 0x1ccc359872f0c16 0x19dc4a7869f0d72 0x1c340cd86670d06) (w 0x15140db82610e2a 0x2edc464899b0962 0x22cc32581d70ae2 0x178c5d78b690b2a))) (q (q (w 0x1fd45da88250c1e 0x2eac40884a5103e 0x47c3d0841704aa 0x2ebc085899a80b7) (w 0x20943df860f0bc6 0x16c1388299052e 0x1e8412a8417101e 0x16e5d58811023e)) (q (w 0x15cc50e891d0b2d 0x7de1e483e481d7 0x27c4241809d0fb5 0x275202dc05b06c7) (w 0x25c43114395843e 0x10542f0860f0c16 0x47c3d085ff102a 0x14542fc88250a8e)))) (q (q (q (w 0x2b521cdc5fd1036 0x11143df8131011a 0x16c40c839b0852 0x17fc40a85f9104a) (w 0xabc16f81d08737 0x19c45a4817283a3 0xed40e8824f0ede 0x231446686230a8a)) (q (w 0x17242e087510e9e 0x4c43df84450bc2 0xe6c411865914da 0x183c2ff88151042) (w 0x17e4412805b1032 0xf861948b6083a3 0x142c40e84d9876a 0x17840e8860b0a0e))) (q (q (w 0x205420a85fd1036 0x1e841cd88230bfe 0x74602d8819023e 0x74440b848b16f1) (w 0x1efc3ed844500f2 0x19645368131024e 0x2064410839b1046 0x10542fc882500b6)) (q (w 0x47c3d085ff102a 0xe6e2858a7283a3 0x11141278171103a 0xa5c4e487bf0582) (w 0x209420a81d104e2 0x17fc2fc881b102a 0x20842e085c90bfa 0x1aba0e8c11f0f42))))) (q (q (q (q (w 0x1e1401180390166 0x4e405280d501a6 0x18143ed8aa701f2 0x287c40b83c3013a) (w 0x204c3fa8079046e 0x1efc02d8819103e 0x1e8410f81cb052e 0x1a0441089c9023e)) (q (w 0x1d9c376876d0d06 0x20942f1860f0c4e 0x206a01cc2710532 0x143c2858823153a) (w 0x93c0b881d9103a 0x2ce02d88191562 0x2cc07cc5cf11ad 0x9c45398039102a))) (q (q (w 0xb0410f8299104a 0xf9201cc8211392 0x24c36f40b3861e 0x10a422288150787) (w 0x209414b87bf0072 0xc3c4c940398532 0x145440e881b09a2 0x116453985070a1e)) (q (w 0x206441083c30852 0x1556411882500b6 0x143c3028a6f1039 0x11140bb8a73102e) (w 0x19644118555102a 0x74402d88190072 0x209414b87bf04e2 0x1e84160821f0532)))) (q (q (q (w 0xe641089c9023e 0x105440b8b5b1029 0x47c3d08039081e 0x230c4a98a108073) (w 0xe40e8839480b7 0x74622d86428073 0x24d22aac3b50b5d 0x32c07745958126)) (q (w 0x3be09c8ace8197 0x1e8401c8255101d 0x23453d4039823e 0xe412d88108ce3) (w 0x137201cc11f0f42 0x132208fc4cf0a12 0x2c5c3054677876a 0x215c28a8af90d3f))) (q (q (w 0xbc413689368d5f 0x5c1f446b385ee 0xac4bf46ed87ca 0x10e42f68b0a8e2b) (w 0x19be17d866e8e5f 0x11ec21d81110961 0x11145854733880a 0x268c3a747858bda)) (q (w 0x25c608289b8923b 0x1b7a4bfc3b50981 0xc9c27e49a3811e 0x4b409180c093e3) (w 0x287e3008b289423 0x29be203891710a1 0x302553c17f09fd 0x190a567c12b0242)))))) (q (q (q (q (q (w 0x2b3c0564af9853e 0x10ec5b84acf806e 0x1ace359823a9617 0x2c5e2fb84670c89) (w 0xfaa5a4c3b516c1 0x12c21b5c3e906d6 0x57c4094b69820e 0x16fe37d85be96f3)) (q (w 0x26125d5c30f09c9 0x21425d7c2fd05f6 0x18dc11f4bb591de 0x22c51e83e70bba) (w 0x2ee62fd897c976f 0x24261e485f71211 0x27de2fb808513ed 0xfa25ddc2bf05d9))) (q (q (w 0x12c21f4c4250846 0x2ef6214842581ee 0x12c21f4c3e9159d 0x11ec4294acf8202) (w 0x138e2fa84e2977f 0x2f0632b81370989 0x2ed6036808b1769 0x21425e1c3ab0985)) (q (w 0x8342d74bc587be 0x2f2604589ee978f 0xd425a5c55b1695 0x71c2b64bcb90ba) (w 0x2f3e26884ea979b 0x24aa5e8c49112ad 0x17d43a9492b8cae 0xf942ea863c8ea7)))) (q (q (q (w 0xd962fb836506d2 0x149c30083290a05 0x26d613d89b48a07 0x1bb252ac50914a9) (w 0x275a5e9c44d0796 0x13442724bd58372 0xe1419c4bd7861e 0x2f6e23e84b097b3)) (q (w 0x21425eec96307b1 0xc3c0fb4b0b9616 0x2f160458bc483ef 0xd025efc5d909c9) (w 0xe841a04be1876a 0x9025f1c40b10aa 0x964409815b176a 0x20a410f85fd08f6))) (q (q (w 0x214c17c82fb04a2 0xdbc2374bb58136 0xf2c58d83e709ca 0x230451e808b0bb2) (w 0x23cc58585fd043e 0x11ec3e283f70dea 0xbec10f85fd1182 0x215404d885305fa)) (q (w 0x26c33788529617 0x2efe04d8bbe8cdf 0x10a4430829f13f1 0x1b405683d90e5e) (w 0x19bc3e2812b11de 0x23cc585882905f2 0x20f45df83f70dea 0x215420582fb176a))))) (q (q (q (q (w 0x19be17e809b10a6 0x2a41f585d911a1 0x19bc428872f8bf6 0x3dc4f484b491a3) (w 0x27a604480ac91df 0x19bc42888d111de 0x2efc1fb88c30e12 0xbf417d88550816)) (q (w 0x217a337c09b10a6 0x5bc42c850f0dfe 0x57c25f815d031a 0xfec461874f0c16) (w 0x26c42982fd05f6 0x1b45e248d18cde 0x12fa477c2f905fa 0x2344337815f006e))) (q (q (w 0x23460b7818c897f 0x101c428872f17c5 0x1cbe04d8853097e 0x2f2c044845914dd) (w 0x21442fd872f17a6 0x214c33784bf080e 0x18ec5ef44bf8136 0x22c11f8a3d07ce)) (q (w 0x21844288829043e 0x17842f185e70bd2 0x94c41444bf897e 0x2245dc85dd14f6) (w 0x19be25f852d1026 0x182c3a788c307f5 0x21442f3872f880e 0x141c17e82fb0cde)))) (q (q (q (w 0x12fe04d8853097e 0xbec04d872f10a5 0x182a337c85105fa 0xbf417d872f923a) (w 0x1c1c5588a32923b 0x1cbe28a872e93f3 0xbf417d85e50816 0x20a2537c4bf10ae)) (q (w 0x63441e825102b2 0x204c0b7803712da 0x1d3c30585070a32 0x216423d83f71186) (w 0x179442f82fd05f6 0x142c48e4b0b8816 0x24762f2840b1616 0x29be25f885714de))) (q (q (w 0x2c2e55e8b370c15 0x29bc59bc09b10a5 0x2ed601b834094df 0x146442f8813076a) (w 0x215425f88570a2a 0xdc5bc481394de 0x19ba5dfca6f10aa 0x215c2f280ad0112)) (q (w 0x20f409b8bbf097e 0x2154409866f84a2 0x19bc42a4bbf94de 0x19be5df850714de) (w 0xf92409c5071025 0x1fa5dfc45b0bee 0x2dc443083df088a 0x17fc2fc867b10a2))))))) (q (q (q (q (q (q (w 0x6d40a882410d16 0x23bc26d84df0292 0xc17e88f3117a 0x179405082ff05f2) (w 0x20a410f84bf10ae 0x215c2f286f30cde 0x17fc1204003897e 0x101c59b42ff8116)) (q (w 0x21440ac82fe897f 0x19bc414821f097e 0x21540af8002897f 0x2de2001c81314de) (w 0x29bc42a8003097e 0x101c18888508007 0x12fe001809b10a6 0xa337c08b1635))) (q (q (w 0x10a4322467b8622 0x1bce18980028d17 0x204e10f85fd0481 0x26c429872f1239) (w 0x179c25f82fd05f6 0x1bcc42b867b10a2 0x87c2fc82408de7 0x1f43c2882910c2)) (q (w 0x4b447987c507be 0x5c1fd80ad0dea 0x26c4298019001a 0xc17c82fd05f6) (w 0x19ec42885e7097e 0x204a001c6f310aa 0xbc0c642fd82b6 0xa419c44bf8a4e)))) (q (q (q (w 0x1bce0ef858a8cf7 0x1cbe0ad82210479 0x63a3c2c1f91229 0x93a3e2c16d03fa) (w 0xe3419648ef8c06 0x3fc4d84915866e 0x232248ec43b135a 0x26c62f684390c1e)) (q (w 0x1c1a537c2a50f85 0x1a7c26d4b3789a2 0x2daa34fc5e50a8e 0x1e025b8c4390c1e) (w 0x19a25bcc117020e 0x10e44e8407580ea 0x2f163da835093a3 0x2f2e22783cd17a1))) (q (q (w 0x12c25e8c8a106a1 0x1c0c34bd38816 0x240c340078022 0x17ec0fb4be3802a) (w 0x183c140897283ef 0x2f96043899c92e7 0x18fa59bc521166d 0x2f9e2e285d3053e)) (q (w 0x2fa621f827d1335 0x87c5f5c08714f5 0x2fbe1608b7497db 0x1fd25f8c0970fb1) (w 0x26c3ff4bf382be 0x2bd4516862297eb 0x1ff2516c8030a8e 0xef41df8bf791ae))))) (q (q (q (q (w 0x141c30587510db2 0x5142f181470c1e 0x102c5fa4bf997ea 0x10a45164bf997f2) (w 0x148c28f880b0dbe 0x14bc5f94a2d8a0e 0x50c4018a4f1016 0x28b4402823f04e2)) (q (w 0x1ff4045821f0bfe 0x200404d87ff080e 0x2fb42f1860f17f2 0x2fce4a88804945b) (w 0x14a428f8bf99016 0x2fee28381470286 0x1ff404d83bf0ffd 0x200c26f8301147a))) (q (q (w 0x254c45e814117f6 0x1d4436c83bd0e9e 0x183c2838a2d0c16 0x28b60a285e3028e) (w 0x28f61f6842914e5 0x1fd4290852b17f1 0x141c0a3814304ba 0x1fd25fcc74f12a6)) (q (w 0x151c405852f04ba 0x22f45fc880315ea 0x141c20a860b0ea2 0xf141904bfb8bc6) (w 0x13dc27c857d0d2a 0x1b1429186c3100a 0x15442a383051016 0x254c4018af509be)))) (q (q (q (w 0x1d3c5fc88bd0db2 0x40a281430ea2 0x201c3fd81470282 0x630785e30a0e) (w 0x182c2078b5b0ffd 0x1ff42f185070002 0x6516879f17f6 0xc862ff80930ebd)) (q (w 0x254c361c52717e5 0x201e208860b0e9e 0x87c0008ac51019 0x51c0a186c2945b) (w 0x1d5c394880b0a0e 0x1b0e29785070c16 0x105c2058bf50f3d 0x2fe612d879e97e7))) (q (q (w 0x1794401815b05fe 0x1fe410f8bf30d86 0x179c40346c3945a 0x14bc40586c30ffa) (w 0x1b0e28381470286 0x201e36182590fe9 0x201c3fc80871635 0x9743cf8001101a)) (q (w 0x267a361c6c30fea 0x1e7c3fa8807810e 0x28b43fc825b02be 0x440686c31002) (w 0x20142858a888003 0x56401587fd11a2 0x25c3ff87d90642 0x200c000821f0136)))))) (q (q (q (q (q (w 0x240c646c397da 0x41258a2d82b2 0x151c51a875097e7 0x17f428788030c16) (w 0x20344ea880b088a 0x1fe459089c9041a 0x6442f3841504b6 0x23400487fd0f7a)) (q (w 0x5bc402832102b2 0x20245f9824f02d6 0x1e7c000821f0282 0x9345164bf38d86) (w 0x12d25f9cbf30002 0x20045fdc47b0226 0xe441dc83b50f06 0x15cc405820d0b52))) (q (q (w 0x2bd427b85450ae2 0x1d6445e89530e22 0x50c30587510e9e 0x142c2f2840f028e) (w 0x76c0c447839006 0x2fe63618bf897fb 0x93c0ed81590311 0x87c302800102d6)) (q (w 0x20244e488ae97ff 0x30065fc87f917e6 0x23bc3ff87831009 0x3004160816b17fe) (w 0x2fcc17e8bf90ff2 0x410f86c30f3e 0x14645448bf68003 0x2fb440180010fea)))) (q (q (q (w 0x25c3ec809b0ffe 0x16fc1fc46c38f3e 0x2c6c406848b0c1e 0x1b0c1de82590ff2) (w 0x25c3ec8147028a 0x1fd45f688030bca 0x1e7c04d87ff0002 0x4dc09682aa8b7f)) (q (w 0x1ff45ce86e10bfe 0x16fc20584071002 0x87c3cf809b0ffe 0x16a2155c1a3033a) (w 0x97415545bf876a 0x290a155c0010fea 0x21c3cf46c382e2 0xaac00087f504ba))) (q (q (w 0x1e0e23e87d88557 0x200c12e8bed0f3d 0x290e00087f50a32 0x17fc23e8a910ff9) (w 0x26c4ea87d90ffe 0x1e7c521821f012e 0x27240af880104ba 0x43fa82590ff2)) (q (w 0xfe2000c2ab1012 0x15ac31f42ab920a 0x5844eb47ff88be 0x241609082f082c3) (w 0x2a62521c3c91771 0x2ca254cc15b0a5a 0x10a42574b2989a2 0x43c4dc4bf38c8a))))) (q (q (q (q (w 0x2fe60a9818897ef 0x13da5ffc0870475 0x11cc50e4b419682 0x183c23d8a1c9803) (w 0x51c0a189509807 0x183c23d864a8287 0x301604589f492a3 0x1cba5ddc1211775)) (q (w 0x29f2603c5fd0512 0xa043de4a7d882a 0x51403680850466 0x43fb85ef0282) (w 0x1ef409589809813 0x1fdc13c82810ff2 0x25ec36f4c0b8002 0x1fdc2f78c09118a))) (q (q (w 0x1ff460586a90002 0x412a87f68d53 0x1aa6354879f12f7 0x6425edc10117b5) (w 0x183c3544c0982aa 0xb0c51487d88d53 0x2e9c3de4c0b855e 0x48409588010fb2)) (q (w 0x303600087f7026e 0x1fdc12a89810f3d 0x2e9c5f84c0f8002 0x19644008c0f0f7a) (w 0x1e7c3048c0d05ea 0x94c3fa820d04aa 0x43fb82510ff2 0x1fdc12887f91816)))) (q (q (q (w 0x2fc635487730002 0x200409b865905e9 0x834605860b0816 0x9543fa87f90f3e) (w 0x1fdc2f7825304a2 0x1aa43b987510002 0xda41a04bf197e2 0x134401b899309ca)) (q (w 0x1392605c5fb061e 0x302c4024c0d86d2 0x141c28a850f1006 0x27d2605c80b1012) (w 0x200409b8c0f8112 0x1e7c605860b0816 0x94412a87f50ff2 0x17bc30f8bf104a6))) (q (q (w 0x1d443fe80010fee 0x88c12746a98d52 0x22d424587d897e3 0x183c36c86f5012e) (w 0xefc2f78147028a 0x43fb86a9080e 0x302e12a879e8d53 0x1aa600087f70d52)) (q (w 0x4ac4d7c9af0f09 0xbda608c80912de 0x200409b89af935e 0x30441ee87bd0876) (w 0x17cc4048271045e 0x1fe2609c0010fee 0x1fdc09b8c1584a2 0x1f43de4c178002)))))))) (q (q (q (q (q (q (q (w 0x17cc214846107ba 0x22d2230c0010fee 0x1e7c60b84c508e6 0x195c60a4c17880e) (w 0x43fb88c3182e 0xefc203846112f6 0x3042230c6a9101a 0x9443fa87f9053e)) (q (w 0x304600087f704a6 0x30561b881c70ad5 0x305e4028b371005 0x200404b87831529) (w 0x2bc621b8af08f07 0x25ec3cf88c30f05 0x1b2435a446188c2 0x26b428a8287060e))) (q (q (w 0x195c32a88011016 0xf7c119835d1826 0x64c0a0814507ba 0x1fe42f9880d032e) (w 0x9543cf82530fea 0x23420cbc0010fee 0x200c143c03702ba 0x202c2878515100a)) (q (w 0x1f43de8c110caa 0x1fe43fa879f032e 0x94412982550a0e 0xefc354880d0c16) (w 0x101c00087f70be6 0x65e23086a70e9e 0x20043ec847d13c5 0x26bc07b81370242)))) (q (q (q (w 0x1fd44048c110f7a 0x1fdc12a879f04a6 0xc6460b44618002 0x202c4f0850f0a2a) (w 0x1a9e32b86551002 0x1ef4138807d0465 0x1e7c3538c1108c2 0x94c12a87f90fea)) (q (w 0x1c2c3a8860b04a2 0x1ba447986731186 0x51420381970de2 0x17cc354880d0282) (w 0x12ba0a2c0010fee 0x4cc17a419788f6 0x1864059873488c3 0xd941c284a30796))) (q (q (w 0x2f0404b84cb0dd6 0x116c2fb8809026e 0x1a9e30186c286cb 0x17a4401851515e9) (w 0xcb235ac0010fee 0xcf41a086c38706 0xdc187852d0d93 0x1ff41f884f10dd7)) (q (w 0x1e7c12987f5028a 0x1bc600087f704aa 0x1e0e268815d1305 0x1bc4402497b8a42) (w 0x1fd40a287fd12f6 0x1bc600087f704a6 0xaaa1b2c65706c9 0x93c2ed896b14ca))))) (q (q (q (q (w 0x26be23d86030816 0x1c6c306859317e5 0xabc160864f0ca2 0x20140b7847b135e) (w 0x1c4435a85450286 0x22f44618953119a 0x182c3a8874f0eb2 0x202437888030a2a)) (q (w 0x94c3fa85e90bee 0x1fe41b288010816 0x1fdc12a879f04a2 0x20340a287fd0002) (w 0x63a0a1c3f10d52 0x834292816f0156 0xd7c21785568d6b 0x2bd426f83810962))) (q (q (w 0x1d6445e89530e22 0x142c30587510e9e 0x200c23e86b5100a 0x4843de86f10fb2) (w 0x19545d48c1101ee 0x200420581431016 0x1fd43fc879f06ca 0x17a4129825104aa)) (q (w 0x1aa440681450ffa 0x64c0a381411012 0xfc400087f70ff6 0x10a4321414197ea) (w 0x51626888fc8287 0x169c2d783870b19 0x15841d885ae828f 0x1fdc0a08c0a8327)))) (q (q (q (w 0xa7c49c40018002 0xd9645f8a1c8283 0x2f32001c0030f4d 0x19540a0442f86e2) (w 0x1aa62858abc8283 0x2db235ac50b1505 0x95400146f18c06 0x2ce2fd80b28f3f)) (q (w 0x24aa3d3c5f51695 0x14943e247bd8bf2 0x1cbe2fe872e8f8b 0x22da0a2c5210289) (w 0x17f454c47d98882 0x1fde2f789728feb 0x2c522acc5350ab1 0x17c433547f98bda))) (q (q (w 0x1fee1ab8b448cd7 0x258a3fec5ff16dd 0x16cc53848018bc6 0x20162fc8ad69007) (w 0x2eda357cab50d5d 0x195c07748098bfe 0x1a7e28a869e81df 0x1c7a405c1ad1341)) (q (w 0x42c5aa471f8882 0x22de2f18b7e901b 0x127624e834b0941 0x1fe2250c2590071) (w 0xd5c33547f98882 0xf562f383d48cd7 0x2662405c5eb1015 0x104c40648bf8bde)))))) (q (q (q (q (q (w 0x144c28c888c901b 0x24ae0a98b2091fb 0x24e621584370685 0x131a4b9cc1501c9) (w 0x19bc3d744c7876a 0x22441a8499984ba 0x158c15186429343 0x7600e816893c3)) (q (w 0x11d623a83c507f1 0x29963058b81096d 0x23cc22086ef07b1 0x87c19046ef918a) (w 0x2a6609b80ac94e3 0xff255ec5bb07f1 0x2e9408f4ad791d6 0x2c5601b818e95eb))) (q (q (w 0x1eea53ac40b14e9 0x1dfa5a2c781021e 0x2d165a280ff020a 0x22d25a5c79506a1) (w 0x1014475c4af11d6 0x7542cd4b558872 0x6c42ac41cd839a 0x19422acc5970b36)) (q (w 0x152c4934a239446 0x426f84dd06be 0x18041948a3096db 0x1854242864a96df) (w 0x2ede24582aa974b 0x42428489124d 0x1cd42b3863c979b 0x12d41ab84b097e7)))) (q (q (q (w 0x126000804897eb 0x15fa510c0011441 0x4334457f8002 0x198e00086628cd3) (w 0x1a62002c0010009 0x434d46998002 0x1a5e00086968d37 0x66a333c0010ccd)) (q (w 0x44c7419b8002 0x249e0008926931f 0x1d24fdc00113f5 0x7bc1cf40018002) (w 0x1d635089270dca 0x2ca20f7c09b10fd 0x148427f46e58a3e 0x140a594c4d102de))) (q (q (w 0xd43be450382de 0x15cc2848b409817 0x1a340b44b41899e 0x221c1a84c118d2e) (w 0x15841d685a49827 0x305e3348342982b 0x30661da855b0b5d 0x18fc321861908d9)) (q (w 0x30761b383389837 0x149c60fc02f031d 0x25862eb89609843 0x1f1a4a3c9470071) (w 0x24f203bc07b00ee 0x58c2744c239386 0x192c1bc8596984b 0x1d043a788cd0af2))))) (q (q (q (q (w 0x71c0224c278eae 0x30ae21c8b689853 0x30b6188808907cd 0xf9c617c0090671) (w 0x24c1f64c318622 0x122c1fc4c338bfe 0x230c16187ef186b 0x57c4434c378dd2)) (q (w 0x30ee0b785049873 0x150429f85271595 0x30fe1298820987b 0x26c59d4c3d987a) (w 0xd2420a84070f6a 0x2082620c34f069a 0x1464621c8a1041a 0xf5443d4c458a2a))) (q (q (w 0x1f4a61ecc3d0c02 0x1ec03e87b51302 0x131459788a4988f 0x14f461e84290c86) (w 0x311c62282e1055e 0x1412597c2df05b2 0x2cec19486010496 0xd2429f8b2f080e)) (q (w 0x2cbe2a0834f069a 0x101c59d851f143d 0xd3c1a683490a7e 0x82c61f4c498a82) (w 0x14fc1da85a49897 0x30dc43d4c4d8a7a 0x14fc2a0851f143e 0x5fc2e084fe986f)))) (q (q (q (w 0xf7c18084e909ca 0x312c6268215186e 0x311c50f887b077e 0x69429f81a10a3e) (w 0xb8416f85410a7a 0x2cbc4488c490bd2 0x2cbe3018b28943f 0x311444882531042)) (q (w 0x190c4524c378a7e 0x30f429e84290872 0x287c6098c47186e 0xb7c1a7834d0692) (w 0x2eaa50fc2d905c2 0x150429e85fb0a3e 0x233423d88b29757 0xabc205860b0e9e))) (q (q (w 0x127c5874c378bd2 0x2cec1a7834d0586 0x304c50f886d186e 0x127e1a78349069a) (w 0x14f42a185f70c7d 0x30f424f88a4987b 0xb8416c8a1f10da 0x311e04d87b4893f)) (q (w 0xa043e94c4984aa 0x10a422e88c50c4e 0x183c51484c50ee6 0xd3416187ef0946) (w 0x312443d82af069e 0x229416f849f0bd2 0xb6450f886d187a 0x2eac448449f85c2))))))) (q (q (q (q (q (q (w 0x21b424f8c450947 0x180c565449f943e 0x1ed250fc5410a7e 0x20842ff825d157e) (w 0x14fc0c28aa69597 0x177450a4aa78a82 0x24c2ff823b047e 0x285624f883705b2)) (q (w 0x1324201833109fd 0x122c4438b3b0496 0x310439184730906 0x229462282c30fde) (w 0x171c2fe85f91342 0xd341a4853f13aa 0xb7c1578541069e 0x127c41b82d905c2))) (q (q (w 0xc8a198ca1510da 0xcc250ac6db0d9e 0x2acc3e943318c06 0xcc261ec06d0106) (w 0xcc624f8837043e 0x18fa24fc76f1735 0x2e6e29e85430bf2 0x30f60458c3d10d9)) (q (w 0x127e16c82df093d 0x63443685071511 0xac05680150112 0x1fbc43d82531042) (w 0x20dc161809b0496 0x1fba24fc2df093e 0x144c6214a898586 0x9745e24c418a1e)))) (q (q (q (w 0x312612e88209887 0xd341a7849f178a 0x183c4654c4b8692 0x22841068c4a989f) (w 0xcc444c82af189e 0x18142ff86f69897 0x21b459d88370792 0x182c20a840f04aa)) (q (w 0x178c6258775129e 0x127c5e285410a86 0x141c1a4834d069e 0x312e12a88368def) (w 0x1bdc4528c519736 0x127c5e282d905c2 0x1bde1a4834d069e 0x2f1416c82e118a1))) (q (q (w 0xd241a6834f093e 0x22841068c4885b3 0x182c3a788cd189e 0xd3c24f8bc5055e) (w 0xcc444c8349069a 0x314616c88a50bc6 0x14f418785fb09c9 0x15cc4ad4c538a82)) (q (w 0x228462989a112b7 0x105c4368887189a 0x22946208c51082a 0xabc0f486f705b2) (w 0x2f14198889905c2 0xd241a6834f093e 0x43c21d8a6485b3 0x127e0898a648663))))) (q (q (q (q (w 0x1bde272801909cd 0x229441b82990c7d 0x14f42a185e30bd2 0x31460b3824e989b) (w 0x93a62ac54f124d 0x294a62bc21f02e6 0x87c2e088d305ca 0xd240d28c571886)) (q (w 0x13c416c834f069a 0x30fc41b4c439042 0x22454c4c439886 0x314a62dc02d18b3) (w 0x28e46254c5d8a5a 0x14f40d285430c7e 0x17e46254c5f914a 0x12dc2f0868a98c3))) (q (q (w 0x1d144a787110c16 0x105c08988f10e7e 0xb9c32b8c13073a 0x2d2c29e854303d2) (w 0xd241a7834d0416 0x8344508c410ae6 0x1784626468b9886 0x1a2c6308c5e8e7f)) (q (w 0x18e4265468b914a 0xe74443813705e2 0x314454147458722 0x1d14478873b12a6) (w 0x17042e485f51342 0x1d161a7834d0692 0x2a2c01589e910d9 0x1d1431f82e51343)))) (q (q (q (w 0xb6429e854303d2 0xd3c1a6820b1696 0x310445285730692 0x1ed4621820d1142) (w 0xbac4d047458d16 0x310434587b50e8a 0x4c4238468b9886 0x14b462984c10992)) (q (w 0xe441ce8891110e 0x296c47884730a8e 0x1d5c4668741143a 0x15cc1a783490e9e) (w 0xab23a2c60f0c3e 0x4dc1788b9d0e2a 0x105420887b5110e 0x177a38ac1a70342))) (q (q (w 0x15042a183c90c0a 0x3134207887a989b 0x17fc6028bc5043e 0x30161a7834d0692) (w 0x20dc12a89a10f69 0x3132602c60b180a 0x2cec626c5ff043e 0xd2412a840f106e)) (q (w 0x21ea62fc34f069a 0x4dc609809b0816 0x21b462f87b51342 0x187c3a2860b0e2a) (w 0x83445085e31882 0xd3c1a6820b1696 0x7a416c8c430692 0x268462147158d16)))))) (q (q (q (w 0x2284287871505d6 0x312a3a2cc43041a 0x296c2a388910fea 0x178c30587570e82) (w 0x1fd6450853d0a1e 0x296c2a38c5d1121 0x21b460287570e82 0x22840f485e3082a)) (q (w 0x1d145e287f50a1e 0x1a2c38a82e705d6 0x7a4621820d1142 0xbae1a7834d0692) (w 0x852345c9c111dd 0xff210ac5270a46 0x95434547158632 0x1a2e12e882102de))) (q (w 0xd3c1a68349178a 0xb66175889905b2 0x1d162f28c450c15 0xb9c4368a711595) (w 0x17a439f85e7106e 0x2e78c16 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,548888),(2,222655533957126),(3,96768366002317),(14,1324083581899038729),(28,1376296),(36,5801031618344898252276075981938705),(45,124825649627337670391423046),(49,936845490254913678),(51,936845490255011985),(53,15975249690491451768851),(58,152464114477142015958780054190553332850734),(59,954848886466486293),(89,125908847075538),(92,75566055071195379098968221),(101,708130115659372115452030607389),(104,2687563784453180771310811903937357165066682520),(107,837758051981418645),(117,36876406948852789460844624),(119,1139539363686260881),(120,14020088513050473963580),(124,16577634485),(143,107598678099293235598630948),(160,1139543210634780829),(161,1153060608666992733),(162,127008962699433),(163,77380144848956866029813934),(168,1315079681447624741),(175,1843241),(176,9335097462319832539309),(180,1324083581899038726),(187,4612077878328240087065),(188,77379886544978794094362783),(190,3449191),(201,77380587593332632860598448),(203,12986944727638820446288),(205,1769972931565568044),(224,623995531359238162279860240532),(230,13577312602188096593959),(231,210013029539887),(232,9445872506202488479932),(247,138548733771862),(251,125908847091925),(259,1053948428160475281),(266,8597223167181031047312),(270,1842004136921817106),(283,12544348967910376710164),(284,1720443782971269151),(285,103366241058964),(290,9445872482560035258516),(309,138005085380789),(323,1044962122512277657),(325,1053948428361777309),(329,1139539361270186141),(336,1053946228801650845),(339,194071990353982),(341,14094852763866106626135),(351,1053948428495978655),(354,13208364209916567396422),(360,4612122915425703477313),(364,129205569724568),(366,954849988797194324),(371,13873009995456766083160),(373,129205569724519),(382,125906229469332),(383,959366238378950809),(386,178126521466949),(387,178127595208773),(400,117110136520873),(401,1468229558850871302),(408,287233524764582917936613924881),(417,15053020595190753755202),(433,92365487071272),(434,1616859344019447902),(437,1098995421161300116),(438,77380587588826834210037908),(443,13208337187768711651407),(448,7261974179330826700152283356323872),(458,16376103093),(461,4612149944720519004220),(481,14765695157),(490,468424944620576788),(493,12544200349672429617172),(496,127558852731088),(499,120960574849172),(500,73752334178755427144245396),(503,9445872506202152935572),(516,102763306749625409194074141),(526,126941712488478997090025498),(530,12987232960764153921624),(535,138554573168781),(560,9445602264932789985425),(570,1540284404982284375),(590,123160269340830),(591,287233524764600933984390815761),(592,1376321),(593,129208120156260),(607,127004935766180),(611,9445818456959444811936),(617,15436906723),(620,1085495069049102551),(625,9445872513900143747292),(628,1062977070777794724),(631,1071984270166614182),(641,130857387614377),(646,1720437186975481918),(664,98966314860596),(682,9445818463007429894320),(683,307042983687519092713074475052),(684,500916249433740747871160036878566971506754),(686,77380144830940816776732848),(692,1135039063399366828),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(703,33551491928950896100589612),(704,13503521126143398363182),(708,131957436235982),(709,131957436039342),(710,131407076245678),(714,134154714316981),(735,8892402629997261234352),(782,14295498905),(788,1711436585126035516),(789,210564262199384),(801,1153060608667254972),(803,12618009843414641926169),(817,218257487446022),(818,93394131665628081068408852),(819,1751958533056086060),(820,224854557212678),(821,126034354072504369630814285),(822,1878069771875614780),(823,1139527816666587289),(824,125906229543069),(825,3547445),(826,1711436585663037532),(827,1153054010859307168),(828,1801471740275482642),(829,114362498449553),(830,3350805),(832,3547417),(833,3547421),(834,3547423),(836,3285285),(837,129208119967769),(838,3252519),(840,3350823),(841,1819486138784964626),(842,14352044320389790793794),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(847,4612194980717195362372),(848,14499618272979467206722),(849,14794766178158820032578),(850,14942340130748496445506),(851,1071984270167023791),(852,1612345298226036774),(853,5192920853161189796119410466226348),(854,117658348167263),(855,1135032458006954051),(857,633896029395852145253445492884),(858,1612349146651205670),(862,1153060604975915181),(863,2535581005434108737882547498123296),(864,3547457),(865,126458200203463),(867,32040223973969267557703746),(868,1044961571750051976),(869,3318085),(871,3252551),(873,3318087),(874,3318097),(875,126035018123768025208995866),(876,15385134060406556999730),(877,14610298737421724516418),(878,4612194985114704920645),(879,14765695124),(880,139103322153108),(881,277330608654923736974124138512),(882,1108016365720871127),(883,126034796825896133218549796),(885,8486533715883101331609),(886,134155184283858),(887,1032479776197398126353701290061),(888,127005539819679),(889,131957436039345),(891,1099008067021611234),(893,3514711),(895,132506520920200),(896,1044962122311188646),(898,12950091770787864870978),(899,1044962122311188649),(904,3514721),(905,210023566794846),(906,1540340480276627543),(907,35062317171089653531058196),(908,16980025501),(909,1139539361538744494),(910,3481957),(911,309516445619338753120351690829),(913,563007134334910526),(915,1153027620096704671),(916,3481959),(919,1031427681311695017),(920,37782510954696409776373792),(921,12986944724889839869981),(922,633901773896676373164203933900),(924,15053047628335000698926),(928,3481969),(929,9445602264932722991264),(930,13873009995456766058584),(931,15237560107816880586802),(932,8855301951524280041616),(933,1085491218543353992),(934,15302557813),(937,9445872513900143747260),(938,1098995421160833161),(942,1080990366486618164),(943,1098977826827477140),(945,14130602325062984450079),(946,134152566677652),(951,12617949321),(952,37782141889192951520952351),(961,1044962122512638121),(962,1053948428160475305),(968,37783211921961261162004511),(975,548917),(979,9445872508951535780027),(990,9335178524913699397813),(994,1085494515534733448),(1004,15385147562958430838861),(1019,1711436584387518493),(1020,126035128849273411341033549),(1021,37783433336941040001228877),(1022,8634035592734449189021),(1023,42540427933790804778689814218281549996),(1024,187475121995864),(1025,4612154443372075573308),(1026,1153060607593250997),(1027,139100369002649),(1028,9482765981703577444505),(1029,114861087508177387602190381),(1030,35062427860559644097486873),(1033,125906229428372),(1108,1008923977160794176),(1109,123159665344601),(1110,12148121757),(1111,103366241099924),(1112,103366241099933),(1113,210015110283326),(1114,1540282755513507925),(1115,37782769222625340372484128),(1116,210013029818430),(1117,8523332619641111781512),(1118,3416421),(1119,4612122919272450531357),(1120,9002880402216092672153),(1121,3383639),(1122,3416445),(1123,14056855885013754445856),(1124,2535603292888878138225496202870816),(1125,1720442135448969278),(1126,3383679),(1127,3137917),(1128,1044962118485704840),(1129,16577429685),(1130,134154714497172),(1131,14295908533),(1132,3121521),(1133,2535603292889062664220725840937040),(1134,8744567407048492089396),(1135,9297884160865784561694),(1136,1080990368634101844),(1137,990909030104211609),(1138,98966314582046),(1139,936835044424687758),(1140,869283249036984350),(1141,29319919527920164951203920),(1142,3137889),(1143,127006345150630),(1144,13577312605488175251504),(1145,3416405),(1146,2892117),(1147,1049444273005002792),(1148,9003074083391570215081),(1149,29319845722928921512034336),(1150,126459138875433),(1151,8338793068526037368872),(1152,8338612924540942352408),(1153,210015110414430),(1154,9445602264933595340953),(1155,29319661241973535297241117),(1156,139102651064525),(1157,6863004042621361627236),(1158,1026943867390058592),(1159,7121168378863580069916),(1160,3121511),(1161,689132662241525788),(1162,8818588628804915822788),(1163,120960574922900),(1164,9445818439364976648352),(1165,1153054010859290784),(1166,240188780625134525140777033757),(1167,3023207),(1168,9445872508951536042172),(1169,139104663273524),(1170,15200554017583478210592),(1171,262470492037476332793191841836),(1172,9445818439365111021737),(1173,1139516820744937641),(1174,9445872513898734166197),(1175,1098999269787607188),(1176,9445872513898734067869),(1177,633901773675270397285614624942),(1178,134153036538004),(1179,1053947328648847525),(1180,123314344747336099095494722),(1181,1080989265095893016),(1182,1071984270166769830),(1183,1071984270166769833),(1184,139100368904340),(1185,3514709),(1186,9297843613625530097688),(1187,12080971928),(1188,7822144650911939199040),(1189,7895931627206777421888),(1190,725165861937872926),(1191,3449209),(1192,1720443784515035223),(1193,3383655),(1194,210013029883966),(1195,9335052421375286984858),(1196,1153045213624926301),(1197,37783101295548812942098480),(1198,9445872513899069612189),(1199,77379886544987041975279776),(1200,1153060608667254963),(1201,187474518016088),(1202,8560158544446727987336),(1203,9445818439365110866080),(1204,77380587593332631719485609),(1205,1540284405183602758),(1206,1085473624411127944),(1207,9445872482559699689625),(1208,106389641527148872540086289),(1209,594282856124500891624589729940),(1210,1711436585662906428),(1211,869298093988044960),(1212,1711436585663037500),(1213,127008962683049),(1214,1099004217455689876),(1215,1153054010859307228),(1216,10738704537),(1217,1044961022799683748),(1218,12618009843965539008582),(1219,2271904730338006202848682145497134),(1220,1860038329056813138),(1221,4612082383028855775263),(1222,14130629347210840129606),(1223,56494542842846765292224138672584425478),(1224,1099004215777730733),(1225,5111771407403575510474127448834244),(1226,76171182140357687318487176),(1227,1139539361270243502),(1228,76472970765295742505222185),(1229,2535603292888472296343975930331168),(1230,1098977826827509908),(1231,139100369002644),(1232,1058438831903285352),(1233,14765695133),(1234,1044931881915941009),(1235,1139531116677685405),(1236,76473561146694288360972484),(1237,114852565098911130903347229),(1238,102762273731957281459183645),(1239,115465034386579482185834583),(1240,37782916796577929780437024),(1241,5192920853161189796119410466488524),(1242,114852565098911132782436397),(1243,9445786914166779666589),(1244,106389641527148872540094481),(1245,810733700538114069),(1246,103065538357668497993728060),(1247,134153036538020),(1249,8634116660276118233255),(1250,210022761488506),(1251,309521886043754414385807376404),(1252,1053948428361834670),(1253,1098984424098472084),(1254,99515734925349),(1255,7084401004151520624668),(1256,1032479775975951629076266516540),(1257,3023201),(1258,134153036538034),(1259,9335097462319832473764),(1260,864776896871931929),(1261,1135013221788254238),(1262,869298093987987615),(1263,841834289141892124979079913492),(1264,9445872508950931742893),(1265,12986944728738130296861),(1266,106389051217826615440678937),(1267,1126004373065261210),(1268,117108727029896),(1269,66498041368780108037496972),(1270,29319919509905216216023072),(1271,125908847075476),(1272,9076870068535266394319),(1273,1040437078246555688),(1274,92919471218836),(1275,1139527817807241369),(1276,609139043696172602356328186025),(1277,4605257708740599656421296491122517505015791660),(1278,114852565098911132782731356),(1279,117658012532766),(1280,114852565098911132782338093),(1281,7084252354570109820981),(1282,1098996520874180756),(1283,9445818461905300660384),(1284,9445818439364506919072),(1285,12581242475301330190396),(1286,9076897091781157093554),(1287,1540279456911376415),(1288,1013429773731586201),(1289,1080989266974941236),(1290,262474119257666047147430658054),(1291,2535603292888287801877792377241620),(1292,309520071917123700996058619924),(1293,37782178872765186920652820),(1294,1720442135448969310),(1295,129208187412649),(1296,3166850113202627131669033295454382120826470417),(1297,34156213156235533949059120),(1298,56497301582337416063455213901729906708),(1299,37783101322570959992520752),(1300,1720443782971244575),(1301,16443228326),(1302,1044934630695026837),(1303,13171538285660035973180),(1304,1108009218089869510),(1305,131957435981998),(1306,126035128867289459990429732),(1307,124806717800596),(1308,869298644079460476),(1309,309521886228302928163606331430),(1310,4949435369223580475486633464627260),(1311,14020088509750059696157),(1312,1153045214564843613),(1313,125908511531156),(1314,279807698323500495343442067494),(1315,105563384447006),(1316,864775247470714944),(1317,4612194981816907989030),(1318,105563384627264),(1319,4612194981816908087334),(1320,1098977826827305097),(1321,1098977826827403417),(1322,1612350795918647366),(1323,9445786914166779674781),(1324,9445818461905300488349),(1325,13577312604388730921008),(1326,13208422760010325221446),(1327,1080947480902557720),(1328,1153060607928934560),(1329,3449189),(1330,35062686128491324949266464),(1331,1134991227059241045),(1332,8781442908838572581009),(1333,1130537659506532500),(1334,9445818461905300717728),(1335,9334917296341484306460),(1336,14295670953),(1337,563007134200692796),(1338,4280113052794485399634),(1339,1098999269653364917),(1340,226507180802136),(1341,125906229543060),(1342,4612154439521905385497),(1343,4612154440623094988829),(1344,9445786914167584981137),(1345,13208364209916567396390),(1346,75564874335441879278280861),(1347,210562785665109),(1348,129205569839134),(1349,129202884771925),(1350,131956697014313),(1351,1135039062794535017),(1352,57180913590357),(1353,7221003339064120070193309094289476),(1354,188022797295701),(1355,124807187701924),(1356,1013416029299310728),(1357,9445809432165856174240),(1358,9445818464106740195504),(1359,209464750571608),(1360,1153027620096704575),(1361,1153027618216861757),(1362,1080989269122424916),(1363,9076856557183004123301),(1364,99516540985489),(1365,131956831232101),(1366,810733703222796349),(1367,127006345150639),(1368,135255970693295),(1369,4612154440623094734868),(1370,16913301621),(1371,9482639885309171630216),(1372,14130498728526183006240),(1373,29319919527920164951179296),(1374,1540285504695238743),(1375,1098995419684708505),(1376,520012606275053889263090421656877483671632),(1377,134153036587189),(1378,139101174407346),(1379,16980123829),(1380,15302295669),(1382,1153027619291521184),(1383,106389051217826615440695321),(1384,9445872505100829106336),(1385,213310893555781),(1386,8117414168678689382548),(1387,1589822351414583366),(1388,869298093987987519),(1389,210013231210558),(1390,123314603042287727034376258),(1391,106389051204313617334009887),(1392,12986944727089064615968),(1393,2352999702804366491168060356165652),(1394,13577880060690558484528),(1395,1022575348967357926247345201202),(1396,9445872510600199241915),(1397,990910129817165981),(1398,7674638256169058181256),(1399,13577871053491706593360),(1400,106389641527145573804253216),(1401,1720442134173540383),(1402,2535588436701712375976671587041316),(1403,118210385412126),(1404,9445872506202152771741),(1405,106390084249003342833516576),(1406,1711436585461653564),(1407,117268165960611931365933084),(1408,76171182081789450612244640),(1409,14020088509750529499195),(1410,14020088509750529450013),(1411,1711436585461653596),(1412,210014908588079),(1413,35062686155517870515732518),(1414,72539681652918763341316112),(1415,127008492937429),(1416,13134604256868827963428),(1417,1139542110049312935),(1418,1044931881915957401),(1419,9335178530960543547549),(1420,869298644079050780),(1421,139101174407316),(1422,178126521507909),(1423,107598678076773038438522948),(1424,139101174407332),(1425,25636462686),(1426,881448370657337264750505599044),(1427,134702322122836),(1428,1108016365720871081),(1429,115465402830517464468152352),(1430,12986944727638819995679),(1431,130857387729065),(1432,981897982156210240),(1433,851249056029835352),(1434,210014103388219),(1435,127008962560169),(1436,9076883579334148505775),(1437,981902380337037398),(1438,1153027620096835759),(1439,1153027620096835743),(1440,4169428086951623770150),(1441,117110941851805),(1442,711654512695975969),(1443,1153027620096835647),(1444,132506722246854),(1446,1134993975838253151),(1447,309520072249205632218914324512),(1448,309520072249196622818757050399),(1449,14610298741271156064322),(1450,4612122919274128515152),(1451,1085496166010273969),(1452,9445602263833278390417),(1453,14430150837),(1454,127557309145224),(1455,14020088509751603462235),(1456,15570960582),(1457,106691983639995675218427924),(1458,2352999702804366491168061698342932),(1459,227057339318334),(1460,106389051217826615440973855),(1461,36876296218843253006073888),(1462,32519705027659348935003224510071125509804759826468),(1463,127008694296791),(1464,37782990583554224618643488),(1465,1468220762757849127),(1466,1107989973884592297),(1467,1044934631164813448),(1468,711647912471830561),(1469,231454983127128),(1470,1589839395522650200),(1471,35062686128492424729395232),(1472,3088737),(1473,9002970478057132277913),(1474,139100368904345),(1475,1153045213557817503),(1476,309520072839564499570479824976),(1477,7708226811039982178460666096820289),(1478,959370086871089300),(1479,7674566192526900969608),(1480,126458804224199),(1481,111225344855152483302244369),(1482,9335065917328211574932),(1483,287233524764609941183981158429),(1484,77380587606845631034261668),(1485,1153060608599883957),(1486,12148015257),(1487,309516445471746786130017910813),(1488,35062686128492424460894240),(1489,1080989266169634856),(1490,210014103625815),(1491,4612122915973311488029),(1492,1139543212580937888),(1493,129208120287445),(1494,1720480069405302815),(1495,1540284404780949571),(1496,36875816589985437895344160),(1497,16980082869),(1498,1044949475913965721),(1499,14094852763865703964703),(1500,125908377288852),(1501,70729281737441757120159897),(1502,12987503211926369583192),(1503,1139534415078768836),(1504,9335065933273747693721),(1505,1013431976714674336),(1506,981897982155882520),(1507,77380144848956864553558185),(1508,1031445275242569881),(1509,1139534415481462938),(1510,262472003526792244406432153644),(1511,9003056070092773687460),(1512,1080983771162443888),(1513,12986944728738600509472),(1514,9335097462319832506541),(1515,9003074085041173471445),(1516,1004416529646256264),(1517,106389051208817217095589913),(1518,35062686105971127587848260),(1519,9003074085041039106244),(1520,1085495068646211720),(1521,96768366002325),(1522,1098977826827509913),(1523,9445872506202622533789),(1524,2535603292888472296341775363342365),(1525,125906229543065),(1526,15369412761),(1527,1107991623152033961),(1528,135252682432678),(1529,633901773896676373163666931885),(1530,12986944728738331992096),(1531,106389641527148872540069905),(1532,8560104498502420471974),(1533,106389051190802268360482833),(1534,8560149533948669903012),(1535,103366241058969),(1536,1720497661390233703),(1537,14093875484396838723671),(1539,1031430430090764457),(1540,1044931882184417416),(1541,761191909103435792),(1542,73753035317191154398240964),(1543,117109331067033),(1544,32038674249289998237229062),(1545,1008926177124515936),(1546,9445872508952140120269),(1547,32039854985043497655091206),(1548,77380587593332633129197744),(1549,5192923329947888899567644306800796),(1550,995408230879887496),(1551,127555161366694),(1552,127005405552806),(1553,589330189420618157237992784041),(1554,1062977070777794733),(1555,13909394532861196697679),(1556,1067465272343003277),(1557,871547570167862407739535269919),(1558,14765695129),(1559,114362498449557),(1560,120960574947526),(1561,990909030104334517),(1562,1540279456911474719),(1563,7047219243291584946229),(1564,15771369513),(1565,9076870067985174806697),(1566,71031070312846811865088087),(1567,15771959349),(1571,15772344344),(1572,15771959321),(1573,15772057625),(1574,129207046414517),(1575,1720443784716410942),(1576,135252682358823),(1577,129208187396309),(1578,20771479616327491572077834781940203566),(1579,9076834016645147377832),(1580,1013427027099984008),(1581,123709353894041),(1583,129206911180825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691014,get4 s2691014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc4688603154d 0x17f410f8a0c8e7f 0x20841298603106e 0xb9c2838bab0e7e) (w 0xbac44c87451122 0x2242173c3f105b2 0x180429f87450dca 0xd241a6834f1676)) (q (w 0xb9e17382eb1132 0x22940d28a391735 0x1d1650f88988e7f 0x30fa3facc3f05d6) (w 0xbac44c87f50a4e 0xcc09980ac8feb 0x21c0d281a1042a 0x20dc16c82eb1132))) (q (q (w 0xc6450747f58fea 0x21ec3f787f509fa 0x14fc301809b012e 0xb6417588990a82) (w 0xb9e173874f1186 0xb623fac15f0071 0x102c44349c198b6 0x21b24e0c87b1382)) (q (w 0xb9c43d89c1080e 0x270617588990652 0x283617586031131 0xcc507c13313d1) (w 0x68450684fd042a 0xb642a081a50a7e 0x8564e082eb1132 0x28e2175c09b10f5)))) (q (q (q (w 0x19124e0c271147e 0x1cfc32b85f908da 0xd3c1a48543114a 0x101c17543498a7a) (w 0xb6410a886d05ce 0x148c2938212842b 0xb6610a81a50342 0xb9e10a84a11095)) (q (w 0x694448890b09cd 0xd3e2a0853d034e 0x1bb2506c3c9177d 0x2a9e2fb8a3f8792) (w 0x94441b4acb88b6 0xb9c16c8a1e9677 0x14fc3018c3a85b3 0x17941a74b4b8a82))) (q (q (w 0x2e6e128860b106e 0x93a5d5c25b0f69 0x17f41a74bbf843e 0x6dc26e434f9122) (w 0xdc5d541b38366 0x212a602c2151096 0x63261dc21504b6 0x30166028c3f82b2)) (q (w 0x142c620cc531121 0x212c6028b3a9887 0x75c4934c05842a 0x256e284895a988b) (w 0xcfa61fc02b187d 0x31044364c538066 0xb9a620c5e70bca 0x10c43114c05980a))))) (q (q (q (q (w 0x96c6234c5d8c22 0xbfc545886c988f 0x61441b87b5043e 0x141c250825104b6) (w 0x61610a884b180a 0x221c1db832d067d 0xb641a683f10816 0x84c0c08183042e)) (q (w 0x6140d282150342 0x85c623887a842f 0x1d2a10bc2151096 0x21ec2058887065a) (w 0x60410b82d9069a 0x1ed404d818505ce 0x6040b942179876 0x17840c18b9a8303))) (q (q (w 0x854425860b0942 0x139a1a6c217030a 0x150429e818302fe 0x2e6e2fd8541830a) (w 0x15fc2ab827305ad 0x6d420d83610c92 0x137c26d8a65096a 0xcf419f83010722)) (q (w 0x6040f4885d022e 0x133c6208217034a 0x1d4445e875b0d82 0xc642be87590e22) (w 0x228410787950d52 0x1d3c4a98a830ae6 0x310c10a884b069a 0x22440c281670306)))) (q (q (q (w 0xb9c16c88991736 0x6d43a58886836b 0x1aa42b983191142 0xd343a789531506) (w 0x60c5cd8c431122 0x6140c0816705ce 0x6d616c8899034a 0x1aa418c874b02e5)) (q (w 0x6140c081671132 0x22420b9c1a505b2 0x6140c081730dfe 0x13a20b9c2d9034a) (w 0x5ca139c18302fe 0x5ce1a6874f12a6 0x11cc32e8a4107b1 0x9cc50e85f50602))) (q (q (w 0x16d42dd83910a82 0x2a0c27b859b1122 0x5cc45082130ae6 0x23cc4a988cd0e82) (w 0xd343a8874f0eae 0x7a429e81a50342 0xb6444c818502ce 0x6d443685e7042e)) (q (w 0xd3c59d4173842a 0x144c285882104e7 0xb6444c81730a0e 0x84a0b9c2151096) (w 0x6940d081830a52 0x221a109c185042a 0x9cc250417382e6 0x85442584d50426)))))) (q (q (q (q (q (w 0x9ce2bb89268427 0x1f4c02e80830035 0x45408887950f6a 0xc640bf833b022e) (w 0xd343a789530d52 0x85442581730a16 0x59c44c82131122 0xb640c281810306)) (q (w 0xb5a02ec301034a 0x1743088553188a 0x274458186270c5a 0x17e445284390fb2) (w 0x21c11d824104e2 0x5fc41b87b5043e 0xdfc250825104b6 0x23144a98a830d52))) (q (q (w 0x1d6c3a8874f0d82 0x84c448850b069a 0x6d443685e702e6 0x7a442e8533042e) (w 0xb6444c82151096 0x12c202ec18502ce 0x15fa0b9c439080a 0x10fc3e94181885a)) (q (w 0x166416788ca8307 0x231439d877701e2 0x151c39289530e52 0x28720c2c60f0ae6) (w 0x14bc62441b5931a 0x14f429f85a70427 0x8563da88a100ba 0x21b43e98aeb10f5)))) (q (q (q (w 0x10a421c843f08f6 0x1e540898a65096a 0xe442f184170772 0xb3e50f8c48842f) (w 0x105c3058b81042d 0xd3c41042178bc6 0x16a410b85130a16 0x312c29e853f00ba)) (q (w 0x195445282cf1132 0x22844258659110e 0xa5c0c18a72842f 0x15f4325418384e2) (w 0x84c10b42cf88fe 0x84e45087b5042a 0xf7a10ac5f7125d 0x84a10bc0010d8e))) (q (q (w 0x2cd2109c7b504b6 0x19ac2ce42d98562 0x15e42cd42e78a92 0xa7c58b434d86f2) (w 0x454085884b0fa6 0x1ed21a7c53d0a86 0x9d431244df9892 0x143c3a245338c26)) (q (w 0x1cfc62545418a0e 0x1ed45d5884b0cae 0x84a2abc8a5110e 0x28722a0c4df0a82) (w 0x1a2c44c45778c1e 0x182c3a788cd143a 0x150410985e30f6a 0x184e2ab82af0c1e))))) (q (q (q (q (w 0x192620a8c5f10d9 0x155a309c7b50c26 0x192430985410e46 0xd3c43645578f6a) (w 0x10a407b8b7e869f 0x242c32282ed0bca 0x20dc2fc8b211472 0x150412d82551096)) (q (w 0x14f40d381a50a86 0x155c20b84df00ba 0x184e15788a50f6a 0x22e425883dd069d) (w 0x1d6447988cd0e22 0x179430587510e9e 0x1914485806d0852 0x17e45908b1b1472))) (q (q (w 0x96c12a884b106e 0x150c45286130a82 0x137c29e81a7034a 0xd3e3da8557082e) (w 0x1f4c2a1c43f13c9 0x1c44548886d1686 0x178c20b860b0eb2 0x40421c88b68c27)) (q (w 0x27462687ef10da 0x212c41b861310f6 0xd3c2a0825b04aa 0xd3e3da8557082e) (w 0x212c41b8a391765 0x1ed40d2825b04aa 0xd5c2ce4557914a 0x188c1ab85968c27)))) (q (q (q (w 0x1d043a888c50a9a 0x27043e946498eae 0x155c2f181a5052e 0x111445887d2834b) (w 0x17f444885470c46 0x313443681a513aa 0x183c10985e3043e 0x1a62335c4df0aae)) (q (w 0xbd2345c2b30562 0xc84436473f8586 0x231417681a510bb 0x182c3f78751024e) (w 0x137c02e840f0916 0x20dc10f85410bc6 0x1ed412d884b04aa 0x19aa0d2c557069e))) (q (q (w 0x10543058751118a 0x155c2f18c4d10da 0x212c2a08255106e 0x69226fc7b504b6) (w 0x137c43d848b1512 0xd3c3da825b1096 0x60c59f87ee834b 0x221c32d84170906)) (q (w 0x212c41b8541034a 0x155c30f825b04aa 0x1ed4109858f069e 0xefc37741a580ba) (w 0xd3e61e81a48427 0x87c0d28a8b10b9 0x1fd22a0c7f509bf 0x94442581371342))))))) (q (q (q (q (q (q (w 0x221c0d28541106e 0x143c2df88a08a83 0x221c02e853d0a7e 0x20843a285410a0e) (w 0x15062a085071872 0xa6433788c10691 0x87c0d2861f0bf2 0x1c8c0c18ad88693)) (q (w 0x13da2abc54100ba 0x16fe2b98a1d0b6a 0x21b2335c0970349 0x30b407f86ef93c6) (w 0x196c14f86370fa6 0x69402e82ed05ea 0x1e523a2c541094a 0x69407b81331372))) (q (q (w 0x1fbc2c787450a82 0x16ac32a88a48e8b 0x1ed6293818e8f2b 0x228429786550b4d) (w 0xc645a588990a1a 0x1fbe45c88a5130a 0x17fc3e987110ddd 0x24d407b812b0eb2)) (q (w 0xd3c0c185570c16 0x6941a488a50bc6 0x60e2a0847b0816 0x60c42584df0941) (w 0x19ac23d87448307 0x1d6438882511096 0x150420585e90c16 0x27d21a4c183106e)))) (q (q (q (w 0x29cc21c886d010a 0x195413882ad114a 0x69c0d082f505da 0x150420581a500ba) (w 0x94c41082511096 0xd244508183106e 0xe443fb87948343 0x3dc09584b50fa6)) (q (w 0x14fc1a488a10342 0x11ec0d2805d0a7a 0x1d4446282511096 0x17a430587590e22) (w 0x15042058183106e 0xabc61b87ee8343 0x1d3c46188cd0342 0x94430588211096))) (q (q (w 0x60c41b85e904a6 0x102c02e853d0a7e 0x13da0c1c54108f6 0x6920d0c1d303ae) (w 0x60e0c1887b0136 0x1954452847b16a9 0x22842d485a70722 0x17429e853f0a36)) (q (w 0x212c2a081830a0e 0x22420d3c8210942 0x287c44c815d0a16 0x1740c881830a0e) (w 0xdc0d381830a0e 0x69417581a5034e 0x226428c84a280bb 0x141c02e886d1886))))) (q (q (q (q (w 0x287c41041a58306 0x21b46218899034a 0x1760c1850700ba 0x60e334831f07f5) (w 0x6961818b2507b1 0x14ec0cc86790e8d 0x74e1bf8902834f 0xab635187030895)) (q (w 0x296c18d8ba50a8e 0x23344a98a550ae6 0xbae3ab87410e9e 0x18920d3c539034d) (w 0xa6453743498aa6 0xa6432b8804869f 0x128e12e80388897 0x1f9a26fc60d0c95))) (q (q (w 0x225229ec11b0262 0x14349453f9636 0x183c10983428a83 0xd222abc4850912) (w 0xa5c56a466b84f6 0x14a42d746798106 0x195c17b46ef8ab6 0x4ac33c47458532)) (q (w 0x190438982f08cf3 0x1e5609b87448e27 0x1b1a3e9c61715e5 0x1fbe18d8573174a) (w 0x193a410cb1b0f45 0x1eea30bc61704c2 0x195442148378246 0xd84309484b8ca6)))) (q (q (q (w 0xd361a6841b055a 0x41a1837d07f5 0x1eda000c003077e 0x20ba20dc7ad098e) (w 0x131e44588431642 0x20ba309c47b1521 0x128c3d6888117d6 0x20e242ec15f04a6)) (q (w 0x20ba436c82f0ca6 0x94c0af885d043e 0x139242eca9108f6 0x1474272487b8ba6) (w 0x20e42fa888789a2 0x2246418883311ba 0x257a0d4c05d0351 0x17415f489980ba))) (q (q (w 0x228602e89b6857f 0xa4a355c05d0d55 0x174150429380ba 0x229602e89928543) (w 0xa2a45bc05d1391 0x1744d9428b80ba 0x242e02e8a569197 0x24da497c05d140d)) (q (w 0x174536493780ba 0x5e602e817892bf 0x265a38dc05d0e35 0x1741a8498580ba) (w 0x263602e8ad086a3 0x24ca4c9c05d1501 0x174103493380ba 0x1ff602e87fc840f)))))) (q (q (q (q (q (w 0x2ea24cbc05d16ad 0x17452c49a180ba 0x1ace02e86b29367 0x1e12077c05d01dd) (w 0x1745dd478580ba 0x270602e8c22936f 0x8ea02ec05d1385 0x49c3ce49c3916e)) (q (w 0x1f2a4e4c8e90f5a 0x196449749cb9396 0x21724e8c7d5125f 0x1fd4421485d82ea) (w 0x281e0f482ec93cb 0x230250fc8e50f45 0x273431648c18bfa 0x874573462d946a))) (q (q (w 0x2c1430785570cea 0x1d3c47988c507b2 0x179c1df860b0ea2 0xc1298a91080e) (w 0x1cc42e81750946 0x8760d9828480e7 0x135c03f80690e8d 0x183c2ab86750cfa)) (q (w 0x1d3c47988c507b2 0x179c1df860b0ea2 0xc1298a91080e 0x1cc42e81750946) (w 0x19e43e5407387aa 0x1fe3d6882f1086 0x2bfa142c62115cd 0x1fd403f46218cce)))) (q (q (q (w 0x1cc2148439088a 0x1ce0ba84a304a6 0x1cc23d87f51109 0x5d425081751522) (w 0x222c58d882e80e7 0x1fc03683d480ff 0x94c0af86131086 0x54263407f80e6)) (q (w 0x1fca225cb1b0896 0x287c22587b9012e 0x128c23d848b13ca 0x1cc0ba8a9104a6) (w 0x1ee2039c07f0852 0x1284039407f94ce 0xd419c407382ea 0x1ae058806a8897))) (q (q (w 0x2462058c8c50c59 0x1d42316c2970262 0x2c62a3860b0162 0x19641068a0902f1) (w 0xdc2978be08cfb 0x1f2c09387ba90bb 0x5ac45b453d8a7a 0x55c2af84e6939b)) (q (w 0x157c27449e58a56 0xbb2504c52b02ae 0x1e1250fc2bf0f0a 0x4844874a41851a) (w 0x301c30d87fe921f 0x7e435e87851266 0x17e414c87451232 0xbc415e87848d7b))))) (q (q (q (q (w 0x1e14566474585ee 0x1ffe3a2828d0e36 0x1f7252bc15d0319 0x60a52cc79d00f6) (w 0xefc3d1883300de 0x9e43134a67880e 0x2f3a536c7b90f46 0x4b44fa4a6f8a42)) (q (w 0x1eb403d882e9503 0x2a2e01b874a9513 0x2b36295855b09d1 0x2b463db807b1071) (w 0x26ec3cd807d0f45 0x20c403d87ae9377 0xfc020856a95ab 0x1f2a573c0e50c8a))) (q (q (w 0x2b241bc94d106e 0x14bc2aa494d8062 0xe440f48ae495d7 0x149c45d8c1f127a) (w 0x7a40c848bb82de 0x83c297818e95cb 0x13862a384e095e7 0x2bfe0fe82050351)) (q (w 0x1f7a592c52f0316 0x26fa08cc90f0232 0x6a2487c5fd02b6 0x1cfa163c2c9058e) (w 0x115c59842c99482 0x16bc0ef89849483 0x15841d68c150c7e 0x2343cd4b3b8bf2)))) (q (q (q (w 0x184630886d6967f 0x16b25a5c52d1061 0x1aa5aac3b50a5e 0xaf40d4406b8432) (w 0x2d5e03c82368433 0x1ee25cdc0730071 0x1372410c7a51042 0x2a4a5d4c1490a8a)) (q (w 0x3c44fe827107ae 0x19f43d787b70a8e 0x1eb43ce89c905fa 0x1c1a549c06d0bce) (w 0xa5c4584bab8a4e 0x2f3e0b788ee9777 0x2fae3dd87cf0586 0x155c0c1821f1776))) (q (q (w 0x1d3c46183bf05f6 0x23145498b5700de 0x23cc5cd860f117a 0x101c2f3860b0ea2) (w 0xefc1fd848b0c26 0x179c305874f1186 0x273c4584a93880e 0x60c3e188470de2)) (q (w 0x155c5ab806f043e 0x2a4c41e87a50fbe 0x23cc2458b9b077e 0x182c3a788c30ea2) (w 0x872549c4070bce 0x3c42678c4f04c2 0xbf45128beb0f9a 0x187c3e5892f043e)))))))) (q (q (q (q (q (q (q (w 0x2e6c5dd853d0c1e 0x1d3c46688c5117a 0xf7c17c86a50d6e 0x84c24488f3077e) (w 0x183c203860b0ea2 0x2acc24584850bce 0xbae0f482ea843b 0x1ade48789dd0f9a)) (q (w 0x30163c2816b17c5 0x2fac35b8289116e 0x1eec497821f144a 0x2e6c10e808d0f96) (w 0xf7430782130c3e 0x23cc1df83df05f2 0x179c203860b0ea2 0x2acc24586130a7a))) (q (q (w 0x2dc50f421d9526 0x211c10d81828d6f 0x1bc41428553179a 0x9c44e786250396) (w 0xefc17e88451162 0x230c30784070bce 0x1f0c24587df05f2 0x8743e1808d043e)) (q (w 0xf7455982f90aae 0x2e6c1df8a9307be 0x1d4410988c511e6 0x179c305874f0c1e) (w 0x176c127421b880e 0xb0c301816f0e0e 0xa1635b80de843b 0xfec18c85270439)))) (q (q (q (w 0x230c5cd83bf14ce 0x122c3ee85570e9e 0x182c3a88829104e 0x87610d84070bce) (w 0xa1617682030509 0x20c43f785211065 0x20e41fd8547183e 0x7e40b581790cb2)) (q (w 0x9c4145829b0c4a 0x3820bcc8290c1e 0xa1410186b7001e 0x10a4161817905da) (w 0x1f0410e83df07ba 0x1e8c3ee812716ae 0xefc10d882f104e 0x23cc24586131736))) (q (q (w 0x183c3a88213118a 0x182c3a788cd1186 0x22ba0bcc4070bce 0x27245ca421b9632) (w 0x86c03c87ad0f72 0x22c43e1421b80da 0x1e944278079069e 0x195c35e421b8436)) (q (w 0x14863d687b9043b 0x87c12785c10ebd 0x22bc51c82c102d6 0x1af656388de8d6f) (w 0x3142383c159098d 0x28542b986b511a6 0x42405283fb0046 0x254c3a082e7069a))))) (q (q (q (q (w 0x1d5c3cc86811186 0x82c3ad87510e9e 0x277430583d503d2 0x1fcc44a88a70586) (w 0xefc10e892f10c2 0x121424584070bce 0x243c10f85210912 0xa246028a3885cf)) (q (w 0x1adc35e870705ce 0x184c24581790436 0x7435a42e79736 0x1a9405288f70d1e) (w 0x1d3c221868112a6 0x15cc30583d50eb6 0x2f8c51681fd109a 0x72c0b586f1108e))) (q (q (w 0x4743e18395130a 0x1cc20385e701ee 0x87c2fc8489090a 0x1f7c41e87a5133e) (w 0x164478401d8916 0x1a0c3a080a5019e 0x182c3ad87570d02 0x3d42b98109015e)) (q (w 0x7ec0ee884d0f12 0x211c5f181e903fa 0x2614163816b0de2 0xe54138834f0546) (w 0x17e410f899f003a 0x210c3d2884f0fbe 0x101c2f3821b05ce 0x122c23986131736)))) (q (q (q (w 0xb243a2401d82f2 0x1f7402cc657024e 0x20bc413883b019f 0x122c3098b9b003a) (w 0x24b200eca9102f2 0x4262fc829914d6 0x8601080f70149 0x1f2c3e6854713a1)) (q (w 0x9c414b8a7f0c4a 0x122c47482fd115e 0x1d44462860f08f6 0x5e620385e70c16) (w 0x1ada0eec6590c59 0x1e140c8417982f2 0x7ee0ad8c070a5a 0x745cd808702f1))) (q (q (w 0x23920bcc01d1492 0x5e400e821b8916 0x5e610182be803b 0x862173c90505ee) (w 0x7454842198582 0xb1c2e08b74803b 0x22c445682410542 0x1a4a1a6c21f02b2)) (q (w 0x19d426b874700d2 0x179c1eb86c71606 0x1e6a034c6a50c1e 0x2eac3e743d7869a) (w 0x60c0ac8a37069a 0xf6422283d700de 0x101c2f383bf00d2 0xbec24484851186)))))) (q (q (q (q (q (w 0x96c1eb41838632 0x231447981831566 0xfec17d85571736 0x84c1df874f1186) (w 0x101c00e860b0ea2 0x720c1c60f0bce 0x122c0c1879d04b6 0x96c4cf87b88307)) (q (w 0x60e5cd801d0306 0x1b4559825b167d 0x2c9452f86b4869b 0x26140e5816b02d2) (w 0x56400489d50522 0x72e2fc821f0646 0xc8e0b785271459 0x1a9434781cb0d8d))) (q (q (w 0x72e17c86a10da2 0xc8c1ebc31f0f61 0xfec24484850396 0x254c4618407077e) (w 0xd3412d80730f72 0xf7c1ea835d0e9e 0x1d4447983bf00da 0x60c2f384070c16)) (q (w 0x1a20c1cb9b003a 0x101c10988c5077e 0x27d2034c60f0bce 0x11ec24581cb906e) (w 0xefc03483d9088a 0x12145cd88f30e9e 0x60c05080030912 0x101c00e860b0ea2)))) (q (q (q (w 0x2acc0e540698bce 0x2e6c245847b00d2 0x267c03f40698306 0x2e6c0c180a100d2) (w 0x26140ed818680d3 0x60c043806880ff 0x60e0d982d680d3 0x1e8a034c0691521)) (q (w 0x28cc594432384b6 0x86a1a6c603166e 0x1a400e832300d2 0x125c1a8401d9522) (w 0x47420d40698926 0x1ec4dd8a8914b2 0x1f40e5421b844a 0x258c1ef41cb80da))) (q (q (w 0x101c2f383bf0396 0x106e245847b003a 0xf5a221c2510039 0x7e40b583fb1842) (w 0x1e9416182850516 0x2964000811d0886 0xf7c036807b1376 0x1d443a788f31186)) (q (w 0x179c1df84410c16 0x122c00e8225080e 0x6214841b090a 0x1ec3db86530435) (w 0x2b5426681a48437 0x5bc2938b2f09fe 0x15c42b987b10c06 0xd841ab821b0b2e))))) (q (q (q (q (w 0x1ec03e87b9055a 0x23cc45e874107be 0x182c3cf87510eae 0x89420385e7077e) (w 0x122c23d8473003a 0x86e2148489090a 0xa163dc80590f49 0x620d80010435)) (q (w 0x2f7210dc2550f59 0xefc20d821b0002 0x11ec00e84070bce 0x26ca000c0730072) (w 0x19644b342ad8cb2 0x26043dd43578586 0x122c23d8445106e 0x2f0412887de86c3))) (q (q (w 0x10a404b83610fe6 0xd862458473003a 0x741b081cb07a9 0x1f9a0e5c48b08f6) (w 0x11ec0e58361812e 0x83445041cb8916 0x95400e43d78cb2 0x1ec417582ec8837)) (q (w 0x1edc07888bb04e2 0xb0c3cd83d7005e 0x231423d841b0f4a 0x1d5c3a0860f0426) (w 0x182c3a888f30812 0xefc00e84070bce 0xfec18c8443060e 0x1b144618301077e)))) (q (q (q (w 0x122430782130d2a 0x1d443a782f9090a 0x84e20385e70c16 0x84a175c57b0b31) (w 0x1f0a109c0010396 0x10241098127023a 0x1d4412883bf11e6 0x179c00e84070c16)) (q (w 0x84c12a879c8427 0x86c00e81cb0916 0x84e00e81cb08f6 0x47415686dd0f6d) (w 0x1eb43ce879b0f4a 0x84c12a867514da 0x1214245847b044a 0x187c0e580010912))) (q (q (w 0x23cc204860f118a 0x101c2f3860b0ea2 0x1e72000c3bf003a 0x110c20d87ad050a) (w 0x40e5848b08f6 0x654880730072 0x14ac2ad85f510f5 0x2174426401d89c6)) (q (w 0x83432a82ee823b 0x84e1c884b48397 0xa160b4868d0db5 0x18943e882711161) (w 0x20d429d8535088a 0x216c0cc8540860f 0x223c59b88968333 0xfec5888319063e))))))) (q (q (q (q (q (q (w 0x69c0cc868902a2 0x656461881f032a 0x228c02c825b1091 0x65403783d5060e) (w 0x22143f680970f66 0x2334325847b0916 0x1d3c45e88c50db2 0x179c1df860b0ea2)) (q (w 0x14e429b853b080e 0x1be0008073103e 0x223a039c0831501 0x6560a4815b1622) (w 0x66604b848b0fd9 0x6640d3c2550f65 0x14dc325800100de 0x101c305874f119a))) (q (q (w 0x600085e70a76 0x1d1448581f90515 0x26f20ccc12b00df 0xc1e20484450502) (w 0x6a1eaca3309fd 0x274c2cd43d7885e 0x106e1df898a87f7 0x10be3e580790f59)) (q (w 0xce2221c0970f45 0x1882186c3ab061a 0x125e0eb8493836e 0x2d8a26bcbef116d) (w 0x14861df87330876 0x291203fc23500fd 0x2eb412742358ae6 0x135e10f84d68a73)))) (q (q (q (w 0x1bec39487790b7d 0x1d8c11c45418df2 0xbbc4e285a68aaf 0x18860ab89d68c27) (w 0x2bca316c8d901e1 0x161427f4689806a 0x14bc0fe81908d1f 0x1ade2c385aa8d27)) (q (w 0x1af64c2863b03fa 0x2972362c65309c5 0x14ac27346dd8ae6 0x159c0d446f98ab6) (w 0x1cce4eb81a88e0f 0x8720f9c1f30d7d 0x2a5c399421d826e 0x6440ec89850e5e))) (q (q (w 0xdc29686bf831a 0x3dc55d472f82b6 0x4bc1764733815a 0x1afe0ad86be8ebf) (w 0x1662175cb0905d5 0x54c0d44763835a 0x88611f823b0442 0x31523cfc1011575)) (q (w 0x11f43cf47ef8a9a 0x20de2da8b6c8f3f 0x216e3e0829f104d 0x1af2430c13100dd) (w 0xed444c46bd874e 0x22b642e8a8b026e 0x22be227845f06a1 0x22ee0c783270de5))))) (q (q (q (q (w 0x14b40ae831309d1 0x57418983d711b3 0x17042e684ea87af 0x45e08b839e91bf) (w 0x23ba1cfc47d16d1 0xce2474c16f09de 0x9c456c48f1871e 0x8c611884dc91ef)) (q (w 0x183c4a88593138d 0x1c2c2578439077e 0xf7437488f3119a 0x241623d8439077e) (w 0x242e3c282e117e1 0xed4545889910b9 0x1cfe090873e92cf 0x16324c5c14f124d))) (q (q (w 0xc6c60b49b3874e 0x12c0d449bd863e 0x271e10589dc938b 0xb9a4e8c52711a1) (w 0x1be2164c1210592 0x1b162fa86c50ba6 0x24ca286c2b50a19 0x274e4b7829f03f2)) (q (w 0x18f2065c0cd0195 0x17d42b2830b10f6 0x158c10c82ee819b 0x11a4520487b841a) (w 0x16b40f2871a93af 0x3dc1c882f705ea 0xbc250acb65095e 0x5e609382f702f2)))) (q (q (q (w 0x26b250fc1db1265 0x57c4174a339286 0x1de426f86409473 0x22d438b86fb0852) (w 0xbd4146820689bf 0x1bee16181251326 0x1c9a38bc5831279 0x2f5410c47278242)) (q (w 0x4ac04182449483 0x13941858c1a848b 0x290417b4a458bea 0x2a6c3534a4185e2) (w 0x290414e871b0432 0x15e441b4a4189a2 0x1f4c328864f0af6 0x7660ec893c906f))) (q (q (w 0x2916268855b1489 0x2926189816509d5 0x17d4268855b0ded 0x146c3d787b714b3) (w 0x297628387a10a32 0x297e106816f1841 0x864533c1f905dd 0x1746104a6b869a)) (q (w 0x1884535828d0f0a 0x1edc28a87af09a2 0x1ec452e850714be 0x14644404a5d8002) (w 0x94c01c4a6d9032 0x4dc5228a6c94ff 0x291628382f712de 0x1f52540ca8d1745)))))) (q (q (q (q (q (w 0x2c52544c7bf0a36 0x88c4774a8d82de 0x63c3c282df1523 0xdc283874502de) (w 0x1d160008a5d14fe 0x2902549c785031d 0xdc5494a97826e 0xa34559c05d1537)) (q (w 0x141c53f8745053a 0x1bda3a2ca5d0002 0x17d43a986f78ba6 0x24744414ad98ab6) (w 0x1ffc0cc81370f9e 0x29fc16487eb0916 0x1d1652e83bf0e8a 0x297644485151101))) (q (q (w 0x2b64581c5190f5d 0x203a594c5070f42 0x2aea5b1c8310a32 0x29145b4c3bf08f6) (w 0x201407b89970852 0x2d8c2fc898d1586 0x141c5948ad907a2 0x1eda522c7450002)) (q (w 0x203a594c7a10a36 0x2c6a5b6c8390a36 0x2e6e5b28b9580da 0x11ec1df8a4101ee) (w 0x2e8e28d80389483 0x179c283843b1481 0x29061228a891502 0x29045d18a971111)))) (q (q (q (w 0x2ca45b68a810a0e 0x29063a28001148a 0x156c4cb85850b4d 0xa645b18b6d0e36) (w 0x42838a41051a 0x2a343d14a418e8a 0x2cfc0844a45841a 0x2a265b484290876)) (q (w 0x2f1430d844f1259 0x25a42c185850352 0x1eb41da819316aa 0x83448c80f71512) (w 0x42838a45151a 0x2916520820d0e8a 0x284c268862114d5 0x1740c44a6b8a0e))) (q (q (w 0x301c0ad86210f0a 0x3fc5cd4a8989a2 0xefc3f887d50876 0x2a5e036853e951b) (w 0x1f3421d80ff16ca 0x11ec54685150fd2 0x29742f3861f077e 0x24ec10e82c9048a)) (q (w 0x29142838a6b1512 0x29160008a410e8a 0xa6402e8a9b0f45 0x2904522829d051a) (w 0x29063a280010a0e 0x23f428d8ad91135 0x3fc5b448fd8a0e 0xb2444187eb0876))))) (q (q (q (q (w 0x1f3c47e881d043a 0x1ec441982450532 0x8763a280011482 0x17d4122c4d11491) (w 0x2db428386551502 0x226a3a2c65514fe 0x1d1440ec81d0a36 0x1d1610e86550002)) (q (w 0x180c0b7890b1841 0xc4c0ae8a6e91fb 0x1d1447e821c9483 0xe74082892491fb) (w 0x2a543f587931186 0x5740c880970416 0x220c01b888d08f6 0x141c3d8889b1556))) (q (q (w 0x1954000874511fa 0x2e6210ec21d0cae 0xaf410c89370ace 0x16fa3a2c2f105ee) (w 0x1eba2dfc953119a 0x206a3c9c7b715b2 0x1fa247ec82315b2 0xd9c2d7492595b2)) (q (w 0x17d42ad89211836 0x2d9454b8830926f 0x1f34440843b123a 0x4dc492848b126e) (w 0x8344b782f701ee 0x179c30f83bf07a2 0x249616480010a0e 0x4dc3ea891d1111)))) (q (q (q (w 0x122c41c87ff0332 0x249444987f10e5e 0x1e4c47e82c9077e 0x85a3c9c0010a0e) (w 0x3b41ba8939008e 0x1c2456f84b117ea 0x4141a8868511e6 0x2ec37e86f51186)) (q (w 0x37c54a8797015e 0x18cc2b2803d0f0a 0x2364040801b0322 0x1f54095831302ba) (w 0x20e404b87f1123a 0x222401b872f08f6 0x227c41187b71126 0x142c3c986550cae))) (q (q (w 0x179c28385130a1e 0x87400183bf0002 0x2be0b58a92808f 0xe4448340df806e) (w 0x15542d780f70f5a 0x1e6c3c2855b1342 0x141c3d087b70f5e 0x78c2d340ed8002)) (q (w 0x1c6c2ad82179526 0x1f543e68785006e 0x18ce14f828d0f7e 0x10ec4d688f51429) (w 0x141c2f383bf08f6 0x206237ec07d0002 0x22023c9c81b1832 0x78c5aa85a70ab6))))))))) (q (q (q (q (q (q (q (q (w 0x1bf43c980371526 0x1bf60008507132e 0x1c6c37e80df1045 0x18cc0008507051a) (w 0x11c14f828d01da 0x142c28785130a0e 0x288206fc21d0002 0x85a01dc0d50076)) (q (w 0x237401b871b0f0a 0x37c3d1880f1072 0x11c14c828d0c3e 0x142c28785130a0e) (w 0x1c6a06fc21d0002 0x208c3db8037015e 0x144c28780df0caa 0x11c14680010a0e))) (q (q (w 0x77c3534047843a 0x37e1ea8500815f 0x5bc495821911dd 0x14a456c40ed843e) (w 0x85e495821883bf 0x1bba10ec20d05de 0x21ec0a143d5876a 0x2b4440780a31576)) (q (w 0x18ce05083bf00f6 0x3dc43d814316c9 0x203c41c820d05ee 0x179c1df863304aa) (w 0x83443d85548287 0x9544078839105e 0x97400085070286 0x87610e80388287)))) (q (q (q (w 0x243c0768aab1125 0x50c000821d1046 0xb04533414384ba 0x1ec56a8833069a) (w 0x15c426f421d8142 0x284c41985f5165e 0x8742f3800104aa 0x1454287858f0072)) (q (w 0x91440e421d8002 0x137e2fc85071036 0x137c48780ed1119 0x1454287858f043a) (w 0x50e12e81430002 0x16bc16184bd0fcd 0x21ec4af82ef0c86 0x42838039041a))) (q (q (w 0x50c23d848b04ba 0x22240bc87f0843b 0x122c12e821d1046 0x1fa210ec14308f6) (w 0x20ba319c88100b2 0x1ffc12a87dd024e 0x11ec245825d0072 0x243c31946a78286)) (q (w 0x143c28a86a709be 0x974000821d0b1e 0x11c0a1847b0916 0x8760b58c1e8287) (w 0x872319c43b16c9 0xe43c280010a0e 0x50c12e828d0e36 0x29044194143808e))))) (q (q (q (q (w 0x1a9e41c850f0bea 0x128c00082551426 0x1bbe0a18655008e 0x135455580ed1501) (w 0x1bbc0a186550002 0x208c28784de8dfb 0x224c287888c89bf 0x137c48780ed0f27)) (q (w 0x11c377825d0dfa 0xa640a186550002 0x1e9c4cb40478dde 0x213452c88468287) (w 0x146428d8513108a 0x10a407144df8a0e 0x247408287c31576 0x474245826d1086))) (q (q (w 0x5400c87df11de 0x1e2404b82230022 0x23440c78af315fe 0xefc285884702de) (w 0xdc41380010a0e 0xe8c4eb46ef909a 0x2bfc1ea85af126e 0x21143d3855b1242)) (q (w 0x141c1e8884d0dde 0x426f87a51022 0x22ec59743d5808e 0x2114423816f166e) (w 0xf542c785150a1e 0x204428387a5006e 0xf56023800109be 0xf5237ec3270e2d)))) (q (q (q (w 0xf56023882704aa 0x2bfc133826511dd 0x1e9401b89f3031e 0xf5426f88110a0e) (w 0x142c4238515109a 0x209c12a80470002 0x156c46c4267808e 0x99c38bc84507ab)) (q (w 0x11c00084df1022 0x143c5208846903b 0x204440e884d1177 0x21142fa800109be) (w 0x26a2133c04704ce 0x2ecc13344df8616 0x237619987c4903b 0x16140fe89c10b5a))) (q (q (w 0x20744c282910546 0x146440882670a0e 0x11c000850b108e 0x16141d185a4903b) (w 0x1e9c30c81a91662 0x76247ac55b0ea6 0x16142d285a7065e 0x139418588f5130a)) (q (w 0x144c42384d102c2 0x5862ad85f90a0e 0x16bc58983351649 0x261414881fd0b4e) (w 0x2b3427385d30ea6 0x156c0b0881102b6 0x4283881d108a 0x58613385f9008e)))))) (q (q (q (q (q (w 0x766408872f0f49 0x26140b680af0311 0x211c057c15b121e 0x14542878811108a) (w 0x99c0b0884d0a36 0x58602380010a0e 0x204428a86ef0f49 0x1f7a133c0010a32)) (q (w 0xa4c3e18097123a 0x1e9413380370f8a 0x211c425847b04aa 0x14542858811109a) (w 0x58400083bf0a32 0x209a133c047104e 0x204219ac04704a6 0x11c13383350e2e))) (q (q (w 0x146c45d8810866b 0x17d419a8001109a 0x99e0238267108a 0x144c4228245108d) (w 0x11c00085070a32 0x16a2122c2670bf2 0x16140fe89c111ba 0x261414886350546)) (q (w 0x21142858847072a 0x99c2fc80010a0e 0x11c0b082451022 0x1b44ec8632866b) (w 0x26fc17e82a5069e 0xefc19a815b03b2 0x204413385f90bce 0x212c23d8047048a)))) (q (q (q (w 0x18d448741d982c2 0x211c0ad84d109ce 0x213428a850f108a 0x17e4122881103b2) (w 0x4283816104ce 0x158c0d44047808e 0x186c59c864302c3 0x27c20ecc6410ba6)) (q (w 0x2ce40d442458b06 0x20ba133c5d30c36 0xe9402f42a58fea 0x139e30d8706866b) (w 0x22bc2628a6100d1 0x4a44c04069970e 0xda439a41298f82 0x190427386428b4b))) (q (q (w 0x169431e44e78526 0x9ce2ba82728b4b 0x1b921b8c3711851 0x31408c46338c02) (w 0x1b9629186fc8233 0x19d20c9c6530325 0x17d437c46758bc6 0x1be62fe8a488ddf)) (q (w 0x91237ec6031671 0x10345ed42458a46 0x1c5e2878a5a8e0f 0x22420c2c5090309) (w 0x17bc500481d8c3e 0x13862f584e09123 0x1aa156c1310559 0x17ac4fe406b80e2))))) (q (q (q (q (w 0xf5e01783d680e3 0x25c245dc5271565 0x17d427348dd8906 0xbe617c86c689cf) (w 0xc1a290c4050a41 0x48417343078bde 0x1b1e29a87ee85cf 0x21ea17dc2fb1379)) (q (w 0x14dc13947ef8caa 0x6962f881a484e7 0x1af243dc5e90c15 0x10343cf46bd8ca6) (w 0x23d62f8898e8f3f 0x19f2058c5e50161 0x1454058467d824e 0x190c30d81608163))) (q (q (w 0x161c2d641618c82 0x122c28648fd8746 0x2b400b83388a1b 0x1d162fa8744920f) (w 0x130413786390bbd 0xe2c30d8a11079e 0x93412581a90696 0x1a4c269832d0492)) (q (w 0x25a400c89d1031a 0x14bc3a583b510ba 0x13419a4249806e 0x2bfc0b5818e866b) (w 0x17e449a8291130a 0xf3e4c282208717 0x134e3ed85190fd1 0x177e40c85131105)))) (q (q (q (w 0x18e63d085130f61 0x11a3d0cb030f41 0x259a42ec4070942 0x142c41942498492) (w 0x243444149219062 0x249623d8988921b 0x110e128825b0885 0x38c111826d11dd)) (q (w 0x54008829315fe 0x10a446887c5031e 0x278c5e980370f82 0x96c08387090f46) (w 0x20bc3ee847b124a 0x5bc0008507077e 0x101c023885d0886 0x38e203804704a2))) (q (q (w 0x9b62038251008d 0xfc413682490645 0x2174203804707a2 0x2482071c0e30ca6) (w 0x4071824984a2 0xfda071c407008e 0xf54071426d89e6 0x17e41e740e390ba)) (q (w 0x1ebc28587b08527 0x1e6c59f8940879f 0x148412d88070887 0x217420380470bce) (w 0x96c40387ac8a43 0x217420380470a42 0x1b44cf452181c6 0x1486071885d0a42))))))) (q (q (q (q (q (q (w 0x4ec5e2844f0995 0x99c163895d1676 0xed4372868912d2 0x23bc30186530a0e) (w 0x412d816f043e 0x217407185210596 0x6a2133c407008e 0x132e2fc898515d2)) (q (w 0x99c3e2c25b079d 0x201c20380470002 0xd42133c0e310ba 0x117c2e987530d7a) (w 0x56c36286ef089e 0x38c290865304ce 0x2aac3c940e390ba 0x174c2e2864084cf))) (q (q (w 0x1af612d893a8a43 0x40718407008e 0x1bbe1288a128d8b 0x40718407008e) (w 0x1b16362885d100e 0xc8a3c9c1e50699 0x101c023893784a2 0xe343798b149273)) (q (w 0x141c59b8b2f02de 0x217436280e30002 0x20e428788329283 0x44a0825112bb) (w 0x101c02380e31272 0x428380ae9273 0x2be42e86c51272 0x132c0b58bfd049d)))) (q (q (q (w 0x13a446f86350c76 0x243c151821f02b6 0x18d601b87b68547 0x18d428780370f61) (w 0x101c02386bf04b6 0x24e4362885d0a0e 0x11e05780e30002 0x12d2057c6190c79)) (q (w 0x43c3cd40e387f6 0x1bec178877d053e 0x264a1fdc0f70586 0x4143cd877d053e) (w 0x3dc1fd879d01fe 0x18d62338af887f7 0xf9a35fc5850b59 0xb9435f46c5802a))) (q (q (w 0x246c29181d90e36 0x195c22d8603076a 0xbcc0ff893283b3 0x134428f89828a47) (w 0xbc450f82f68d7f 0x76e0ed81a88df7 0x1bb242ec3ab0681 0x1fbc2d748df8bba)) (q (w 0x27e427f491b841a 0x180c32085210bae 0x954413452182de 0x1c5449e4933926e) (w 0x24942db864b0ae2 0x1c5646688c308f6 0x2496163815511a1 0x10723c9c793165d))))) (q (q (q (q (w 0x107624283c50c2a 0x76429082e5183d 0x954415892308b6 0x5bc02386570ffe) (w 0x2684010896c9273 0x182a010c16f1426 0x1d3c3c180211592 0x20ac41787150cfe)) (q (w 0x24cc293893904aa 0x103c4a3804702de 0x8449b87a48043 0x237c16d824e8cff) (w 0x195c22d85210ffe 0x1eb429381d983b2 0x17dc0b786030816 0x23ba290c0470f52))) (q (q (w 0x15c415785050bb6 0xff415588b90632 0x180c46188cd07f2 0x5bc30181d88557) (w 0x24ea0ecc5270bee 0x3082282c5270f06 0x1d3c43d8505041a 0x149c0ec87ad0e2a)) (q (w 0x5bc02387a90f46 0x8433f85058a42 0x5bc38a4021928e 0x122c067882e8a43) (w 0xd43da40cf88f6 0x20bc4dc87870416 0x20ac155870903b2 0x33c0b7840f008e)))) (q (q (q (w 0x24cc01089470146 0x1f72010c2551072 0x83460f40a38202 0x8452f8946819f) (w 0x118c1a840219266 0x14144a341d988a6 0x141601089370f4a 0x20aa33fc69b0e71)) (q (w 0x9444a4473984a2 0x18ec17286b68f6b 0x158c10c49338e36 0x2ee249cc2ef0b5e) (w 0x156c187852917be 0xf2c1f2493d8bee 0x2c7a4a0c5f708a6 0x25b24b3c5450602))) (q (q (w 0x2fc2134969806e 0x251a4b7c6190796 0x1774127498f844a 0x63a4d4c3eb0b9e) (w 0x26b60b5813d006a 0x7211ec1530479 0x1864271401d862e 0x27062ea83e4937b)) (q (w 0xfb24ebca7f105d 0x27e627689f1802a 0xa3438d89970d6d 0xe5614c83948d6f) (w 0x2e0c4fec25d0f59 0x17dc14c87530bae 0x304c29788fc9403 0x12741f7896f0ac2)))))) (q (q (q (q (q (w 0xb2410683f10346 0x582164c5f713a6 0x22416441618e36 0x20bc10d85f702c2) (w 0x86c04981088437 0x79c1c489328213 0x1ffc0b582191252 0x304c2c3819d041a)) (q (w 0x24e20cec46308a6 0x86e106852f0746 0x114c609819d0e36 0x14bc10e419d88c6) (w 0x5860b0820d043b 0xb2612a825b104d 0xe8426043ef8f4a 0x8f42b581d0893b))) (q (q (w 0x116c39a85d70532 0x5ac38d41d18bee 0x1cd64f084ca8b0f 0x2632499c1331341) (w 0x1e9249cc4b101ee 0x19bc4fe496f84ba 0x26824c6c82f1086 0x10a461649d381ee)) (q (w 0x2012508c4b113c3 0x10a450889470532 0x2e724e9c9d30962 0x209c3d28c2d177a) (w 0x11ec53f825d13a6 0x146430587590e22 0x20c24e9c5e50072 0x206c4228a7f1332)))) (q (q (q (w 0x19bc417481b93a6 0x9744ccca7f0f5a 0x128440d88191086 0x102c20789989037) (w 0x128442149d39036 0x206c20589d3142b 0x1ade35b83509037 0x274e2fb831713f1)) (q (w 0x27e64138bed0f49 0x138c2e985d513a5 0xe8c1a844e38ab6 0xa9a35bc55b0d6e) (w 0x3dc17784b1055e 0x183423d89a1132e 0x102c35b87530f4e 0x138c23184530852))) (q (q (w 0x29fc01c825d13f2 0x275a153c4a11036 0xa9c40c881b1402 0xf9a153c2a7142a) (w 0x13c03144e38116 0x13e146871b040e 0x23743c3820708c1 0x86404b87110fba)) (q (w 0x182c146829d0eb2 0x2b244a38839104e 0x2b235bca7f1502 0x1c442718429084a) (w 0xbfc52887590032 0x179410f808b0c16 0x1adc14c88450f4a 0x17dc01c825d08f6))))) (q (q (q (q (w 0x10961538a810816 0x14143c381330a45 0x29fc41c875d1372 0xabc32587590e22) (w 0x182c3a788cd0c9e 0x11ec540840b1592 0x138e2fb86410c1a 0x233427180f70e25)) (q (w 0x102c564860b0e9e 0x20142fb847b1502 0x20e2271c2a7084a 0x136c0a6835513f6) (w 0x53646688b909ba 0x534449839913f5 0x18fc2a2856b0356 0x2b6c45c860d0b6a))) (q (q (w 0x2c8c4618baf0c9e 0x3dc550847b119a 0x22f438884b1095e 0x182c3a8874f0eb2) (w 0x53623d840b1592 0x179429f808b0f5d 0x24e2291c60b04ba 0x53429187590e22)) (q (w 0x187c271842908c6 0xe4540840b0bee 0x536153842508f6 0x138e53f8805104d) (w 0x15ac1f585d50c7d 0x1945c781bd0026 0x1f7c019804d00be 0x3fc1c887a50f12)))) (q (q (q (w 0x2cc407b89d9021e 0x118c25884af0f86 0x138c214846708a6 0x179430587590e22) (w 0x109423d814d108a 0xa9c540840b0bee 0xd3c42d405f8942 0x6f60198340829b)) (q (w 0x26ba212c1ff08c1 0x230c466875d02e2 0xe740f8870901c6 0x1c6c21287871372) (w 0x251c41c8b6d0432 0xe423d840b14fe 0x1e1a230c299053a 0x864087871b084a))) (q (q (w 0x118453f8947029a 0xa76153829d0532 0x109650e85b71311 0xa7453f825d13f1) (w 0x1eda14ec05f0072 0x1392230c8390cde 0x1674268851f0a8a 0x1c3c07187410eba)) (q (w 0x1e1c4dc839d03e2 0x17dc18787450266 0x118428d847b0816 0x2082071c66f04ba) (w 0x38c271c9470126 0x187c53f803904ba 0x17e14e805f054e 0x264c39384671689)))))))) (q (q (q (q (q (q (w 0x38e07b85f70df6 0xa9e2fb89c10c81 0xe412e80e307f5 0x1e9202fc29d00be) (w 0x29fc12e8827157e 0x17dc14e805f1022 0x38e30184fc80bf 0x263202fc4a100bd)) (q (w 0x17c40c8a7f04b2 0xa76466842480bf 0x25cc58b85d513ed 0xa7c23380850256) (w 0x15d418d82c48a47 0x192c0eb85808637 0x15d628f83408a7f 0x19542ad8bd7108d))) (q (q (w 0xef453a45818bee 0x211400c8c330bca 0x11ec49e821f05fe 0x1e94045823f0c6e) (w 0xe410f85f704ba 0x129402f8655104e 0x21122ceca7f0942 0x141c28c85130b02)) (q (w 0x129402f86550b3a 0x20ca2c0c0390942 0x3fc472459d8cde 0x182c3ac87111422) (w 0x29fc2058ac90f82 0x129402f86610a46 0x17c330866f0b02 0x1e9235bc581094a)))) (q (q (q (w 0x17dc35b8947072a 0xe5601c825d0942 0xc64268851f01c5 0x192c1fb859d0ae2) (w 0x182c2d885b3143a 0x1c3446188cd129e 0x3dc30e40e38e12 0x209c41c80e31422)) (q (w 0x11ec1ca85810816 0x1982071ca7f0942 0x17c2c080e30cde 0x97430f84e3094a) (w 0x38e53f84a10072 0x38c28d84611099 0x128401c825d0b02 0xae432840e394fe))) (q (q (w 0xe2e045838a872b 0xd02230c655178d 0x138e18780370a5a 0x169c1c381d90039) (w 0x14ac32a820d08c2 0x16cc1fc401d8ab6 0x1c34461894f0c16 0x30b42148bd30e12)) (q (w 0x3dc60744618816 0x2cc2230c0e308c2 0x11ec230458188c6 0x17dc32a816088c3) (w 0x109621287b68b3b 0x1c4425884290b3a 0x1d3c3ac87b1119a 0x102c112887b0a0a))))) (q (q (q (q (w 0x118407187a508f6 0x38c53887a28cc3 0x109237dc4610d6f 0x3dc3d888cd1342) (w 0x21ec33085050e9e 0x1e9423d86fb044a 0xcea212c4610816 0x109219dc52d061e)) (q (w 0x29c4071442584a2 0x118421286b68cc3 0x1ade14e8a78884b 0x109237dc5e50c15) (w 0x10a42ce471384aa 0x182c3ac87110962 0x38c205801d1592 0x6d418c833a803b))) (q (q (w 0x16c42d98ac9006a 0x26e430583910f0e 0xa74384874f096a 0x1c4c413801d1072) (w 0x20ca00ec0e30816 0x7423085050e26 0x7623d842504b6 0x6d614c82170395)) (q (w 0x260a00ec6610039 0x9540a641cb8a5a 0x1f744e38786853b 0x38c164829d04aa) (w 0x404085811501ee 0xa76212801d0226 0x42c14e834f0b29 0x17dc212801d022a)))) (q (q (q (w 0x14543c18844803b 0x30fa14ec84d0a0e 0x5b6045829302da 0xa4e3d8850f0f6d) (w 0xcee423850b1089 0xdc27186c30679 0x99c149834f861e 0x16342d344258a0e)) (q (w 0x5ac38d87ef0436 0xdc4b6820d0caa 0x38c00e85070676 0x141c07183f1069e) (w 0x954490421b803a 0x38c19d83cf036a 0x77a230c21b003a 0x195410c824f0b0e))) (q (q (w 0xf141368ba48b0f 0x176c2c383ee8b1b 0x282415184e50b9a 0x86c230855b061e) (w 0x7428380e30bee 0x30b44a085808437 0x1b944b489d10032 0x1412230c16f006e)) (q (w 0x38c10d846114e2 0xe2c00e82490437 0x7428380e3006e 0x92610d801d0f8a) (w 0x141c1f8834f126d 0x38c124821b003a 0x11860b581888717 0x243c148898515fe)))))) (q (q (q (q (q (w 0x38c124838b02b6 0x4fa124c01d0a0e 0x30b44fa8467012e 0x129428286890112) (w 0x9240b7821b0596 0x86e0718a7101c6 0x926426850f108d 0xc3c151825512b9)) (q (w 0x38c1f88267084a 0xa8e10d801d0a0e 0xe2e54982bd1521 0x141c49d829d006e) (w 0x1454422429d82de 0x840768425909a 0xa8c071829d0142 0x1bba14ec21b003a))) (q (q (w 0xa8c28380e302da 0x1af414e821b003a 0x1e0c10d801d053a 0x38c00e85070546) (w 0x20bc1888808803b 0x7402f87ad14fe 0x1a202fc03904ba 0x1d745db87dd024e)) (q (w 0x1fd402f4069904e 0x212c0ce810881c7 0x2dd2084c01d1086 0x17742e7871b05b6) (w 0xdc40e1801a82db 0x17540b6863f0ad6 0x148c2fb831107d6 0x29c3ff8133006e)))) (q (q (q (w 0x303a0cec4630ffe 0x86e3d688431392 0x1ac34c831f0009 0xadc15c83ff0356) (w 0x2d042a081a90e5a 0x9bc0b3816b1506 0x173c2ee83bd049e 0x2b4171831107d6)) (q (w 0x29c4417888507d2 0x2242458573006e 0x67431b862f0436 0x222429187cb185a) (w 0x220442187ad0212 0x38c00e85f7121a 0x116c61640058006 0x116c2fb816080d7))) (q (q (w 0x1ac3d2801d1096 0x12084c00501c6 0x5b4153419d80d6 0x1ffc2fb80170dda) (w 0x195c1b6845b0437 0xa6418482a6853b 0xa743d241d183a2 0x38c0028109033a)) (q (w 0x42612a882e800b 0x140718843036a 0x584071419d803a 0x212c0ce845b0bee) (w 0x259c48a4161803a 0x1cd40fe8b550b5e 0x14bc1da8255104e 0x17943058751117a))))) (q (q (q (w 0x116c0b088450676 0x741f8884b033a 0x586002840f01c6 0x38c00e8a710211) (w 0x116c0e84109800a 0x954034419d8cae 0x182c3a788c3119a 0x42432b819d1592)) (q (w 0x99c002840f01c6 0x1524142406982c2 0x30c2084c597039a 0xc6418f81090722) (w 0x15cc52a8a83174a 0x254c46687410636 0x1794305874f0eae 0x2124426884508b6))) (w 0x99c0348843107a 0x74002840f02c2 0x2c0e302ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,76473044619837021635665984),(3,96768366002317),(14,139102515896407),(16,9335092931777203462169),(28,1376296),(29,3166850113202627106908418604445470220431294481),(35,16979255381),(36,5801031618344898252276075981938705),(39,76472232868511196896297105),(44,1139534413736255647),(45,124825649627337670391423046),(46,1040433780048076967),(47,1139533865322610775),(49,936845490254913678),(51,936845490255011985),(53,139103322153113),(55,1153027618821636253),(56,14020088513050473963612),(57,1013409433303359641),(58,152464114477142015958780054190553332850734),(59,954848886466486293),(63,626455393059973521956687487112),(81,6641539488606366998553),(87,9445872510601273245915),(88,54709354136819870789763160),(89,125908847075538),(92,75566055071195379098968221),(101,86441664509200697687007261),(102,9445872504003733717197),(103,1085495066498506918),(104,2687563784453180771310811903937357165066682520),(107,837758051981418645),(111,74357793388417197140197542),(113,139102516478039),(117,36876406948852789460844624),(118,1139537712271237289),(119,139103321989265),(120,14020088513050473963580),(124,16577634485),(139,831929559901757939104627564577),(140,725165861937610782),(142,68009309341783832677711936),(143,107598678099293235598630948),(148,810732055297425436),(160,1139543210634780829),(161,77380587593330981445533873),(162,127008962699433),(163,77380144848956866029813934),(166,1139514613868953628),(168,1315079681447624741),(175,1843241),(180,1324083581899038726),(182,9335002866933965332641),(185,106390084249006641502658592),(187,4612077878328240087065),(188,9445746381770938720415),(190,3449191),(192,2535576054278599099717986134999084),(193,484615261968264804687519521416206908497952),(194,13245325257006199382081),(201,9335137996365679403184),(202,107601076428255733926944872),(203,12986944727638820446288),(204,1153027618821611673),(205,1769972931565568044),(208,13208337187768711503919),(210,7221379649562506723196548432937037),(211,10201423925),(212,12483674284),(217,107598678058756990325727277),(222,1044949475913834641),(224,623995531359238162279860240532),(229,1031448573777354916),(230,13577312602188096593959),(231,210013029539887),(233,1720443783441145927),(236,139103053717710),(237,105015844151468),(238,8892344059559182409885),(239,1153060609002873020),(247,138548733771862),(249,2535581005434108737882547497992209),(251,125908847091925),(253,1031430429688012936),(259,106115355779217),(265,12987449133546267672608),(266,1139531666433941652),(267,1139516821416091817),(268,12953575596),(269,77380587498746593177575573),(270,132502963740841),(272,9002857884217687482516),(280,881448370804924729788666912789),(282,34156139369264188121022502),(283,12544348967910376710164),(284,1720443782971269151),(285,103366241058964),(286,9002857884217955950761),(290,1108018014988288207),(292,1080990367291875392),(307,131956832239721),(309,138005085380789),(310,846784538436974591914176864338),(313,279808000370424893023302664236),(323,1044962122512277657),(325,106115557081245),(329,1080990364607520792),(336,103915996954781),(338,98967321575476),(341,15238051027663786278999),(342,132506252222621),(351,106115691282591),(354,13208364209916567396422),(355,12819202207),(356,12886376473),(359,1720442134777831503),(360,4612122915425703477313),(364,210014103412795),(366,954849988797194324),(371,9445602263832808644761),(373,115465993126336620609208367),(380,3911160153072420356165),(381,32040334654438657617354770),(382,125906229469332),(383,959366238378950809),(386,178126521466949),(387,309521886043736398337828888605),(390,123708817064072),(397,108203030288100962368938063),(400,117110136520873),(401,98966247579700),(408,287233524764582917936613924881),(410,7637672709877039988872),(413,1035953271506542656),(417,15053020595190753755202),(420,114852565098911131977089069),(422,1080990919531282601),(423,70126184071364375234289817),(424,14631420108),(427,8892344059558377029791),(432,123155570753566),(433,92365487071272),(434,1616859344019447902),(437,1098995421161300116),(440,130302598054029),(443,13208337187768711651407),(448,7261974179330826700152283356323872),(453,8560329687829369372808),(458,1720435537103675423),(461,4612149944720519004220),(463,106389051208817217095868447),(481,14765695157),(487,1035953268822188056),(490,139104396026025),(491,1135039062862012564),(493,12544200349672429617172),(496,127558852731088),(499,120960574849172),(500,73752334178755427144245396),(503,105565197107264),(509,77380587377115861690359832),(516,102763306749625409194074141),(525,4612082383029057101855),(526,1891562427138105370),(530,1080989267780247616),(535,8264843990133075779605),(545,1139510221727825944),(549,936857587298934929),(560,1044931882318635172),(570,1540284404982284375),(585,269902967459890680502558244892),(587,2251617368972795316747496375877660),(590,1153045214564942031),(591,287233524764600933984390815761),(592,1376321),(593,1376281),(607,127004935766180),(611,8264880003536931782708),(613,9445872497403442348204),(617,1026913084621266974),(619,1107991623890280617),(620,1085495069049102551),(623,9335151507164830122189),(624,107599010140684363212816420),(625,1031441426616230041),(627,9445872502353861918877),(628,1062977070777794724),(631,1071984270166614182),(641,130857387614377),(642,1139537711398584407),(646,14093821435702678134815),(656,124830151204885092685774935),(664,98966314860596),(665,14020088509751603191861),(668,115461492373013352810209311),(670,869283245211238428),(671,945896811228035281817214500927),(673,106390084249006641569308697),(682,9445818463007429894320),(683,37782178881772386846777375),(684,500916249433740747871160036878566971506754),(686,77380144830940816776732848),(692,1135039063399366828),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(698,1040457421964214408),(699,1720443784716410974),(703,33551491928950896100589612),(708,131957436235982),(709,131957436039342),(710,945889557045887758741147418711),(722,633901773896676373164203933905),(735,15237519568823500128294),(751,1035951070872674400),(776,126035128804232467466305562),(777,7748514366741540756574026067214458),(779,210013029638203),(782,14295498905),(784,9335097462319832473769),(788,1711436585126035516),(789,210564262199384),(790,13614260143428863828028),(793,130857387729111),(794,9445872506201683009693),(796,1035920283473354776),(801,1153060608667254972),(803,12618009843414641926169),(804,933444573054567718107344601165),(817,218257487446022),(818,93394131665628081068408852),(819,1751958533056086060),(820,224854557212678),(821,114852565098911131977130029),(822,1878069771875614780),(823,1139527816666587289),(824,125906229543069),(825,3547445),(826,208915598770268),(827,1153054010859307168),(828,990898033041580185),(829,114362498449553),(830,8892344059559182409887),(831,277332120402588641210264829996),(832,3547417),(833,3547421),(834,3547423),(836,132502493905041),(837,1819512527936544812),(838,3252519),(839,74357830281905344559308966),(840,3350823),(841,1085463728806461576),(842,14352044320389790793794),(843,1783483730447679532),(844,1819512527466643500),(845,1842030525603495980),(847,4612194980717195362372),(848,14499618272979467206722),(849,14794766178158820032578),(850,14942340130748496445506),(851,76473413559203957941542964),(852,1612345298226036774),(853,633901471333153050184327233708),(854,117658348167263),(855,1135032458006954051),(857,77378373745324965554774164),(858,1612349146651205670),(859,35063018201415896829460567),(863,127008962683044),(864,3547457),(866,120960574849189),(867,309519165997544756919495245870),(868,1044961571750051976),(869,3318085),(871,3252551),(873,3318087),(874,3318097),(875,126035018123768025208995866),(876,15385134060406556999730),(877,14610298737421724516418),(878,13208422761659592663110),(879,14765695124),(880,139103322153108),(881,277330608654923736974124138512),(882,132506654990502),(883,126034796825896133218549796),(885,8486533715883101331609),(886,134155184283858),(888,127005539819679),(889,131957436039345),(891,1130537662728175845),(892,127558718603445),(893,206715166171224),(894,1085495069049110703),(895,132506520920200),(896,1044962122311188646),(898,12950091770787864870978),(899,12986944727638752878617),(904,3514721),(906,124830151204883443418333271),(907,1657386792527913008),(908,16980025501),(909,139101174472878),(910,3481957),(911,309516445619338753120351690829),(913,563007134334910526),(916,3481959),(919,1139536611954204825),(920,37782510954696409776373792),(921,3103575140717391006061939594551378),(922,9445872508950931742894),(924,116560312827969),(927,1153027619291390105),(928,3481969),(929,9445602264932722991264),(931,15237560107816880586802),(932,8855301951524280041616),(933,1085491218543353992),(934,15302557813),(938,1098995421160833161),(942,1080990366486618164),(943,7121298999746992775313),(945,111225344864161882049978405),(946,134152566677652),(951,12617949321),(952,37782141889192951520952351),(961,1044962122512638121),(962,106115355779241),(968,37783211921961261162004511),(969,1080990919531421865),(970,9335065917328211706009),(975,3579082729299630088217),(976,1026913084218613784),(986,7822144650911939199029),(990,9335178524913699397813),(1001,210013029621791),(1004,15385147562958430838861),(1018,1843368),(1019,1711436584387518493),(1020,126035128849273411341033549),(1021,37783433336941040001228877),(1022,959366238379032733),(1023,1153060605781156000),(1024,187475121995864),(1025,4612154443372075573308),(1026,1153060607593250997),(1027,139100369002649),(1029,114861087508177387602190381),(1030,35062427860559644097486873),(1033,125906229428372),(1038,76471790025011701868167220),(1051,34897321281830441369981017766758135176786583257119),(1070,1044958822367002760),(1072,1153045212618367133),(1078,9482765963555997745204),(1091,9003096605238333579460),(1096,14020088513050473570349),(1100,9445746390018014355616),(1104,1153027619291390109),(1106,623995533130310267332200071364),(1108,1008923977160794176),(1109,123159665344601),(1110,9445818456957498237081),(1111,139103322218702),(1112,103366241099933),(1113,210015110283326),(1114,1540282755513507925),(1115,106115557138606),(1116,210013029818430),(1117,8523265059048020844697),(1118,3416421),(1119,4612122919272450531357),(1120,8449478080004806123673),(1121,3383639),(1122,3416445),(1123,14056855885013754445856),(1124,2535603292888878138225496202870816),(1125,633901471333153050184327495884),(1126,3383679),(1127,3137917),(1128,1044962118485704840),(1129,16577429685),(1130,134154714497172),(1131,14295908533),(1132,15839568041),(1133,2535603292889062664220725840937040),(1134,12987016787981636984849),(1135,134155184283827),(1136,1080990368634101844),(1137,990909030104211609),(1138,98966314582046),(1139,936835044424687758),(1140,1071984270166704297),(1141,29319919527920164951203920),(1142,3137889),(1143,127006345150630),(1144,936862535101046920),(1145,3416405),(1146,6896281739058667987302794957848582),(1147,869291495843684413),(1148,9003074083391570215081),(1149,29319845722928921512034336),(1150,9445818460806728515759),(1151,8338793068526037368872),(1152,8338612924540942352408),(1153,210015110414430),(1154,309520072839514951177411928084),(1155,936857584882884744),(1156,139102651064525),(1157,9482734445509794406566),(1158,1035953273654026336),(1159,125906699329705),(1160,3121511),(1161,689132662241525788),(1163,120960574922900),(1164,9445818439364976648352),(1165,633901773564580919047368442025),(1166,240188780625134525140777033757),(1167,3023207),(1168,1035953270701236276),(1169,139104663273524),(1170,8560329686729857687688),(1171,262470492037476332793191841836),(1172,9445818439365111021737),(1173,1139516820744937641),(1174,9445872513898734166197),(1175,1085491218207908000),(1176,9445872513898734067869),(1177,1139543209829146769),(1178,134153036538004),(1179,12080840769),(1181,1080989265095893016),(1183,1071984270166769833),(1184,139102919499972),(1185,3514709),(1186,9297843613625530097688),(1187,12080971928),(1188,7822144650911939199040),(1189,7895931627206777421888),(1190,761196308224704657),(1191,3449209),(1192,1720443784515035223),(1193,3383655),(1194,210013029883966),(1195,9335052421375286984858),(1196,1153045213624926301),(1197,4612194981816908103728),(1198,1080990366486569012),(1199,1153054008711544992),(1200,1153060608667254963),(1201,187474518016088),(1202,8560158544446727987336),(1204,1085473624411127961),(1205,1540284405183602758),(1206,1085473624411127944),(1207,105563317338153),(1208,106389641527148872540086289),(1210,1711436585662906428),(1211,869298093988044960),(1212,1711436585663037500),(1213,127008962683049),(1214,1099004217455689876),(1215,1153054010859307228),(1216,10738704537),(1218,139100905971886),(1219,2271904730338006202848682145497134),(1221,17614319690372888063741565640496234533),(1223,11275534389),(1224,1099004215777730733),(1226,76171182140357687318487176),(1227,132504104681649),(1228,76472823191343151956361240),(1229,2535603292888472296343975930331168),(1230,1098977826827509908),(1231,139100369002644),(1232,139104395731104),(1233,14765695133),(1234,1044931881915941009),(1235,1139531116677685405),(1236,9002970482455782670484),(1237,114852565098911130903347229),(1238,4706073678383980573385257452273816),(1239,115465034386579482185834583),(1240,37782916796577929780437024),(1241,8892407130297883828398),(1242,114852565098911132782436397),(1243,7121289985950399848601),(1244,106389641527148872540094481),(1245,810733705034899477),(1246,9445872508951536042203),(1247,134153036538020),(1249,869294245563105428),(1250,837764099362398351),(1253,73752740007131645353918492),(1254,869298644079419559),(1255,7084401004151520624668),(1256,127004935749768),(1258,134153036538034),(1260,864776896871931929),(1261,1135013221788254238),(1262,869298093987987615),(1263,841834289141892124979079913492),(1264,14295441501),(1265,12986944728738130296861),(1266,9003096601389706879145),(1267,1126004373065261210),(1268,117108727029896),(1269,66498041368780108037496972),(1270,29319919509905216216023072),(1271,125908847075476),(1272,9003002017000365523109),(1273,1040437078246555688),(1274,92919471218836),(1278,123155503644713),(1279,117658012532766),(1281,7084252354570109820981),(1282,1098996520874180756),(1283,869299194304921649),(1285,12581242475301330190396),(1286,1139534415213011140),(1287,959372833770840200),(1288,106393331128166843253719072),(1289,1080989266974941236),(1290,123158188589152),(1291,2535603292888287801877792377241620),(1292,309520071917123700996058619924),(1293,37782178872765186920652820),(1294,1720442135448969310),(1297,34156213156235533949059120),(1298,56497301582337416063455213901729906708),(1299,37783101322570959992520752),(1300,1720443782971244575),(1301,16443228326),(1302,1044934630695026837),(1303,13171538285660035973180),(1304,1108009218089869510),(1305,129660873218382780596396061),(1306,126035128867289459990429732),(1307,124806717800596),(1308,98962489376809),(1309,309521886228302928163606331430),(1310,4949435369223580475486633464627260),(1311,134155184300245),(1313,125908511531156),(1315,105563384447006),(1317,4612194981816907989030),(1318,105563384627264),(1319,4612194981816908087334),(1320,1098977826827305097),(1321,1098977826827403417),(1322,1612350795918647366),(1323,1044961018974093448),(1326,1080989269927731296),(1327,132506654875817),(1329,3449189),(1330,35062686128491324949266464),(1331,9445602264933595472041),(1332,8781442908838572581009),(1334,1026943871617933408),(1336,14295670953),(1337,563007134200692796),(1338,4280113052794485399634),(1339,1098999269653364917),(1340,226507180802136),(1341,125906229543060),(1342,4612154439521905385497),(1343,1376309),(1344,131956697530473),(1346,75564874335441879278280861),(1347,210562785665109),(1349,1085491218543354009),(1351,1135039062794535017),(1353,8560158547195238596744),(1356,1013416029299310728),(1358,9445818464106740195504),(1359,209464750571608),(1361,1153027618216861757),(1362,1080989269122424916),(1363,139102986625237),(1364,99516540985489),(1365,131956831232101),(1366,810733703222796349),(1367,127006345150639),(1368,135255970693295),(1370,16913301621),(1371,9482639885309171630216),(1372,14130498728526183006240),(1373,29319919527920164951179296),(1374,1540285504695238743),(1376,520012606275053889263090421656877483671632),(1377,134153036587189),(1378,139101174407346),(1379,16980123829),(1380,15302295669),(1381,139103322169557),(1383,106389051217826615440695321),(1384,8855247886883912065045),(1385,213310893555781),(1387,1589822351414583366),(1389,210013231210558),(1390,123314603042287727034376258),(1391,106389051204313617334009887),(1392,12986944727089064615968),(1393,2352999702804366491168060356165652),(1394,1044928033289470001),(1395,344407298648360227072717044857660658319505),(1397,9445818463006959730857),(1398,7674638256169058181256),(1399,13577871053491706593360),(1400,106389641527145573804253216),(1402,2535588436701712375976671587041316),(1403,118210385412126),(1405,106390084249003342833516576),(1406,1711436585461653564),(1408,76171182081789450612244640),(1410,14020088509750529450013),(1411,1711436585461653596),(1412,210014908588079),(1413,35062686155517870515732518),(1414,72539681652918763341316112),(1415,127008492937429),(1416,13134604256868827963428),(1420,869298644079050780),(1421,139101174407316),(1422,178126521507909),(1423,107598678076773038438522948),(1424,139101174407332),(1425,25636462686),(1427,134702322122836),(1428,1080956279747059736),(1429,115465402830517464468152352),(1430,12986944727638819995679),(1431,130857387729065),(1432,981897982156210240),(1433,851249056029835352),(1434,210014103388219),(1438,1153027620096835759),(1439,815235105437220888),(1441,117110941851805),(1443,1153027620096835647),(1444,132506722246854),(1445,1049437680566042676),(1446,1134993975838253151),(1447,309520072249205632218914324512),(1448,309520072249196622818757050399),(1449,14610298741271156064322),(1450,9445818464106471358633),(1451,12544348967910376710169),(1452,9445602263833278390417),(1453,14430150837),(1454,127557309145224),(1455,14020088509751603462235),(1456,15570960582),(1457,1026919682362122292),(1458,2352999702804366491168061698342932),(1459,227057339318334),(1460,3579082729849721888800),(1461,36876296218843253006073888),(1462,1080962877890568244),(1463,127008694296791),(1464,37782990583554224618643488),(1465,1468220762757849127),(1467,1044934631164813448),(1468,711647912471830561),(1469,231454983127128),(1470,1589839395522650200),(1471,35062686128492424729395232),(1472,3088737),(1474,139100368904345),(1476,309520072839564499570479824976),(1477,7708226811039982178460666096820289),(1478,959370086871089300),(1480,126458804224199),(1481,111225344855152483302244369),(1482,139101174407189),(1483,287233524764609941183981158429),(1486,12148015257),(1487,309516445471746786130017910813),(1488,35062686128492424460894240),(1490,210014103625815),(1491,4612122915973311488029),(1492,107603142445550652047007842),(1496,36875816589985437895344160),(1498,1044949475913965721),(1499,14094852763865703964703),(1500,125908377288852),(1501,106115020169373),(1503,135252682383526),(1505,1013431976714674336),(1508,1031445275242569881),(1509,1139534415481462938),(1510,262472003526792244406432153644),(1511,127006345150633),(1512,1080983771162443888),(1513,12986944728738600509472),(1516,1004416529646256264),(1520,1085495068646211720),(1521,96768366002325),(1522,1098977826827509913),(1523,9445872506202622533789),(1524,2535603292888472296341775363342365),(1526,15369412761),(1527,1107991623152033961),(1529,633901773896676373163666931885),(1530,12986944728738331992096),(1531,106389641527148872540069905),(1532,8560104498502420471974),(1533,106389051190802268360482833),(1535,103366241058969),(1536,1720497661390233703),(1537,14093875484396838723671),(1539,1031430430090764457),(1540,1044931882184417416),(1541,761191909103435792),(1542,73753035317191154398240964),(1544,32038674249289998237229062),(1550,995408230879887496),(1551,127555161366694),(1554,1062977070777794733),(1555,13909394532861196697679),(1557,871547570167862407739535269919),(1558,14765695129),(1559,114362498449557),(1560,120960574947526),(1561,990909030104334517),(1562,1540279456911474719),(1567,1044934630695026841),(1575,1720443784716410942),(1577,1044949476048052369),(1579,9076834016645147377832),(1580,1013427027099984008),(1581,123709353894041),(1582,14020088509751603454037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x745388251105d 0x24da034c00501c6 0x14071806b14e2 0xeb41a8400580d2) (w 0xc7c1fe40698746 0x5861e383f88213 0x1eb202dc31f00b5 0x38c00e83f10dd6)) (q (w 0xfc4375419d800a 0x27ba0dac0e3000a 0x6d43d286570436 0x38c002819d08b6) (w 0x17640e541d184a2 0x1e8c0ad81cb8166 0x7440ce845b036a 0x131a0cec00501c6))) (q (q (w 0x187c12a882f02b6 0x72a0dac25b003a 0x6740da845b02ba 0x1ec2002c0e3000a) (w 0x74002888300d6 0x1e1459e81a8833b 0x1ef42eb861b047a 0x195c12a88330532)) (q (w 0x220c22d80e30bee 0x38e0ce8005003a 0x14071825b108d 0x744cc4005833a) (w 0x74421881904ba 0xa3415e89e681c7 0xfa40b78a930c36 0x1eb429380370112)))) (q (q (q (w 0x7442180050bee 0x3b4010419d81c6 0x210c071819d0142 0x20ba010c01d000a) (w 0x96c12887ad100e 0x7600e802100be 0x74002806b0a09 0x860d18734800b)) (q (w 0x1400e80930dc1 0x5bc3018bbe800b 0x59418b84ec803b 0x1ae4fe881880bf) (w 0x20da071c6670d39 0x244c05640ed92aa 0xca42938500833b 0x7460498a7a836b))) (q (q (w 0x20d210dc3c90805 0x171c201428584aa 0x182c2858896851b 0x19d43b3894f0652) (w 0x171c22284150806 0x29c44ea87d110d6 0x135c487888f1162 0x1fd441a8849043e)) (q (w 0x181429a825504b6 0x26c3d988a30bc6 0x5fc177429d90f2 0x2c8414c8657049e) (w 0x20d4424821f042e 0x18143fa825504b6 0x26c3d9829d02ff 0x17fc435429d90f2))))) (q (q (q (q (w 0x65430589bf082a 0xca41d68b60832b 0x1454285889f112e 0x243c44781950a0e) (w 0x189413882850fea 0x1dd445e88c5129e 0x228c2f189030ee6 0x14dc29d853502fe)) (q (w 0x125424883510f66 0x21e404d829d08e6 0x6560b78c1e82ff 0x227c44b8285841a) (w 0x182c28385150a16 0x2c8c2f28775129e 0x1fb44878483111e 0x207c424809d09ae))) (q (q (w 0x181420b825d04b6 0xa7644287b310f2 0x5fc14e81a71069 0x30ba0bfc8790136) (w 0xa044cd41a7870a 0x172c2e88a84853b 0x7860f087428547 0x3cc13480d9017d)) (q (w 0x70c06b801a81b3 0xcbc199819f038e 0x17042fa84030ad6 0x3cc06c86410c86) (w 0xed405985a481af 0x3661e5844f0c32 0x1ea4153c25b107d 0x362171c047000a)))) (q (q (q (w 0x96c3d540d98bee 0x3cc262431f9082 0x2f2c18f40f3889e 0x49c09182e301e6) (w 0x24da079c44f098a 0xedc09d86191262 0x113c26282cb0982 0x35c5e542e381e6)) (q (w 0xed430c8347079a 0xc7e22784c50982 0xcbe3208269017d 0x17e41b6c2511059) (w 0x186419743e9808e 0xcbe096844f07d2 0xa46023829106d9 0xaa41b6c72f0fe9))) (q (q (w 0x19042d28bf30522 0xc7c19784270b8e 0xd1c16582e3025a 0xed407984c50c32) (w 0x252a148c44f0982 0x113c26284a5063e 0x24b412a882c8553 0x113c30c88410f56)) (q (w 0x35c26242e3808e 0xf345e584c1076a 0xd1c14882a905c6 0x35e22780470c32) (w 0x24b4148c2551055 0xb22154c7a90276 0x1ea415481311262 0x25241b687388553)))))) (q (q (q (q (q (w 0x129430c85a50552 0xedc06c80f3098a 0x35c22784c1076a 0x12943da82a885c7) (w 0x186449180f3098a 0x13041db80d905c6 0x1eaa06bc0d7089e 0x307c3fa40d984aa)) (q (w 0x35e24880d681e7 0x11c41642a98cae 0xaa404f42e39056 0x1fd218fc137024e) (w 0xc7c197c6570ffe 0xdb6002882a863f 0xdb21f4c78505dd 0x143d48ac704aa))) (q (q (w 0xffe192840286db 0x36224ec4950939 0xdb61b6882d06da 0x24ac10b8a670995) (w 0x1fd432b836d0532 0xa4210bcacb08b6 0x85e10b87a9158e 0x91e111824707d1)) (q (w 0x9be177826f0f09 0x70e0e1802f030d 0x9bc10c82df0496 0x218406087ff0c7e) (w 0x195c123831f00b2 0x55400381c88523 0x190a1b6c631000f 0x864125836d0386)))) (q (q (q (w 0xa4430d878505de 0x70c00342918cae 0x9bc10c82df0496 0x1ffc12382910b86) (w 0x16432b88610182 0xe340f34007863e 0x12e42018351071e 0xda41a840c188be)) (q (w 0x100c26081c38706 0x15840da8588848f 0x1254028835103ce 0x3044b080c1048e) (w 0x5b40b5824f0bb6 0x1c16d82e50e36 0x195c02c87ff01de 0x20b2003c605063e))) (q (q (w 0x85c0238ac701b2 0x12541ff4007800e 0x1e00387f480b3 0x30640b851910e9) (w 0x1e0038137065d 0x20aa077c5c10519 0x1fd20b6c5e70bd2 0x14b427442178a5a)) (q (w 0x10842374247861e 0x9be2ff83e707d6 0xf92146c0330f0d 0x2e7a148c31708b2) (w 0x1774201431f821e 0x4420432f8ba2 0x9f4489823e86db 0x1f8a1c7c22504e2))))) (q (q (q (q (w 0x5540c343e9812e 0xd5e093835687ff 0x116e0b7802b0319 0x12e6023800510c9) (w 0x14b418787830d91 0x22dc11044c7806e 0x20b400282e28443 0x10a41f1873285c7)) (q (w 0x1c1424743e3877a 0x179c20889de891f 0x148e1be89268997 0x240a29dc80307b9) (w 0x38c0fa45418c56 0x1c342d88b7a81c7 0x13d20fac4b116d6 0xc122a4c4f716e6))) (q (q (w 0x10b45af43058d9a 0x160623985768ad7 0x16622c3c45d07cd 0x14242b9860f0c5a) (w 0x179c29d45898a8e 0x131632e84c48a77 0x16563a888c515f9 0x84a0dac6010369)) (q (w 0x84e201833908e6 0x162a225c3b70895 0x13f628084fd03c6 0x1b6c2c5c6cf0a91) (w 0x169626b890e8b3b 0x9dc14182eb124d 0x229221ac447086a 0x1892223c337181a)))) (q (q (q (w 0x16c634d86c70506 0x3c21f5c08907d5 0x183c33a8c27086a 0x23343a888c50a8e) (w 0x10d63ab87410e9e 0x21fc45988ed1855 0x1f9415a87650bf2 0x1284128882d0d5a)) (q (w 0x25c455886310e6 0x1eac043825b0f56 0x29c4128882d04b6 0x172e2508251105a) (w 0x12822e6c08b1719 0x1746128882d02b2 0x21f416b852f15c9 0x1e343b681f30d82))) (q (q (w 0x21fc09a844512ea 0x2fb44038b9d10ea 0xad407e8bff04e2 0xdc03987e50f92) (w 0x174417f8863012e 0x96c3d584a10c0e 0x172c128882d043e 0x21dc222839a83e7)) (q (w 0x218c03989d10f92 0x2ffc138821f05fe 0x21fc5f688750056 0x20b40f98159100e) (w 0x128412d87ab04a2 0x16f450b40738b96 0x17b433282330b72 0xb5e28c860a83e7))))))) (q (q (q (q (q (q (w 0x3c21cdc0190d89 0x11541a845b98b72 0x11341a845bd88ca 0x17461cd85cb88b2) (w 0x30a303c6591251 0x153c31440c38846 0x544fa44238506 0x1da42dc8232802b)) (q (w 0x47c390871d0ce6 0x622119c5470bde 0xc441f5454f841a 0x161e042858687d7) (w 0x23641a083ab1329 0x15d419645b98626 0x340564575805a 0x1bb2006c12d0b0e))) (q (q (w 0xf342c3c5fb089a 0x18a622c8c308c37 0x18ae1a2834b08dd 0x2bea316c47b169d) (w 0xc941a8462f8826 0x284c3538b6c8c63 0xe141b383508c6f 0x2a8c4ad441f883e)) (q (w 0x233c62746418b12 0xbd413882af0c4a 0x151c32081e905ee 0xd42320c60f0bd6) (w 0x239a1d4c3b30752 0xece01683a511e2 0x6a2330c32d1839 0x185450e41e583ca)))) (q (q (q (w 0x1b4436786a116a6 0x2bc41c0859c8ccb 0x19ce04e87dc8b3b 0xd4234ec4830fb9) (w 0x7921d3c3a70762 0x9942d785ad038a 0x83417a82f7076a 0xd3c3d141c58fea)) (q (w 0x19043058831081e 0x20cc6278775129e 0xfc4171883b0bc6 0x14a0f2c0011056) (w 0x122c3ee80f50712 0x1e141348a2708e6 0xbc40f481f90416 0x189a029c39105ea))) (q (q (w 0x240c3b988c512b2 0x14c13884c908e6 0x25740f282af05e2 0x183c0e288390eba) (w 0xfc4171883b0bc6 0x257435b40538fea 0x20ec2f188331072 0x122c20783f105c6)) (q (w 0x9c45a380ca81eb 0x1a1446286250c46 0x15c4481877b0ee6 0x8345758b550a8a) (w 0x1f043ee848b01ea 0x4dc09881270f46 0x178c30787f500a6 0x14e1f882e31076))))) (q (q (q (q (w 0x32e2078c5b0f45 0xc64266830f088d 0x2c240b484fb09ee 0x183c26183910b36) (w 0x20cc2bb84730eba 0x10a42fd88391076 0x20ac0788a731062 0x254c3a888c50002)) (q (w 0x1b6c34687570e82 0x2e9441a85770912 0x1924414874f119a 0x1d7441c88330c16) (w 0x20ec30785e312ba 0x139207ac3f105c6 0x68418785fb099a 0x15142a386c71062))) (q (q (w 0x98417681e90b32 0x49c02d80f504e2 0xabc24584890fba 0x1d045d2864d0aee) (w 0x1d3c3ab8953119a 0x20a40ba80cb0c16 0x20ec2f1860f1066 0x1d7441c83f105c6)) (q (w 0x19644ae80011056 0x188a029c7f500a6 0xadc2d886c70892 0x1a8c24787030572) (w 0xd4202dc60f0686 0x6b408f40f5893a 0x7162f2854b0e2e 0x29a20f2c20b1349)))) (q (q (q (w 0x20b2134c28b02e2 0xefc5b2434f813a 0x20ca1c4c4390bda 0xec618c832914aa) (w 0x1522223c4830ce5 0x254c46684498cca 0x13262c286aa893b 0x50a1d6c3ad0ab9)) (q (w 0x22ca0a1c2010e36 0x102c41744e59572 0x17ec148835089f7 0xca420f83368523) (w 0xbc19e455d961e 0x23642d081908b63 0xc3c2d8833302ba 0x190601783408c4b))) (q (q (w 0x144c407830f0c4a 0x7dc2ae883312ba 0xb222aec507061e 0x30b43d18285850a) (w 0x2d8c58783e1083e 0x141c2ae8a131242 0x19d421489f087c3 0x221c275883b0a8a)) (q (w 0x13c42fd84d5103a 0x147628e858f09a2 0x1f722aec3b512b9 0x414312c7a30132) (w 0x14b42d8468d8226 0x2994564816d061e 0xb8c214809b128e 0x20ac1e483ea8b63)))))) (q (q (q (q (q (w 0x105c20880ef0f46 0x18dc3c3868d0b62 0xe841d183a5105e 0xe0c171841f0722) (w 0x1a8e04d82e28b63 0x4f2353c10b14c9 0xee416489a1013a 0x1a8c3d186a70c6e)) (q (w 0x5b441787c10822 0x76445784571056 0xe4417185b106a2 0x24822d8c3670852) (w 0xa162838a13050a 0x83435ec02f0321 0xa140ae81e50776 0xd9c235834b0a0e))) (q (q (w 0x1e8c16489470b62 0x14c423d88ea8777 0x20bc20884290722 0x16e21ddc82b0776) (w 0x284c19186c3806e 0xeec28383b516da 0x1bcc17a43238b62 0x2db45098793165e)) (q (w 0xc8c41383a1076a 0xeec2ae84bd0976 0xe845b783508647 0x15761d083508777) (w 0x1b161918367089a 0x2292290c5210e11 0x284c18785fb09a2 0x148425b46cd8a0e)))) (q (q (q (w 0x11543e08787021e 0xee4417840b0852 0xf8441686c50d9a 0xd9c2d885070646) (w 0xc3c28e45218722 0x1c2c462852116c6 0xee43c3810f096e 0xd9c21483910d9a)) (q (w 0x1b14417840b0b62 0x1f041e583e1105a 0x27b228ec32308aa 0x233423d895109e6) (w 0x20bc20584b70e12 0x1e1c08783e1105a 0x1474419895d0772 0x10a41c884550f82))) (q (q (w 0x1b1441785b11076 0x1b344ae44b78646 0xc8c25b83510746 0x65a191c5b106ce) (w 0x102c30587590e22 0xe8428ec82f096f 0xd9c214839106a2 0xc8c2d8883b0bc6)) (q (w 0x148620f8b0f105a 0x20b4290844d0a39 0x107c2148391161e 0x16c441d83230bc6) (w 0x148646c88308a3b 0xca423584210805 0x441686010776 0xd9c20f851d1056))))) (q (q (q (q (w 0x1e8a1ddc3230b62 0x108620b840b0a62 0x15142a385210fe9 0x20e441985e31712) (w 0x20bc25d84bd0cee 0x107c21483910842 0xeec19185b11076 0x29940808672883f)) (q (w 0x26c3d184290722 0x20ec2f1841f0646 0x7a417b446b8b62 0x209c2a682730b36) (w 0x16dc1388aad0c46 0x2c1421183dd0a76 0x114441587c11376 0xe841a88419089a))) (q (q (w 0x11ac41784bb097a 0x1d5c47988c50e82 0x20a441c860b0ea2 0x178c1b384290722) (w 0x20cc19185b11076 0x9ce04d841f0776 0xed43c3849f105d 0x26c3d182730772)) (q (w 0x20ec2f184290722 0x9ce20f83230b62 0x2f321d3c44d074d 0x28742a6859b03d6) (w 0x20e43ae8b050f0e 0x11341d387c10752 0x6dc0cb882f08ba 0x233438887410cea)))) (q (q (q (w 0x1d3c3ac8757118a 0x183c539860b0ea2 0x9cc41680011056 0xc8c1dd8833083e) (w 0x20a42d8883b0bc6 0x65e2148391106a 0x24da139c6050435 0x200429d43238136)) (q (w 0xea60cb8c2c874f 0x12bc4158a0d105d 0xb8c1ae83550606 0x2ed2181c3011076) (w 0xa143d1435d8a5e 0x77a142cb630d46 0xd421ddc6550e36 0x16bc47e8197137a))) (q (q (w 0x19540a183bb075a 0x18dc142855b0a0e 0xa141918826850b 0x274171428585c6) (w 0x126424d8350883f 0x20bc43680d68847 0x19540a1445185c6 0x209c1ea84a08287)) (q (w 0xc8c17143d58286 0xd440cb80ae88d7 0xeec1d685af11fa 0xf5423588270caa) (w 0x2be2fa855b0a52 0x299407f810b0c49 0x20bc208843b075b 0x191431e814d0cae)))))))) (q (q (q (q (q (q (q (w 0xe4441382e30c32 0x1d742ac43bb832e 0x10dc21587570e82 0x10443468a650c16) (w 0xe843198787105e 0xd441ba8387074a 0x20e426a82851052 0x5b44158391015e)) (q (w 0x187c171819703ee 0x1044198814c870f 0x174c41787870c8a 0xe1c26f83ab075e) (w 0xe442fa82850776 0x65c0fb816d1056 0x18cc3ae43a585c6 0x1d0456083bb8ae2))) (q (q (w 0x182c3a78757119a 0x5344d387dd0906 0x5b42fa82850f82 0xb8c0fb882b0822) (w 0xb8a1eac0af1072 0xf5421d8285075a 0x7dc0b6882b0822 0xaa4417442b85c6)) (q (w 0xe941b483870856 0x209c1718391032e 0x35c06680f48553 0x1562066c2e30cae) (w 0xe743468af115c2 0x104426a82851052 0xb8c05783bb1072 0x1bdc32240f58c3e)))) (q (q (q (w 0xafc50343698bea 0xda42a285670b32 0x1d5c3a08125009e 0x7b440743a58c16) (w 0x15144198599028a 0x534322859d124e 0x278c30685b50572 0x120c3e9864b0ca2)) (q (w 0x2bc457083a50fba 0x254c1f888351052 0x1e1c1dd874f119a 0x1d5c3a0837501ea) (w 0x20e430587590e22 0x5b41428411015e 0x209c066882f0bea 0xaa417181f71056))) (q (q (w 0x16640f48062874b 0x1f7402683690a8a 0xe9407b8101009e 0x3d43c38c530f46) (w 0xd4431883750776 0x1d043ac87110552 0x2bc41c860b0eae 0x20ac066882f0822)) (q (w 0xb8c0fb816d050a 0x44274404d904e 0xda62b2830b06e6 0x7fc092804b00c5) (w 0x3fc24189e28097 0x1c6c0a6804b0fba 0x104430587590e22 0x7dc0b682851056))))) (q (q (q (q (w 0x203a025c82705c6 0x15240f68833028a 0x1f4c0e785b5124e 0x1b441f884830c96) (w 0x73e41488350d42 0x255c03180bd1389 0x73c3ee8423024a 0x16641cc839303d2)) (q (w 0x15142b383bb0856 0x23344a9804b0c8a 0x182c3ab87410e9e 0x20ac20880af1072) (w 0x209c0fb816d050a 0xb8c1e684190bea 0xcc41ea404b8c32 0x1340258787073a))) (q (q (w 0x334417841106d2 0xb8c0fb882b02da 0x209c0578839050a 0xa141d6404b8552) (w 0x115c3e082e30852 0x114c415841102da 0xbe41ec404d8096 0x13f205ec41100c7)) (q (w 0x20cc300832909a2 0xb8c1f883bb0a92 0x1b441a580af050a 0x20a441a84190d42) (w 0x23cc4a980bd0b76 0x1d443a783990726 0x5b4208860b009a 0x20d420c84531056)))) (q (q (q (w 0x12c21484d5050a 0x20ca026c0af1072 0x13444a988cd0892 0x182c26f874f099a) (w 0xf442f3841108da 0xa141f888351052 0xb8c1dd84a50bea 0x2bc41c83930732)) (q (w 0xc3c3188336817b 0x6f43c340cd9212 0x2994353810f0f46 0x31423680bd0616) (w 0x5b42528429050a 0xb8c066882b0822 0xcfc01a8946817b 0xdd407a878718a6))) (q (q (w 0x1f0423483510c62 0x1d043ac8711017a 0x20ac208860b0eae 0xb8c066816d050a) (w 0x12e02582a9009a 0x12c026c007105d 0x2f610b804b904e 0x11b40fa811b0d39)) (q (w 0xd1441783d10822 0x33621480f70696 0x20ac521830f185d 0x2f414280cd024b) (w 0xd141a58387064a 0xb8c05783bb104e 0x2b842da859c819b 0x254c46687110c96)))))) (q (q (q (q (q (w 0x182c3a78759088e 0x7dc415816d0822 0x20a407b83bb019a 0x20cc14283f1106a) (w 0x2f4417804b0a3e 0x33617180af1072 0x2b042da83990891 0xd5433241bd8c96)) (q (w 0x10a42a483d9095e 0x192c0de85b50b6e 0x3d43c3804f088e 0x254c46687110e82) (w 0x1d3c3ac875711e6 0x179c208860b0ea2 0xa141f888351052 0x12c28f88330bea))) (q (q (w 0xdd441c80bd105e 0x209c1a2834b070e 0xb8c05783bb019a 0xe1c1718325024a) (w 0x1e8a027c3450696 0x167404d809d0146 0x1c4450e85b50c2a 0x1d3c3ac8953119a)) (q (w 0x20ac0b684110c16 0xb8c1f888351052 0x7640fb40a3850a 0x129c03140cd85c6) (w 0x2bc42ce85590b76 0x269c04c89ba80c7 0xd4c1af835107b6 0x12ac25485970ab2)))) (q (q (q (w 0x254c388874100c6 0x1d3c3ac875711e6 0x120c30587dd0ea2 0x28c208847708fe) (w 0x13c066882b02da 0xa141f888351052 0x12c28f883309aa 0xeec41c80bd105e)) (q (w 0x12e30f82e3015e 0x16ec201831909e9 0x26c3d1404f877a 0xb8c191804a80c7) (w 0x1f044dd84ca8097 0x2dc10380668133 0x10423483af01c2 0xa401e83348083))) (q (q (w 0x5343ee804106a2 0x1e8c08581010f82 0x3dc1e6846b104e 0x26c171868d0f0e) (w 0x258c04c403d85c6 0xef40258ac9050a 0xb8c1e4882b0822 0x19e22382e28083)) (q (w 0x1bec3ac87110962 0x12c4188285007a 0xb8c1e4882b0822 0x2b9c00b867a8133) (w 0x12d43c38391025e 0x10a41d880671372 0x1d644a987110132 0x10414f86fb0e9e))))) (q (q (q (q (w 0xa14208803d0d46 0x209c2c7804b1062 0x20ac2e385d508d6 0x209c02682e30792) (w 0x1c413403d88d6 0x2b842ce404188d6 0x278c5c086fa809b 0x27aa033c0ff0822)) (q (w 0x20ac03387c1029a 0x10a41888013002e 0x1e8c08084b10426 0x1e1c302809b0052) (w 0x254c38883b111ba 0xb8c37d874f0eb2 0xf40258831050a 0x20bc23588270906))) (q (q (w 0xc4419c40138082 0x104441583a9005a 0x20bc00984170f46 0x76461640298082) (w 0x20ac3d18029064a 0xb8c0098411082e 0x1f72009c041105e 0x4e0098029883e)) (q (w 0x21b41da88af0981 0xf60098839105e 0x105c4158c2d0f45 0x5c1f240678822) (w 0xb8c41589230792 0x19c0ec882a8133 0xb8c19280678822 0x10a404c82148147)))) (q (q (q (w 0x2664f184b11056 0xb8a057c4a1104d 0x1d40c140b78802 0x2fd425a8adb0afe) (w 0x75424182b50fa6 0x1c44162838109f2 0x1b0445e8953119a 0x1d6c3a8874f0eb2)) (q (w 0xa1441a88290c16 0x133c18c80131592 0x12c41883291066 0x2dc01e81050146) (w 0x107c3ee82e3064a 0x8640f340758f0e 0xb1427c857102ce 0x6a4305874f12a6))) (q (q (w 0x190c05d8563132e 0x18c41e6845712ae 0xa14062814d0282 0x20cc26783191592) (w 0x14402588310652 0x2dc01e80a3083e 0x209c32a82e3064a 0x146009883900ea)) (q (w 0x1d6438884830131 0x12c56482850c16 0x2dc01e81050146 0x107c3ee82e3064a) (w 0x14602887c10f0e 0x16b42978933128d 0x1441dc86550422 0xb1400988390ae2))))))) (q (q (q (q (q (q (w 0x2b24305874f12a6 0x20c4192803d0146 0x20cc14283190096 0x1d605782e30652) (w 0xd42d48ba90315 0x59c03a852f041e 0x254c16284f90ae2 0x182c3a8874f117a)) (q (w 0x2b24142803d0146 0x20cc26783250632 0x12c41882e30652 0x4c41c80510772) (w 0x1a240b38b0a807b 0x11440c9863080eb 0x83c03a80a3105e 0x2b2441882850a5e))) (q (q (w 0xca441983190096 0xb8c009883900a2 0x20e410880ae80eb 0x26603a80510026) (w 0x4c41c8655015d 0x1f4c2bf40af80ea 0xc0c0a587dd0832 0x2c7c26e84230c62)) (q (w 0x15c42d585450ac2 0x254c4668711058a 0x1d443a78759117a 0x2b2414288290c16) (w 0xca441984cf0632 0x12c418861f05c6 0x4c41c80510772 0x1d4407803d08e6)))) (q (q (q (w 0xa9405780990146 0x104417403d80ea 0x251a028c0670083 0xe44033cb610a5e) (w 0x26c3d18101096a 0xf4009883905c6 0x14430587590e22 0x12c56482850082)) (q (w 0xb8c02084470052 0xf405080668053 0xa400988390746 0x193a009c2e300c6) (w 0x125c48140298a7e 0x98446288cd0c46 0x1c8c53987510e9e 0x23a201ec60f0c16))) (q (q (w 0x240c4598571055e 0x2bb2020c709119a 0x141c0674027804e 0x1460178a568097) (w 0x12c50940678a0e 0x1e7a033c0670097 0x1af203ac439077e 0x28e106809982ba)) (q (w 0x19c0b7892112ba 0x1e8c16489470a0e 0x2be009883a80cf 0x165a05bc0890ea9) (w 0x178c05740bb923e 0x33612c8826817b 0x17843e0810b16fd 0x105c214836b08ca))))) (q (q (q (q (w 0x17844be8ac8819f 0x3861f083c90c16 0x2b3a07ac10b0079 0x50633981258906) (w 0x1c4418883e70852 0x20bc20b80e10eb2 0x162070c09b0f46 0x11341a8814d8c0a)) (q (w 0x38636f83c901c2 0x11644178447019d 0x1e8c1e480e10dbe 0x502067c3e10136) (w 0x178c30587590e22 0x118c417883b082e 0x26c3d1842908b2 0x45407a40e187c2))) (q (q (w 0x182c3ac87110962 0xaea07ac4170bc6 0x75c30b892704f6 0x1aec307864f1206) (w 0x100426141418d4a 0x60e07083ab0c52 0x22f434d830509b5 0x292c392827703d6)) (q (w 0x18a41d884cf149e 0x2f8c0b3816f1066 0x20e42b481ab0406 0xd4c1f083d1106a) (w 0x2b2c41d87c11062 0xb2409c8787128e 0xdcc2a281830f46 0x23c00b800f01c2)))) (q (q (q (w 0xf241a282911592 0x60e067809b068e 0x60c106852f0321 0x251c07080090736) (w 0x33c04d87a30592 0x62e2bf82c48307 0x3d20c1c3ab0305 0x17dc41d81bd887e)) (q (w 0x111c04787c10dda 0x20d40708183105e 0xf8404d87a30792 0x6f405740e1819e) (w 0x1e8c22383e1106a 0x23c3e041838136 0x2e2067c0cf0306 0x12541a840b988aa))) (q (q (w 0xf240a641838922 0x33c417814d86a2 0xe5c02d41cf81c2 0x165c2bb8c4f06aa) (w 0x231439d877709b6 0x254c3948787117a 0x151c52a81390e4a 0x20a441c865d0eba)) (q (w 0x133c41d882f106a 0x1964164405b9066 0x1304618831900b6 0x1e8c1e883f10986) (w 0x1064070818307c2 0x186c5648831089a 0x20bc0e78b6f0136 0x9ca02dc013019e)))))) (q (q (q (q (q (w 0x165c39d89530762 0xed441c875d0a8e 0x2dbc41d805b0722 0x3840c183e10026) (w 0x20bc0e7861b1062 0xa2c176405b819e 0x3862f18978819f 0x183c21f85ef0539)) (q (w 0x9940dd81da8273 0x2fa20ddc1870307 0x17ac2b541118222 0x75626886f8839f) (w 0x13b20edc25d0f6d 0x79e2fe8165062a 0x26420f5c51f03a9 0x7b62fe8219116e))) (q (q (w 0x25ba0fac4a10f49 0x1f9a0ffc8110136 0x20b2109c78f0206 0x1f0210ac82b0002) (w 0x20ec41587a316ae 0xf042188610842f 0x9142ba833684cb 0x124a139c4d1061e)) (q (w 0x1a7c41d427b84c2 0x240a142c8311072 0x8f2148c8b303ae 0x1964456423d852a) (w 0x17e2fe805e853b 0x9aa154c5ef0a65 0xf2c05c426b8b86 0x7b616081ec8173)))) (q (q (q (w 0x77a17cc5ed18b9 0x145437d41df8caa 0xb5e2f282d68607 0x19fa13dc53504f5) (w 0x10141c443058a6e 0xc5632a891a8617 0x10d2198c02f0b71 0x3ec01d43358a2a)) (q (w 0x3ee59181408077 0x20ea076cb1101d9 0x5063ee80470836 0x11c3dc84070835) (w 0x645f08a12866f 0x141c22d816f187e 0x142c3f44347806e 0x142c44a435f8fd6))) (q (q (w 0xd7c2ab8369913a 0xd1c1338a8b0632 0x25c1288407077e 0xdae00080470fea) (w 0x25c1b58bed0281 0x2cfa0a0c251080e 0x243c03682711432 0x24dc12d87f505fa)) (q (w 0xdce017892486d7 0xf3c00e83370f3a 0x50449b87b906d6 0xefc2f3804704b6) (w 0x1fd40008507080e 0x19d446789028283 0x2bac5aa85450ae2 0x1e6c3ce84450916))))) (q (q (q (q (w 0x77432c820d0cfa 0x11c3dc80011276 0xa4c32c8a9c83bb 0xa5445b805d03c6) (w 0x6443b78c070f0a 0x301c0ad87850312 0x428387a503ba 0x1dba02ec1410fea)) (q (w 0x1e140c48191139a 0x1fd40ad8507180e 0x11145058b5683bb 0x7f423041e38bce) (w 0x92413881e3139e 0x213c30781eb121e 0x56c0008507008e 0x5043fa800103ba))) (q (q (w 0x142c30187ce83bb 0x78e14b87cd09ae 0x5dc1b4860309ad 0x11c000827103c6) (w 0x8640a9854e83c7 0x2a3c1b4860702de 0x1e145fc43378a0e 0x5bc00e82bd0432)) (q (w 0x122c5438a2886d7 0x181c1af82af0703 0xcdc1b582670cfa 0x1fd4283804703c6) (w 0x78e02e81dd0002 0xabc1c083730fbd 0x78c427833b003a 0x141c023805d03ba)))) (q (q (q (w 0x760a080010fea 0x1e6c5758545060d 0x183c32c820d055a 0x14c12a87b90526) (w 0x7420383bf008e 0x1763fa80010a0e 0x102422282811415 0x9543dc879b0c1e)) (q (w 0x5e45db87dc83bb 0x1ba413888c3119a 0x20ec3e0821702ee 0xf4443081dd0f46) (w 0x101c1df85e7008e 0x3ca0bcc7f5003a 0x2cbc2b881791216 0x141c02e816f0c06))) (q (q (w 0x1fd2079c7f50002 0xab449d404b8096 0x5bc025825503ba 0x179c023805d01e6) (w 0x43fa8407077e 0x50400e83ef003a 0x163c00c811c803b 0x141c19d842508b6)) (q (w 0x163c189811c80bb 0x141c02e82870492 0x50400e87f50002 0x99c00a845a80bb) (w 0x1fd42838137053a 0x5414e86c2802b 0x11c3fa801d00ba 0x229a00ac0010a0e))))))))) (q (q (q (q (q (q (q (q (w 0x227200ec8250a36 0x1ec41d405d8a1e 0x174453407b8f72 0x3ce10c8bce80bb) (w 0x163208ec26d1205 0xbf403d4141890a 0xefc08e417980da 0x225428c882483bb)) (q (w 0x85e0d780e083c7 0x9b643485131029 0x98406482650d8d 0x2ec4316870b04f6) (w 0xc2c0b985790af6 0x183c4d88b710872 0xa1e02388668193 0x2102183c219049d))) (q (q (w 0xc1219bc83f002a 0x15fc0eb859306f6 0xdce3918903095e 0xe1e023800510d1) (w 0x240a0e9c37d03a5 0x6a21bcc37b06f2 0xdee2ed822313ca 0xdf6019808b0159)) (q (w 0xe74082847d1741 0x98418243898816 0x2ec40eb837f036e 0x3245b888c916a2) (w 0x32621c860f08f6 0x25321bfc8cd0aed 0x22645f04393826a 0xe6e22e89a2872f)))) (q (q (q (w 0x6221d1c3cb0b0d 0xe960ad8c070f0a 0xea6283836b06d1 0x3dc08089db05d9) (w 0x29a42cf8c1e875b 0x40417a87990fe6 0x5ac10680f70226 0xbc60442f58582)) (q (w 0x213c0bc83a8875f 0x1ec12e825b0072 0xea203dc0a10002 0x1f5c41d8297121e) (w 0x10ec12e82550072 0x1ec12d8b65109e 0x222c20283bf08f6 0x1ee00085e7002a))) (q (q (w 0xe41d682f50515 0x44c3cc821104ba 0x42c3eb8115109e 0x5e600a888b00f6) (w 0x5e432d806f0039 0x454085884f0fae 0x54445807b01ee 0x5bc028406f8002)) (q (w 0x141c547805d003a 0x30fc41d401d8002 0x4283816f04a2 0x146250806f0f72) (w 0xda41288bed1075 0x1bc3dc800100a2 0xea403682fc80a3 0x247407f883b16ca))))) (q (q (q (q (w 0x1cfc3f9405d8876 0x8340cc87d700ba 0x75453f883a80bb 0x78c289889d00f7) (w 0x144427805d104a 0x179c20283bf003a 0x1bc3dc80010a0e 0x7600a888b08f6)) (q (w 0x144c44e850700f5 0x4028c1e3104a 0x5bc0ae836880bb 0x141c0158c1f0322) (w 0x17432d820d0002 0x1bc3dc801d0cbe 0x235c438401d802a 0xf8c1f3405d803a))) (q (q (w 0x102c055805d0622 0x21c409087f308fa 0x17609b888b003a 0x1be05b85dd14a5) (w 0x1ee202ec05d1739 0x238a03dc82504ba 0x213a05bc3cb089a 0x26c43f805d0942)) (q (w 0x1762ff808b0eca 0x174438801d03dd 0x5e607f89e2822b 0x904138814915e9) (w 0x21da0eac547047e 0x144c060882d03d6 0xe2a0f1c17504a6 0x1e141ff41ef82de)))) (q (q (q (w 0x20aa17ac2bd0432 0x2784415436980b6 0xeb604280ac8717 0x203c16b87f509f5) (w 0x12c407f803c8763 0x154c0d980e08777 0xf20d9c8c5117a 0x10742588a73018e)) (q (w 0x1d64388894f085a 0xa42063c47b0816 0x26043e0429188f6 0xf3608080ff0f46) (w 0x257430543d581ee 0x1e1c1ce8bfa87b3 0x251a1edc82d0842 0x1d6438883db0416))) (q (q (w 0x10fc09443db8f46 0x5ec0f88a350f0e 0xec43a889470a8e 0x20bc415805b105a) (w 0x4a628b81750fea 0x2e4c3c3828d141d 0xec43ab87410252 0x145c415805b105a)) (q (w 0x5d43fa882f128e 0x4a62a38259104e 0xf440bdc09b0429 0x251c28b812907c3) (w 0x2b4a094c0af02ea 0xbe458e43e38d2a 0xd5434c89270d96 0xe361c688ca86ab)))))) (q (q (q (q (q (w 0x2d721f2c3130c81 0x120c5d843ef805e 0xe7a1ffc2b5020e 0x2dc21cfc47d15ae) (w 0xb4623d82d109e6 0x3ec014859301c1 0x10b423d860f12a2 0xbc0f74029887a)) (q (w 0x178c30589470a0e 0xa2200c5051076 0x2cac35287370ece 0x253c4668711096a) (w 0x20d4200874f0eb2 0x11ec30784f11052 0x141441d843d085a 0x27e073809e8053))) (q (q (w 0x209c20783f10052 0x251a014c0a104b6 0x3d425885070082 0x20ec20788350052) (w 0xa623d80a10a0a 0x178c33a827b0c4d 0x9a417940418c1e 0xfc42c783db0cb6)) (q (w 0x25442b882c3094a 0x141441d874f119a 0x74e0e983fc84d3 0x10b421e8269130e) (w 0x254414888b30082 0x1d3c46288c3119a 0x1f043ee84010ea2 0x44c08581010f0e)))) (q (q (q (w 0x96c413802901ee 0x13c4414883508f6 0x284282883b081e 0x230c46681d28053) (w 0x141441d840f0e9e 0x3ca089c4890142 0x12c0ab85fb11be 0x1fd4164816f0a9e)) (q (w 0x172c089860b0a0e 0x20ec2f1840f06ea 0x5441580a10a0a 0x3cc347837a8227) (w 0x12c0ab85fb09a2 0x180c30582c90a9e 0x12e0b785250bc6 0xd4407080b91559))) (q (q (w 0x1a2c35283530aa2 0x11cc3ee8357104e 0x2edc32681ab1062 0x6a41bd8903174a) (w 0x13bc34785710b06 0x175c2e485db0446 0x183c3018829106a 0x23140b785250226)) (q (w 0x1d3c46688c30ea2 0x20ec00a882b0096 0x2e620780a10a0a 0xb241ab85390fb9) (w 0x12c3a788cd0172 0x20ec207860302de 0x5441580a10a0a 0x12e41787f51072))))) (q (q (q (q (w 0x147c45283450ba1 0x17ec26886bf061e 0x163c40781291062 0x3ce2458abc8173) (w 0x182c19a839b0f81 0x2e44bd88311426 0x54415804b0b1e 0x20ec2f18029105e)) (q (w 0x20a441a840f0a0a 0xadc1aa40298142 0x165c21c848f0572 0x2c1c17c89030c9a) (w 0x23140d988cd0e82 0x309c3a8874f0eae 0x151c30582850c92 0x284c266860f0ae2))) (q (q (w 0x6d441d893f1062 0x4c19481450a4e 0x5b44158829106a 0x20e40b7882d00b6) (w 0x20b402d882b082a 0x297c16440298052 0xa605089470052 0x1e8c0ba8b6302f5)) (q (w 0x5ec3d1404b8052 0xa403140b98052 0x41406488fa80c7 0x1e1c47283bf0872) (w 0x32641684211052 0xcc032809700a9 0x3241dc81330422 0x13c412286fd00c6)))) (q (q (q (w 0x5b44158a390c06 0xa43d18259104e 0x20ec025851f09a2 0x2db405c40338026) (w 0xc12019c1750066 0x198c4b58951063a 0xf1c46188cd0d2e 0x29d43a782b70572)) (q (w 0x2d8c09482d70e46 0x5d441488351062 0x12e2f1847b0842 0x1c441f684290775) (w 0x182c53a8759077a 0x178c23d8421106a 0x9cc0cb89ee80cb 0xc5c032850716da))) (q (q (w 0xb8c41d882d0bf6 0x1b9a032c0890136 0x154c0a587510b76 0x2d8c02582d714ea) (w 0x25c3ee80651062 0x5d430184f10596 0x28e4416847b0842 0x26c171883b0bc6)) (q (w 0x33401487a30066 0x26bc15788b28067 0x230c466853108f6 0x1e8c2f1860b0e9e) (w 0xcc407816f0052 0x122025c0af0842 0x1a1445e88c51016 0x2ab43bd877309ca))))))) (q (q (q (q (q (q (w 0x4b411c82b50f82 0x122c3c3882701ee 0x20c41c98a99015a 0xac4bd80890fba) (w 0xb8c10a883b012e 0x12c4178063105a 0xcc4078829106a 0xffa024c0290f46)) (q (w 0x20bc1c084210716 0x183c4138347056a 0x5743ee883b03de 0x25c41682e30056) (w 0x124283845b0136 0xcc40780290f46 0x20bc08382d08053 0x85400a8407003a))) (q (q (w 0x20cc191882d05c6 0x24dc47283d10052 0x12616582c88067 0xc44418835d0761) (w 0x1dd44a783b51772 0x25c3ee80890472 0x16c171883b105a 0x12e49b80331056)) (q (w 0x1d045c583d71061 0x1dcc3bb84a1118a 0x25c3ee80890a1a 0x25743ae80490f46) (w 0xa4419804b1072 0xb8c41d860f105a 0x126019882b00b6 0x1f744d1842907fd)))) (q (q (q (w 0x1e8c08880970f82 0x20bc210825b08f6 0x20ec2f1860f0092 0x20ac02d882d05c6) (w 0xc641cf40498066 0xb421481970672 0x25c3ee8311185a 0x20ac04d882d0842)) (q (w 0x2ab43c8404b8066 0x1f74616839b0852 0x20ec2f1882d012e 0x20ac02483c905c6) (w 0x24da019c9370066 0xce019882f0096 0x10f425783590c45 0x3fc146819c8093))) (q (q (w 0x12c43d180f7020a 0x12e23e84210e0e 0x10a421c8c2d1055 0x18e1f882e31076) (w 0x2574407820d004d 0x1f0402580010a26 0x3dc08280ff0f0e 0x18c25784b10722)) (q (w 0xcc41380291066 0x27a013c47d0842 0x20aa013c02707e2 0x20ec21084c703ba) (w 0x203c49083f105c6 0x12e01488330a26 0x1e8c32384f312a1 0x23344a7860b0096))))) (q (q (q (q (w 0x9c384870d1186 0x11f4171883b0bc6 0x1084014883307e2 0x2d4447b8bb0804f) (w 0x83421c860f0906 0x2574009880f1076 0x108401488330a26 0x20b402d816d1056)) (q (w 0x12e0198827004e 0x1c4405784391659 0xf3425840638eb2 0x16c41584390842) (w 0x1962418027105a 0x108430583d50095 0x9c416805b02da 0x1c4403280ae8097))) (q (q (w 0x19a025c04b0eb2 0x5b4210860b0136 0x18c013882d00b6 0x16c415804b01ee) (w 0x9e2108027105a 0xd0c1fb85b7059d 0x4240b0866905f6 0xa44198829106a)) (q (w 0x1d3c46688c30842 0x4c41d842d087a 0x504063404b88f6 0x183c024862701f6) (w 0x20cc414883506f2 0x231401380330052 0x1d3c46688c30ea2 0x12bc009883b0bc6)))) (q (q (q (w 0x11ec21087590e22 0x9c3ee834f0096 0x163c05e83d8804f 0x12c05188388097) (w 0x144c40789210a0e 0x4c41d85e30c16 0xa441980270842 0x262009c033104e)) (q (w 0xcc413820d0a0e 0x20cc289880f1242 0x14bc02940278052 0x20bc01988270052) (w 0x4c41787f50026 0x9c42a286128097 0x1f0422286270c46 0x178c3fa820d10c2))) (q (q (w 0x1c41d860f0cb2 0xcc4138013105e 0x12c416805b1056 0x1d3c4668751118a) (w 0x1e8c20a860a80c7 0x1fd4297829d00c6 0x20ec2f1805b1056 0x9c0198827000e)) (q (w 0x12c4168013105e 0xd442e58bc2804f 0x249c10b85988097 0x123415b82b90d8e) (w 0x192404e87dd090e 0x20d4307875d189e 0x20ec2f188331052 0x20e40198827000e)))))) (q (q (q (q (q (w 0x20bc014802712ba 0x23343a888c50026 0x16e3ab87410e9e 0xa4013895d07c1) (w 0x1d3c02d837e80c7 0x18c3d184150c16 0x178c41983d1042a 0x4c41780071076)) (q (w 0x257441c8033104e 0xda402dc029004e 0x2e9432483e280c7 0x233418d860f0eba) (w 0x182c34f874f12a6 0x25742f18829106a 0x20cc2678063105a 0x209c003883b0052))) (q (q (w 0x20ac05988310066 0x20e4009882f00b6 0xcc41380cb004e 0x16c4158013105e) (w 0x209a032c063105a 0x4c417803318b6 0x12a033c05b1056 0xcd4239848b0a7a)) (q (w 0x1e8c207860b0d6e 0x14c296883100ce 0x178c4198829106a 0xcc41380071076) (w 0xa4013895d1072 0x1941e58063105a 0x20ac009882f0b96 0x4c152404b80b6)))) (q (q (q (w 0x1604261404b8096 0x1c41d80291066 0x9c41c8033104e 0x4c417804b0742) (w 0x49c61a87dc8097 0x230c03283bd0096 0x103c305874f119a 0x9c4ae8063105a)) (q (w 0x1c41d85e30052 0xcc4138013105e 0x14c19a8b4a8097 0x182c025845d0f82) (w 0x20d403387a3081e 0x1c41d85e31052 0xcc4138013105e 0xa4013895d1072))) (q (q (w 0x18c416805b1056 0x4e009882f0fea 0x165c2cd81b101c5 0x1f5403c87b6804f) (w 0x1f9435681788053 0x3fc4ff87aa8067 0x104438884b10216 0x12e43987c90876)) (q (w 0x265a029c1211551 0xa643ca805b9586 0x17e402d40638bf2 0x2e54571405b8532) (w 0x48435680f7055e 0xbbc031887305ee 0x104432a829900b6 0x218a02dc06310e6))))) (q (q (q (q (w 0x21d202dc05b0cde 0x10a402d85e503be 0x16e14c8655100a 0xabc20886ad0e61) (w 0xb2c4a5843f01ee 0x4ac3e4805b022a 0x24641738a7110c6 0x22ac5a840639252)) (q (w 0x252c3f28a71087e 0xb2c07b8121026e 0x178c14b87c904e2 0x19602d811500c6) (w 0x22dc03281e112d1 0x142c43b406380c6 0x9c41448a731176 0x66c358825e80cb))) (q (q (w 0x2ec40db827703ae 0x3fc4d88b711336 0x10e430785e310f2 0x25da033c6ad0fca) (w 0x26dc03387c90256 0x25b4297896500ca 0x2841658225006e 0x10e4455820d02ea)) (q (w 0x16c08a8a7110c6 0x18e031865910e6 0x56c295802b0321 0xae106806310ea) (w 0x18e45581e314e5 0x4a032c8b70025 0x24c11040678532 0x45403d409f8bfe)))) (q (q (q (w 0x1f1c21c8b1880f7 0x2ce21d8870815f 0xa1a057c0af087e 0x1e4c47740b9800a) (w 0xc4419e40bd82de 0x32e36e8a1c8193 0x1ba066c459122d 0xbfa037c5ff0156)) (q (w 0x7443840ab843e 0x10e447a40e390fe 0x42621c83dc820f 0x169a047c08f11a9) (w 0xc2a089c5af1366 0x10e45b4412788f6 0x18b42d98aba8253 0x38c1388297015e))) (q (q (w 0x21ba057c47b07e2 0x2e5a0a0c005008e 0xdac55541458822 0xb5c30588230a0e) (w 0x10fc258870d129e 0x102c0a0847d114e 0x224c2f2809b10fa 0x4ac3ea801301ee)) (q (w 0x208a0a5c01317da 0x27341d2416183b6 0x5b60b0890f0a5a 0xa5c45b82e51359) (w 0x22c40f2813c82f3 0x39c0bc817b82b2 0x11e438f8b0c82f3 0x51402b8a650902)))))))) (q (q (q (q (q (w 0x1f5409e88a7087e 0x564458886f1642 0x1edc20b80e714e2 0x226c26785070bca) (w 0x5b444981790a4e 0x222407b80130296 0xb940b5818680af 0xbc0ac8057116e)) (q (w 0x22240a581610026 0x720a5ca7f00af 0x21f40a0847d0616 0x3dc444807d0136) (w 0x99a0bcc12b0faa 0x229c18f850703de 0x131c205814108fa 0x26c01b888910fa))) (q (q (w 0x1e5c3ea817910de 0x1eda0bcc1330256 0x15c0a5817904aa 0x1f540cc8a7e80af) (w 0x2224205865b174e 0x26c43e8141114e 0x99a0a5c2550f6e 0x5e62838a8106d6)) (q (w 0x50423e8543114d 0x2d6c43e4197882e 0x2d0c3ea87b7032e 0x1b8c0118106832f) (w 0x2943fc862f0902 0x1f5401488a713c6 0x135c0ac88b11642 0x21f412e86051046)))) (q (q (q (w 0x65c437800115be 0x1d6434088f30e22 0x5e4305875b0ea2 0x4040b688930bca) (w 0x217c44f87b7082e 0x15c0a58013173a 0x50445340239112 0x21bc0bc800080af)) (q (w 0x87c017832103f6 0x4a083c161014b 0x1edc083814184aa 0x1fc404b809d10fa) (w 0x2b441ef40238046 0x2fbc4378221082a 0x3bc1de8301002e 0x16419c832f0436))) (q (q (w 0xc345e883a1092a 0x1c45385e31462 0x3be302802f0142 0x7ba083c52d0661) (w 0x316c437414b8a4e 0x58604d887d002a 0x2c141e083190315 0x254c2228a2501de)) (q (w 0x23cc46281b30fb2 0x1d443a787d50052 0x133c26b860b1162 0x224c1338605082a) (w 0x7ec43e886f1136 0xbc0528a710296 0x1edc3fa82550026 0x1c45385e302c2))))) (q (q (q (w 0x15ba011c85f0046 0x155404c83ef075e 0x19643fa820d0a5e 0x15ba014c007076a) (w 0xa043cd409986de 0x1ee420a8870814b 0x1ea400a87aa81df 0x103c20a886282c3)) (q (w 0x62e014802282db 0x65e3e480150f8d 0x6662d2824d0749 0x67643b801510d1) (w 0x9920a0c4d70281 0x12c4024837301d2 0x183c24187230c2e 0x1d64388874f119a))) (q (q (w 0x1d444628675036e 0x10e420885e70c16 0x6ae154892681d3 0x3420d8cb430025) (w 0xaec01c80e7041a 0x66c28386b904ba 0x151415781d701ea 0x14dc138828304ee)) (w 0x266c4648bb10ae2 0x105c05082cb16d6 0x42c062860f0bc6 0x1a3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,16980287575),(3,16980385985),(6,1013427024684064916),(9,1474612),(10,15100207189),(14,138546787311701),(16,9445872508950931792053),(17,16107708528),(19,500914421684389411279827512961182669799440),(20,16175079617),(21,72845676707539200691609686),(25,106393368044172988272779293),(28,1376296),(29,386578382959305066761281567924922548912145),(30,20771540456128057976104027241107062812),(32,940872212183241140661859500060),(35,16979255381),(36,7708187196958725059795520710180941),(37,129665559258870089339551829),(38,267919558412368306732069086378760981962332103428816928),(39,886439425257561279649062641747),(40,138549740404841),(41,869294244556382353),(43,131949717749847),(44,1108009217821393103),(45,76473450385145258581368918),(46,1135024216233681020),(47,1062975421309165749),(49,554661822953182233605232361513),(50,106115557081140),(51,139101174472756),(52,16175022289),(53,123156577845344),(55,117110136316041),(56,14020088513050473963612),(57,14362001473),(58,4612122915425703157785),(59,954848886466486293),(61,138550613180540),(63,626455393059973521956687487112),(71,134154714497181),(76,1135037413527888044),(79,959372835650125993),(81,1085495068914622633),(82,5756068766864311230488),(85,117110136406169),(87,5111692165034522428941849217130528),(88,54709354136819870789763160),(89,9298113844446847803421),(91,1013430326977274009),(92,139103522553943),(93,13245271212161739063376),(94,1080990919531315369),(96,1026938374059794518),(97,121508518412443),(99,62642404889798746455182579100908257332),(100,127557644632200),(101,115465624150917801633890374),(102,123709353992340),(103,7121298993149788815517),(104,40047537110654446320513634393655582745),(107,1153060607929049303),(108,117657945423925),(111,74357793388417197140197542),(112,208915598770236),(113,138552828133500),(116,37782769222620390825107487),(117,36876406948852789460844624),(118,520010609654045720836650860347833543065631),(119,1135023664531472473),(120,14020088513050473963580),(121,1540285504292577311),(122,309517050192924524576573390873),(124,16577634485),(125,7748189982017836973216184903639070),(131,1135039062862471337),(132,841837009926003066741801500692),(136,309521886338924840862033125405),(137,633898146602654646519524098222),(138,138550613057660),(139,831929559901757939104627564577),(140,725165861937610782),(142,7748727257364615445190966279594066),(143,107598678099293235598630948),(146,12986944727638819987481),(147,4612122915425703165972),(148,4612122915975593631776),(156,37782510954694208404062237),(160,1107991623890182169),(161,1139543212245393585),(162,35062686128492424259174429),(163,77380144848956866029813934),(165,127006546403464),(166,1013429777355940044),(168,1315079681447624741),(175,1843241),(176,1013427578130858008),(180,1324083581899038726),(182,117661971980313),(185,106390084249006641502658592),(187,4612077878328240087065),(188,1080989267847979113),(189,4706073683522394976140941669417112),(190,3449191),(191,876630),(192,2535576054278599099717986134999084),(193,12819341489),(194,13245325257006199382081),(197,15101075568),(201,9335137996365679403184),(202,127558852411561),(203,1013427578130890780),(204,1044961020584829097),(206,1035951623716372582),(208,13208337187768711503919),(210,7221379649562506723196548432937037),(211,1004416529646256277),(212,12483674284),(213,517249969098023311461261407400700556984364),(216,117110941655092),(217,126035128903318257009442861),(221,7047507509406495703176),(222,309517050192924524573888847897),(224,623995531359238162279860240532),(225,130306759336135),(226,13578406981846893895725),(229,1031445275242471588),(230,13577312602188096593959),(231,14020088505353087230043),(232,125908377051314),(234,40545125428329583929042467048068522076),(236,139103053717710),(243,1062975421309100213),(245,15504023733),(246,125907034955957),(247,1044962120096358536),(249,309512818362206001125912772628),(250,105564391800856),(251,125908847091925),(255,118210386264128),(259,106115355779217),(265,8264852992934283845665),(268,12953575596),(270,132502963740841),(280,881448370804924729788666912789),(281,309519165776233357734404456468),(282,34156139369264188121022502),(283,12544348967910376710164),(284,1720443782971269151),(285,103366241058964),(286,9002880402216092803241),(291,1062975420436390052),(292,1080990367291875392),(309,16845856949),(310,1035944473802907732),(311,623989487504961895271482228884),(317,32945590051500394952376348),(325,106115557081245),(329,1080990364607520792),(334,1085491218207809689),(336,103915996954781),(337,9113547359708362563741),(339,116561118134297),(341,15238051027663786278999),(342,132506252222621),(351,106115691282591),(354,13208364209916567396422),(355,12819202207),(359,1720442134777831503),(360,2535561198998127652642737797734432),(363,206714964738089),(364,210014103412795),(366,954849988797194324),(373,115465993126336620609208367),(378,869299742785716360),(380,1711436585126027349),(381,32040334654438657617354770),(382,125906229469332),(385,206715770151000),(387,1107991623152009382),(394,76473450466218299016839337),(400,117110136520873),(410,113945870693662265891635229),(411,1013427578131185728),(413,1035953271506542656),(420,114852565098911131977089069),(422,1080990919531282601),(424,14631420108),(431,1035953269224841246),(432,123155570753566),(433,92365487071272),(434,1616859344019447902),(437,1044962120096456873),(438,963875880353570880),(440,130302598054029),(441,285878490665693551520223022600350239805715825937563692),(443,13208337187768711651407),(446,959366237170901137),(448,562997787881881631),(451,139103656788055),(452,35063018201412597824348177),(454,5192920853160968408155732638793927),(455,604169449632333145829630550077),(458,1720435537103675423),(459,633898146455049156636083224712),(461,15101239453),(465,125909182669013),(467,37782769200104043230756884),(468,76170739220313494789259369),(470,959354692097482888),(471,127555161399465),(473,932352885542559889),(481,14765695157),(487,1035953268822188056),(498,127558718455977),(499,120960574849172),(500,116558500888606),(501,134154714497177),(503,127557309145257),(509,77380587377115861690359832),(530,1080989267780247616),(535,8264843990133075779605),(545,1139510221727825944),(548,34897343578491753037054479002074088904417111277634),(549,1013418780964233361),(570,1540284404982284375),(590,4605257709405457077895853225329640073136275522),(593,1376281),(603,4280113052794351181904),(604,139103254085719),(607,127004935766180),(610,76171182086308995305832608),(612,5192920853160968421677524556570796),(617,1026913084621266974),(619,1107991623890280617),(620,1085495069049102551),(624,107599010140684363212816420),(625,1031441426616230041),(627,9445872502353861918877),(628,1062977070777794724),(631,1071984270166614182),(641,130857387614377),(657,2150170653798176453410861072367660),(672,4612208496464282501208),(673,106390084249006641569308697),(676,886463599641382996314285588558),(686,123709689569484),(694,1135039063399170220),(699,1720443784716410974),(703,33551491928950896100589612),(708,4612194981816908087344),(709,983032594112199574789814927438),(714,1697925786579542076),(734,121510330744989),(735,15237519568823500128294),(742,959370086871089305),(751,1035951070872674400),(779,210013029638203),(782,14295498905),(784,9335097462319832473769),(789,1135030266232430748),(790,309520072249196622820569219104),(792,119861197504711),(794,9445872506201683009693),(796,1035920283473354776),(804,933444573054567718107344601165),(816,69521389052605340881289352),(819,1751958533056086060),(821,114852565098911131977130029),(822,1878069771875614780),(823,1139527816666587289),(824,125906229543069),(826,208915598770268),(828,990898033041580185),(833,3547421),(837,1819512527936544812),(840,3350823),(841,1085463728806461576),(852,1612345298226036774),(853,633901471333153050184327233708),(854,117658348167263),(855,1135032458006954051),(857,77378373745324965554774164),(858,1612349146651205670),(859,35063018201415896829460567),(868,1044961571750051976),(871,3252551),(873,3318087),(874,3318097),(875,126035018123768025208995866),(876,15385134060406556999730),(877,14610298737421724516418),(879,14765695124),(881,277330608654923736974124138512),(882,132506654990502),(886,134155184283858),(888,127005539819679),(889,131957436039345),(892,127558718603445),(895,132506520920200),(896,1044962122311188646),(904,3514721),(906,124830151204883443418333271),(907,1657386792527913008),(908,16980025501),(909,139101174472878),(913,563007134334910526),(916,3481959),(920,37782510954696409776373792),(928,3481969),(931,15237560107816880586802),(932,8855301951524280041616),(933,1085491218543353992),(934,15302557813),(943,7121298999746992775313),(945,111225344864161882049978405),(951,12617949321),(952,37782141889192951520952351),(968,37783211921961261162004511),(969,1080990919531421865),(976,1026913084218613784),(1001,210013029621791),(1004,15385147562958430838861),(1018,1843368),(1019,1711436584387518493),(1020,126035128849273411341033549),(1021,37783433336941040001228877),(1022,959366238379032733),(1023,1153060605781156000),(1030,35062427860559644097486873),(1033,125906229428372),(1070,1044958822367002760),(1072,1153045212618367133),(1096,14020088513050473570349),(1104,1153027619291390109),(1106,623995533130310267332200071364),(1108,1008923977160794176),(1109,123159665344601),(1111,139103322218702),(1112,103366241099933),(1113,210015110283326),(1114,1540282755513507925),(1115,106115557138606),(1116,210013029818430),(1118,3416421),(1119,4612122919272450531357),(1120,8449478080004806123673),(1121,3383639),(1122,3416445),(1123,14056855885013754445856),(1124,2535603292888878138225496202870816),(1126,3383679),(1127,3137917),(1128,1044962118485704840),(1129,16577429685),(1131,14295908533),(1133,2535603292889062664220725840937040),(1134,12987016787981636984849),(1136,1080990368634101844),(1143,127006345150630),(1145,3416405),(1148,9003074083391570215081),(1151,8338793068526037368872),(1152,8338612924540942352408),(1153,210015110414430),(1154,309520072839514951177411928084),(1155,936857584882884744),(1156,139102651064525),(1158,1035953273654026336),(1159,125906699329705),(1160,3121511),(1171,262470492037476332793191841836),(1172,9445818439365111021737),(1175,1085491218207908000),(1178,134153036538004),(1181,1080989265095893016),(1184,139102919499972),(1185,3514709),(1186,9297843613625530097688),(1189,7895931627206777421888),(1191,3449209),(1192,1720443784515035223),(1193,3383655),(1197,4612194981816908103728),(1199,1153054008711544992),(1207,105563317338153),(1208,106389641527148872540086289),(1215,1153054010859307228),(1216,10738704537),(1218,139100905971886),(1221,17614319690372888063741565640496234533),(1223,11275534389),(1227,132504104681649),(1229,2535603292888472296343975930331168),(1230,1098977826827509908),(1231,139100369002644),(1233,14765695133),(1236,9002970482455782670484),(1237,114852565098911130903347229),(1240,37782916796577929780437024),(1242,114852565098911132782436397),(1245,810733705034899477),(1249,869294245563105428),(1253,73752740007131645353918492),(1256,127004935749768),(1258,134153036538034),(1260,864776896871931929),(1262,869298093987987615),(1264,14295441501),(1268,117108727029896),(1271,125908847075476),(1273,1040437078246555688),(1274,92919471218836),(1278,123155503644713),(1279,117658012532766),(1281,7084252354570109820981),(1282,1098996520874180756),(1288,106393331128166843253719072),(1290,123158188589152),(1293,37782178872765186920652820),(1294,1720442135448969310),(1297,34156213156235533949059120),(1300,1720443782971244575),(1301,16443228326),(1302,1044934630695026837),(1303,13171538285660035973180),(1304,1108009218089869510),(1305,129660873218382780596396061),(1307,124806717800596),(1309,309521886228302928163606331430),(1310,4949435369223580475486633464627260),(1311,134155184300245),(1313,125908511531156),(1315,105563384447006),(1317,4612194981816907989030),(1318,105563384627264),(1320,1098977826827305097),(1322,1612350795918647366),(1326,1080989269927731296),(1329,3449189),(1330,35062686128491324949266464),(1334,1026943871617933408),(1336,14295670953),(1337,563007134200692796),(1339,1098999269653364917),(1340,226507180802136),(1342,4612154439521905385497),(1343,1376309),(1346,75564874335441879278280861),(1356,1013416029299310728),(1359,209464750571608),(1362,1080989269122424916),(1363,139102986625237),(1364,99516540985489),(1367,127006345150639),(1368,135255970693295),(1370,16913301621),(1371,9482639885309171630216),(1373,29319919527920164951179296),(1378,139101174407346),(1381,139103322169557),(1389,210013231210558),(1390,123314603042287727034376258),(1393,2352999702804366491168060356165652),(1399,13577871053491706593360),(1403,118210385412126),(1406,1711436585461653564),(1408,76171182081789450612244640),(1410,14020088509750529450013),(1411,1711436585461653596),(1420,869298644079050780),(1421,139101174407316),(1424,139101174407332),(1427,134702322122836),(1428,1080956279747059736),(1430,12986944727638819995679),(1432,981897982156210240),(1433,851249056029835352),(1434,210014103388219),(1439,815235105437220888),(1441,117110941851805),(1444,132506722246854),(1446,1134993975838253151),(1448,309520072249196622818757050399),(1449,14610298741271156064322),(1452,9445602263833278390417),(1453,14430150837),(1456,15570960582),(1459,227057339318334),(1461,36876296218843253006073888),(1463,127008694296791),(1464,37782990583554224618643488),(1467,1044934631164813448),(1468,711647912471830561),(1470,1589839395522650200),(1474,139100368904345),(1480,126458804224199),(1486,12148015257),(1491,4612122915973311488029),(1496,36875816589985437895344160),(1501,106115020169373),(1508,1031445275242569881),(1510,262472003526792244406432153644),(1513,12986944728738600509472),(1516,1004416529646256264),(1520,1085495068646211720),(1521,96768366002325),(1522,1098977826827509913),(1523,9445872506202622533789),(1526,15369412761),(1527,1107991623152033961),(1531,106389641527148872540069905),(1536,1720497661390233703),(1537,14093875484396838723671),(1541,761191909103435792),(1544,32038674249289998237229062),(1554,1062977070777794733),(1555,13909394532861196697679),(1558,14765695129),(1560,120960574947526),(1561,990909030104334517),(1575,1720443784716410942),(1579,9076834016645147377832),(1580,1013427027099984008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc5a989530b15 0x1fec14182770e9e 0x142c5328a730c16 0x214c43b8875099e) (w 0x11dc23d860f0bc6 0x5ec17640e788fe 0x15fc5b3417b813a 0xa0c13b874f055e)) (q (w 0x182c267817b0ff6 0x1fac3f48a6514e6 0x2740a0835f0fc2 0xdac0cc80e70c0a) (w 0x105c050820d0a5e 0x120c085860f0bc6 0x39e23d817f08ee 0x39c0a0c25d06c5))) (q (q (w 0x4c0c5802301a2 0x277414b87c881a3 0x2eec3dd40e7813a 0x39c08d87c882f7) (w 0x504106817b013a 0x39e011848308f6 0x50614b811b13b9 0x1f443e6850b01e9)) (q (w 0x75c13d417b8f9e 0x2d445b588c91762 0xf20cdc60f0202 0x5ec0a0835f0fda) (w 0x834297836b0332 0x105c2f1819b0026 0x7ac3f541b58596 0x1fb407a84d30a26)))) (q (q (q (w 0x315a0dbc0130fb6 0x50410089970546 0xf20e9c2c3052e 0x1f3c3df85130fa2) (w 0x4c16581eb03a6 0x74c0bd41db8bc6 0x66c0db81db0026 0x5ee20b82cb0bc6)) (q (w 0x5044cb826b1509 0x3d20a0c2c3043e 0x1f443df87cd0a32 0x5ec37888b70282) (w 0x66c0da81b703b6 0x8c16580d101ce 0x178c20b8013043e 0xadc15c892681a3))) (q (q (w 0x974458881481cf 0x29da07acb43052e 0xf0a0a0c5ff0792 0x10fc07a87c70852) (w 0x34600980d10872 0x3d60718a7100f5 0x141c02881990751 0x27c0a2887080a3)) (q (w 0x14bc0cc8bef156a 0x14407a8605043e 0x27e2f3814480a3 0x146085805100f5) (w 0x2c6412e88b11049 0x2745a680510fae 0x4c01180d101ea 0x1ee08a87b880a3))))) (q (q (q (q (w 0x141c3d0836b079d 0x42e04e879c81a3 0x4241817b8f56 0x1ecc2f182cb007a) (w 0x2d0c3d484390822 0x18e201ec0130f36 0xf406881eb121e 0xf6009879b052e)) (q (w 0x66e241847b02f5 0x1c4433a804906e5 0x1d6406388c5119a 0xa0c13b87510e9e) (w 0x178c2058a730c16 0x1ea2063c43f0c1e 0x1e7407f814516b6 0x51606387ab013a))) (q (q (w 0x14a40f581990c72 0x1ecc2f180030596 0x6d6009819b007a 0x66c0da80d10289) (w 0x4c16587b3007a 0x2dda01ec5e30006 0x346106852f006e 0x219c40a894f05ad)) (q (w 0x2aec25883bf0e1a 0x10e421f87c6828b 0x30407488628337 0x66c4cd81450fca) (w 0x173449a88ab0bfa 0x1ab430785e3043e 0x6d603485aa828b 0x30b446b80990796)))) (q (q (q (w 0x1f245f6843f00c6 0x278405741b7902e 0x9c42f1840b0c5a 0x93455881b6815f) (w 0x3e412788b7043e 0x1f2416d843f00c6 0xba405782e5102e 0x29c0a28271052a)) (q (w 0x26c10f80f70256 0xf40688b9d012e 0x8c028800300f6 0x6d201ec0130316) (w 0x22dc1e580991562 0x2e745f282e905ca 0x173461680f911ae 0x29b400088650bfe))) (q (q (w 0x26c068887317da 0x97440c4051843e 0x243204cc4d700c7 0x42838a6d06d6) (w 0x2be2fe85ff10ca 0x2bc10f809913a9 0x177c1d340998f5a 0x1f2c2178aaf088a)) (q (w 0x9c414b84d7116e 0x2be3d68415043e 0x1ac106852f16ed 0x2d6c43280af0ede) (w 0x1ae10c809910e6 0x18c104852f075d 0x28f2031c7ad00d6 0xc8418880930bbe)))))) (q (q (q (q (q (w 0xa5c3e5817710ca 0x21cc20788d304e2 0x17042e786050c06 0x1eb4009821f00c6) (w 0x8c01e888b00a2 0x87c56280130316 0x10443d4403d8026 0x29fc01e4051882e)) (q (w 0x1c045f3813c80c7 0x7bc0b780370666 0x1ffc18a81470772 0x265c2b180630a5e) (w 0x8c32a818b0432 0x1c6c16082c3057a 0xe1c43b406b8582 0x2be25c88728133))) (q (q (w 0x195401e892914fd 0x21d2035c06b0046 0x87403140b98172 0x8c035871b0402) (w 0x34621e818080c7 0x241207cc2c1155d 0x30c06e413d8bda 0x5161da83968187)) (q (w 0x4220a3c08d0f8d 0x742f683bf080a 0x22440d54109808e 0xeac1d08b3082ef) (w 0x6ae1d5855c8303 0x6d641f80471081 0x2bf20dbc20b16b1 0x76e2bb81d3919e)))) (q (q (q (w 0x166436981ad0d15 0x1d042a48c4f023e 0x1da41bb88cd14c6 0x2c1c46d87610ece) (w 0x151c2b98185099e 0x21f20c2c60f0a12 0x6ac1a041ad8136 0x3c20eec30f0746)) (q (w 0x233408e41df845a 0x26c3d2411d9186 0x1d841cc849c83c3 0x151c284807111b6) (w 0x78e30784cf0ae6 0x11220f2c48315ed 0x78c21e84a70176 0x14242678577059e))) (q (q (w 0x2ee2b985470c1e 0x30920f1c3110d91 0xa5c00941bf837e 0x2ec4678b0683f7) (w 0x275400940bb8bd6 0x10e40748a728403 0x1d8c26e42098822 0x24400942118a96)) (q (w 0x7560ea80128123 0x1fda041c0830025 0x33210ac577119e 0x54c00940cd8112) (w 0x85e120801282a7 0x4a10dc23f0025 0x22c009421d852a 0x88612180128117))))) (q (q (q (q (w 0x4a11dc23b0025 0x234009423f9162 0x21e0438012811b 0x4a049c0930025) (w 0x17fc00942418bf2 0x9162fe80128487 0x4a0acc1590025 0xa3c009421f843e)) (q (w 0x56e0ad8012849b 0x4a0b2c1650025 0xa84009425f8e32 0x99e3b7801284cb) (w 0x4a134c99d0025 0x261400941c18382 0x9ce51b801284d7 0x4a13bc99f0025))) (q (q (w 0x2c9c009428594a2 0xa2658d8012850f 0x4a146cb210025 0x235c009428f926a) (w 0xa563fe80128523 0x4a14bcb9d0025 0x1acc00942999792 0xa8e33880128543)) (q (w 0x4a152c66f0025 0x2d6c00942a9945a 0xaee17e8012856b 0x4a164c8130025) (w 0x2aa400942db94e2 0x256112809485c7 0x4a172cbed0025 0x19e400942e7970a)))) (q (q (q (w 0x2c6058801285d3 0x26ea179c8c10025 0x2cfc0094225844a 0x1fe03f801285ef) (w 0x4a17ec9c30025 0x24bc00942ff921e 0xc164e580128603 0x4a185c6f90025)) (q (w 0x110c009430d8b9a 0x8f611e8012862b 0x4a02fc05f0025 0xe3c00940218042) (w 0x9be1378012862f 0x4a18dcc330025 0x79c00941ed83da 0xc761b5801283cf))) (q (q (w 0x4a0e8c1d10025 0x2dc00941eb83d6 0xc7e1be8012816f 0x4a08ac1150025) (w 0x2ac009405d80ba 0x6660cc80128157 0x4a03dc07b0025 0xac009405b80b6)) (q (w 0x14e02980128057 0x4a07ac0f50025 0x5e400941418282 0x1be037801282f3) (w 0x1fd2009c1470025 0x4dc043814793ea 0xc8643184150f56 0x123415c803b0f19))))))) (q (q (q (q (q (q (w 0x5c50e8c4f0896 0x52c3f28877065a 0x1fd401b89f5012e 0x1db43b08683119a) (w 0x1114140807d0c4e 0x4dc2f3885310f2 0x4dc4c0414b8c1e 0x4dc1da89068647)) (q (w 0x105419187aa865f 0xc9c5c8432390c6 0xe8423883390986 0x38c0a583450696) (w 0x65c0548017000e 0x21f419081470646 0x218c20a87ab026e 0x6944c540a98052))) (q (q (w 0x23cc2f3851501da 0x16d445c8751117a 0x19442bd85790c9e 0x182a0a3c74f119a) (w 0x142c0c5814b866a 0x141c59941a58bce 0xc72190c19905fe 0x69418ec8770a4e)) (q (w 0x1fd406c832110ea 0x4dc0988197088a 0x2a4431885310f2 0x2c1a0d2c00701c6) (w 0xc8443a8179153e 0x15cc2a4432190fa 0x1b6c367831d099e 0x182c3a78c2712a6)))) (q (q (q (w 0xbfc43a81790a8e 0x10c4220819703f6 0x21f43078321088a 0x179c42988790602) (w 0x1c07180a910c6 0x5da18ec7f5034a 0x151c61382f905d6 0x23343a888c50c1e)) (q (w 0x5de3ab87410e9e 0x9c4222807d074d 0x1964156895f032e 0x1d443ec817710fa) (w 0x179c42988790c16 0x1c07180a910c6 0x14540c540a9834a 0xa743fa40a98152))) (q (q (w 0x41e08387f4834b 0x39e246848701cd 0x21d4003858f020d 0x21f2054c31d0152) (w 0xc7406c80a9034a 0x36622283a68153 0xb2c4a5861d0151 0x5bc06f41a590e6)) (q (w 0xfd4162429d8a4e 0x1fda156c1db0ae6 0x27ba18ec43f118e 0x1e920eec1dd0012) (w 0xc2418d80cd04aa 0x9543dc43218792 0x30b412a879a8647 0x6aa0a0c1410736))))) (q (q (q (q (w 0xad2193cc311462 0xc8e0038c2d0646 0x1ebc52a891115f9 0xa0412982551202) (w 0x1bb415a83190b8a 0x7dc0c58327185a 0x5041f883c90c0a 0x94418d41418646)) (q (w 0x50419083c90612 0x1842d1865c8613 0x130426183410276 0xedc09d84c480c3) (w 0x68c02a8061076a 0x109c004800f017e 0xd442e183e70922 0x30b437683111596))) (q (q (w 0x181402c809d0736 0x3e18481410792 0x53202ac0231099 0x3e0078459089a) (w 0x166227845f0c61 0x8741b881e70089 0x6c139812b0266 0xa5c01683130476)) (q (w 0x96441f404582ca 0x76023801c80c3 0x2cc4293818107dd 0x11e3fa84950922) (w 0x17640ff817511fd 0x13c41f883290806 0x26aa023c0470c02 0x21f205fc5ed0502)))) (q (q (q (w 0x3fc596402b8056 0xa6c06180e48277 0x2a445540c3833e 0x10e4054887281cb) (w 0x22c022414187a2 0x69442040459082 0x5d60e98c4e829b 0x15cc1ce81f11445)) (q (w 0x18ec2b641818a22 0x1160398044833f 0x6a0d1c2430479 0x71e0b184ed038e) (w 0x8820e9c4e314fd 0x74c0b2805f033e 0xd1404489ef038e 0x14a42ec85dd0bf6))) (q (q (w 0xcb4187802d0682 0xc3c1a083390a3e 0x11ba02fc02d0792 0x70c19e408986ce) (w 0xc3c2fd852d11f2 0x17c01683cb0bb2 0x28520e1ca7f033f 0x2242f182f3096e)) (q (w 0x10a41c8800500ba 0xe0c19e8507008a 0x70c14c836706a2 0xb402f81ab033e) (w 0xc3c2ee83cb0792 0x1161288840805b 0xb62fd802d07d5 0x9444c780a30f49)))))) (q (q (q (q (q (w 0x17612a8529005a 0x17418585d90521 0x128c0fa405d8a52 0x2262f1862280bf) (w 0x300a051c271051d 0x11ec063419f919a 0x70e24187d2818f 0x13a0e3c01f1821)) (q (w 0x13e2b985b71802 0x1d644a987110099 0x1ea2026c5730e9e 0x295203bc077044a) (w 0x19b439241d386ca 0x14bc5f087ac83cf 0x6220f8c3a70822 0x23441e741f58a5e))) (q (q (w 0x9f422281f10a0e 0x90403680170f72 0x99c3d4823b0f36 0xb6c0ac823f0402) (w 0x94410f805f05fe 0x11140f341f18f4a 0xc64267879b09f2 0x1d2c0b387b104ca)) (q (w 0x1eb40c688d10d26 0x1824208852f005e 0x5642f281f104e2 0x79e3d2825100be) (w 0x9940b581fd03e9 0x56459984450f36 0x5bc25f41f584a2 0x79c0fa41ff879e)))) (q (q (q (w 0x79e3d2805f03e2 0x9dc0b581fd17c5 0x7fc0f387b904d6 0x1e94128805f02b2) (w 0x1ea20f3c7af03e2 0x94402f81e705b6 0x16841f241e78f4a 0x5c00484e90322)) (q (w 0x79c15d815b0a56 0x79e3d2825100be 0x13342a281e90469 0x13ac274819102ce) (w 0x1edc00b80090552 0x2f43d8815b048a 0x17c05e8293043e 0x1e940f38251043e))) (q (q (w 0x93a05ec05f0a5a 0x24135816b00fe 0x181410f82410402 0x27440c287b080ff) (w 0x42f387b3030b 0x240c241f1888a 0x1fc3dc844502b2 0x1ebc49d800100e6)) (q (w 0x17c3d982f7017a 0x79c3db87a504a2 0x24ea03fc7a90bce 0x93a05ec29303d6) (w 0x7c43cd41858376 0xbc0c2816b04ca 0x56413b823b0f72 0xaec3d78605043e))))) (q (q (q (q (w 0x1ea4000807300fe 0x79c05e87b700be 0x94416d87a504a2 0x8e202fc05f0f4a) (w 0x2f3203fcafd119e 0x15dc32482d90566 0x1d3c4668573189e 0x183c3a888c5136a)) (q (w 0x1452187aa817b 0xb7c0b181c8830b 0x159c16180430186 0x10e160871b0432) (w 0x10ec07f841115c5 0x17cc021879b044a 0x1eb424182af0f52 0x7b4161879d000e))) (q (q (w 0x7dc3d54043830a 0x2ca2061c467000a 0x253c30585070c42 0x174c306864f0eea) (w 0x7240ab898e82c7 0x1440b1864501b6 0xb8432a85e90186 0x120c160871b055e)) (q (w 0xb0c3ce80070f5a 0x8642b385f503da 0xfec5d840c38086 0x183400387ad00a2) (w 0x18d4273863f0852 0xb0438d82af0186 0x1e7400387ad0906 0x8642b385f50586)))) (q (q (q (w 0x18c40d384028187 0xc3c0fb894103b2 0x1eac30283c91212 0x10c0618095000a) (w 0x24502404383da 0x100c1c283110672 0x118c22981d90c62 0x1eac1e486050bee)) (q (w 0x143d58a3f000a 0x52414640c38bee 0x70c56d80ed028e 0x1d443a788bd119a) (w 0xc3db893b0606 0x1ebc2f884830f66 0x1aa06dc0070f5a 0x1eb402880db0b1e))) (q (q (w 0x10c06187a9000e 0x1e7416082af0e36 0x87c0d140438586 0x1ac43080a480d7) (w 0x23140c580f10fea 0x3c3d58a290ee6 0xb0c3ce8219055e 0x10c3dc87af0c1e)) (q (w 0x141c0ca83ce814b 0x92c01782f48187 0x263c15a87aa81b7 0x36c01c82d70816) (w 0x120c4598775129e 0x1e7415780a50f5a 0x1ebc02187b90586 0x182c06187a0814b)))))))) (q (q (q (q (q (q (q (w 0x1ebc3dc85eb0816 0x1334301829c8187 0x8b408f84dd0f62 0x151c07887f500d6) (w 0x1eb432c818b1276 0x1ebc2f5860f0186 0x22f4462894f0f72 0x1ee451487730eea)) (q (w 0xf406d8a7e80d7 0x1eac007865b0b1e 0xb0410c82e100d6 0x1e7402180a5055e) (w 0xd344c7406b8586 0x14ac08940a580ba 0x19644cb855f0fea 0x151421480888187))) (q (q (w 0x1fd40ab82470396 0x1edc6278773118a 0x2943d8860f0186 0x10c3dc806b03da) (w 0xabc16082bd0432 0x91c1ce8aee8113 0xa4c32d81b70efa 0x120c45987770e82)) (q (w 0x1edc2b987b90f5a 0x2c02061c1570f62 0x6043be8207025e 0x1e6c3db80c30072) (w 0x1ee43d68483117e 0x1e6c145805d0f62 0x2243d68483117e 0xabc03581ed014a)))) (q (q (q (w 0x1e7410c82bd0582 0x1ae02187b90586 0xa2c0e4803f0ef9 0x2ec43cd8157020a) (w 0x157c02888bf14fe 0x10e4241860f132e 0x1e4c149403f8f52 0x1ea4001820914fe)) (q (w 0x1ee403581ed007e 0x864161879d0086 0xfe15782c1057a 0xfc3d68029020d) (w 0x1104583403f8086 0x2263a88177118a 0x19343d885710a05 0x1382052c60f189e))) (q (q (w 0x2c1c07883d3045a 0x2943b988bd118a 0x57c01c80890c16 0x17b430787b30006) (w 0x292044c0150f56 0x11140388761119a 0x183c0a982fd05ee 0x1edc49d80890fea)) (q (w 0x1ea400a87ab0052 0x302c0f740298f5e 0x141c3d083cf020a 0x10e402882091762) (w 0xfc01487ad0906 0x1ee4307806b0f52 0xb0c10c879d0086 0xa615780030582))))) (q (q (q (q (w 0xbfc01c403f80be 0x1ae21487908087 0x1c60cd80b30fad 0x8640ea8aaf10ed) (w 0x9a443f842900ca 0x87c1528c2d051e 0x90c17288750bca 0xf442080e50116)) (q (w 0xac06040899082 0xae17288750a2a 0x5044628b070079 0x1794015860b0ea2) (w 0xb9443a82cb0112 0x2240518a72814b 0x218c04582430056 0x1f22051c2cb014a))) (q (q (w 0x28c214843f05d2 0x1ab45fb878c8147 0x4ac09081330f92 0xcc18f8862814b) (w 0x1f9446e878d014a 0xac30587590e22 0x21f417288750bca 0x224051887f00b6)) (q (w 0xb9c3e440338596 0x28c43f8033014b 0xe74029878c8067 0x1c441748429095e) (w 0xb2c044860b0eb2 0xb9443a85e50056 0x28c43f805b10fa 0xa9443140338066)))) (q (q (q (w 0x1294019804b0167 0x182c3ac80a310fe 0xb9443a85e50056 0x1ab2019c2cb0112) (w 0x2ca019c03300a6 0xe740878a650876 0x16c43e80330f1a 0x179401580a310fe)) (q (w 0xb2c04482e510ea 0x694051887f014a 0xce03483388057 0xaa025c1910071) (w 0x56c01c402b8136 0x16e21d813a80a7 0x2c2034c2890229 0x2194433886f00e2))) (q (q (w 0x2240bc80008113 0xc3412283f11156 0x187c015821f051e 0x4406e406980d2) (w 0x196c095823b0542 0x2b2008c28900d2 0x4409b823b0016 0x1a62c7803c8023)) (q (w 0x146c00040118022 0x177c0cc890c8113 0x19407c80010a0e 0x87c008802b10ca) (w 0x29cc03481788147 0x19c08a82710576 0x9b453940698022 0x87c138806501f2)))))) (q (q (q (q (q (w 0x66c015840b00d2 0x440fd8067022a 0x294044803c814b 0x66c20580690072) (w 0x4540fd802b0146 0x1982034c01100ce 0xc4413782850c56 0x19c01583f10dbe)) (q (w 0x19407c824303f6 0x1a610f801100d2 0x226034806f1531 0x219c3f1848b03b5) (w 0x45413880970112 0x1a400a801100ce 0xaec3fa40a38056 0x21a443780690146))) (q (q (w 0x19418080f90112 0x87c0348137002a 0x4f2008c02b0022 0x21c008402b880a) (w 0x1a628980008023 0xc0a044c50f0001 0x120c18e40a3866a 0x36042800c814b)) (q (w 0x2cd2059c18d0071 0x1e406c40c184c2 0x30e00a87a880f3 0x3663f180150fc9) (w 0x1eec08680250f01 0x40c012877e81b7 0x3dc05680db01fa 0x543c540db810e)))) (q (q (q (w 0x9f450d40dd8f1a 0x36e04b80da81cb 0x1bc06e810301b1 0x2b404b809b004a) (w 0x9606d808301ee 0x25c1718b790425 0x17a012c02501ee 0x94165806f84b6)) (q (w 0x20e2978038804b 0x72009c0930025 0x49c00e40d9846e 0x3760b9801c81b7) (w 0x72076c5eb0cd5 0x87c183407580ea 0x3f62f1854081e3 0x72081c279062d))) (q (q (w 0x17940d941078702 0x43e12a81bc821b 0x72089c40505a1 0x143c35b41158252) (w 0xefc2028a328243 0x7430780bf0ed6 0x4a61018038824f 0xe2097c2050071)) (q (w 0x7e401c413b82aa 0x54e1058038828f 0xe20aac20d0071 0x14b401c415b8a56) (w 0x5ce292803882c7 0xe20bbc5270071 0x7f401c4181841e 0xc60188038830b))))) (q (q (q (q (w 0xe201ac0350071 0x56401c4037806e 0x5ae0b5803882b3 0xe20b7c16f0071) (w 0x57401c415782ae 0xbe017803882bb 0xe20c4c1890071 0x63c01c4187830e)) (q (w 0x14020c6c1550073 0xb441f418f82de 0x8640674191908a 0x180c0c741958256) (w 0x6660b5828a831f 0x213a0d1c25501e9 0x60409f41a784a2 0x2f8405685bd012e))) (q (q (w 0x6341888c2d0072 0x4fe01b8038815b 0x8620c0c0370165 0x6ce05988ef0276) (w 0x6de09781850351 0x6ee3bc872b0195 0x6f601b8083067d 0x1ea20e4c03718b1)) (q (w 0xaaa0e5c7b9000a 0x7b653c81d582de 0x5320f7c15d0311 0x16f44d1414d84a2) (w 0x7d601b81e283e3 0x322055c1590155 0x71a064c1770652 0x13dc62782eb056e)))) (q (q (q (w 0x1c9439e877309ea 0x8ca0fbc60f0ae6 0x1b620fcc229044e 0x15dc0e9877307e6) (w 0x74e26785eb0c1e 0x219420782b510e5 0x1d1a0fec255082a 0x13e4a988cd009e)) (q (w 0x1eb20ffc253006d 0x42101c1fd0136 0x7f43d6884303fe 0x24340b7818c83ff) (w 0x2204283851914ba 0x6a411181b2840b 0x5bc01c8129028e 0x8ac0fc41b382ee))) (q (q (w 0x78a0e9c1d303b6 0x81e44481e38106 0x440d9888303a6 0x122c44080af1116) (w 0xb40ff80970fce 0x1eb410188731156 0x44129884303fa 0x74e42181fd0f5a)) (q (w 0x2ac45541ff84a2 0x74c0ff82590136 0x21c0ac823a83a7 0x74c0fe87ac83ff) (w 0x7f65ec840283a7 0x7d2097c12f0311 0x13c443281f58106 0x215405e88890002))))))) (q (q (q (q (q (q (w 0x178c44281d30c16 0x9641f880af1116 0x122c2bb8206817b 0x13c401b80970fce) (w 0x1d3c466800110ca 0x2bc44585e30c16 0x4412981d307e2 0x4205ec0bd1086)) (q (w 0x250c421876b017e 0x183c0e980d901ca 0xefc1f880af1116 0x14e02982c8817f) (w 0x219405f806d00fa 0x144c278890d005a 0x57402540bf817a 0x944421815501b3))) (q (q (w 0x2fc3e5808100a6 0x144c2878889006e 0x13c405e8507121a 0x8140ae80b28103) (w 0x1f9c24581ed0a0e 0x222c2f181d3012e 0x220c0b783f1015e 0x2ac43240bd8102)) (q (w 0x25c15787e7020e 0x5bc301821f049e 0x210a05fc0811106 0xdc05f8251017a) (w 0x220412981ea817b 0xd8205fc1d305ae 0x233400888430472 0x220c05e80bf0e9e)))) (q (q (q (w 0xfc4057888b0102 0xe2040c0bd04a6 0x1eb205ec16f02e6 0x62205fc08104b6) (w 0x148a072c24f0306 0x193416289030342 0x41e30784cf0afe 0x17bc2a9814f09b9)) (q (w 0x9fc2a98a2f029f 0x5ac07841a18bde 0x20fa0f6c21d00ca 0x95402f4203800e) (w 0x81e1b6883e840b 0x8ea105c08110e5 0x1c3dc40138026 0x4b60968980841b))) (q (q (w 0x61a084c22f0211 0x1d7a0c1c24b0306 0x66401c420f82a6 0xd60a98035041e) (w 0xcba0a9c0150151 0x20c01b8137028a 0x66610587ac828b 0x16dc1e3804905f5)) (q (w 0x21ac23a83f907fa 0x211400887ae8427 0x97400887a88433 0x58c06c421d84a6) (w 0x77c26e40d9805e 0x1ee20efc8bd118a 0x9e450142219212 0x1df4082810a844b))))) (q (q (q (q (w 0x42e3d28029041e 0x71a0abc1570095 0x10e442741cd839a 0x8a641f820f9086) (w 0x8ae453843910dd 0x8b644e843910d1 0x732117c9450f51 0x16fc0dd81c30422)) (q (w 0x23342418573099e 0x1bcc0f741bb8a12 0x5bc0c784ff0656 0x1b8a0c7c60509a2) (w 0xb3c05a835b0076 0x233415c80d301aa 0x1d8418e88bf0d06 0x1fdc30784830eda))) (q (q (w 0x2c0c4403b8502 0xd2c19280328017 0xce0f8802f0622 0x36427481bf0ad9) (w 0x645f040d382c6 0x66041802f0096 0xedc1b840d582aa 0x57400d834109d2)) (q (w 0x6e0b1802f0626 0x35c0c986311691 0x1645b040d78ca6 0x29607f80a480b3) (w 0xbc20abc16302ad 0x228408d8129057e 0x2c1c02787608327 0x6fe3078509099e)))) (q (q (q (w 0x134406f814701b1 0x37e301816f02ee 0x33a0e6c40d0e29 0x13bc07c40cf8236) (w 0x3e6145858502e2 0x70c2bf827f0691 0x46e2f7860f12a2 0x22840c981470515)) (q (w 0x64e09481a882e3 0x34a0b8c65b02e1 0x58c189815d10ba 0x51632c814481a7) (w 0x27a205fc0bf1085 0x74a018c1350062 0x1743d74135881a 0x45e08b84ae8353))) (q (q (w 0x211a04cc0991139 0x1c4204047808e 0x80e101887083df 0x71e27a81c709ed) (w 0x64a0f7c1ef10fd 0x93c1768223028e 0x2c0c641938586 0x2e0b7817302aa)) (q (w 0x210c4f981730399 0x12e444541cd908e 0x68626781a08423 0x88e44080071129) (w 0x21ca119c4830729 0x80c43241ef83de 0x6ac017833e846b 0x8de194817716de)))))) (q (q (q (q (q (w 0x23a11ec0631081 0x80a047c5f70792 0x2bc0f78015000a 0xbc0b58038815f) (w 0x2102067c2c3019e 0x64a101c8730316 0x21020c9c16f0c06 0x210211bc847046e)) (q (w 0x105c0e940a98152 0x9540c5805e847f 0xec2a28230848b 0x1ec41e785a9099e) (w 0x298c481800b0ae2 0x1d843b38391119a 0x1fdc21f80a501fe 0x20c3d980030bd2))) (q (q (w 0x120c12887a502aa 0x9143d6809d0f3a 0x9543db805d0352 0xec019879a8077) (w 0x1df201dc2550f6e 0x4143cd803f006a 0x8bc028899b174e 0x2743ce84830076)) (q (w 0x20c2f482510f4a 0x1eb4307861f0f6e 0x1eaa01ac255048a 0x954140879b0066) (w 0xee12a817a8067 0x3a400580d9079d 0x55401987a90076 0x1eb401a82790f4a)))) (q (q (q (w 0x1edc3d58003048a 0x18c3d2400b84aa 0x95400587b904a2 0xce01482ec8017) (w 0xd612a809d0f55 0x1ebc3d881f9037d 0x1114017801b0366 0x254102820d0c0a)) (q (w 0x17a400787a900ee 0x9543cd800b0f56 0x76431881fc8037 0x1ee41108aa71282) (w 0xc4406487b1042a 0x181401784830792 0x1e6c00d87ad0016 0x9543d580350f3a))) (q (q (w 0xa4c0c7893a8077 0xec3d4809f0a0e 0x6c3d6848301fe 0x1eac3cd80350f3a) (w 0x6e005858f04aa 0x68426781df03ed 0x24ec0d985470f62 0x1c069860f0f5e)) (q (w 0x1e743d985e9041a 0x2c2c7802f006a 0x3aa01dc255040a 0x3f42a380bb095a) (w 0xc0a03bc5730c1e 0x42c3d48051009a 0x1dc3dc829f011e 0x1eac3d98003099e))))) (q (q (q (q (w 0x1c5c2df873a809b 0x2cc0f4854502ce 0xc4c0ae80d909d2 0xa4c02687af02c6) (w 0x1eb424181b30f62 0x944102802f0076 0x163c00d80350f3a 0x2f82005c2550016)) (q (w 0x6e041802f0622 0x77201ac16f0e29 0xc3c2fd88a508b2 0xfc40b0800509a2) (w 0xee12a81770016 0x72a026c19f0e9d 0xec49d4051803a 0x8140c5858f0526))) (q (q (w 0xbc0d9403b84aa 0xab2047c20500ef 0x2562a380e11222 0x62c04787b10076) (w 0x2c02882050f5a 0xe6c3cd40a584aa 0x1441f881610502 0x182a059c2550016)) (q (w 0x17a405980a50b2a 0x2c02882050316 0xee12a87ad0076 0xe8c0d5802f0681) (w 0xec3d78163061e 0x2c1f887ad02c2 0x1dc1e7403b84aa 0x1d8203bc255040a)))) (q (q (q (w 0x3e431387b1023a 0x3dc3cd803304e2 0xefc093847b0c1e 0x1743d4822f022a) (w 0x102c30f85e900ee 0x8140aa80830076 0xce12a800b00a2 0x182c3a780830069)) (q (w 0xcc01d840b0bd2 0x33c3ce40358016 0x1243cd842d0236 0x11ec30787f714e6) (w 0x8140aa80830006 0x43d481a900a2 0x1d3c4668751118a 0xcc30587590e22))) (q (q (w 0x2c01d840b0bd2 0x17612a80350f62 0x9d43a383c5020d 0x183c02e8049044e) (w 0x1ec4267814f08f6 0x254c4668711006a 0x1d640d488bd118a 0x182c3d487510e9e)) (q (w 0xc2f480330002 0x102c12a80510f66 0x24ea019c00b0076 0x954102829301be) (w 0x1343d840358066 0x17a43058051011e 0xcc3db803b0816 0x94c12a800b006a))))))))) (q (q (q (q (q (q (q (q (w 0x2a019c14d0017 0xce01980358136 0x6e005801b0101 0x20400d81c91099) (w 0xdc0c6401b8016 0x21bc19b817302de 0x541f882510036 0x6e019800b0102)) (q (w 0xee00581c9148d 0x1d241888a2b1351 0x27a401c81b9014e 0x5bc0e480310302) (w 0x2c0408177006e 0x6e00d80330b1e 0x2c018c0370365 0x6c12883370073))) (q (q (w 0xcc005808107e2 0x9440e488468037 0xfc4040801b033a 0xeb200dc00b0066) (w 0x1b9405640338256 0x2140168037084a 0x1fdc30587c30a0e 0x27cc0ea87610e9e)) (q (w 0x1420585e9109e 0x944278801b08f6 0x2932026c0390016 0x2c128804d0062) (w 0x13612881b48063 0x424313405d81c6 0x2063b086e900ef 0x94441f822903aa)))) (q (q (q (w 0x129445585e908f6 0x38c30784f10036 0xc402680450062 0x23cc46280768063) (w 0xc2022c4390bd2 0xc6005809b0072 0x2c01cc03713d1 0x1c4423e8a10809b)) (q (w 0x17a4205860b0eb2 0x1de00589e901ee 0x462042c251108d 0x4e419d87c300ee) (w 0xc4205825108f6 0x13407b8037005a 0x78c42640778016 0xec0c8848b03b6))) (q (q (w 0x89400d803707a2 0xc403b820b025a 0x8a01dc2510016 0x4e43e7812103c6) (w 0xdc019804d01ee 0x724105840b08f6 0x2c01885e90076 0x1de00281a70077)) (q (w 0x11ec09081f5114d 0x1dc0e4820b0816 0x2c002803b0132 0x21f201dc0310bd2) (w 0x1f24356821503c6 0x69401b8033012e 0x21dc00582511082 0x6ea019c0310076))))) (q (q (q (q (w 0x1c3c38888bd0e82 0x10a4259870b0e12 0x1ab43c6839d185a 0x8f404b81330fca) (w 0x3dc128884103de 0x21fc016804d10ea 0xec43c88770066 0xb601885e90016)) (q (w 0xefc019c11d0101 0x13614081f28077 0x20fc103820f0075 0x1294307861f0bd2) (w 0x214128847b0816 0xcda01dc02d0062 0xb401d820b04a2 0xee016805d0016))) (q (q (w 0x11ec02286f51169 0xc400d88690816 0x84a00dc60f005a 0x1d6446288c30e22) (w 0xb430587510e9e 0x6c20585e908f6 0x142c06c8866808b 0x8c0aa802d008a)) (q (w 0x102c2f4847b0242 0xca011c03b0036 0x8c1df80010872 0x183c2f4840b08f6) (w 0x122c1f440238036 0xb42f4818b0242 0x82c00a801b0076 0x219a019c00b0046)))) (q (q (q (w 0x143c14080d3012a 0x62c01b8145032e 0x4dc00a80331302 0x187c00d80230416) (w 0x6e01d800b005a 0x102c23d812100c5 0x38c04c801d046a 0x17a401d82cb0036)) (q (w 0x27fa00dc031005a 0x82c05080030412 0x1f402640238016 0x5ac0a481950f92) (w 0x5540c6804b02ae 0x142c287887510fa 0x50401b80230a0e 0x94405488411156))) (q (q (w 0x21dc01688630016 0x2a011c0310036 0x1a4456e4033812e 0x9c30a801f02d2) (w 0x287406585bf0466 0x70c11e857312e2 0x1d0401987e50d5a 0x1d5c4a988cd0e22)) (q (w 0x17a4305874f0eb2 0x21e400580a10006 0x7bc071803110ee 0x6c12880a91156) (w 0x18a005c023005a 0x9440da800b0a1e 0x6c43b802301c6 0x2e01a8031005a)))))) (q (q (q (q (q (w 0x6e18883b303e1 0x742005c2530015 0xbba00fc00b043e 0xa432a814300ce) (w 0x59414640238016 0x2c0f540278016 0x2c17287aa805b 0x1eac00888408063)) (q (w 0x7ec00940338016 0x4e005819b087e 0x86a01ac00b042d 0x2c11d403b8016) (w 0x12e0058090808b 0x542026c00b0125 0x2c120405d8016 0x1de005824280c7))) (q (q (w 0x93203ec00b043d 0x2c03340818016 0x216005825e80cf 0x9a2032c00b00c9) (w 0x2c0e0408f8016 0x24e005826a8123 0xa3204ac00b050d 0x2c14a40a18016)) (q (w 0x29e0058296814b 0xa8a056c00b0401 0x2c15a40b38016 0x32600582e48177) (w 0xc12058c00b0161 0x2c18a40cb8016 0x860058020819f 0x3c2069c00b04f5)))) (q (q (q (w 0x2c02040d98016 0x1ee005807a8083 0x5e206fc00b01e9 0x2c01e40e18016) (w 0x31e00580c6807b 0x2da074c00b0361 0x2c04340b78016 0x22e005808a810f)) (q (w 0x232075c00b03f5 0x2c008408d8016 0x3c600581588023 0x10a012c00b0049) (w 0x2c02940438016 0x3d600581fe80a7 0x2aa07bc00b03d9 0x2c10c40ab8016))) (q (q (w 0xf0405a86d68017 0x2d630a84870866 0x192403c828301cd 0x179c3078c4f0aee) (w 0x15cc3a788cd082a 0x24c0b580e481cf 0x10440e940e582b6 0x17e165805e81f3)) (q (w 0xbc37f40ff8192 0x3fe12d80fe820b 0x2ca084c41303a5 0x5ac0c440b380fa) (w 0x56c085c15500ca 0x57400f886f107e 0x213a08ac0ff0086 0x1f407b884d01ca))))) (q (q (q (q (w 0x39607f804302ba 0x181407180a11081 0x57400f801d01ca 0x2bda072c11501fe) (w 0x11142f6827116a2 0x45408480e50f86 0x1e94059884313b2 0x324021860501ee)) (q (w 0x3dc426810501fe 0x39607f80430c0a 0x210c3d289d901b5 0x324059810b1082) (w 0x1b4021815d02b6 0x39408a80ff00a6 0xcda06dc0ff00aa 0x57400f815b0216))) (q (q (w 0x36c07280ff0086 0x41400a887c820b 0x36e08a80e501b6 0x5ac12780090305) (w 0x29f2072c60500fa 0x394049884f0492 0x2cc3d2883f0f86 0x7c30280f70192)) (q (w 0x9c4029815d005a 0x3fc06d858f0086 0x7c05081b48167 0x39605980ff02ba) (w 0x51c0b58009030d 0x57400f883f00ca 0x19607f80530086 0x1b4019802b0331)))) (q (q (q (w 0x38c07f80db00a6 0x19400f80b301ca 0x5042878a728057 0x220a082c8771082) (w 0x4240828089027a 0x10c138802d0056 0x3fc06d805300da 0x7c05980e501c6)) (q (w 0x54c19b402b80ca 0x2cc07f801f0056 0x10e0af802b80ca 0xac01680690f61) (w 0x20fc00887a880a7 0x1ea032c0ff003e 0x8c28980698412 0x1ec43ce87b70f5a))) (q (q (w 0xac01680c90f4a 0x10c032800301fe 0x9c28880688047 0x1e943d8879d0f5a) (w 0x3fc015802d0192 0x57c01180650006 0x144c10340238056 0xfc40298011108e)) (q (w 0x3fc015802d003e 0x274011401f80ca 0xaa00fc01f0062 0x2b200fc01f04ba) (w 0x26c037402380ee 0xae0788034804f 0x1ca016c077009a 0x1f40164031804e))))))) (q (q (q (q (q (q (w 0x210404d896f005b 0x2102018c031107e 0x75c069403580e6 0x2d445b889b10e62) (w 0x8a442781010906 0x31404e80850fbe 0x93a021c84307a2 0x27c157833b02de)) (q (w 0x7c2f3807d101a 0x10c4ec87c303ca 0x9c42181e104ba 0x181401880f90bce) (w 0x4ec0c34027806a 0x3c402240318252 0x181407b8022806b 0x443d4802380fa))) (q (q (w 0xd602680348087 0x2b2026c023004d 0x196033805380fa 0x9c04a804d10e2) (w 0x4945be803c809b 0x7c43380f10026 0x4c04e87e28027 0x10c11f804d0046)) (q (w 0x8c4324013804e 0x1ea2009c0270026 0x9c008825d0176 0xf3c10440138026) (w 0x93c050816f00f6 0x27401480f10f3a 0x44001807d0c0a 0x2340224043803e)))) (q (q (q (w 0x1fca026c0eb01e2 0x1c4409287e9160e 0x7c3a88759118a 0x1a4070860a80d3) (w 0x134038803d0b1e 0x7c02185e707a2 0x10c03180648087 0x9c009809d01f2)) (q (w 0xf428a814a8087 0x114445808d0f96 0x181407b80f10142 0x10c4408855110a) (w 0x4c2f380f9004e 0x16c0674043803e 0x2743ce820900f6 0x146416b87590e22))) (q (q (w 0xb2c12e80030016 0x27f400f80f90022 0x9c00880130086 0x214c051803c8027) (w 0x10e00f887910ea 0x10c43f80670069 0xcc12e80e90f92 0x5c403440358596)) (q (w 0xf43e4858f0606 0x21d407181410086 0x8fc01a886304ba 0x9c43982cb0066) (w 0x2b2009c01f0026 0x1f4009806300ce 0xe341a84013804e 0xae043802a804f))))) (q (q (q (q (w 0x1ec031805100fa 0x20c09f40338026 0x10e0b58185006b 0x2f4a026c07d014a) (w 0x1a2c06886d5022e 0x231408687110092 0x1d6415885370afa 0x182c39180fd0ea2)) (q (w 0x183c23d850b099e 0x2028c5e30816 0x134433405b8226 0x1f34012805b0f5e) (w 0x44400180511126 0x183c20585e308f6 0x1c2406e404d803e 0x223443381d5004a))) (q (q (w 0x18b2028c01f08f6 0x11ec1168731059a 0x16e2f1840b0c3e 0x5bc0b980f10301) (w 0x16e012805b00cb 0x754012870917a5 0x2ac02d889b0456 0x16e205861f08f6)) (q (w 0x180c03e803f049d 0x13402d87b102de 0x142c0558206807f 0x13600f884507e2) (w 0x1e940268065108d 0x4c019803f109a 0xfc400281a28067 0xcc00e82a7007f)))) (q (q (q (w 0x614355404d8026 0x15c402580a5011e 0x43c07e80830f86 0x1f430f847b0a16) (w 0x7c03b8849108a 0x23c0c284c880b7 0x150c3e1804b014a 0x211c0e681730e12)) (q (w 0x4d423d807700b6 0x7c03e861f0026 0xb1c09d812e80b7 0xcec3ef816f11de) (w 0x20fc10380750a0e 0x1f412d884d00b6 0x197c009803307e2 0xce00f804d0c3e))) (q (q (w 0x4c026c00500f5 0x95c002884e80b7 0x184019801300b6 0x160098033003a) (w 0x75c46289e10081 0x1c8c06380fd0ea2 0x1e94454851905ae 0xc12c88451092)) (q (w 0x4c019847b07e2 0xcc12e801f000a 0x211428c8206800b 0xfc40028259003e) (w 0x1601e80330026 0xce00f80b91129 0x16a020c1d50131 0x10201fc013007e)))))) (q (q (q (q (q (w 0x964020c3f10242 0x102c3a683030e9e 0x74019803f107e 0x14009847b07e2) (w 0x2ac3d7405b803e 0x6c3c44061803e 0x3b43e183890f4a 0x124493833501f6)) (q (w 0x14dc57e81cf0c2e 0x2314466871103ae 0x1d64613872301fa 0xc0c28a87510e9e) (w 0x17ac001860f08f6 0x18400dc40b0a8e 0x18602d80050026 0x19600f825b1089))) (q (q (w 0x249c07d80f30219 0x2bf40e786170092 0x233438881d70a6e 0x1c8c07e88c51186) (w 0x1d443a78759184e 0x11ec35783030a2a 0x151c2f5860f0c3e 0x4d40328049803e)) (q (w 0x16c002801300c2 0x7c12c884480c3 0x4c030825d0036 0x14200dc05b000a) (w 0x2114433840b0112 0xfc44554051803e 0x3f40ea88e080c3 0xc0c28a874f0002)))) (q (q (q (w 0x146028858f08f6 0x45b885911361 0x11ec4228867004a 0x9640284065803e) (w 0x1840328515040e 0x4c1f8805b0036 0x3a43cd401b800a 0x2c3d98515018e)) (q (w 0x7c00882cb0006 0x3a406387cc8007 0xb2c42b888f01c2 0xc09a8049003e) (w 0x6c002858f0026 0x8740204003807e 0x11ec3a683030e9e 0x4d400f801d10ce))) (q (q (w 0x14009801d0f52 0xfe001801b0022 0x101409e806d0161 0xb2c00587a9045e) (w 0x10600f861f0022 0x7c43380e10001 0x10409a858f0092 0x1400d8003007e)) (q (w 0x84400940038026 0xc05f40058006 0xfe01e801b8026 0x1f2c02580cb0035) (w 0x74c28a860b066a 0x17ac03b888510aa 0xc4408005007e 0x14540004005803e))))) (q (q (q (q (w 0x22040028865007e 0x600f80130006 0x7c20a800f10cd 0x20c02c897e8007) (w 0x82002c653076a 0x140db8495115e 0x1bc422400581ae 0x26c00084a50446)) (q (w 0xca007c01f10ea 0x1eba007c00f07e2 0x96c00f88750136 0x6e0c588448027) (w 0x4e00f80010026 0x8621487910fd1 0x1f34616809704fa 0x178c00587af001a))) (q (q (w 0x400a8867001e 0x6a007c01f0026 0x7c000800f04b6 0x4e0318052801f) (w 0x112002c6530009 0x640db80f10102 0xb441f401b811a 0x140aa884e8067)) (q (w 0x2002c0830032 0x35400040198036 0x40af80188037 0x55407b82ee8033) (w 0x26c0f380290cb2 0xa6000815f0c0a 0x8da002c0050001 0x1fe45828283020e)))) (q (q (q (w 0x2334002844500f2 0x1d3c46280b512a6 0x20f420a860b0ea2 0x57c3ef87c30066) (w 0x96c00785e50002 0xa4000818b02fe 0x80a002c09d0032 0x1294002801980e6)) (q (w 0x13641e740058002 0x404d801f0a0e 0x96c00d82368053 0x57c007850b0052) (w 0x129400c80050002 0x660d680058002 0x643db825b00a9 0x48c01c4005800a))) (q (q (w 0x129405780de8033 0x48c053401b87e2 0x33401381bc8053 0xed4165806f016e) (w 0x9e00f815f0106 0x22c01b8ab71859 0x13430f802703ce 0x1412d82cb02be)) (q (w 0x5c01d40278002 0x7404a807b0126 0x59c3548868802f 0x7a40be8035017a) (w 0x1f8c11c87710eea 0x94002800f002a 0x25c1da81bd0632 0x9f4000815f006e)))))))) (q (q (q (q (q (w 0x65c5f08043002e 0xfc4041812d006e 0x1f4000815f000a 0x96c16581e7004e) (w 0x40af802c802f 0xcdc00880c2803b 0xf419b402587e2 0x400283f1003a)) (q (w 0x1ac3f84017802e 0x1f40148c2d0206 0x1dc00785e500ae 0x14000801510de) (w 0x154165806f002e 0x26c02f4005802e 0xb540ba400f80e6 0x162200bc00512b6))) (q (q (w 0xb34002801705a6 0x96c0074017802e 0x12941118844801f 0x1a1c02e4027803e) (w 0x15cc35a40298cce 0x3c40c14035800a 0x24c0b5824f005e 0x57c03e86050026)) (q (w 0x4e007884f0002 0x181406c80090061 0x5bc01a889c8013 0x1d3c4a9800902ce) (w 0x1c07780450c16 0x181401180f101ee 0x14542f280130022 0x3c013815f000a)))) (q (q (q (w 0x98c08340078002 0x23340278afd05f2 0x1924462810d12a6 0x105430587510e9e) (w 0x15cc267809b0f4a 0x212441e85e30c1e 0x21142a3858f084a 0xcc3028007000a)) (q (w 0x7c007800102be 0x4e000800f008e 0x1f3444680e70c15 0x2c00187e910ce) (w 0x178c002800110ae 0x3040144003803e 0x1cec3bb811f05d6 0x254c39481af117a))) (q (q (w 0x28ec01a8a4b0e4a 0x151c2f1860f0ae6 0x10540a5400b800a 0x21643d888690f9e) (w 0x59c0b780030016 0x5fc022808d0012 0x8c07880f701c2 0x4c0088605013a)) (q (w 0x57c007858f0bc6 0x7c00280070002 0xc01680a88007 0xe000815f001e) (w 0x1e001801b0001 0xb2c0af802b00dd 0x5404a807d000e 0xb72003c0030002))))) (q (q (q (q (w 0x30b2004c1d50326 0x1dc00c81030042 0x178c001801510ce 0x1bc000815f000e) (w 0x2e00f807d0596 0x1fc3f5816f11dd 0x6400681030122 0x5400280770116)) (q (w 0x40af861f0006 0x5c03e82cb00de 0x1fa006c0070016 0x25c3f180f504e2) (w 0xb2c037800b001a 0x1c0018015000a 0x71a005c00102be 0x15cc26781c50182))) (q (q (w 0x254c45e886b02be 0xbac3a888c515fa 0x151c30787570e82 0x182c3a788cd10ce) (w 0xfc4005802502da 0x7455280070bc6 0x400a80050b1e 0x672006c01f0006)) (q (w 0x3ac098800d0012 0x182c19a874f032e 0x21ac552885110ce 0x7419b802502da) (w 0x1c2f1815f0016 0x142c78001002a 0xf800307e2 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h60 h63 h64 h66 h75 h91 h100 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691014 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3999,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1217,(R u75 Z2214 75),(R u121 Z3039 121)⟩,⟨⟨(R u66 Z496 66),Z4133,(R u66 Z496 66),(R u66 Z496 66)⟩,Z1519,Z2391,Z3439⟩,⟨Z784,Z1712,Z2644,Z3737⟩,⟨Z1021,(R u37 Z1972 37),Z2829,Z3897⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u121 Z1268 121),(R u101 Z2307 101),Z3166⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1543,(R Z2433 u127 127),Z3559⟩,⟨Z809,(R Z1787 u36 36),Z2677,Z3783⟩,⟨(R u85 Z1064 85),(R u100 Z2042 100),Z2901,Z3922⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,(R Z1338 u92 92),Z2346,Z3207⟩,⟨(R (R Z666 u69 69) u73 73),(R u91 Z1584 91),(R Z2482 u108 108),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2930 121),Z3944⟩⟩,⟨⟨⟨Z402,Z4099,Z402,Z402⟩,(R u21 Z1449 21),Z2371,(R (R Z3315 u124 124) u127 127)⟩,⟨Z721,Z1641,Z2567,Z3670⟩,⟨Z927,(R u37 Z1913 37),Z2793,Z3873⟩,⟨(R u85 Z1166 85),Z2143,Z2946,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4006,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1223,Z2227,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u66 Z500 66),Z4137,(R u66 Z500 66),(R u66 Z500 66)⟩,Z1527,(R u63 Z2399 63),Z3493⟩,⟨Z788,(R u100 Z1749 100),Z2648,Z3758⟩,⟨(R Z1037 u92 92),(R u101 Z1988 101),(R Z2853 u127 127),Z3903⟩⟩,⟨⟨⟨(R u100 (R u66 Z180 66) 100),Z4036,(R u100 (R u66 Z180 66) 100),(R u100 (R u66 Z180 66) 100)⟩,(R u28 Z1290 28),Z2329,(R Z3182 u64 64)⟩,⟨(R u75 Z593 75),Z1547,Z2439,Z3564⟩,⟨Z814,(R u100 Z1799 100),(R u100 Z2685 100),Z3789⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2046,Z2908,Z3929⟩⟩,⟨⟨⟨Z308,Z4073,Z308,Z308⟩,(R u91 (R u75 Z1381 75) 91),Z2351,(R u63 Z3231 63)⟩,⟨Z677,(R u91 Z1596 91),(R Z2486 u108 108),Z3637⟩,⟨Z883,(R u101 Z1892 101),Z2765,Z3835⟩,⟨Z1128,(R u121 Z2093 121),(R u121 Z2934 121),Z3951⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4117,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1481 85),Z2375,Z3327⟩,⟨Z727,Z1648,Z2590,Z3707⟩,⟨(R Z957 u27 27),(R u101 Z1934 101),Z2801,Z3877⟩,⟨Z1182,(R Z2166 u108 108),(R u60 (R u57 Z2950 57) 60),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4019,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1228,(R u60 Z2235 60),(R u57 Z3111 57)⟩,⟨⟨Z504,Z4143,Z504,Z504⟩,Z1533,Z2409,Z3506⟩,⟨Z793,(R u100 (R u66 Z1753 66) 100),Z2654,Z3762⟩,⟨(R Z1041 u92 92),Z2011,Z2860,Z3910⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u28 Z1302 28),Z2335,Z3192⟩,⟨Z619,(R u63 Z1557 63),(R Z2458 u64 64),Z3582⟩,⟨Z819,(R u100 Z1850 100),(R Z2695 u124 124),Z3816⟩,⟨(R u21 Z1080 21),Z2051,(R u57 Z2915 57),Z3933⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4081,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u60 (R u28 Z1407 28) 60),Z2359,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z693,Z1609,(R u121 Z2516 121),Z3644⟩,⟨(R Z904 u2 2),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2770,Z3859⟩,⟨(R u21 Z1133 21),Z2117,(R u121 Z2938 121),Z3955⟩⟩,⟨⟨⟨Z465,Z4122,Z465,Z465⟩,Z1500,Z2380,Z3337⟩,⟨(R Z749 u11 11),(R Z1655 u92 92),Z2594,Z3715⟩,⟨(R u91 Z980 91),(R u101 Z1941 101),Z2806,Z3881⟩,⟨Z1201,Z2170,(R u57 Z2954 57),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4025,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u57 Z1245 57),Z2276,(R u121 Z3137 121)⟩,⟨⟨(R u75 Z545 75),Z4149,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1539,Z2421,Z3524⟩,⟨Z804,Z1765,(R u60 Z2662 60),Z3776⟩,⟨(R u21 Z1057 21),Z2025,(R Z2881 u64 64),Z3916⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,Z1334,Z2341,Z3203⟩,⟨Z648,(R u63 Z1573 63),Z2465,Z3608⟩,⟨Z823,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨(R u85 Z1103 85),(R u100 Z2056 100),(R u57 Z2925 57),Z3938⟩⟩,⟨⟨⟨Z366,Z4089,Z366,Z366⟩,(R u60 (R u28 Z1412 28) 60),Z2366,Z3310⟩,⟨Z700,Z1634,Z2553,Z3663⟩,⟨(R u66 Z923 66),(R u37 Z1908 37),Z2778,Z3863⟩,⟨(R u85 Z1156 85),Z2138,(R u121 Z2942 121),Z3961⟩⟩,⟨⟨⟨Z472,Z4127,Z472,Z472⟩,Z1513,Z2386,Z3410⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3721⟩,⟨(R u28 Z994 28),(R u37 Z1960 37),(R u63 Z2814 63),Z3885⟩,⟨Z1213,(R (R Z2193 u11 11) u59 59),(R u121 Z2979 121),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1219,(R Z2217 u108 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1520,(R u63 Z2392 63),Z3458⟩,⟨Z785,Z1729,Z2645,Z3746⟩,⟨Z1022,(R u101 Z1985 101),Z2838,Z3898⟩⟩,⟨⟨⟨Z146,Z4030,Z146,Z146⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2311 101),(R Z3179 u64 64)⟩,⟨⟨(R u28 Z577 28),Z4158,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1544,(R Z2434 u127 127),Z3560⟩,⟨Z810,(R Z1788 u36 36),(R u100 Z2679 100),Z3784⟩,⟨(R u85 Z1066 85),(R u100 Z2043 100),Z2903,Z3923⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4070,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1339,Z2347,Z3208⟩,⟨(R (R Z670 u69 69) u73 73),(R u91 Z1585 91),(R Z2483 u108 108),Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R u121 Z2931 121),Z3946⟩⟩,⟨⟨⟨Z403,Z4114,Z403,Z403⟩,(R u21 Z1452 21),Z2372,Z3321⟩,⟨Z722,Z1642,Z2577,Z3689⟩,⟨(R u66 Z928 66),(R u37 Z1915 37),Z2794,Z3874⟩,⟨(R u85 Z1168 85),Z2150,(R u60 (R u57 Z2947 57) 60),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4009,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1225,(R u60 Z2229 60),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,Z1529,(R u63 Z2401 63),Z3495⟩,⟨Z790,(R u100 Z1750 100),(R u60 Z2649 60),Z3759⟩,⟨Z1038,(R u101 Z1995 101),(R Z2856 u127 127),Z3907⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4039,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1294,Z2330,Z3183⟩,⟨(R u75 Z596 75),Z1550,Z2444,Z3566⟩,⟨Z815,Z1808,Z2686,Z3791⟩,⟨Z1076,(R u100 Z2048 100),Z2909,Z3930⟩⟩,⟨⟨⟨Z334,Z4074,Z334,Z334⟩,(R u91 (R u75 Z1384 75) 91),Z2353,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z681,Z1606,(R Z2487 u108 108),Z3639⟩,⟨Z896,(R u101 Z1895 101),Z2766,Z3840⟩,⟨Z1129,(R u121 Z2096 121),(R u121 Z2935 121),Z3952⟩⟩,⟨⟨⟨(R Z429 u11 11),Z4118,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1482 85),Z2376,Z3328⟩,⟨Z738,Z1652,Z2591,Z3708⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),Z2802,Z3878⟩,⟨Z1192,(R Z2167 u108 108),(R u57 Z2951 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4020,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1230,Z2236,(R u57 Z3112 57)⟩,⟨⟨(R u66 Z505 66),Z4144,(R u66 Z505 66),(R u66 Z505 66)⟩,Z1536,Z2412,Z3517⟩,⟨Z795,(R u100 (R u66 Z1754 66) 100),(R u60 Z2656 60),Z3763⟩,⟨(R u21 Z1045 21),Z2019,Z2862,Z3911⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4043,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1313,Z2336,Z3198⟩,⟨Z621,(R u63 Z1562 63),(R Z2459 u64 64),Z3598⟩,⟨Z820,(R u100 Z1851 100),Z2700,Z3820⟩,⟨(R u21 Z1081 21),Z2052,(R u57 Z2917 57),Z3934⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4083,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u60 (R u28 Z1409 28) 60),Z2361,Z3304⟩,⟨Z694,(R u28 Z1611 28),(R (R Z2537 u81 81) u97 97),Z3645⟩,⟨Z920,Z1905,Z2771,Z3860⟩,⟨(R u21 Z1140 21),Z2128,(R u121 Z2939 121),Z3956⟩⟩,⟨⟨⟨Z466,Z4124,Z466,Z466⟩,Z1504,Z2382,Z3339⟩,⟨(R u75 Z751 75),Z1656,Z2600,Z3716⟩,⟨(R (R Z985 u67 67) u81 81),Z1957,(R u63 Z2811 63),Z3882⟩,⟨Z1202,Z2172,(R u57 Z2956 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4026,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u57 Z1254 57),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4150,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1540,Z2426,Z3525⟩,⟨Z806,Z1782,(R u60 Z2665 60),Z3778⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R Z2884 u64 64),Z3918⟩⟩,⟨⟨⟨Z262,Z4048,Z262,Z262⟩,(R Z1335 u92 92),Z2342,Z3204⟩,⟨Z654,(R Z1574 u27 27),Z2475,Z3611⟩,⟨Z824,(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨(R u85 Z1104 85),Z2061,(R u57 Z2926 57),Z3940⟩⟩,⟨⟨⟨Z377,Z4091,Z377,Z377⟩,(R u60 (R u28 Z1413 28) 60),Z2367,(R (R Z3311 u124 124) u127 127)⟩,⟨Z715,Z1635,Z2562,Z3665⟩,⟨Z924,(R u37 Z1909 37),Z2790,Z3864⟩,⟨(R u85 Z1157 85),Z2139,(R u121 Z2943 121),Z3963⟩⟩,⟨⟨⟨Z475,Z4128,Z475,Z475⟩,Z1515,(R u63 Z2388 63),Z3418⟩,⟨Z779,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3722⟩,⟨(R u28 Z1000 28),(R u37 Z1961 37),(R u63 Z2815 63),Z3886⟩,⟨Z1214,(R (R Z2194 u11 11) u59 59),(R u121 Z2980 121),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4003,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1221,Z2224,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,Z1521,(R u63 Z2394 63),Z3467⟩,⟨Z786,(R (R Z1734 u2 2) u36 36),Z2646,Z3752⟩,⟨Z1028,(R u101 Z1986 101),Z2839,Z3900⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4032,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1288,(R u101 Z2320 101),(R Z3180 u64 64)⟩,⟨⟨(R Z587 u11 11),Z4159,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1545,Z2435,Z3561⟩,⟨Z811,(R u100 Z1796 100),Z2680,Z3786⟩,⟨(R u85 Z1068 85),(R u100 Z2044 100),Z2906,Z3925⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4071,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1340 u92 92),Z2348,Z3209⟩,⟨Z671,Z1587,(R Z2484 u108 108),Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z2753,Z3831⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2932 121),Z3947⟩⟩,⟨⟨⟨Z404,Z4115,Z404,Z404⟩,(R u85 Z1475 85),Z2373,Z3322⟩,⟨Z723,Z1646,Z2588,Z3690⟩,⟨(R u66 Z929 66),(R u101 Z1932 101),Z2796,Z3875⟩,⟨(R u85 Z1170 85),(R Z2164 u108 108),(R u60 (R u57 Z2948 57) 60),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4013,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1226,Z2230,Z3105⟩,⟨⟨(R u66 Z502 66),Z4141,(R u66 Z502 66),(R u66 Z502 66)⟩,Z1530,(R u63 Z2402 63),Z3501⟩,⟨Z791,(R u100 (R u66 Z1751 66) 100),Z2651,Z3760⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),(R Z2858 u127 127),Z3908⟩⟩,⟨⟨⟨(R u100 (R u66 Z182 66) 100),Z4040,(R u100 (R u66 Z182 66) 100),(R u100 (R u66 Z182 66) 100)⟩,(R u28 Z1299 28),Z2332,(R Z3184 u64 64)⟩,⟨(R (R Z617 u92 92) u108 108),Z1551,Z2446,Z3569⟩,⟨Z816,(R (R Z1817 u67 67) u97 97),(R u100 Z2689 100),Z3792⟩,⟨(R u21 Z1077 21),(R u100 Z2049 100),Z2910,Z3931⟩⟩,⟨⟨⟨Z335,Z4075,Z335,Z335⟩,(R u91 (R u75 Z1387 75) 91),Z2356,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z687,(R u28 Z1607 28),Z2488,Z3641⟩,⟨Z898,(R u101 Z1896 101),Z2767,Z3854⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z2936 121),Z3953⟩⟩,⟨⟨⟨Z459,Z4119,Z459,Z459⟩,(R u85 Z1487 85),Z2377,Z3331⟩,⟨(R Z746 u11 11),(R Z1653 u92 92),Z2592,Z3710⟩,⟨Z969,(R u101 Z1937 101),Z2803,Z3879⟩,⟨Z1195,Z2168,(R u57 Z2952 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4023,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1231,(R u60 Z2239 60),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z508 u73 73),Z4146,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1537,Z2413,Z3519⟩,⟨Z796,(R u66 Z1757 66),(R u60 Z2658 60),Z3764⟩,⟨(R u21 Z1048 21),Z2020,Z2871,Z3913⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4044,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1331,Z2339,Z3199⟩,⟨Z622,(R u63 Z1563 63),(R Z2460 u64 64),Z3602⟩,⟨Z821,(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨(R u21 Z1083 21),(R u100 Z2054 100),(R u57 Z2923 57),Z3935⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4085,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u60 (R u28 Z1410 28) 60),Z2362,Z3305⟩,⟨Z697,(R u28 Z1617 28),Z2541,Z3649⟩,⟨(R u66 Z921 66),(R u37 Z1906 37),Z2776,Z3861⟩,⟨(R u21 Z1142 21),Z2132,(R u121 Z2940 121),Z3957⟩⟩,⟨⟨⟨Z469,Z4125,Z469,Z469⟩,Z1507,Z2383,Z3341⟩,⟨Z774,(R Z1657 u92 92),(R Z2615 u59 59),Z3718⟩,⟨Z989,Z1958,Z2812,Z3883⟩,⟨Z1203,Z2175,(R u121 Z2977 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1256 u27 27),Z2299,(R Z3155 u127 127)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4152,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1541,(R Z2431 u127 127),Z3545⟩,⟨Z807,Z1783,Z2674,Z3780⟩,⟨(R u85 Z1060 85),Z2031,(R Z2885 u64 64),Z3919⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4065,(R u66 Z284 66),(R u66 Z284 66)⟩,(R Z1336 u92 92),Z2343,Z3205⟩,⟨Z660,(R u91 Z1580 91),Z2476,Z3613⟩,⟨Z825,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨(R u85 Z1105 85),Z2064,(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨Z395,Z4092,Z395,Z395⟩,(R u60 (R u28 Z1414 28) 60),Z2368,(R (R Z3312 u124 124) u127 127)⟩,⟨Z718,Z1636,Z2563,Z3666⟩,⟨(R u66 Z925 66),(R u37 Z1910 37),Z2791,Z3866⟩,⟨(R u85 Z1158 85),Z2140,(R u121 Z2944 121),Z3964⟩⟩,⟨⟨⟨Z478,Z4129,Z478,Z478⟩,Z1516,Z2389,Z3420⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),Z2641,Z3724⟩,⟨(R u28 Z1007 28),(R u37 Z1969 37),(R u63 Z2823 63),Z3895⟩,⟨Z1215,(R (R Z2195 u11 11) u59 59),(R u121 Z2981 121),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4005,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1222,(R u60 Z2226 60),(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u66 Z499 66),Z4136,(R u66 Z499 66),(R u66 Z499 66)⟩,Z1524,(R u63 Z2398 63),Z3488⟩,⟨Z787,(R (R Z1735 u2 2) u36 36),Z2647,Z3756⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),Z2842,Z3901⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4035,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u28 Z1289 28),Z2325,(R Z3181 u64 64)⟩,⟨⟨(R u75 Z592 75),Z4163,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1546,Z2437,Z3563⟩,⟨Z813,(R u100 Z1797 100),(R u100 Z2683 100),Z3787⟩,⟨(R u85 Z1073 85),Z2045,Z2907,Z3926⟩⟩,⟨⟨⟨Z305,Z4072,Z305,Z305⟩,(R u91 (R u75 Z1379 75) 91),Z2349,Z3210⟩,⟨Z674,(R u91 Z1591 91),Z2485,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2764,Z3833⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2933 121),Z3950⟩⟩,⟨⟨⟨Z405,Z4116,Z405,Z405⟩,(R u85 Z1478 85),Z2374,Z3325⟩,⟨Z724,Z1647,Z2589,Z3694⟩,⟨Z936,(R u101 Z1933 101),Z2797,Z3876⟩,⟨Z1180,(R Z2165 u108 108),(R u60 (R u57 Z2949 57) 60),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4017,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1227,(R u60 Z2233 60),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u66 Z503 66),Z4142,(R u66 Z503 66),(R u66 Z503 66)⟩,Z1532,Z2404,Z3505⟩,⟨Z792,(R u100 Z1752 100),(R u60 Z2652 60),Z3761⟩,⟨(R Z1040 u92 92),(R u101 Z1997 101),Z2859,Z3909⟩⟩,⟨⟨⟨(R u100 (R u66 Z183 66) 100),Z4041,(R u100 (R u66 Z183 66) 100),(R u100 (R u66 Z183 66) 100)⟩,(R u28 Z1300 28),Z2333,Z3187⟩,⟨Z618,Z1553,(R Z2456 u64 64),Z3570⟩,⟨Z817,(R u100 Z1845 100),(R u100 Z2692 100),Z3810⟩,⟨(R u21 Z1078 21),(R u100 Z2050 100),Z2911,Z3932⟩⟩,⟨⟨⟨Z336,Z4077,Z336,Z336⟩,(R (R u91 Z1389 91) u92 92),Z2358,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z692,Z1608,(R u57 Z2490 57),Z3642⟩,⟨Z901,(R u101 Z1901 101),Z2768,Z3858⟩,⟨(R u21 Z1131 21),(R (R Z2112 u73 73) u97 97),(R u121 Z2937 121),Z3954⟩⟩,⟨⟨⟨Z463,Z4120,Z463,Z463⟩,Z1496,Z2379,Z3333⟩,⟨(R Z747 u11 11),(R Z1654 u92 92),Z2593,Z3713⟩,⟨(R u91 Z971 91),(R u101 Z1939 101),Z2804,Z3880⟩,⟨Z1196,(R Z2169 u108 108),(R u57 Z2953 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4024,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1232,(R u60 Z2242 60),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4148,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1538,Z2417,Z3521⟩,⟨Z797,(R u66 Z1758 66),Z2660,Z3775⟩,⟨(R u21 Z1053 21),Z2021,(R Z2880 u64 64),Z3914⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4045,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1333,Z2340,Z3200⟩,⟨Z647,(R u63 Z1569 63),(R Z2461 u64 64),Z3603⟩,⟨Z822,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨(R u21 Z1085 21),(R u100 Z2055 100),(R u57 Z2924 57),Z3936⟩⟩,⟨⟨⟨Z353,Z4087,Z353,Z353⟩,(R u28 Z1411 28),Z2365,Z3306⟩,⟨Z698,(R Z1630 u64 64),Z2547,Z3661⟩,⟨Z922,(R u37 Z1907 37),Z2777,Z3862⟩,⟨(R u21 Z1144 21),Z2135,(R u121 Z2941 121),Z3959⟩⟩,⟨⟨⟨Z471,Z4126,Z471,Z471⟩,Z1510,(R u63 Z2385 63),Z3399⟩,⟨Z777,(R Z1658 u92 92),(R Z2616 u59 59),Z3719⟩,⟨(R u28 Z991 28),(R u37 Z1959 37),Z2813,Z3884⟩,⟨Z1204,(R Z2191 u59 59),(R u121 Z2978 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),Z3158⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4154,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z1542,(R Z2432 u127 127),Z3546⟩,⟨Z808,Z1785,(R u100 Z2676 100),Z3782⟩,⟨(R u85 Z1062 85),(R Z2034 u36 36),Z2890,Z3920⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,(R Z1337 u92 92),Z2345,Z3206⟩,⟨(R (R Z665 u69 69) u73 73),Z1582,Z2477,Z3615⟩,⟨Z827,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),(R (R u57 Z2929 57) u59 59),Z3943⟩⟩,⟨⟨⟨Z401,Z4095,Z401,Z401⟩,(R u28 (R Z1415 u27 27) 28),Z2369,(R (R Z3313 u124 124) u127 127)⟩,⟨Z720,Z1640,Z2565,Z3668⟩,⟨(R u66 Z926 66),(R u37 Z1911 37),Z2792,Z3868⟩,⟨(R u85 Z1159 85),Z2141,(R u121 Z2945 121),Z3966⟩⟩,⟨⟨⟨(R Z480 u2 2),Z4131,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1518,(R u63 Z2390 63),Z3432⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),Z2642,Z3735⟩,⟨Z1016,(R u37 Z1970 37),(R u63 Z2824 63),Z3896⟩,⟨Z1216,(R (R Z2196 u11 11) u59 59),(R u121 Z2982 121),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
