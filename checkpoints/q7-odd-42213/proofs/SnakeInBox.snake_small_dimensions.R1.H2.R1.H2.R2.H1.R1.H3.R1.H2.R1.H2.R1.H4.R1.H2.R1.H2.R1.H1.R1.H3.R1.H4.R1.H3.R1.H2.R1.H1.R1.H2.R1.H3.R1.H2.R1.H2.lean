import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309947) (lf 155653) (lf 155653)) (lf 88521156264080) (lf 499761) (lf 1957999)) (node (node (lf 110510650499207) (lf 13422362654) (lf 110510650499207) (lf 110510650499207)) (lf 97318121824421) (lf 972891882211819656) (lf 16980598971)) (node (node (lf 46730922074131) (lf 125356540198966) (lf 46730922074131) (lf 46730922074131)) (lf 26941189333009) (lf 102762974726246480931749908) (lf 3522847)) (node (lf 10330573015638421438472) (lf 136901614297269) (lf 6913040483) (lf 3539273))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 55531042054213) (lf 958547)) (node (node (lf 15944059559941) (lf 1335363) (lf 15944059559941) (lf 15944059559941)) (lf 1433773) (lf 7315529805) (lf 1958079)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 66526426882133) (lf 3162411)) (node (lf 7969822190145161560200) (lf 3959840795) (lf 125909249589412) (lf 3359063))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 8412670172896167502018) (lf 1859763)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 5436465223) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 15772319828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363716796102272647188) (lf 14564270233) (lf 3424565)) (node (lf 51131384602653) (lf 8389107765) (lf 66527500755045) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 13087506460) (lf 22541129293831) (lf 22541129293831)) (lf 127004935774343) (lf 109964519030918) (lf 7986798679)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3154436111) (lf 1728595) (lf 3227927)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 11437260579116744491030) (lf 14832804045) (lf 3440961)) (node (lf 10551816850933027127318) (lf 1135011022429847708) (lf 1925347) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 417827) (lf 1597507) (lf 1958119)) (node (node (lf 84122371432581) (lf 15435874334) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 745549) (lf 8389615677)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 3288702993) (lf 990910679573217428) (lf 3326245)) (node (lf 101715631349911) (lf 101716973658265) (lf 1876069) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 9664380944) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 974899)) (node (node (lf 9887797121270329483268) (lf 14227767331) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433763) (lf 7315628109) (lf 3162371)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3326251)) (node (lf 50029859676187) (lf 12685107355) (lf 57731273252903) (lf 3490135))) (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 8412670172895966150788) (lf 8121131109)) (node (node (lf 43433863667727) (lf 100066832859176) (lf 43433863667727) (lf 43433863667727)) (lf 15906250925) (lf 1712209) (lf 3178761)) (node (node (lf 17044108140563) (lf 15435874390) (lf 17044108140563) (lf 17044108140563)) (lf 103916265447573) (lf 8255152219) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 68723570810925) (lf 66527500754985) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 125354795368476) (lf 13745036271621) (lf 13745036271621)) (lf 8486285992611741450374) (lf 40136939708425) (lf 13872496543863466164312)) (node (node (lf 1812127763) (lf 12080300084) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122137102) (lf 6107619411) (lf 3408153)) (node (node (lf 100615582834835) (lf 16912449643) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503480342) (lf 14832738461) (lf 3178821)) (node (lf 18144022470681) (lf 4228309039) (lf 68726792429613) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3342721) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 811075) (lf 16040960177)) (node (node (lf 92919001391241) (lf 16912449566) (lf 92919001391241) (lf 92919001391241)) (lf 828759099802173576) (lf 876635) (lf 68726792364093)) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (lf 11879702673) (lf 12618104419557713788998) (lf 3309863)) (node (lf 101715094446217) (lf 833265998702641304) (lf 107598678076773038304280612) (lf 3211601))) (node (node (node (lf 11074117765) (lf 10200793112) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 125907840344261) (lf 811091)) (node (node (lf 112709673787525) (lf 15301640227) (lf 112709673787525) (lf 112709673787525)) (lf 1925307) (lf 14027432077) (lf 3252619)) (node (node (lf 117108525703317) (lf 13422649416) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 66526426767385) (lf 3440943)) (node (lf 10470252690) (lf 1548349) (lf 108203214755541699262988326) (lf 3178845))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 88858040197222780681601030) (lf 56630687899719) (lf 8389566549)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 14027432137) (lf 3195149)) (node (node (lf 30238650343447) (lf 16912449622) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 1810525) (lf 3522871)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 57731139051561) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 16711876792)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 116562394103954) (lf 3244315)) (node (lf 1253401) (lf 105015642742935) (lf 139103053717661) (lf 3342661)) (node (lf 2214846489) (lf 34638307647519) (lf 15906676909) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 1859779) (lf 15973613744)) (node (node (lf 7379454317793297612932) (lf 12080930868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876589) (lf 15705145538) (lf 139105000063164)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 12618104419557713690646) (lf 3424553)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 107598678076773038304034852) (lf 3424597))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 125907571875973) (lf 2056419)) (node (node (lf 112710479093893) (lf 1925155) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 15906611405) (lf 3326211)) (node (node (lf 99516339626117) (lf 14227783764) (lf 99516339626117) (lf 99516339626117)) (lf 29140480991253) (lf 136903762026697) (lf 3277107)) (node (lf 33537051025429) (lf 68723570860085) (lf 130857387704486) (lf 3318163))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 56630687883271) (lf 7852433461)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719399) (lf 1712329) (lf 3391763)) (node (node (lf 47832447000599) (lf 136354743648356) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 68725718556749) (lf 3162431)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 876643) (lf 3178861))) (node (node (node (lf 79791760533807327459983364) (lf 12080021534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929636) (lf 972891882211819716) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 102762974726248130400632900) (lf 3522845)) (node (lf 84628054144109948558278664) (lf 855785096552431766) (lf 1777873) (lf 3375433)) (node (lf 2214797329) (lf 105015844192430) (lf 139104127590605) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3342715) (lf 548869) (lf 548869)) (lf 1335331) (lf 499745) (lf 61029808201775)) (node (node (lf 92919001325703) (lf 14227767326) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 972891882211803272) (lf 2056379)) (node (node (lf 46731190509587) (lf 126456051843126) (lf 46731190509587) (lf 46731190509587)) (lf 3288719377) (lf 102762974726248130400518164) (lf 3178789)) (node (lf 88520954929301) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 46734143692805) (lf 958515)) (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 1417379) (lf 6241755205) (lf 16779165886)) (node (node (lf 99516071190675) (lf 16644595832) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 48934106603545) (lf 3195179)) (node (lf 1269787) (lf 8254873627) (lf 1062975421309026468) (lf 3408215))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 7822338331541218279556) (lf 1728691)) (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 90673421238059478307602444) (lf 7449747535) (lf 3522821)) (node (node (lf 7822122132367603810436) (lf 136353669906516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93091568025196665124454420) (lf 16711884953) (lf 3473717)) (node (lf 51129237020685) (lf 4094009373) (lf 57731273498697) (lf 3375461))) (node (node (node (lf 22541666164743) (lf 109961632350236) (lf 22541666164743) (lf 22541666164743)) (lf 127005875364007) (lf 126457193447558) (lf 7986798647)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 5839167571) (lf 3277079)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578662) (lf 16980353237) (lf 3473729)) (node (lf 10551816850933027127310) (lf 1564735) (lf 2056427) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 811043) (lf 565315) (lf 16040911023)) (node (node (lf 92919001325701) (lf 876574) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802173604) (lf 876621) (lf 68727732019293)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 972894631594852500) (lf 3162407)) (node (lf 119307280507017) (lf 136901614280873) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (lf 88255274414894044026257412) (lf 97926681079912863791333380) (lf 1007715)) (node (node (lf 9887797121271134814221) (lf 14228414548) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1532079) (lf 14027432133) (lf 3187075)) (node (node (lf 117110136283283) (lf 13422477384) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 66526426865737) (lf 3391789)) (node (lf 10404368998033204142098) (lf 16845873339) (lf 56631493189671) (lf 3539287))) (node (node (node (lf 10134560903) (lf 10201423896) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 1630279) (lf 8121131093)) (node (node (lf 9961593105863934074886) (lf 11274838056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992677) (lf 44535388905489) (lf 3211529)) (node (node (lf 30238247673875) (lf 876630) (lf 30238247673875) (lf 30238247673875)) (lf 101716973625493) (lf 6241869851) (lf 3408183)) (node (lf 85837127663781805736230924) (lf 68723570810909) (lf 57731273269289) (lf 3539301))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 57729259986953) (lf 2040024)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 5839151123) (lf 3473689)) (node (node (lf 100615582834823) (lf 16913358972) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730988573316399126) (lf 16980353181) (lf 3227973)) (node (lf 18144022470673) (lf 4228309023) (lf 13429788191944845393964) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 1614019) (lf 15973843152)) (node (node (lf 110511187435657) (lf 11274616867) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802157192) (lf 12175328519692063703106) (lf 114852565098911132447113276)) (node (node (lf 29139004465157) (lf 704579) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 12617969311018801217558) (lf 3326247)) (node (lf 119307280490633) (lf 1116994424628641944) (lf 107598382910851810972958756) (lf 3342673))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 112713432342661) (lf 811059)) (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 14832738501) (lf 3260675)) (node (node (lf 99516071190661) (lf 15772221512) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 14564368585) (lf 3522863)) (node (lf 12483526811) (lf 4094124085) (lf 108203214782563847118569510) (lf 3195229))) (node (node (node (lf 11208351879) (lf 10469228572) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 47833655336967) (lf 8389566517)) (node (node (lf 82209907429036952849072140) (lf 11274993704) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 1712333) (lf 3244301)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 828761849185206420) (lf 68725718605909) (lf 3522875)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 66527500509225) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 286750) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 99135754527527676485877768) (lf 16711876792)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 1744981) (lf 3391773)) (node (lf 18143619768341) (lf 855785096552530086) (lf 139103053652125) (lf 3162439)) (node (lf 2214846481) (lf 11732412989545260630046) (lf 16980484301) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 1613893) (lf 15839396016)) (node (node (lf 7379454317793767399558) (lf 12214255651) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 483375) (lf 1679437) (lf 139104999932092)) (node (node (lf 83417800140907063963435012) (lf 15435874371) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 797232803100295312) (lf 12618104419007622332438) (lf 3457321)) (node (lf 7969822190145161576596) (lf 8254890043) (lf 130307497435301) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 100065759117336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 125908377247941) (lf 2056403)) (node (node (lf 112711552966797) (lf 1335403) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 14832738445) (lf 3350935)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (lf 11363464594523139899412) (lf 119311307448473) (lf 3309875)) (node (lf 51129237069845) (lf 68723570860061) (lf 127008761233574) (lf 3514795))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 98531217785703672605851654) (lf 8121147495)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 14027399313) (lf 3178773)) (node (node (lf 30238650327059) (lf 138553766936676) (lf 30238650327059) (lf 30238650327059)) (lf 34638307680279) (lf 51132995575837) (lf 3350935)) (node (lf 34636696870935) (lf 139100905906333) (lf 1007723) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 12214255646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 8255135803)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 16040452239) (lf 102762089264516544363790356) (lf 3359007)) (node (lf 10330573015638421454868) (lf 855784546461073558) (lf 1777825) (lf 3408201)) (node (lf 10805813401) (lf 4228358177) (lf 139104127590573) (lf 3162491))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 401441) (lf 1648378493627318350)) (node (node (lf 110511187370119) (lf 704542) (lf 110511187370119) (lf 110511187370119)) (lf 101716705222823) (lf 647245) (lf 2072701)) (node (node (lf 46732801122323) (lf 12214689846) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 121510330671253) (lf 3227941)) (node (lf 119307280507029) (lf 136901614297257) (lf 15504023779) (lf 3195211))) (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 55531042086981) (lf 974947)) (node (node (lf 42333143965709) (lf 13422362659) (lf 42333143965709) (lf 42333143965709)) (lf 1532077) (lf 7315497029) (lf 1024121)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 66526426882121) (lf 3244331)) (node (lf 17044376608787) (lf 94905178124558541550665754) (lf 129757741613220) (lf 3424599))) (node (node (node (lf 4764917767) (lf 10201251864) (lf 4764917767) (lf 4764917767)) (lf 56628003282983) (lf 8412634141899923931268) (lf 137454121795762)) (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 11879686309) (lf 7449731143) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 138552693194836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363716799950764670996) (lf 136903761928345) (lf 3506485)) (node (lf 51131384569877) (lf 8389107757) (lf 57731273498665) (lf 3391845))) (node (node (node (lf 40133852209159) (lf 116558702215196) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 1646665) (lf 7986667575)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 4228243471) (lf 6107603027) (lf 3293463)) (node (node (lf 47832446984199) (lf 16643981419) (lf 47832446984199) (lf 47832446984199)) (lf 11437512784544503578646) (lf 14832803997) (lf 3522881)) (node (lf 10551816850933027094542) (lf 4228341815) (lf 1941613) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 581699) (lf 1958063)) (node (node (lf 110511187370117) (lf 1925150) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 745551) (lf 8389501021)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 11215841098488869093392) (lf 990909030104334484) (lf 3211559)) (node (lf 88520954912905) (lf 136901614280857) (lf 57731139018789) (lf 3342667))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 97926681115943859833552900) (lf 1007699)) (node (node (lf 9887797121271134789636) (lf 704547) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925295) (lf 14832771277) (lf 3195139)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 48933972287513) (lf 3457325)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 108203214782563847118798918) (lf 3359067))) (node (node (node (lf 11208302727) (lf 15771828248) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 47834058006599) (lf 8121131061)) (node (node (lf 96216999387271) (lf 13087604776) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 1513254010252525584) (lf 3227913)) (node (node (lf 47830433718291) (lf 1925206) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 8255135771) (lf 3473719)) (node (lf 103914654638229) (lf 95509714816837451367415836) (lf 66527500738633) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 10469859356) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 99135754527527676485877828) (lf 2039992)) (node (node (lf 82814444134824463330082835) (lf 126455917625396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 6107586579) (lf 3490073)) (node (node (lf 83573018345606) (lf 138555109113976) (lf 83573018345606) (lf 83573018345606)) (lf 105015777091751) (lf 139103053717709) (lf 3260741)) (node (lf 2214846493) (lf 4228243487) (lf 16980484325) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 9663922192) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 1630403) (lf 15973843120)) (node (node (lf 110512261177481) (lf 11275624488) (lf 110512261177481) (lf 110512261177481)) (lf 385069) (lf 1679555) (lf 139105067049149)) (node (node (lf 46731190509573) (lf 1597526) (lf 46731190509573) (lf 46731190509573)) (lf 11879686313) (lf 12618104419557713788950) (lf 3375401)) (node (lf 119309428007061) (lf 1116994424494424216) (lf 107598678058756990325784612) (lf 3375445))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 125908377215173) (lf 679987)) (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 15906480325) (lf 3293443)) (node (node (lf 117108257235077) (lf 136352864600136) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 16711885013) (lf 3211569)) (node (lf 12483518610) (lf 4094124061) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 88859811120685952352403462) (lf 56629748359175) (lf 7852564565)) (node (node (lf 82209907429036952849072136) (lf 125355600674856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488437388) (lf 14027432081) (lf 3326223)) (node (node (lf 30238247673863) (lf 15301697636) (lf 30238247673863) (lf 30238247673863)) (lf 846776247694688404) (lf 51133398294557) (lf 3244349)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 893035) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 1335326) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128487) (lf 99135754527527676485861384) (lf 2056315)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 51133264076869) (lf 3440925)) (node (lf 13745439023113) (lf 855785096552530070) (lf 1810649) (lf 3227975)) (node (lf 2214830105) (lf 12819325111) (lf 16980484269) (lf 3473785)))) (node (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 46734412161093) (lf 974965)) (node (node (lf 7379454317793767399556) (lf 12215148598) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 876603) (lf 5436448837) (lf 139104060407996)) (node (node (lf 83418980732527781374738436) (lf 15436636262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 1777753) (lf 3506473)) (node (lf 7969822186296669536392) (lf 4228341811) (lf 129757741859012) (lf 3490133))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 117111747289221) (lf 2056371)) (node (node (lf 774704907479523460) (lf 1925283) (lf 774704907479523460) (lf 774704907479523460)) (lf 3020201997) (lf 15906480269) (lf 3416479)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950764785700) (lf 136903762026649) (lf 3375413)) (node (lf 51131384569883) (lf 4094074925) (lf 130857387475110) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 98531217821735768159698950) (lf 8121147479)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 14027399313) (lf 3277077)) (node (node (lf 47830836371475) (lf 15435915366) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 68725718556701) (lf 3375425)) (node (lf 34636696838159) (lf 851282596235411612) (lf 1941739) (lf 3342701))) (node (node (node (lf 79791760605869319544422404) (lf 548894) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 10920940892388331929608) (lf 936859236700815496) (lf 13946297033705294348346)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 102762974726248130400632852) (lf 3440927)) (node (lf 10330573011789929414664) (lf 101717107974313) (lf 120960776274080) (lf 3457353)) (node (lf 10805813393) (lf 516157) (lf 139104127393965) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (lf 319523) (lf 1441185969645944864) (lf 1648378493627121710)) (node (node (lf 110512261111943) (lf 15301640222) (lf 110512261111943) (lf 110512261111943)) (lf 101716705222821) (lf 630851) (lf 8389615709)) (node (node (lf 15944596496389) (lf 136351656640566) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 990910679573217476) (lf 3309861)) (node (lf 88520954929289) (lf 136901614297241) (lf 8634112179769926238370) (lf 3244363))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (lf 88253503491431971867082756) (lf 55531042021381) (lf 974931)) (node (node (lf 9887797112474236461060) (lf 13423108168) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1925293) (lf 5167947789) (lf 25770819704)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 48934106505241) (lf 3309867)) (node (lf 32437673631771) (lf 12819341499) (lf 1892455) (lf 3473751))) (node (node (node (lf 4765048839) (lf 125354526933016) (lf 4765048839) (lf 4765048839)) (lf 30239321546759) (lf 8412670170696942895236) (lf 8389599349)) (node (node (lf 43432789811215) (lf 98967321215016) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 5302181903) (lf 3383707)) (node (node (lf 1237015) (lf 15301640278) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 1117012018828214424) (lf 3522869)) (node (lf 85837127663781805736280084) (lf 8389107741) (lf 66527500755017) (lf 3457381))) (node (node (node (lf 40134925950983) (lf 10469687324) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 48933166964805) (lf 2039929)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 5704933395) (lf 3375385)) (node (node (lf 84022336846697872777953286) (lf 16644923512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437512780695877238806) (lf 16980353229) (lf 3547567)) (node (lf 1318945) (lf 4228341791) (lf 68726792429645) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 680003) (lf 16040911023)) (node (node (lf 110512261111941) (lf 16643981342) (lf 110512261111941) (lf 110512261111941)) (lf 828755251310133384) (lf 876623) (lf 8389369917)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 11879702697) (lf 990910679573102740) (lf 3227943)) (node (lf 101715631349909) (lf 136901614182553) (lf 107598678076773038304280644) (lf 3178833))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 117111747322053) (lf 1007667)) (node (node (lf 86321394720901) (lf 1335382) (lf 86321394720901) (lf 86321394720901)) (lf 1532067) (lf 15906513101) (lf 3227907)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 66526426865689) (lf 3522861)) (node (lf 10404369013426501148690) (lf 9224227824150620029082) (lf 108203214782563847118798886) (lf 3391835))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 56630151028807) (lf 8389566565)) (node (node (lf 11678113926) (lf 109962437656616) (lf 11678113926) (lf 11678113926)) (lf 15906218149) (lf 14027432137) (lf 3326217)) (node (node (lf 17044108140551) (lf 16643981398) (lf 17044108140551) (lf 17044108140551)) (lf 846777897163571364) (lf 12765696388745191374874) (lf 3506487)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 66527500738601) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 136349911810076) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 99135164195684672269221896) (lf 16711876792)) (node (node (lf 10134659219) (lf 12080472116) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 14295916691) (lf 3522841)) (node (lf 100065692762246) (lf 105015777091735) (lf 121510330736797) (lf 3293509)) (node (lf 18144022437905) (lf 34638576148511) (lf 15906676941) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 1728707) (lf 130857723101360)) (node (node (lf 110512261243017) (lf 12080021539) (lf 110512261243017) (lf 110512261243017)) (lf 483373) (lf 1925325) (lf 139105000063196)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 11879686289) (lf 103367511405016791359471638) (lf 3408169)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 107598678076771388835266596) (lf 3391829))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 117111478853765) (lf 111830139851395718072385586)) (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 13758931085) (lf 3318163)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 14564368537) (lf 3309873)) (node (lf 1286173) (lf 8389107771) (lf 130857387704518) (lf 3342685))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 56630687948871) (lf 7852564533)) (node (node (lf 97317584773257) (lf 126455112319016) (lf 97317584773257) (lf 97317584773257)) (lf 1433647) (lf 14027432081) (lf 3522833)) (node (node (lf 47830433718279) (lf 15772450916) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163456660) (lf 68725718605853) (lf 3309885)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 909419) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 11274616862) (lf 40134926082057) (lf 40134926082057)) (lf 10920688686960707141640) (lf 119311039013063) (lf 8389615707)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 51132995510293) (lf 3490077)) (node (lf 10330320810210796666888) (lf 828762948696850582) (lf 1810593) (lf 3342663)) (node (lf 2214830097) (lf 12819292335) (lf 15906480301) (lf 3506553)))) (node (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 55530505183301) (lf 958563)) (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 6241787981) (lf 16846282943)) (node (node (lf 83418980840616371454885892) (lf 1925187) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691421747) (lf 48934106603593) (lf 3522857)) (node (lf 7969822190145161576584) (lf 8254906427) (lf 129757741858980) (lf 3539285))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (lf 8412490009117514285188) (lf 125908377182341) (lf 1859795)) (node (node (lf 918828892453707908) (lf 16643981347) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 117110136283269) (lf 14227955796) (lf 117110136283269) (lf 117110136283269)) (lf 11363716799950764785684) (lf 16711885001) (lf 3391797)) (node (lf 51129505521685) (lf 4094074909) (lf 1071983720075411622) (lf 3309923))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 127007083520135) (lf 8121147447)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 1712273) (lf 3211543)) (node (node (lf 47832446984211) (lf 15772467302) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 12839492372788972978204) (lf 3408193)) (node (lf 86440483642843358226989070) (lf 1135011022429913260) (lf 1958123) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 1597470) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 972888033719779464) (lf 2072827)) (node (node (lf 29138736029715) (lf 12214517814) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 102762974708232082422267924) (lf 3490079)) (node (lf 10330573015638421454856) (lf 101717107974297) (lf 1859683) (lf 3490121)) (node (lf 10805780625) (lf 4228259873) (lf 9298226494919463764140) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a33ec5db0cf9 0x8de09c823707aa 0xd5a4b7c32b06e9 0x14524b8c1390462) (w 0x20243e2497389c6 0x1464313851292eb 0x146636387a10a27 0x25e60bf89778dce)) (q (w 0xc7c32c8111067d 0x25f640787a092f7 0x18cc1b3497f8ef2 0x1b043e9874f0b62) (w 0x144c3d387a90d7e 0x199422885cb0492 0x260640787488d7f 0x5ec1b289838dce))) (q (q (w 0x201a4c2c111063e 0x19042dc49879012 0x564291817a9313 0x7641d481b49317) (w 0x25f4373498d83a2 0x149c0bf8515131f 0x18d428a499180e6 0x18ec28449938c52)) (q (w 0xc7c1b249958d2e 0x19fc34b499782c6 0x138c28f84fc9333 0x26760b185169337) (w 0x267e27186650a3e 0x268609f84370a15 0x18841df8109067d 0x266447a49a38c6a)))) (q (q (q (w 0x269e2c085ac934b 0x23cc472853911cd 0x150c2a089349353 0x213c29f88409357) (w 0x202437949ad9356 0x26be09b85088de7 0x26c63d0880f0f29 0x26624d9c8090ebd)) (q (w 0x19fc34d49b58bda 0x26e64d884fe936f 0x192c29089bb8a22 0x1f9c31b49bd89c6) (w 0xe3446d47e78d8e 0xf5c34d49bf8712 0x14dc49449c18cfe 0x1fcc3a049c38a82))) (q (q (w 0x1f4c3f287a68e83 0x271e4c0873c938b 0x1cfa4e4c8090f2d 0xcec4e5c4071366) (w 0x15341d181ae939b 0x15363f987988747 0x1bd60e585010dea 0x22023ccc42f0a0d)) (q (w 0xe3c47949cf8a82 0x1a624e8c9bf118e 0x19744de49d38cfe 0x27561c58672937b) (w 0x1d7236fc6df02cd 0x1d041a249d79302 0x273420386230ec2 0x216c09b88648e83))))) (q (q (q (q (w 0xb941708362939b 0x2766217850e85cb 0x15f24edc74906c5 0x150443149dd89b2) (w 0x278618f834093bf 0xcee1a286230675 0x1b921a2c5ed0d39 0x1b0437b46b78d6e)) (q (w 0x251409b88f48d83 0x1c9c3dc878a8dcb 0xd4237bc29f0926 0xd5a4f1c12b065e) (w 0x188428149e5845a 0xec434d44fb89f6 0x1aec39445038aa2 0x20243f84729853e))) (q (q (w 0x16c14749e78e7e 0x27ae319859493d3 0x1b824f6c3d90d35 0x4c447346e18fda) (w 0x237a4e6c9cd025e 0x23224f7c8c70706 0x27be4f7838906fe 0x27c642c838310b9)) (q (w 0x27ce23f84ab0901 0x1cfa4fac2c50565 0x248c00c49f79012 0xe0c48249239182) (w 0xe3c48349f991b2 0x17cc34e49fb8706 0x1eec3a249fd8ae6 0xd04500c79d13ff)))) (q (q (q (w 0x1f943cd4a0389fe 0x165427f8a058f8e 0x15bc094850e940f 0x19fc4f6456f885e) (w 0x282e1ec83509413 0x1402506c3f50565 0x1e72507c3430c6a 0x19645014a118f76)) (q (w 0x28561c5866c9427 0x285e106820f051d 0x1fc250cc5e50d39 0x1f3250dc4ff1392) (w 0x287e3e18a1d901e 0xa7a510c63509fd 0x158c4db47278e4e 0x28962b589ec9447))) (q (q (w 0x1262513c4b50c25 0x186a514c57d0966 0x62515c5f5062a 0x227243fc87510fe) (w 0x28b6107821106ee 0x19aa505c32b1415 0xe344734a2f8a3a 0xe0441d4a319086)) (q (w 0xe3446f4a339072 0x201a519ca33070e 0x4b40d048079366 0x1c643f98760946b) (w 0x146c36287aa8e33 0x10d42d047618ea2 0x28e631a833e946f 0x204a29cc5390cd5)))))) (q (q (q (q (q (w 0x1fb43574a3b80ea 0x28fe0028725147b 0x29061e883d70565 0x124c0028a3d0f0d) (w 0x290e18f833c947b 0xd4a522c7ed0f0d 0x20243bd4a478656 0x17e42cf4a498f2e)) (q (w 0x293618f83629497 0xaca527c0b501b5 0x1ae2528c3d307b6 0xcbc07c46b98d76) (w 0x13e4318858e8d77 0x1af635e87970f8a 0x1ea23e2c3310c89 0x29563a78a538f76))) (q (q (w 0x25ba52bc3310565 0x296641d88391466 0x296e10e85d10b29 0x297627186650a21) (w 0xb2630c82c90c25 0x17fa4cbc665132d 0x186252fc6130592 0xa141334a6188ee)) (q (w 0x1a0c159426785d6 0x299652a836694c7 0x1bba3bfc7bb0efd 0x108427c46ef8d8a) (w 0x29a6085885a94cf 0x122a6c54d1015 0x276a357c6b10d5e 0x1ba40c046b18d8e)))) (q (q (q (w 0x21a421088629017 0x29ae264861293b7 0x185430c84af0bfd 0x1dc2e8847094db) (w 0x239421088ea94df 0x240421088fa94e3 0x98c52b837494e7 0xe42234a75841e)) (q (w 0x29e6195834e94ef 0x1d4238fc6c50e3d 0x96c15947518d8a 0x29f608889e094f7) (w 0xa7a362c6c50e8d 0x42c0c04747947e 0x29fe1c08a46947f 0x11c2392c725053d))) (q (q (w 0x1e1c2494a8180ee 0xf541e782b28f0f 0x27b431e83549507 0x20243744a8587b2) (w 0x25d43bd473f8e7e 0x2a260858862950f 0x262545c03506a1 0xb2c1a84a8d805a)) (q (w 0x19640888340951f 0x1df63f2877c9523 0x13fa534c11114d1 0xe0453c4a939492) (w 0x2a5e1c0896e952b 0x1ba254cc5fb0b3d 0x2a7627f8a9b9392 0x1aa635586a90009))))) (q (q (q (q (w 0x1c6a355c3810cd9 0x2a7e375871b8fca 0x145a550c44b0a21 0x5644c58aa3931e) (w 0x145a552c4e30cca 0x51c2894a6594ca 0x2aa63628a90954f 0x5ea531c5e314c5)) (q (w 0x2ab627e8aab9536 0x2a42557ca9b09f9 0x13e2558c2050412 0x5540bf4ab38836) (w 0x19941f58368956b 0x2ae633f86a2956f 0x1e5a133c20f04cd 0x18a41b049b39366))) (q (q (w 0x54c43d436186d2 0x2aee036818086d3 0x145a55ec43f0b41 0x188428b4abf8c6a) (w 0x8742e8827a9583 0x1b1c3a483669587 0x1d2605980de8d8f 0x27fe37689ff067d)) (q (w 0x54c4404ac58c3a 0x2b2621f850e958f 0x2b2e27783330c89 0x1662566c80f0ef1) (w 0x19c2567c7bb0f92 0x15143394ad18a7a 0x2b56407871495a7 0x20b22a2c5450cd5)))) (q (q (q (w 0x1994532482d8616 0x2b5e1f58a4c94cb 0x68256cc3a907bd 0x295428b4adb812e) (w 0xdae332836b15bb 0x19aa56fc2cb07c1 0x2984230453d8a7a 0x16c13384150cd6)) (q (w 0x239c29188e884cf 0x271c19f4a619072 0x2b8629f866a938f 0xb22133c5b504cd) (w 0x298c335846108ee 0x99c131836d0d46 0x16d402d8415041e 0x12d42cf42678cda))) (q (q (w 0x106c2874ae38b42 0x2b9e38f827895cb 0x1642574c80f0f85 0x1852575c3410c66) (w 0x33a576c619095e 0x148c5524aef85ea 0x2bc603b827c954b 0x2bce00a801102d9)) (q (w 0x19ba57ac10b10b9 0x157427e4af78a6a 0x2bee26d847a95f3 0x2bf60d381a90ded) (w 0x2bfe004800702d9 0x2a52524ca4908e9 0x13f2545c32b1516 0x2092580c9731362))))))) (q (q (q (q (q (q (w 0x5e2581c07700e2 0x195427f4179955e 0xcb411f834e955f 0x20243e74b05854a) (w 0x16402d8376960f 0x2c2e54384709613 0x11c2586c039047d 0x16142dc4b0f92fe)) (q (w 0x2c4e026819e9623 0x266c58ac9b10a2d 0x138c33084510a3e 0x68401683529337) (w 0x1f542d84b178266 0x1ea63d486330f76 0x45c1e5855d141d 0x145c3d4836a941f))) (q (q (w 0x133c2be436b8cc2 0x1a4a58cc5670f53 0x2c6e280854d8a9a 0x71a58eca050b1d) (w 0x179434c4b1f8352 0x1f4e3f287d29643 0x13fa583cb070f2d 0x11942718a710a3e)) (q (w 0x2b5656a87cc9647 0x1d1a592c08d1469 0x69c0d280c3018a 0x30e0f581e103ca) (w 0x1e72593c79509f1 0x1d0c507479d959e 0x51c1bb4a0f8f36 0x1f1e3f287c6959f)))) (q (q (q (w 0xd4c1a883a715bd 0x2ca631e835095bf 0x13fc2a880fb0d36 0x2c842cc4b2b89f2) (w 0xd5c1a882150c7a 0x2cb613183729643 0x1652597c97d0fdd 0x17b434c4b318836)) (q (w 0x2ba657487a09667 0x114421085170b2a 0xbb44fa4b358b02 0x4bc57c886e93eb) (w 0x16ea59bc65101f6 0x18e43514b39809e 0xd3a59ec5bf1677 0x19041a94b3f8c82))) (q (q (w 0x1ae635c80049683 0x71c0e580a315f9 0x9941bb4b4383d6 0x2d1e228836a968b) (w 0x14425a4c4510b65 0x1e5e3cb88090f46 0xf82506c3f71419 0x8ec1a94b4b8556)) (q (w 0x2d3e30086a2969b 0x13fc27c81bb03c1 0x203c3f987950dfa 0x108428a87a10f4a) (w 0x1bf632a84e30a3e 0xfdc35182f706e5 0xbcc1bb47a18cfe 0xaca3d2c32b12de))))) (q (q (q (q (w 0x2d461eb83d10f42 0x2d4e34087a50565 0x16ba5aac5e50c2d 0x117c2404b578b02) (w 0x2a3e547835296b3 0x2d6e004800702dd 0x25ba3b2c7670ec9 0x137c0714b5d941a)) (q (w 0x2d862c085b096bf 0x7b437e4b6388a2 0x2d8e3308b6296cb 0x1a8a5a8c32b16a1) (w 0x13642404b6794c6 0x13402980d896d3 0x2dae293893481b3 0x1f363e68acd08e1))) (q (q (w 0x25ca566c05706e5 0x1fcc3e84b6d8a3e 0x14842718af88fa3 0x150c33747f38c8e) (w 0x2dc62b1850896df 0x2dce32c811715f1 0x142a580c4e31601 0x11442884b75805e)) (q (w 0x1c063b3870096ef 0x2da23cec79d09f1 0x29143b54b7988be 0xd4a522c42b0926) (w 0x190c2fa85ed161a 0x158c4d7850f132a 0x2422586c1370a6e 0x168a5bdc89102c6)))) (q (q (q (w 0x256a5bec6970c72 0x5ba5bfc9370842 0x8fa0b7c32b065e 0x2bba5c0c031059a) (w 0x8345c04aef80a6 0x118e20a84629703 0x11822c3c4190b0d 0x104c2204461882a)) (q (w 0x13c620b84f08883 0x110a224c4130891 0x104c22244438826 0x111e2098446888b) (w 0x9a2135c20f04d5 0x17742ff4269841e 0x8fe106823e8bff 0x29da11ec20d0479))) (q (q (w 0x8344fa4a778826 0x17ae2ea85ea93eb 0x952128c20704a1 0x81c1294255840e) (w 0xca6104832884a7 0x10aa216c40b0859 0x103422e442b8816 0x116e206845a88bb)) (q (w 0x181a113c205044d 0x102c21446078bae 0x18162eb86048853 0x8a22c1c5d90b05) (w 0x8141154229840a 0x278632689e08457 0x2a2a53ec65914f9 0x170c5b14a8b8702)))))) (q (q (q (q (q (w 0x296e32b8a5a96c7 0x2be255bc163156d 0x19445074af98ca2 0x28a62098a28941f) (w 0x2cd2582c2af1609 0x1ad40024b358cc2 0x1ab635680048d6b 0xa2002c6b30009)) (q (w 0x1b6407640298d86 0x1ace390829e81db 0xb0a14fc723053d 0x1cb416146c38e56) (w 0xb0e39782c28db3 0xba2390c73105d1 0x1ce419442e98e66 0xca639d83288e47))) (q (q (w 0x124a1d2c7530749 0x1e14249472b8f06 0x1cbe3c484928e5b 0x124a398c78b0925) (w 0x1eb42a744938f1a 0x153e3d7854e8e67 0x160a39cc7c10b05 0x1ef42c1473b8f7e)) (q (w 0x1d4e3f486368b07 0x19f231bc7eb0c6d 0x200433e47839006 0x19f63fd867c8f0b) (w 0x1cca37dc80f0df5 0x20240764733901e 0x1b0e40486c281db 0x1d4a2a7c8090a9d)))) (q (q (q (w 0x1f9436c47539012 0x1bb63dd86ec8db3 0x1be237fc7bb0dfd 0x1d9c36b46f98ece) (w 0xa63b380288daf 0xba2161c7670585 0x1d9c1d242e98ece 0x1d663fe8758874b)) (q (w 0x1dca385c7fd0e15 0x1ff435947678ffa 0x1cae3fe872a8d67 0x19f22c1c7fd0b05) (w 0x1ffc368467d8ffa 0x1dce3ff87b28da3 0xa7a356c7ff0d59 0x1ffc396429f8ffe))) (q (q (w 0x1b363f686cc8e5b 0x1c3a382c7ed0e09 0x1fb43b5470f8fda 0x1dd63f687748ed7) (w 0x123b6c7e10ed9 0x1f8439740058fc2 0x1dbe3dc876e8e5f 0x1cc235ac7b90d69)) (q (w 0x1d6c36a47318f72 0x1c263ad87088dab 0x1b3a389c75b0e25 0x105c00c46cf8eb6) (w 0x104e2098018882f 0x623adc89f0031 0x105400c44098812 0x106620c8018882b))))) (q (q (q (q (w 0x6224ac4950031 0x246400c4789919a 0x1e3648680188f17 0x623d6c9110031) (w 0x245400c47af924e 0x1ee647c80188f67 0x623ddc91d0031 0x238c00c47bd907e)) (q (w 0x1f0641180188f7f 0x126200cc8610031 0x228c24c4017802e 0x3600684988fc3) (w 0x1f82009c0130931 0x84c2c34499917a 0x1d6e101875a8b0f 0x1062204c8a10811))) (q (q (w 0x82c39c44198426 0x1cee105873a8e73 0x1e222c1c20b0b05 0x22cc3c54789912a) (w 0x1e36453878c8f17 0x1eba3d6c8ab0f59 0x22bc3d947af918a 0x1ee644e87b88f67)) (q (w 0x1ef23ddc8b70f75 0x22643df47bd906a 0x1f0640c87c08f7f 0xde200cc8570031) (w 0x170c59a47e194ea 0x1fa610e8aea8fcb 0x1fae009800d082d 0xfac4cb89d7080d)))) (q (q (q (w 0x1fee10e85988fdb 0x1ff610e89eb0679 0x13bc2ee85f30fd5 0x1fae2b18509132a) (w 0x105a3ffc08516f1 0x143c400c4ef086e 0x24b2401c5630a12 0x1d1a404c5d30b9e)) (q (w 0x86c407c3230642 0x120a40cc33b067e 0x20fe26c8823886a 0xd4c547802d047d) (w 0x27dc4ba87fc90c3 0x5c49147fd8cae 0x227e4b3800d0026 0x228e26c84390905))) (q (q (w 0x22f60b581690825 0x23360b581691245 0x238e1f5816306c9 0xd9247cc25f0b75) (w 0xc541ee490d8ea2 0x1a7434b861b0d02 0x17c41f049118bda 0xd5c1a9859f065a)) (q (w 0x2dca48ac2331682 0x1e5e22884e30f2e 0x24662f784d30c25 0x1a0c54783e106a1) (w 0x279c19f491d8c7a 0x8cc1978352924f 0x279e506837493af 0x27ae08b8a1b0cd1)))))))) (q (q (q (q (q (q (q (w 0x175415c84a50ded 0x23b250dc5910b2a 0x185253ac8e508a2 0x114c3574aeb8c12) (w 0x2cd628a851309d6 0xcac5c1c23106a5 0x19742908972970b 0x191c324895a970f)) (q (w 0x2e2e27784129713 0x23ea5c6c50f135e 0x23aa5c7c88107d6 0x24da5c8c6490c9a) (w 0x1bd25c9c95b0b9a 0x28632a84270142 0xa3c1b983f513e9 0x97c30489890522))) (q (q (w 0x147c3308796972b 0x2e5e30489888f2f 0x265a3f6c3bf0fd9 0xfac5ccc31f138e) (w 0x2e7612f85b89737 0x106c2864b9f8c12 0x36606c83769743 0xcb45d1c035069d)) (q (w 0x1da42144b05960a 0x139c2728a3c974b 0x2ea608584fa974f 0x2eae0c08a9b09f5) (w 0x27dc4e48a21067d 0x91412587469443 0xcb45828350848b 0x3a607481aa960b)))) (q (q (q (w 0x1d1a5d6c24916ad 0x81413c4baf864a 0xc9c1b24bb1840e 0x1fd25dac14b1767) (w 0x95413c4bb78e36 0x2eee2a88a189773 0x526080814902f5 0x13f431a862706c9)) (q (w 0x1ba437389c91302 0xd925dec15102f6 0x1a0434d4bbf8c6a 0x1b7600286dc9783) (w 0x16045e1c2490b61 0x4ac09f8408978b 0x2f2609e8508978f 0x14225e5c56d0f31))) (q (q (w 0x3f435a4bcd827e 0x1dc2108474979f 0x2f4e123836697a3 0x53e031814f02fd) (w 0x81410585911161 0x2f5e0da81d497ab 0x143425b80330889 0x13e2019c13d03b2)) (q (w 0x17aa5ecc40f0816 0x2f6e2ea872b0fb2 0x17aa3c7c72b0f1d 0x1ae43b84bdd8572) (w 0x2f7e20580250852 0x29025f0c5d90b21 0xbde10785df05ee 0x2f8e103820504f5))))) (q (q (q (q (w 0x2f962f384250d79 0x16c208fc6dd023d 0xb645ab46dd808a 0x43c0c042dd85ba) (w 0x1f1c3fa4be780d6 0x196c2c086690b22 0x10945d34be98c92 0x2fae5ec84fd09f6)) (q (w 0x1fe236ec0430db9 0x19a40bf8bed8dde 0x2fc6304861897df 0x16625f9c5810b1d) (w 0x1a6a5fac4a30952 0x1f725fbc3550c7a 0x1ca62ea8bdd0e52 0x163a5efc4f717bd))) (q (q (w 0x196c5b044a98952 0x2fe62f2869696c3 0x104a5f0c5d517c1 0x98c1bd4bfb8072) (w 0x2ad60318ab497fb 0x1e2a5ffc02304f5 0x300600680170026 0x1eba601c6ed02f5)) (q (w 0x2a7c13f4c05827e 0x1dfc3fb4c078302 0x302e30485bc9813 0x7225fdc20d17f5) (w 0x128435e4c0d8152 0x17642c746bd893a 0x1f4c3fa4c0f8baa 0x17d44e947f58cd2)))) (q (q (q (w 0x9041bd4c1187ae 0x305630485b89827 0x305e17f83050e4d 0x306630582630b71) (w 0x5c00680130f65 0x139427c4c1b929a 0x307e3318bac983b 0x3086375877d08e9)) (q (w 0x17145d684c50b61 0x2eb612486630b02 0x142428584b30889 0x3096004812b1847) (w 0x8fa613c6810d31 0x2a2e1c08a791516 0x1a62614c60b0b79 0x30ae1598a410bea))) (q (q (w 0x53c0a48be70d5d 0x30b60098bfa829f 0x12cc222c00d0889 0x1f5a617c5090a16) (w 0x260c1b04c318ea2 0x272427f498382fe 0x1ac635887149867 0x260a38cc719080d)) (q (w 0x5fa61ac3eb02a2 0xd3a54fc27d153e 0x163a61bc211041a 0x2042404c3992ea) (w 0x27cc224847e9877 0x161e2f0858688ff 0xd424f9c12b0a15 0x15b44cc4ba39746)))))) (q (q (q (q (q (w 0x2d445454c3d8be6 0x2a0c1a84a8b8702 0xb3c54a4c3f827a 0x19fc5a88a8b0d32) (w 0x14743374a8b8702 0x2e0432183549883 0x31160a888849887 0x2be222ec77708b9)) (q (w 0x179c2c74c478216 0xd922f3c64f083e 0xa32624c15107d6 0x9341b1428d842a) (w 0x16b2625c66307d2 0x11b2626c4c30982 0x1f7c3034c4f8896 0x102c236890a98a3))) (q (q (w 0x95c1b94c53881a 0x315e15f822698ab 0xd8262cc6090b6d 0x16e262dc15107d6) (w 0x1182133c5b704ce 0x3cc0da4c5d80b2 0x14371816698bf 0x318635288dc8dc7)) (q (w 0x143a631c5770d35 0x17b434b4c658ac6 0x18ac3188b1a98cf 0x31a650885009637) (w 0x1a4c2c7862d0f92 0x11c2316c64f1636 0x2ce2635c4510842 0x17bc30d4b39809a)))) (q (q (q (w 0xddc026819c98db 0x31c62f2858e98df 0x105a044c0890341 0x58c5c34c73810a) (w 0x66c02581a098eb 0x31e65a085a098ef 0x31ee35487690855 0x31f61a98a8f047d)) (q (w 0x31fe2f882390b3d 0x299a3cec4210f39 0x16142cf4a678caa 0x320e2c2859c9903) (w 0x2d8a642c66112e5 0x32261b98c878482 0x2a5e1958acd152d 0x9a2566c4211751))) (q (q (w 0x55c35c4ba980ae 0x1e1c2498b35029a 0x144c4e285ac966b 0x32364e285b09917) (w 0x1a72647c2eb04d1 0x136430d4c918ac6 0x32560de81e09927 0x2b3264bcb1d09fd)) (q (w 0x4e45a64acd8a5a 0x2ed41268bae9933 0x145a5d7c36106ca 0x1cc4104c9b82b2) (w 0x103426484df08de 0x26043f7446f8816 0x28d60458a34993b 0xd5c1a8832f17f5))))) (q (q (q (q (w 0x3286084817a993f 0xe2c0bf80771195 0x10342918c9a9947 0x19a2652c665081e) (w 0x244a653c97d0fde 0x10dc2874ca99936 0x17342c74cab8276 0x17942f689170c92)) (q (w 0x242a656c4110816 0x1a944904caf89b2 0x103c206899c9963 0x32ce2e78594933b) (w 0x263265ac6a51249 0x149428840b98172 0x167c14085b8996f 0x246c2c2860915d6))) (q (q (w 0x174c2e389171196 0x1fc465686690b9a 0x2f643cd89c90f8e 0x6c265cc64b0a56) (w 0x32ee2b58567002e 0x14844ce89b117b1 0x102265ec64b0cbe 0x243a65fc017001a)) (q (w 0x45c19f4cc18ac6 0x10342e984709987 0x8746594cc58816 0x32ce32684110816) (w 0x2f0a663c2cf0479 0x32fa5e1c411081a 0x329c64d4cc989a6 0x333621a850a9997)))) (q (q (q (w 0x332a667c5291225 0x14cc48589130b9a 0x197c207840d0a3a 0x11be2378cae9997) (w 0x1eaa657c67f1449 0x25f4654490d921a 0x332c63389169953 0x17cc34b4ccb8ac6)) (q (w 0x29764be8a5c99a3 0x26da669c3b1136d 0x1b143e54cd58ad6 0x145c4c7817a99af) (w 0x1f9c39e833e99b3 0x3376529851a99b7 0x337e28484b30a15 0x338633185cb1785))) (q (q (w 0x3322671c38f0cd9 0x19943b04cc9923e 0x244c1f58163132e 0x1d86207840d10fa) (w 0x15842874ce591c2 0x33a60f8887c99cf 0xfac0f086ff0e9d 0x232a675c1511892)) (q (w 0x161462c4ced942a 0x33be2f6859e98b3 0x103c32c811109fd 0x33a46514cf18816) (w 0x326c3d586ef02b2 0x1474332840d081e 0x244c336853f1216 0x33a61c6866c9947))))))) (q (q (q (q (q (q (w 0x99a651cca3107a 0x33ce30486a30c72 0x1d441b28cf587c6 0x20f40ac8c9b0f56) (w 0x328c470831f0a86 0x244c332840f081a 0x328e47b866b0a3a 0x1e9c3e98ce119d9)) (q (w 0x1e8c4e48cf111c2 0x20f429a890f194a 0x14fc485851d0a86 0x33b61a3859e99c3) (w 0x5fa670cce10cd5 0x33844894cf780e6 0x328e651891b11ee 0xcfa670c3190c31))) (q (q (w 0xcfa67cc31f0ca6 0x26e46524cfb877e 0x26e6205840f0216 0x329633f8a2519c9) (w 0x3312672c31f067d 0x30262e986691812 0x32963528ca51249 0x243c32589b910be)) (q (w 0x147447b85331226 0x329665288f69373 0x1d443118c4910f9 0x10342078c9b0f56) (w 0x19fc6654cfd8cbe 0x244c67e86a5124a 0x154434b4ccb8a3a 0x1f1c33f8cb9195a)))) (q (q (q (w 0x13fc352879b124a 0x332c487864b0216 0x102c2078ca510be 0x242c47b851d0cbe) (w 0x29743f749b99372 0x147432f840d0cd2 0x14dc487864b1226 0x297647b89b9107a)) (q (w 0x15d4652c9b51969 0x29742e68917195b 0x26e441e85411216 0x103c54e817a9373) (w 0x4c6644a5d8816 0x2a7648f857d09a6 0x15f265cc5251225 0x132441e882103fe))) (q (q (w 0x3314629807700ea 0x2adc4894c539216 0x9243eb875110fa 0x16e2662c65f1786) (w 0xc6c17582ed1676 0x7fc30482c90c32 0x331448d857d1677 0x20044d74cc59196)) (q (w 0x1ffc4898521121e 0x200665c890b1142 0x10dc0ce80591719 0x148448949af826e) (w 0x120c24089af121e 0x22846628389012e 0x242c26c89b911ee 0x200424149af9972))))) (q (q (q (q (w 0x173c48d88cb012e 0x242c26c89af0b82 0x329448b89b91972 0x2004667883c9003) (w 0x197c3fa8bc29003 0x26764ce887c935f 0x246c2e08913194e 0x2e36324865f16f2)) (q (w 0x1a944928a41136d 0x2f0e48f88a1061e 0x17942da828d0b2d 0x10442058c930c32) (w 0x2da45e1846309b2 0x26743d18975171a 0x19a2146c6490cbe 0xa3446585978b9e))) (q (q (w 0x197c4ce897d0fde 0x197c334428d8c92 0xa361468912933b 0x2f1c5c6c4ef0a11) (w 0x12d45e1861a978f 0x21c2048bc70892 0x2004146802f09b2 0x23dc4dc8ca5122e)) (q (w 0x2f0e654883c851b 0x173c3348cc50fde 0x103c206828d1196 0x329448b86490cbe) (w 0x23dc4dc880109b2 0x1fbc59d8bc2851b 0x173c4d786691236 0x197c207840d1196)))) (q (q (q (w 0x25e24d7c4d90c92 0x25c41e891302b2 0xa344d7848300be 0x103426c857d03ce) (w 0x329448b89b911ee 0x1a942f5428d9002 0x121e24387090fba 0xafc2438c53044d)) (q (w 0x25d43bf85950b1e 0x17344ce87f10fee 0x1924400828d1216 0x102c0018ca5122e) (w 0xcd44dc88f70822 0x249465e8cc08007 0x154443e86a51226 0x32fa001c8f70006))) (q (q (w 0x17b4613428d8026 0x121e3048612857f 0x197c2cb48018bda 0xa3648f828c8b2f) (w 0x242a4d7c5e50c25 0x23445149b99972 0x192c29086689147 0x2f0e2778ccc9677)) (q (w 0x5ea5e3c5850b41 0x1fc43344c2783ea 0x23843b088f698a7 0x27dc19f40038006) (w 0x23de3a9874a8ec3 0x19ba652c63b0d2d 0x4942044ca7871a 0xc65189209953)))))) (q (q (q (q (q (w 0x328e09a8ca88007 0x2cca430c09710c1 0x2d40714ca98cfe 0x2a6c0be44d789ae) (w 0x19fc1ec8b32997b 0x33060428198997f 0x3316041808b0811 0x104420585c10b1d)) (q (w 0x332e26884829993 0xddc1bc833113e9 0x97c1c1828f0522 0x171c2e9891b1196) (w 0xdda667c003123e 0x232c12f8cc50666 0xc2e385d31236 0x19742928c08998b))) (q (q (w 0x1684663859c9813 0x25f42884cc78c7e 0x103459d8cfd8fde 0x33fe290865d081e) (w 0x1a9449284d91001 0x243c67f85c91236 0x23404284091786 0x17c0c88c091216)) (q (w 0x238432683831196 0xc1c3892106fe 0x136424141919226 0x19a42e9890b1003) (w 0x10342908cfd1813 0x33fe32e864d081e 0x179434985631249 0xcec31782150b4a)))) (q (q (q (w 0x1fc43628987067e 0xefc2a8864d0ff2 0x149441f890a9a03 0x3ec42f8d011812) (w 0x193428581310a0e 0x64467f890f0cba 0xe1c49083831196 0x244c001837f11c2)) (q (w 0x143c25c828c9813 0x18fc663859d026a 0x64467f890f1812 0xe0c47089211196) (w 0x244c001837f070e 0x302612f828e8323 0x171c465891b046a 0xa3267fc0030ba6))) (q (q (w 0x249454e8d018ace 0x15dc34b4a9d8d4a 0x1a94492867f0bda 0x4945e14a9d953a) (w 0x2a7433889209787 0x5ac63741918322 0x31be0fd819a953b 0x10343348b2f0a2d)) (q (w 0x2482681c65d081e 0x28343f04d058cda 0x1f86001891f1142 0x642662ccc5199d) (w 0xe1c3364191995a 0xc0c88921199f 0x341e19c87528323 0x120a684cccf0005))))) (q (q (q (q (w 0x242c46584d9012e 0x64448b85cd0b9e 0x9fa685cd091242 0x34246584d0d8616) (w 0x344632e89129a1f 0x34566848d139242 0x266268bc5630a0d 0x217c4ba856b18e2)) (q (w 0x148459d89eb0fe2 0x1924208840b081e 0x26642f9828c9a33 0x245c68c890f0ac6) (w 0x345468489210322 0x244c6858d0f124a 0x342e2b18998851b 0x3454207840d19f9))) (q (q (w 0x19a414689130a3a 0x14742a0890b0b9a 0x24843248d15051a 0x6460c889171a12) (w 0x28344db8cbb075d 0x1e846088b511856 0x228468789250cfe 0x23841bf832b123e)) (q (w 0xdda0c8c0030322 0x4dc1a9428d84be 0xbc01b819c9857 0x328c4018cb49977) (w 0x22844898521121e 0x32d665c890b0a3a 0x1484487842f0025 0x32d40c8891f1226)))) (q (q (q (w 0xe1c62049b99372 0x26e600189b91242 0x32c2620cad11241 0x3102658c003070e) (w 0x3412620ccb10d4a 0x12d40094cb18d4a 0x158c3f586971946 0x64448f88a10cfe)) (q (w 0x310662089250a6e 0x24944e982cb0fc1 0xc45e859b1962 0x1f822cdc1911142) (w 0x248435289251532 0x22f43f0c5850cda 0x166c0c888a10006 0x166c01c87e08b37))) (q (q (w 0x340c48947e18322 0x33fc3f08ca3828e 0x166c01784391216 0x248432589b90322) (w 0x166e620890f0cda 0x248432589b91945 0x1f86620890f0cda 0x19b44908cad0335)) (q (w 0x192c4dc86689947 0x101a656cc41121e 0x217c41081c50616 0xf8c0f381fb03fe) (w 0x3ec1208ca306f2 0x287427f84f90b62 0x1fc43f787651392 0x17243f08cad0ff2))))))))) (q (q (q (q (q (q (q (q (w 0x1044205840f081a 0x243c32589b90006 0x19b4490865b1882 0x8cc09183528fc3) (w 0x150404b819e9043 0x25c1638292995b 0x8542f689d313ce 0x331419d89251216)) (q (w 0x1b144f583bf0d4a 0x48427f885f0f3e 0x103c48f88a101f6 0x243c32589b90816) (w 0x19b4490865b1882 0xc199882111c2 0x166c48d87e11196 0x17c418a8c929963))) (q (q (w 0x27ac66289e71216 0x32c465181fb10be 0x1024199882111c2 0x103c48f88a1117a) (w 0x26e40c880030816 0x196c620890f0c96 0x1f84465866d1242 0x16c2204c59b1236)) (q (w 0xa3c2e382410fea 0xbc21c80391216 0x26e40c88411081a 0x196c620890f0c96) (w 0x1f84465866d1242 0x28323fac59b1236 0x20c1bc828f045e 0x1fd445e840904ba)))) (q (q (q (w 0x166c48d87e11196 0x644001891f1142 0x166e3368d128813 0x13fc08b8a4711c1) (w 0x1e8c0fd89c910be 0xbc01b85170342 0x5a445e891317f6 0x2284206814702d6)) (q (w 0x644001840b081e 0x19b4490864b1372 0x15042cd8c41121e 0x1fd6430819c8fc3) (w 0x244c205840d1379 0x248448787f501f6 0x31042a087e10cda 0x1fd6001832b0812))) (q (q (w 0x232c42f85cf13d5 0x6740cd809703f6 0x192c4dc840b081e 0x3104487866d1242) (w 0x15042cd8409122e 0x21863fa88e10fc2 0x184c19986a106e9 0x25c0cf81fb028a)) (q (w 0x1e6c3e38cb31196 0x238443080fb09fe 0x112425a84ab0fea 0x103c2a087e11976) (w 0x26e40c880030816 0x243c33689210c96 0x1f8620489171882 0xdc53b8a470005))))) (q (q (q (q (w 0x310420487e1088e 0x25d462947f58322 0x7ec0cb48619966 0x340c4f5814710be) (w 0x103c48987f511c2 0x243c32589b90816 0x248448585cd0b36 0xdc01789170cda)) (q (w 0x310420487e1088e 0x344443041918322 0x232c1c389211372 0xdfc47086590706) (w 0x310448780030322 0x19fc68086968813 0x248435289250bda 0x166e0018191070e))) (q (q (w 0x245a3f0c70f04a9 0x1026204859b8b36 0x232c20485cf0b35 0x6441c383831242) (w 0xdf41a841918006 0xdf41198a468813 0x1fd6088898a8b37 0x4c00680170f59)) (q (w 0x28345b348619282 0x4cc3d648a1862a 0x2d40e8490f8246 0x3943a349178ad2) (w 0xd8c625836707ca 0x8cc196834e923f 0x182c18786149373 0xa424dec69d14a2)))) (q (q (q (w 0x118a4f5c25b061e 0x29de23c8483009e 0x141601b85050891 0x2d8c228827108e1) (w 0x2fee29a866a96cf 0xb2c620c0390479 0x1a5c31c859f0b3a 0xa3a625c5ed068a)) (q (w 0x29041a6829305d6 0x16c4171825098a7 0x161447c42518b5a 0x188c30e83649947) (w 0x41408c86b88c3b 0x4c00b87bc9963 0x4a659c84d001a 0x283455c4cb5899e))) (q (q (w 0x331632686689973 0x199467fc99306c9 0x34064be898102b2 0x1a5c16883a70565) (w 0x7a46504d058d36 0x203e407833e9943 0x1b8a684c133151d 0xcec18f8323004e)) (q (w 0x1e62371c4f7067e 0x343e31f87998ac2 0x1c140b28bd30451 0x1c1639387250d6a) (w 0x2f4e15082ab07bd 0x25ca688c4c108b5 0x2db2689c74f14a6 0x265c0b1874f14a6)))))) (q (q (q (q (q (w 0x1cc43c24d158cca 0x346611988b08e63 0x2fb60bd8bed0cd1 0x19ba3f2c4e30fc9) (w 0x4fc5c14d1b8702 0x347635288be9707 0x230a68fc4210b29 0x4cc3ad4d218d4a)) (q (w 0xac1474d238246 0x1734452402b8462 0x80c5208d209a4b 0x348635588bf1172) (w 0x32e2588c2631621 0x80c35288c30c1a 0xa8435588bf1172 0x137c0ff80e09a4f))) (q (q (w 0x230c2f688b09a53 0x3482695c6470c92 0x1c40c04d219a4e 0x5c006875a9a4f) (w 0x26dc2b3875b8026 0x22fc45c86a51186 0x274a690cd210d56 0x17b46404d2d8be6)) (q (w 0x22c445a82331a5f 0xd4a698c5cd0b8e 0x58c4394d338c86 0x19a464e83669a6b) (w 0x327669a8209040e 0x2c3445485210c96 0x226c45686650406 0x2c3633788bf1a42)))) (q (q (q (w 0x34d66908d351135 0x179461585931a31 0x31944ca86430836 0x22a409b856316e2) (w 0x26044ba87ef1676 0x82410383670e96 0x226c332820b040a 0x34d433788bf1a42)) (q (w 0x327a2c9c8ad161a 0x1ffc2418a411a46 0x22d426c809713d6 0x80c2e685c1114a) (w 0x164c33788bf1172 0x2cfc04b8c52961b 0x34c42cf88a51682 0x8cc45c82030bda))) (q (q (w 0x19bc45f8b0d1162 0x290464f4b0d8b26 0x184c691859d0c16 0x13642c287ff0bda) (w 0x173c45288b51162 0x2c3444985d30b92 0x22fc45c82030b26 0x2adc43945938cde)) (q (w 0x1ffe10387151302 0x38c2be84bb0eb5 0xc2c40b81ff09be 0x2f8c5d8805f05fa) (w 0xaca3ffc8b90ffe 0xd1c11c860b057e 0x16142f6859f0c26 0x229445a88b109b2))))) (q (q (q (q (w 0x1ffc2e985c90b9e 0xe341c488bf1126 0x22e410188ad0b26 0x327215fcd211136) (w 0x348444d865f0ba6 0x197c64e45938c96 0x164c4498d310c96 0x22fc28e8d211136)) (q (w 0x22a42a088a50a86 0xafe15f88ad0a6e 0x81c1b381591159 0x22b22c9c65f0412) (w 0x21540fa810b1316 0x1d3c376867f144a 0x226c15f88330b26 0x13845b847ff9a42))) (q (q (w 0x79c0bd851501f6 0x56426c85630afa 0x197c29988ad0a52 0x164c3a78a530dda) (w 0x348444d82bf1066 0x224a40bc7ff1152 0x205c4528d310ba6 0x19a46958998902f)) (q (w 0x2c3429488ac961b 0x1ffc4548563102e 0x197c2c989810fde 0x348444d82bf1066) (w 0x159c11d84428b27 0x17b45fd859f0b3a 0x22d44588585068a 0x224c45285cb0ba2)))) (q (q (q (w 0x164c45f866d0716 0x1ffe2c988bf15c2 0x205e2c98ae1117d 0x174445a8d2f1161) (w 0xd1c40b88a50b96 0x19b41c588930ffe 0x28fa3ffc593117e 0x215428e88a903ea)) (q (w 0x19fc512866b17f6 0x81c13d871d0dda 0xe2c44987ff040a 0x22fc15f88330cda) (w 0x2b84452471d8b26 0xe2c449871d00ee 0x22fc15f88330cda 0x5641b342bf8b26))) (q (q (w 0x1c7611c8a988b27 0xe4a3ffc9731151 0x182455c481784da 0x226c33288ac947f) (w 0x12d42214b0d9a42 0x2fec28e87fe96e3 0xd9c3a78a530cd6 0x22b41c6883302b2)) (q (w 0x348444d8b0d0cda 0x164a3ffc209040e 0x34722c9c209040e 0xafe15f88c30ffe) (w 0x65a3ffc25b1851 0x22fa586c16b0106 0x2f8e45486a517f6 0x19aa614c60904cd))))))) (q (q (q (q (q (q (w 0x327668e8c538a86 0x19b264fc33106e5 0x1a1c27e4d19870a 0x1cf43a287e71422) (w 0x194c10582091562 0x138c15f88970222 0x2f8c64e88330a46 0xfdc450861897c7)) (q (w 0x22e41018a3f0c12 0x170445288b509b2 0x226c5f188c30b9a 0x1fc433489810b26) (w 0x225c32c8ab113ee 0x22c22c9c521057e 0x228633a88c318ce 0x22842c985cf1125))) (q (q (w 0x15444fb87f10cd2 0x2f8c08884fd1562 0x82c10487e70a42 0x138c15f88970cb2) (w 0x16742a88ab28b27 0x22d42f685850d2e 0x19642e785c91162 0xcf2559c2bf112e)) (q (w 0x1c7c3628bb10802 0x8145598b3b0ff2 0x19d42908be31186 0x196410582090fce) (w 0x2ace27182bf112e 0xe0c44d83fd1499 0x2ec615f8897040e 0x2ccc2b58a1917a9)))) (q (q (q (w 0xd041d8811710aa 0x1fc43628975067a 0x8141048b3b0ff2 0x225c32c8be31186) (w 0x15044ee4bd5857e 0x32762a0880093bb 0x17344528d1d812e 0x13fc2a8841b1142)) (q (w 0xafc44b865909fa 0x22c42f689bc9143 0x22942e385cd116a 0x21540fd856b13ba) (w 0x224c5ea88a1022e 0x230c45c82031566 0x1f9c33a852117c6 0x225c32c820b0412))) (q (q (w 0x164c41984e3057e 0x13f408b88548b27 0x225c32c85510ad6 0xec450c48a1857e) (w 0x2ace2a08ada9433 0x34922c9c593117d 0x22840fd88b113ba 0xec442a867f1666)) (q (w 0xcf43348833022e 0x1cf43f78ab10682 0x230c10282090b26 0x225c32c84e317c6) (w 0x164e45f8521057e 0x22862e78b331161 0x7ec5598d251161 0x22844498bb11666))))) (q (q (q (q (w 0x3ec08b83b110aa 0xd0419e86691066 0x196410282091562 0x1fc433a82bf112e) (w 0x27243a886c50fce 0x14842c9879f0f2a 0x230c1058209117e 0x225c32c84e317c6)) (q (w 0x15ac34d420b857e 0x45c1d888550b27 0x8141048341067a 0x82615f88970cb2) (w 0x1cf44c08ad710e5 0x226c104c67f0412 0x81c2918833199e 0x230c10582bf112e))) (q (q (w 0x81c104485597c6 0x2f8c46182bf112e 0x60420282768413 0x19ac29f88a500ee) (w 0x1d0c3a2871b0dda 0x333c41981111562 0x82444d8d191126 0x814103820b10aa)) (q (w 0x2b92102c2bf112e 0x1b143eb420781f6 0x82e04b81988413 0x26642f988b90eb5) (w 0x22a45f188c30ac6 0x14cc2be4205840a 0x19b445f427789b2 0x13f215fc2050cba)))) (q (q (q (w 0x1dc452475b9402 0x7c4225847712f2 0x21cc60582c902a6 0x18e4351836d141a) (w 0x182433582670a3a 0x198445a88b90406 0xe1c41983851126 0x226c32e88bf057e)) (q (w 0x110a101c2050cca 0x182465c42058072 0x17d434e42bf8bea 0x17cc269861a88ef) (w 0x80e10188ac9067 0x1cea0c8c1911079 0x104439c473b8822 0x104620885828e73))) (q (q (w 0x2a5a282c4b30a09 0x33c40c845838702 0x215609b890e907b 0x343a439c53b1785) (w 0x14cc41f48938a66 0x225e1be8b84907f 0x2cea44dc5c116c1 0x19242cb48a18cba)) (q (w 0x11be23781908b2f 0x245a451c5411145 0x192466448a583fa 0x20861c488209153) (w 0x200a456c3831619 0x199447148038a66 0x1fee32b87fa9163 0x24723f6c1ed0fd9)))))) (q (q (q (q (q (w 0x17045f448b58cfe 0x22fe3328c9a9173 0x28823f2c51f0fc9 0x17445e848c38cb2) (w 0x243e3288be491c7 0x2c6a35ec6550d79 0x29740c8461f8c3e 0x24760f88cea922f)) (q (w 0x2823f4c6570fd1 0x1c04e40a1822a 0xcbc410409b8136 0x20862e28c1e813b) (w 0x1f92510c4ef1849 0x14b447147e58caa 0x243e2ac890e91c7 0x254a35ec49f0d79))) (q (q (w 0x20aa52ec5c90b9e 0x248a54bc8db012a 0x752558c8db010e 0x165225bc4b3096e) (w 0x2b5e2c0821d0cae 0x2b6e1018107179d 0x12d4572c0171859 0x1a742f1863b0a1a)) (q (w 0x4f41ec89ed17ee 0x28ec42045718ae2 0x341c27f49ed9606 0x19344938cc49477) (w 0x39436e8746924f 0xd0419e82db072e 0x1b14526836704f2 0x198c18f87510e3e)))) (q (q (q (w 0xcf216dc2030492 0x1b1416d8279056e 0xade124831f0e3e 0xb7417386b104f1) (w 0x208412486630b8a 0x1b7407286b485b7 0xd042ca8367004a 0x1c544fb89751302)) (q (w 0xc18f86570e2e 0x874331858106b2 0xb9e10182490b8a 0x1b1415b801d0681) (w 0xade1ac8003063e 0x10a433b84e70c6d 0x11a42528bdd0d6a 0x16542c88a1b0042))) (q (q (w 0x9e402082b70f96 0x1dbc3ec82e704f6 0xc32b87270d66 0x17142d88bad06b2) (w 0xb6c2c086630492 0x20842eb821d063e 0x13b431b42db8406 0x2e9c31b42e78cf6)) (q (w 0x2f6c3b586790852 0xe5e10184a50f0e 0x18dc35484e51749 0xb6c1cb867b05ce) (w 0x164423484a50572 0x195c15b87cb0b2a 0x175c5d683590006 0x9ec02082791042))))) (q (q (q (q (w 0x198c12485c50b62 0xd0215bc2030b02 0x292427c42e7844a 0x10a61018c7a872f) (w 0x13f4276ca010675 0x1a5c34c85510762 0x75c00481b48c6f 0x1652358cb81047e)) (q (w 0x28743be87c716ce 0x138c53387950f36 0x1b7632a85810a3e 0x15f238ac4b50d39) (w 0x53428b474789b6 0x1984228852709d6 0xd0466b85949437 0x263c4b94a498cae))) (q (q (w 0x19844b04b0382f6 0x11442d64b0d8cba 0x5f259dc5811637 0x255c6004b6182b2) (w 0x2d9a5c2c56716cf 0x19fc5c286970be6 0x20c12e828e970b 0x3c0038144974b)) (q (w 0x53422b8a3c9763 0x28f61018c850a22 0x2f0e33084510a2d 0x19945b18c3106cd) (w 0x57c1938366979f 0x1aa436d811a97a3 0xad4115411b8406 0x226099808897ab)))) (q (q (q (w 0x2cbe5c38b2f1141 0x2f6e32e865f11fd 0x2f6c4838665129d 0x57c0b2811a97b7) (w 0x25d43f44be382b2 0x33143fc87f10d8a 0x1022297c52f0222 0x275c51044098656)) (q (w 0x54c28a49d78256 0x2f963bb845a9443 0x5fa5f4c63f0a19 0x30a600c15303e2) (w 0x80c57e40c38406 0x2d0e1018b4295fb 0x91240cc2031031 0x80c35442458406))) (q (q (w 0x1610180048d53 0x2e9a356c2030d59 0x80c35c4ba78406 0x1abe10186ae8d73) (w 0x1c9a35ac2030d69 0x80c39247278406 0x1ace10186b28e4b 0x2faa14fc203053d)) (q (w 0x80c37b4beb8406 0x305e1018c168def 0x2f7a0a7c203029d 0x80c08f4bdf8406) (w 0x1ca61018728823f 0x2cd25d7c203175d 0x80c48f4b358406 0x1b8e10186e2923f)))))))) (q (q (q (q (q (q (q (w 0x32c2407c203101d 0x80c3824c1f8406 0x20c12e82908407 0x48409689228e0b) (w 0x22c4668376984b 0x30b612f8c091312 0x31ee48085c11205 0x326e42883831211)) (q (w 0x17aa658c98906ed 0x160456b8591094a 0xaca664c21d0cae 0x18f4340837704ae) (w 0x1b2635486c899af 0x1ad43834ceb80f6 0x152439842298452 0x1cc64e4875317d6))) (q (q (w 0x2fae33281591605 0x13443094cf18216 0x1ae42494d078be6 0x15ce2b98cb29a1f) (w 0x1c52690c5ed0c35 0x8741a047158966 0xa44016828a9a47 0x34ae31e86969a4b)) (q (w 0x34be16982d103b1 0x16f453dc20f14f5 0x2c2e585858e9a63 0x25ca69ac37f0f49) (w 0x8c1144d378a46 0x1ce269cc33d067e 0x34ee2288453183e 0x2c0a36fc6ad0dbd)))) (q (q (q (w 0xf7269ec1f102a6 0x29e269fc2a10556 0x39408d4d4186fa 0x279c12b8a568237) (w 0xdfc5a64a5786f2 0xefc6614d438266 0x10746874cc38cb2 0x13e408a81031a8b)) (q (w 0x138c32385250fe6 0x143a6a3c453089a 0x352621b81350a76 0xd925c1c37d1705) (w 0x352e18f866502b2 0x17742ef84d90c25 0x1674102859e9a9b 0x125e2f085dd092e))) (q (q (w 0x9fa6a7c04f08c1 0x14a43344d51843a 0x1e1c3ba845a9aa7 0x165c57387f89aab) (w 0x2b9e0b1836a8b2f 0x2ede3348bb704f9 0xd826abc2491499 0x5fa6acc24902a2)) (q (w 0x4440be4d5b83de 0x357e377817c9abb 0xdd26b0c24904f9 0x2f925d4c3731752) (w 0x112c5534be58d72 0x1a5a553c5bf06f6 0x16726b1c5dd0bc6 0x65a620c59f1882))))) (q (q (q (q (w 0x49420a4d65825a 0x2c4e02b8b129acf 0x17742ef84df0c25 0xab41538d698636) (w 0x35b61fc86a29ad7 0x17862f085df1739 0x35b25cecbbf117d 0xac415685df0bc6)) (q (w 0x255a2f0cd6b0bc2 0x1dfc2368421092e 0x22844a089330fee 0x14946b185631282) (w 0x13242e3894d08a2 0x25ac6a686131266 0x257c2ee85df0d4a 0x44469e44978bc2))) (q (q (w 0xe143398543109a 0x23c44a6888d07f2 0x2fec50a86a31282 0xac415685df0bc6) (w 0xfe2426c49712ce 0x178c3518673070a 0x147415882ad0bbe 0xac624b8967109a)) (q (w 0x257c15886611299 0x4bc1f042b18bc2 0x9121f0c34f06a6 0x2b5a24bc3210646) (w 0x1b2403c45e18842 0xa9c1588d688bc7 0x2ba42f042a7855a 0x54c4bc42ad8a22)))) (q (q (q (w 0x91413c42b183e2 0x1b262e586dc8bc3 0x17742ef82a70c29 0x17764be8bc2854f) (w 0x94612886b50e21 0x230a2efc2150675 0x11b236ec52d0222 0xcf2426c58f150e)) (q (w 0x163a446c21d0cae 0xcf2478c59518ae 0x108446149338642 0x154c60e49418222) (w 0x9142d8494d8842 0x257e35a8c1692af 0x259e10c830504fd 0x16523c7c78f0999))) (q (q (w 0x226a4b5c21f084e 0x1aba543c24b08b2 0x1ae2574c725048e 0x25ba5dfc14d02ae) (w 0x4ec5644c1d86fa 0x2b2604b8b688277 0x3592315c62b0b5d 0xc746094c578116)) (q (w 0x1b1438f833d04f2 0x90410a82889a9b 0x359608c86ae9ac7 0x35a6031815702f9) (w 0x116c020804704f9 0x1444022811a9ad7 0x1484271865d165e 0x64445087ef12fa)))))) (q (q (q (q (q (w 0x7c40a98bec9adb 0x10a427c4d6f8cba 0x1ae422c85169ae3 0x32bc4b14d73977e) (w 0xe843994d7590d6 0x19ec2c787e717be 0x1f742c08a3d0bd6 0x25f4080810f1ae6)) (q (w 0x12a427c43a189c6 0xe8412244a9884a 0x32140ba896704fa 0xe86080810f12fa) (w 0x176c14e87230fcd 0x1c8e5c2895a853b 0x2d5c44d84c50c0d 0x1f8c5ee88b904de))) (q (q (w 0x1a7216ec2dd0fba 0x24942a885e507b2 0x192c5ec88a910be 0x19746b982dc90bf) (w 0x1fbc50e897d10be 0x12a4080810f0216 0x1fc44e489750b02 0x192c27185211142)) (q (w 0x22a62b58a849137 0x24964298a091121 0x138c27e8d6f0aa2 0x148445087f11392) (w 0x15243f34a858c96 0x2f841388b5697b3 0xa7451e4bdd8bae 0x2fb40a68a3d800a)))) (q (q (q (w 0x1a9454281f50aaa 0x25f432e8581150e 0x102c19a87ef143a 0x13fc21384fd0946) (w 0x22843f889c909c6 0x258a542c64b0a42 0x2a144444bdf8d4a 0x2a1632585211ade)) (q (w 0x21da03dc1f900f5 0x35ce32585211ade 0x138c51e4a85950a 0x1ed42af4a3d92fa) (w 0x138c67e472f8e5e 0x35de26c847c99fb 0x25f432e8aa19542 0x138c27f841b0fde))) (q (q (w 0x148445087f11392 0x12342af4d798c96 0x33f46b5cd6b1af7 0x2efc0fa87770f6e) (w 0x35e402f817d0302 0x1fe438f86ef0cba 0x13f427f84a30816 0x272427185210c96)) (q (w 0x1a942d388a10fe2 0x138c27f84270842 0x148445087f11392 0x1edc6b54cfd8c96) (w 0x17c5504d6b8eee 0x1bbc32e84050302 0x106c3f7897d0ff2 0x1fc44e484e309fe))))) (q (q (q (q (w 0x33f432585211142 0x35bc4404a85950a 0x272427184ff0842 0x228432585210fe2) (w 0xe82542cd73150a 0x28f424887f90e3e 0x40408586a510be 0x2a140878a1d150e)) (q (w 0x1fc44e489750952 0x148432583350b02 0x138c32e88a10fde 0x217e03b8c6a8743) (w 0x2a141d086a51135 0x22843fb877f10be 0xf3420343a18a42 0x9f412a829b05be))) (q (q (w 0x34dc0b9817512ce 0x1abc35687550e1a 0x1a9408781010216 0x1d9432e8d3702ae) (w 0x1fbc4be87f90e3e 0x54c43e42df9142 0xb7c290864b1a06 0x22a442942df866a)) (q (w 0x54c13d82151122 0x1fe438f8b2f02ea 0x5d608580fb1142 0x5d23aac5d90539) (w 0x43c356870d04aa 0x5fa0bac2ff0202 0x5d40ab8063080a 0x22843fc86ef0a42)))) (q (q (q (w 0x2fc20bac6a505be 0xbf40ba891b08de 0x1fdc3bf852105be 0x5d654283a11142) (w 0x42c42c8caf18c1 0x343a0bac175150a 0x9244108bd10bae 0xe860ac8d3685bf)) (q (w 0x197445087ef12fa 0x25f432e83a088df 0x5d623781748743 0x9521cec39d0651) (w 0x217e13d827f05b2 0x2efc35c806302f9 0x21f6023827a80c7 0x1f9c11582970651))) (q (q (w 0x1c34383854910be 0x1ce403b844d166a 0x2efc21486ad0d6a 0x10340ab814d02b2) (w 0x226e251897d0a22 0x246e4808cbf10b9 0x9c5f3840504fd 0x11442148a3d8042)) (q (w 0x1d5444d4a85881a 0x55c0a68159000a 0x226e4be8511081a 0x226a542c4a31509) (w 0x13f427f8a85147a 0x1c7c37783350c96 0x14443f889c90ff2 0x25f4271865d0a42))))))) (q (q (q (q (q (q (w 0x55c0a688a10fde 0xa5412a4a85965e 0x217c5ea822b04fa 0xaec1f98406950f) (w 0x2f541158297052a 0x2a86657885287e7 0x42c55086a51121 0x2cbc0a98175150a)) (q (w 0x226c228842882eb 0x14442068157029a 0x217a44dc4a312fa 0x1c1c5434a858e26) (w 0x2a8635686b50e1a 0x9246b08bd504f5 0x2cd635a8be50e0e 0x2efe13d8bd504f9))) (q (q (w 0x318601084690851 0x5d4635c15310ed 0x22843f7897d1a6e 0xef466441758cba) (w 0x2f9443c821d0676 0x32fe206855f091a 0x14bc10e86910675 0x10843528cbe8a5f)) (q (w 0x54c0ab89750d8a 0x192c27e84ff0946 0x1f743db87f11392 0x1974288840d00c6) (w 0x5343f7897d09c6 0x22843fc86ef165e 0x2df2348c1b70a42 0x24044848cfd8bda)))) (q (q (q (w 0x305c578824106ee 0x15243f3831d0642 0x15440a3855f0922 0x6dc03187b70836) (w 0x85435a873b0dde 0x1c34214845110be 0x55c0a68c610d5a 0x128c4be8511081a)) (q (w 0x13fc27e889b02b2 0x1fe438f87f11392 0x148459788a10fde 0x1a94325865d09c6) (w 0x2f7424946918d22 0x28743f8897517ca 0xcea44dc40d0fde 0x21e45eec21d077e))) (q (q (w 0x54c4ba86c5197e 0x1edc0ab84fd0946 0x144420680630fba 0x5343f7897d0cba) (w 0x10843fc86ef165e 0x1fc44e484e309fe 0x18e32585211142 0x18c3f9852f10b5)) (q (w 0x13f43fc86c50cba 0x272427185210c96 0x18e34888a10fe2 0x31840c081f510a5) (w 0x1fe4377869100c6 0x2cbc0a98157029a 0x25f432e8511081a 0x13f427f84a30fde))))) (q (q (q (q (w 0x272427185210c96 0x13fc51e88a10fe2 0x1bbc29084e30c96 0x1fc44e487f90e3e) (w 0x44443c40639142 0x2cbc0a9839500c6 0x18e333817102ea 0x157a0bac0170f7d)) (q (w 0x7d40c043958922 0x3400981748a5f 0x1fce22684928d23 0x28f61de82210675) (w 0x18e0318c6b165d 0x214203dc04100f5 0x318641c882f195e 0x218c49b812f1151))) (q (q (w 0x22e44ee82151153 0xe6420385eb03ce 0xe7419482dd052e 0x3ac35a86b90fb6) (w 0xca650e85810fce 0x24921ccca0910a5 0x6441948be502ba 0x144402284a30aa2)) (q (w 0xca6630865d12fa 0x101c0f389dd1151 0x9e410a8219079a 0x1f9c1ad8325182e) (w 0x2f943ab85810492 0x644194815f0d6a 0x25f428880450aa2 0x5d2194cc610cba)))) (q (q (q (w 0x15f458c8cb5001a 0x23d442d854103f6 0x154c630832914e2 0x192c24685490aaa) (w 0x2cbc031852109c6 0x1fe438f87650fde 0x109c2c485511142 0x20c20bac2a70842)) (q (w 0x31d4418432982ba 0x21243078cb91076 0xca435c849308ae 0x6444e089b71482) (w 0x19742908511008a 0xca6153883509c6 0xca41cec6a510a1 0x154459780631072))) (q (q (w 0x109c3f7897d0946 0x272427e84ff02ea 0x148432588a10fe2 0x9bc20343cd89c6) (w 0x27745ab88b903ce 0xe7c44086070bd6 0x1cc414b829b076a 0x116c2af85810fce)) (q (w 0x1f643ef80eb02ba 0x1cb435c87750f62 0x197424987870e56 0x28743fc87650322) (w 0x13f425185510fde 0x13fc2108427008a 0x138c45087f11392 0x2d72398c64b0a42)))))) (q (q (q (q (q (w 0xdfc1958377041e 0x136423c4757854e 0x29cc3ecc5410eeb 0x1f6e20d89c10eae) (w 0x2704512875710b9 0x1d5e2a881470cfe 0x69c0de8c17080d 0x1ec42af81ed03c6)) (q (w 0x25bc35a86a907c6 0x2424448837f02ba 0x51c03181910fb6 0x15443fc87010eca) (w 0x1444022844b0946 0x148445087ef12fa 0x162459784e30cba 0x22020dec175084e))) (q (q (w 0x108420d87db8fb2 0x131c22581bd18ea 0x13fc0ba83cd0e62 0x192c3f889c909fa) (w 0x25f42888063165e 0x197429088a10fde 0x112c3ba417589c6 0x106c0ba8a710a82)) (q (w 0x19743f7897d0a22 0x1fc44e484ff0b12 0x138c290864b1142 0x1c9a0bac6a5079a) (w 0xb7c5f241bd864a 0x1f9c0758005053a 0x176c24784910bb2 0x644213842102ea)))) (q (q (q (w 0x28743fc875100c6 0x272427e84ff0946 0x1444022864b0fe2 0x148445087ef12fa) (w 0x5d659784e30cba 0x1e1c381870f150d 0x26d4428429d8e56 0x13f435288470aa2)) (q (w 0x192c45087f11392 0x282a16fc4e30a42 0x2efa1e6c12f06fe 0x2a1a248c7e706ba) (w 0x104439c87030e26 0x29142aa83988823 0x1c3e251855108ae 0x19f41f9829b1771))) (q (q (w 0x1f9c3ab830b03ee 0x2a1c39d848d00f2 0x3ac271870f08b6 0x57444888790ede) (w 0x644022842902be 0x1da43b3870b0eb2 0x10ac3b886cf0e12 0x152414e429b8946)) (q (w 0x2a8407584110fce 0x1c1c2a4849081d7 0x1ae435a84930e72 0x11a422880eb02be) (w 0x644271829b089a 0xdda075c0450946 0x246c484429b86fe 0x26d4475429d8536))))) (q (q (q (q (w 0xc7414e43f391ea 0xa762a485550fce 0x7b457e83e703c5 0x1b542af81670196) (w 0x124c37b87b10dc2 0x32e0c8872b0f0e 0x9ec2d58a850e71 0xf9c0d381e28823)) (q (w 0x1adc2af816703da 0x1c343888773053e 0x32c263845710be 0x51c2718411053a) (w 0x9ec12082d9008a 0x32e13f83050616 0xfcc0658c750fb5 0x42118021004e))) (q (q (w 0x1d94597864b01d6 0x15443fc87010e3e 0x144422584a30836 0x148445087ef12fa) (w 0x343a000c4e30cba 0x2065c423089a 0x272427e84ff0d4a 0x1484450864b0fe2)) (q (w 0x18c0ba82df09c6 0x26d435289688003 0x272427e855101d7 0x228432585210fe2) (w 0x5d4000895509c6 0x59e3f087248003 0x343a0bac2a716a5 0xa7608a85550ab6)))) (q (q (q (w 0x9fa16fc01d17fd 0x2422208c01d0046 0x217222dc85106fe 0xa6a248c67f144a) (w 0x318424885ab8656 0x34bc30b44918d0a 0x7f41bd86a1141a 0x20bc409832b09be)) (q (w 0x19f615388351076 0x1a9435bc5ab1211 0x11343c784748d9f 0x1244367867c8dab) (w 0x9ec17e830b0482 0x35b400e80230822 0x2cbc0a3855101f6 0x124645087f90e3e))) (q (q (w 0x305c13e80d300f1 0x78c1f683e704aa 0x1304263844d08ae 0x1b2c3868755053a) (w 0x1b7c35686b5000a 0x4540df81c30376 0x3940c8864b0922 0x1fe436b87010e3e)) (w 0x1fbc4be8511008a 0x138c32e85211142 0x79965e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,415984427043245742130542747668),(1,1491011),(2,1805979735667294212),(6,15705145477),(9,15705145479),(11,15705145491),(12,702641815212294172),(20,130868728892618215167950853),(21,6789217063577542893701),(25,4624934147632914851794182187778205),(49,6198651001501764984857),(60,246384540333796576324414457017717401780245),(61,653654104027051669067353104388),(68,65288783476248604302254213),(77,900812294652559497),(78,1031423831812808851),(80,2048751176628746425861783922286597),(92,66498483964537087500370053),(97,47522050948155554692703369871835144196),(101,144294679154210597108698960016868626284550),(108,3732416506929978754610264835981447),(116,10404368998033204142103),(117,125908846321771),(118,126033542186047456325828627),(141,163423802254450953630540414980),(143,207993875794555023565875363844),(157,8449599696438547423365),(164,84628054382804577703632915),(167,8052809885671217246535492279984153),(179,262474118076966323544475885574),(183,99517816037510),(186,626473526762809314453939830934),(188,19275672138467955724088101795205906440),(200,548888),(222,14905446623357811671084),(257,231980319633811849511895247523618401842687926962634756),(258,954875284611965093),(259,990910679572062229),(260,2941237),(261,65289410611503914898604180),(275,10773132750418941878276),(276,247607956756593339174915981316),(277,10773348927599370608644),(283,828761848849604741),(286,810742502202318980),(287,1026915284316102788),(290,2150190453584585897409895756611588),(296,3991994021096221501340137090413146846458331140),(297,10847144907794660253702),(298,10847144912193109417990),(307,136905171460322),(308,1035923583082487942),(309,1035927981531652230),(315,120960574890144),(326,8523224525002509721750),(333,6752323580377926148246),(334,2150165700526935801809428260470790),(335,1769972931565568044),(339,235),(342,1315885541293805062755913011391653921654480937),(344,3247018808625449869320),(347,59488956659663841706005026728650768388),(351,9335119983067084021922),(353,130870204740245898366582796),(356,15973613741),(365,886396201694690895436865437737),(366,4549839325455166303166489105332331455929786409),(367,10920940888539839766533),(370,11437512780695877312527),(371,93091568209844249846513669),(372,130870278536229392593764366),(379,1139542110049312935),(404,255937895151159081021337783676781648158076861900054532),(413,1387141674136010772),(418,139103590645948),(432,1396149973036613654),(436,819702964561322007),(437,17282053251296826546188019068156821526),(458,12839492380485755699228),(459,19275915537287626663686616996913905672),(460,1139531664150741020),(462,138548666638360),(464,15237555588273461977113),(465,1270082716897075218),(466,130870721258093759498174490),(486,1139511323186667673),(496,623978001639660807331530440857),(505,990890882390327348),(516,846777347407683732),(520,10920940892388331790341),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(532,247610980104290664207699984388),(533,11953940561512800755716),(534,11953940565911115702276),(544,1026937276964864197),(545,954875284611965060),(546,1053967670822109381),(547,1026937276696404100),(548,1026937276964839556),(557,9297992278594801811480),(558,15053002578593220976646),(560,13423403142),(561,15436669062),(567,4464580488033418534937),(571,139102986404013),(575,68916741666347340694356100),(579,15839584464),(585,15053020595190753755202),(586,923326993851793540),(587,2150190453584401461496005454520324),(588,1671331),(596,59157542118927522824365464420080042061),(603,7564052382712339865754),(619,7563957791726800871560),(630,1535760461839237140),(632,14228807826),(637,12544200349672429617172),(641,139104998891581),(642,125359158239381),(649,1540279456911376406),(652,1860035030454681622),(663,10330573013989153996808),(668,16711852233),(670,16711852185),(674,16711753881),(678,103065538357668497993728060),(679,15385134047211947704346),(695,7969952819276588228755),(696,139102516584605),(697,1139532212296941592),(705,1121500773102297223),(707,15436906723),(713,139104999669917),(715,2454429084098647300345526502080548),(717,1031424932129874068),(725,824258248752439446),(750,124825391300854247923982358),(751,1387199398966370324),(752,3300654586388159899674493626128887334977028100),(753,178283313818643190094904737796),(755,107599010100150317097787465),(757,1639378441399271468),(767,1135037413527748780),(770,201218077802574),(771,201218077605934),(782,1396180210076278806),(783,309517654471344368206515503124),(789,108203399286036679835312166),(790,63140865368410444705342629295335899156),(795,42041906553441638036667007117381894164),(840,128656552132660),(852,1751936540138848260),(853,16711606453),(854,1769950938648330244),(855,1787965337157812228),(856,4624934140076242909375426030968980),(857,1751958533056086060),(858,1823994134176776196),(859,76169005104757981714546742),(860,1842008532686258180),(861,7748447747163028619411),(862,126034354072504369630814285),(863,31133086873886977576738838),(864,3514653),(865,126034501461787381667758092),(866,3547445),(867,15237542059880044871702),(868,255046176864326375480163336233),(870,3252489),(872,3219725),(874,29961965646351452185332491228553027368018006638600),(875,3547409),(876,128452353101016640017170444),(878,126033652970117782307250201),(879,163424406791147737239764647940),(881,3434472667045966905915179945552604041633259526),(882,9297848145814540156980),(886,3514649),(887,3547417),(889,3416349),(890,19275672131039408277628379748389519372),(891,262470492037476332793191841836),(892,3547421),(893,3383583),(894,19608161676624737146870827046683254806),(895,3514655),(896,3547423),(898,6789226074625289691271),(906,139101979844796),(908,1337603178216423456),(909,3481897),(910,1139536614974202029),(911,3547433),(912,126941269622481847775969294),(913,15301836900),(914,1783483730447679532),(915,1819512527466643500),(916,37480722140567033904218156),(917,14352044320389790793794),(918,14499618272979467206722),(919,307041169708493860410606764060),(921,15237560094622271291418),(924,224307217989731),(925,222108194734179),(927,2531609),(928,18740564052032768300023828),(931,990910678767501457),(932,62870636653085369849487502),(936,3547447),(937,126035018231867610875183154),(938,8377625554007159994497039079997458),(941,93393799624234754296659988),(944,15385107008019447037972),(946,3547457),(949,3252549),(950,3285317),(954,118760746303684),(958,3481929),(959,3514697),(961,1837536825943212090),(962,1819522427433730106),(963,14610298737421724516418),(964,756685010740740136),(965,1026900988382969956),(966,900800198816596040),(967,32039854998555396720312336),(971,37782732284096247601995805),(972,972894631594926281),(974,19275996696640531480412628307396861988),(976,1139511873076871343),(978,828762948898250902),(980,990910679036272800),(982,954843394345042004),(983,1134987379439861884),(985,80273342496854),(988,819735405523927094),(989,1035908187637710950),(990,684627416702812184),(991,810728206269186100),(992,657604719426961424),(994,1126024165750956215),(995,3481957),(998,108504929629537204097810440),(1000,3449191),(1001,3481959),(1004,110514207752345),(1010,31133566489239492302766102),(1011,124826092412252981700476978),(1012,881506399244266231986032812052),(1013,1139529467276050580),(1014,3209981195945246973981),(1017,1010191111911895880212456988738),(1018,84628017489329076144701465),(1021,107598382910851808959569961),(1022,126034354072493372836585513),(1023,127006881996969),(1024,118760746287240),(1025,9335011878529454473350),(1027,3121473),(1028,1026930674324283433),(1029,15348087403687419478024),(1031,419247152002633912475140212974032112369668),(1035,1116994424628510761),(1036,419247152002633912475140212974033521770502),(1040,13208364209366676987945),(1041,8449581680390435315848),(1046,1134986279256465449),(1049,16980222128),(1054,1531272257522393141),(1055,125908377215112),(1062,19275996696640531701773554442528407620),(1066,815235655193903188),(1071,6004321182859828938078344638955526),(1072,14228750420),(1081,1031441426146336915),(1086,89464347894028006462652423),(1087,80273342496798),(1094,11363649245956354228265),(1097,124808865620169),(1099,824258248953725061),(1101,20490771155886431741189140172243196633965342929947791470936068),(1103,16644669560),(1104,1693419987324821589),(1105,125907571515525),(1106,923324245609709713),(1110,6752269527285920596103),(1112,1396163716932059167),(1114,1130504673687732372),(1118,7268841412844082880644),(1119,103366404595866019574505497),(1121,126033763704625420093005844),(1126,9150409303414520447096),(1137,99135643833552435346219033),(1144,59156568563266547544185103954687098884),(1147,93998484012079937745469490),(1148,1040455772025577641),(1158,12654997893409333985302),(1159,126035128849273411341033549),(1160,76473007690317333586583708),(1162,76170776073269245562290324),(1163,35062095778624023061250068),(1164,15973785805),(1166,4353679326864830840857),(1167,3456776136663793465656812243666798028146130948),(1169,1116972980930379896),(1171,299617156656059775173943246868),(1177,11363716799951167463460),(1184,1032472521387962221729939890201),(1190,841837009926021082789779775561),(1195,32702415023542671729326757736682564768141433520132),(1199,262463237744567271133242507268),(1203,10920940921525658525704),(1205,881448370657337264749968433157),(1207,855785096552554646),(1208,6936804533563372576901),(1209,12618104419557713813526),(1210,3416421),(1211,1265559879641776150),(1212,26599578080260235085398024),(1213,11363577188362450542617),(1214,3383639),(1215,2810185),(1216,3383607),(1217,217896187293743957622208512008),(1218,2393542236369772647757286555721750),(1219,3416445),(1220,130857387319462),(1221,84628017489329074735357972),(1222,8117288054694178078860),(1223,2810137),(1224,292180146433521171515771633681),(1225,1540279456911220758),(1226,9335115471769868869780),(1227,11437373172956055117855),(1228,16980476124),(1229,287233222348656069942127542292),(1230,13872496542763149099063),(1231,103366367693365725098336287),(1232,7969952822025367494789),(1233,1387154318519672857),(1234,1062970470419103796),(1235,108203214782563847118823494),(1236,8006697641899207491636),(1237,119307280253000),(1238,119305065267224),(1239,15973613677),(1240,2810197),(1241,2793793),(1242,16980418780),(1243,16980345020),(1244,8449455565305607004329),(1245,2393611561919589466091272555495444),(1246,626468995135876361187879043229),(1247,833265447134494760),(1248,139102986346669),(1249,119307279958088),(1250,2941271),(1251,11474397264393022095380),(1252,3416405),(1253,1391646373744869408),(1254,689132662241525788),(1255,119307279859742),(1256,833250051756556328),(1257,16980476092),(1258,136903694655657),(1259,65289853472986468395065491),(1260,8117540287063462060180),(1261,8412616103304641421340),(1262,120959769247897),(1263,977366891314610204),(1264,11363739315200122454036),(1265,959370087072440467),(1266,6936804533563641110676),(1267,70728949673531531723030678),(1268,7342632896587577229447),(1269,1040432680737775752),(1270,900803498021822473),(1271,833250047327371304),(1272,6825997952930667626524),(1273,7969952822025031950483),(1274,1053947328648847525),(1275,3416373),(1276,833250050884157480),(1277,833258850064728118),(1278,139101979771037),(1279,10367592619970448998420),(1280,2793781),(1281,2352977417163207235219136799080468),(1282,2924885),(1283,19275915559573569796066474858350149652),(1286,1053947328447479970),(1287,128150748948012475185659933),(1288,3514709),(1289,217903139613466041255649902612),(1290,16711590057),(1291,101166412488840),(1292,139102985756733),(1293,12618036865012607426579),(1294,3383655),(1295,2941285),(1296,103367511405016791359152153),(1297,16980287676),(1298,139104999612573),(1299,130855844028613),(1300,1053961074020753568),(1301,139102180974761),(1302,101166009729078),(1303,2039897),(1304,9187433413538822389784),(1305,1121498015665127448),(1306,65288783422205409042309253),(1307,1031448573777617060),(1308,11363716812595618291732),(1309,4650168178185767948605416452004964240816775205),(1310,1387164214124453908),(1311,16980435134),(1312,9335106447525834768546),(1313,11363716799950899028004),(1315,828762948898160788),(1316,257522057164172478927826354196),(1317,1139536614974398628),(1318,11437512784544503603238),(1319,62871706505693199774892168),(1320,9335106447525364908189),(1321,3514711),(1322,2810167),(1323,579413369151215735964855189654),(1324,75262642718388286111776792),(1325,107598124629397786098835497),(1326,1035953266741813289),(1327,9298230998519091167436),(1328,954862087250321460),(1329,138000387637410),(1330,217903744076384856869003640854),(1331,102762421323925919114084425),(1332,810733700538114069),(1333,15973843025),(1334,9298230998519090905260),(1335,812119194395110487953636663321),(1336,8412616116498780954676),(1337,8412616117598292582454),(1338,8486403092793753395252),(1339,1035946675511304388),(1340,846777897297813668),(1341,8634116660276118233255),(1342,11363577185613537116185),(1343,1121496924677243028),(1344,812120101089475198925517692953),(1345,8633927506343123763357),(1348,7379400237759766667285),(1349,626472924144776577593654968482),(1350,7379454324941129851014),(1351,828761849185280148),(1352,11363577184513824161817),(1353,99438428704291852191825940),(1354,1121499673590669476),(1355,9150490359409638965264),(1356,1139536614974136484),(1357,2793753),(1358,65288783485265699161669767),(1359,2109588490735310590562870363340808),(1361,84931392655893696445202454),(1362,26297272838392927807021076),(1363,56829324605287432133439569433671172183),(1364,15975263202941212065817),(1365,12581075792630986752020),(1366,2352987321590326626475598363672596),(1367,102762421305909871135719444),(1368,74960817064825511073480744),(1369,7416419872882147139732),(1370,84628054247701536751951879),(1371,1396163716931960863),(1372,16980492478),(1373,84628054328761381772492805),(1374,1031448573777313925),(1375,103367511405016790554009622),(1376,103367511535621730644574230),(1377,89464237222577360865640456),(1378,10367606130769331109908),(1379,900767759061950487),(1380,972888033719558297),(1381,1126024165952250003),(1382,102762421323924269040902169),(1383,828762948696850455),(1384,136903493353625),(1385,136902688047257),(1386,2941225),(1387,107598235332395619655786537),(1388,1135011022027194523),(1389,14942159953224739758086),(1390,93998336303003415255498774),(1391,76169374120719644240347284),(1392,2040009),(1393,125909249663140),(1394,128656552272037),(1395,17282053251296826546188019068156821535),(1396,17613609726801645310645872814238875652),(1397,15839584432),(1398,15973589168),(1399,1368207),(1400,89464347903039054343880729),(1401,10939990167),(1402,6715317451105014849557),(1403,16711852216),(1404,102763306749625409193877524),(1405,7969898772232433442952),(1407,10201784453),(1408,292188911514715843286486138900),(1409,292180448849497559105689272340),(1410,8412562077158187901096),(1411,2941269),(1412,896317493198864519),(1413,19275996696640531701773550594036367368),(1414,136354877857879),(1415,103669226351078687398985736),(1416,1071983720276615343),(1417,7969822193993922060423),(1418,103065279950113134065795094),(1419,65288783476258500376731781),(1420,1139529466739499168),(1421,886400735498763035597200875593),(1422,103065206253218178899132484),(1423,703177750965524787600768081940),(1424,59155777727579552254229880347520966724),(1425,6896583820305423996690734640431124),(1426,65289410679057909577621637),(1427,124523639479311455545344068),(1428,1130506872912519316),(1429,56497321736009720508278135644446408772),(1430,8523251547150365376687),(1431,544992735355641878),(1432,107601666485341776270606372),(1433,139105000005820),(1434,221502997016559089918075834167429225614762821153767428),(1435,56497220306621171344277607955120693330),(1436,127008760733831),(1437,886400735498763035597402202185),(1438,1071983718196297894),(1439,1022420481855627428),(1440,1022418282630906004),(1441,3166850113202627131669033295454382120826470417),(1442,8523224525002509566087),(1443,17282053251296826546201529867038933014),(1444,886400735498763035596462563366),(1445,1135011021691650204),(1446,8449437547608159715461),(1447,16778772591),(1448,76473192018133288295506082),(1450,130855843790957),(1451,108203214782563847118823462),(1452,8523368653936024158343),(1453,12215050373),(1454,70728949673533180990472342),(1455,792721505079361672),(1456,84628054391824420939399176),(1457,13208332683068834390054),(1458,2393574423416105608748880187596822),(1459,15302492260),(1460,118760746303624),(1461,9150485846462082768921),(1462,12618104419007823683606),(1463,16711614617),(1464,1067469673342738564),(1465,102763306749625409194074141),(1466,7969952822021810364549),(1467,103367511472571335861485641),(1468,1040450274668380295),(1469,1135007169977704471),(1470,9335115476717939490980),(1471,9298185943824139460677),(1472,125355601207437),(1473,7859137233649826865285),(1474,16980410468),(1475,1540297598853357590),(1476,138553766912117),(1477,7859263343234412232836),(1478,990910679572709523),(1479,109963377180735),(1480,125356406153333),(1481,9298185943824139755625),(1482,8634116659177344802952),(1483,15503614118),(1484,287228385538451353318900097044),(1485,35062058772539289297477652),(1486,56830784658962734433899197080849817622),(1487,127008761110697),(1488,990909030103941189),(1489,846777897163571333),(1490,6789226070776663449735),(1491,262468981064678267941168398340),(1492,69520245219352135872135336),(1493,227807566732794247322431291400),(1494,13208332683068297371689),(1495,3456776136663793465658928048318557219538911236),(1496,954862087519248519),(1497,11437512784544503349267),(1498,11437512784544503373843),(1499,2454463750953809558977229491585032),(1501,139100838273117),(1502,19275672138467954986321925487148081172),(1503,6004316231099598000573751083728900),(1504,139102986404027),(1505,103366958002694580072947734),(1506,886400735277397602011667947561),(1507,127008962543780),(1508,8117540287063797440669),(1509,9335025395928628043977),(1510,8117540287063797440645),(1511,255046176679795867854066466838),(1512,11437512798288398827539),(1513,138551150149807),(1514,10773348927599706152964),(1515,66497856892333821558669452),(1516,1022574140041488767624826994738),(1517,16644489335),(1518,11363649242107258052628),(1519,138553901129830),(1520,13134604256868827963428),(1521,215421516141055859897210675204),(1522,252563344724350999821138575364),(1523,84628054382809525573066757),(1524,1022438075987951764),(1525,26599578147826874349461524),(1526,2454463750953809558968432324689940),(1527,2454463750953809558968432324689928),(1528,15503851696),(1529,107598678076773038438522948),(1530,107598678058756989990314020),(1531,9335043396581295685780),(1532,139104999932013),(1533,2040021),(1534,8523251546600273993878),(1536,10330573045875393896456),(1537,15827702749603867836436),(1538,76170185763930494244798588),(1539,2109588490735310581555671108583432),(1540,8523224525001905701000),(1541,15503769766),(1542,386605299826214757733571640212996665507844),(1543,13134604256868827963460),(1544,16980025517),(1545,855784546460942375),(1546,15503999142),(1547,1819512527466668073),(1548,127008761110703),(1549,1671254),(1550,855784546662424726),(1551,15089819494550180372486),(1552,84930876147055783683063816),(1553,68916741670855888258367620),(1554,9150292209824074612856),(1555,10330573013989154013204),(1556,16711999714),(1557,7859141737249454194841),(1558,5030626910986569414965381804793976),(1559,70730573135648049870733460),(1560,2941239),(1561,126034796735813694035361812),(1562,26598397344524330000916488),(1563,103366442524835),(1564,126034796825896133218549828),(1565,7969930299079226695815),(1566,16980287693),(1567,579420320474669516182225436829),(1568,8707894651362471149736),(1569,68916557090809215412502669),(1570,47282691186711),(1571,102763306749625409193877529),(1572,11437512780695877181465),(1573,1139536614571540648),(1574,108203214755541699263078479),(1575,99139259480963673854910532),(1576,215511728767022),(1577,2039961),(1578,7010591510958326538409),(1579,55616823422432118175875205),(1580,15504023750),(1581,1396146123605008409),(1582,13423403159),(1583,12483518615),(1584,684615316571127832),(1585,139104999669921),(1586,1139529467276329108),(1587,139105000005852),(1588,129661574212671980068962324),(1589,756652568838610967),(1590,125908041703600),(1591,7969822188495894134932),(1592,107603142224867673034735684),(1593,63778253305456582278062212),(1594,12618117929806705647647),(1595,7969822190145161560199),(1596,8449491592453157060756),(1597,8486529194685113376822),(1598,68915560935102388437680260),(1599,125909249466541),(1600,129757876101284),(1601,129757876101316),(1602,12618036865563303256086),(1603,13208620914545437368393),(1604,7261573110939566468578862659461193),(1605,2393596711475411674346944002048022),(1606,103669742931986839857840166),(1607,1035925232349929606),(1608,139104060350652),(1609,15839338672),(1610,708129812284214559682131632150),(1611,19275996696640531701773557191911440404),(1612,8449437547608159789189),(1613,9297992271997732044824),(1614,110514073182344),(1615,855786745887121574),(1616,84628054238688839737745430),(1617,1040457421293019305),(1618,139104060408019),(1619,136903694655641),(1620,16980418748),(1621,8117540287063193264261),(1622,7416419872882147139734),(1623,16980025501),(1624,8781690611767021191318),(1625,13691453464),(1627,103367622220589222437920838),(1628,9335124486663490076834),(1629,7969880750134456926341),(1630,12581075788782494711816),(1632,65289410570967669760229511),(1633,1387155418031472669),(1634,13872496543862660726837),(1635,8449559153044570308740),(1636,7383678546517717019819654160678953),(1637,972890232944361608),(1638,8449581680390569533588),(1639,16711606425),(1640,139104999932109),(1641,16980344893),(1642,16980082845),(1643,5132071146352543551684886922543254),(1644,2393542236974973494869998593818644),(1645,2474746160557239841457292339200020),(1646,15827837887833084313622),(1647,972894631594926228),(1648,130855843733649),(1649,16711491737),(1650,11363716799950899027988),(1651,972894631259308180),(1652,16711590041),(1653,178283314408939000453610389508),(1654,8707894651363075236021),(1655,139103590695076),(1656,26599578147826874349494297),(1657,16711999678),(1658,16711999551),(1659,84628054328761381772509201),(1660,11363757332347545362452),(1661,11363716796102272589844),(1662,1139536614571671716),(1663,846844682976048207787620491286),(1664,15237406969484215246873),(1666,76473782516625421978943650),(1667,139104194502857),(1668,6789217068525815013509),(1669,16980476117),(1670,10920940888539705516040),(1671,262470492037476332790507159556),(1672,12027736547755672788998),(1673,11474406286987721613334),(1674,26297272851907576523563039),(1675,1139529467276443844),(1676,16711606441),(1677,136903694672053),(1678,110514073313433),(1679,881448370657337264749968695332),(1680,139103590547632),(1681,93091568209844249846685716),(1682,828759099802173573),(1683,84628054184646193696636945),(1684,792717656788680840),(1685,139104060407987),(1686,16980222140),(1687,8744747577974843482260),(1688,71939720383737310022566057),(1689,950360688592978068),(1690,824258249356419222),(1691,12618104419007823290390),(1692,419247151880939454853230208444748456411142),(1693,2028486098790218399601680219283477),(1694,35666558697448432440909844),(1695,103915929854108),(1696,846777347407683748),(1697,8449433044008532385925),(1698,17614096571487847391846150224063021060),(1699,3791296845040390002765814717956572204096831517),(1700,990909029500002437),(1701,11437373172956055117849),(1702,589400632384017685013273548991016498176036),(1703,13423403145),(1704,89464348029142593159110664),(1705,113643491687329514818035737),(1706,2150187984958800258232302042628102),(1707,93696104915640006664953897),(1708,93695551328666361425813529),(1709,84628054139606348930883592),(1710,84628054382816122173046792),(1711,15975276698345052209160),(1712,89464348038150891925479432),(1713,6789194545577391874085),(1714,119989023840511190087385094),(1715,64382642428287602228510852),(1716,84628054391816724358004743),(1717,4549754935427825069846881310641578529901584412),(1718,2454429079867296237708086993920004),(1719,299616552193149982701286268948),(1720,31058203372631436463359943398578107975207581958148),(1722,1035927428419862556),(1723,110514207752328),(1725,12839492372788234780700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70e2ed85d90fcd 0x7ec248c9dd1101 0x15642a981c30daa 0xe6441888531122) (w 0x104413d830b06ba 0x192c6b6801d0046 0x2cbc27b85510322 0x1fdc3bf87f90e3e)) (q (w 0x138c32e85210a22 0x1fbc4be807918ea 0x212c19443999142 0x19f60ff88148823) (w 0x113414e8c0f12a9 0x13dc2a889b50922 0x114072830b0cfa 0x86422b87388d9f))) (q (q (w 0x9e43f3829d0e4a 0xd6c1af87850386 0x138c20383e507d2 0x15742aa81c5037e) (w 0x45435a86af0d72 0x10420dfc04501ca 0x1fc44ba85510d9e 0x4542ad855518ea)) (q (w 0x14844be8511037e 0x1fe43b2871f09c6 0x64459788a10fde 0x1574448864b0cba) (w 0x18c03c8c750732 0x22843f7897d0002 0x716180872480f3 0xc0610b83bd0675)))) (q (q (q (w 0xcec160c2c10bd5 0x217a208c21d0fd2 0x29ca367c46908a2 0xafc4cc46d5936a) (w 0xafe15388b312a6 0x1b5620d86d519fa 0x1b864ad8c5912c5 0x114406585530daa)) (q (w 0x85410e842908ca 0x1c2622584a30aa2 0x1b3c34784110851 0x1f7438687090676) (w 0x1c7c0c886b90d5a 0x128c4ba87f90d8a 0x1fc44e484fd09fe 0x25f428880450c96))) (q (q (w 0x197429088a10fde 0x221a208cb2f09c6 0xec43478891068a 0x5741a0833f043a) (w 0x9fa384c5510646 0x86c010833b0802 0x13f427f87090822 0x138c29087f11392)) (q (w 0x22843fc871f0d8a 0x2552208c64b165e 0x10442ea87e901d6 0x15444ba87f90d8a) (w 0x22843f889c909fa 0x3ae27185210c96 0x1cac3b6844d0855 0x128c2af87b10f6a))))) (q (q (q (q (w 0x18c07580008823 0x178c0f9840681d7 0x305c392827d07da 0x10ae0c886b50d5e) (w 0x319c15fc2bf1201 0x34ec3f386750dc2 0x138c32e864b08a2 0x10aa2eac6a50896)) (q (w 0x24b2215c191048a 0x21a40fd884713ba 0x2772370c9b5108e 0x21c449b870983f6) (w 0xce42ea86e110a2 0x22843f78117043a 0x175635285510322 0x258a15fc9b5057d))) (q (q (w 0x90415f870b9816 0x1a941908c1704f2 0xecc2a48782857f 0x34ec15f833d0fce) (w 0x138c32e864b08a2 0x1fe4362871f0fde 0x1ad460f844b1142 0x1a942a881050232)) (q (w 0x1b846a68908857f 0x178c0f9840707c6 0xc8419b8c1704fe 0x64435a871f0eca) (w 0x12146b5470f8d4a 0xecc13c824517ca 0x1c3c19e8401077a 0x46408b864b057e)))) (q (q (q (w 0x1fe4362871f020a 0x15440c88c1f1142 0xb043fe42bf8d4a 0x175415f8bf50b32) (w 0x1fc44ba81470c96 0x41408c86df1142 0x6440228c1f0fba 0xe5215fc6a509ee)) (q (w 0x45c35282bf0916 0x6440228c1f0f6e 0x15642a98786857f 0x71618381c48583) (w 0x21a2183c6a50e15 0x294443543958ad6 0x2ccc2d182130b0a 0x1b541ca82a70bda))) (q (q (w 0xb5c12083070836 0x19ec60b872504fa 0x10743c387e70cea 0x113422884691a76) (w 0x138c32e864b08ca 0x1fe438f87ef022e 0x85c10a844b1142 0x15ac43143078672)) (q (w 0x16662f685a48673 0x175610a86e1072a 0x175442887d9126d 0x1abc2258117060e) (w 0x11408c81050d6a 0xafc27c841b0322 0x138c45087f11392 0xc1e35285210c96)))))) (q (q (q (q (q (w 0xcdc60b86c30855 0x10ae0c886b50642 0x10041de83b30bc1 0x129c5f2842b067a) (w 0x1b3c2148485094a 0x1b1438f8765060e 0x1ab438686df0ff2 0x6440828119008a)) (q (w 0x1fc44e482bf09f2 0x148432584e31142 0x10ae2b589b4860f 0xc1c436895512d2) (w 0x153a183c6a5022e 0x115c203889b03b6 0xa542f1825503e6 0x305c2f5827f04f2))) (q (q (w 0x18cc19083370b22 0x1fe438f87650c5e 0x1c343ee86b50dbe 0x2f840c880450d5a) (w 0x9563f88975043a 0x178c68882e101a5 0x9e466480ad0e4a 0x100c1de83b304fe)) (q (w 0x2f8412a833d0802 0xc1c10e8421084a 0x1b1438f81170d4a 0x1ddc4ba87f90dae) (w 0x1abc3698c1f0fba 0x64408c8105008a 0x25f428882bf09f2 0x2724597865d0fde)))) (q (q (q (w 0x192c27188a10fe2 0x178c13d40ad8a42 0x1abc39281c505b2 0xee449942558322) (w 0xc1e2f1885e857f 0x2b607580630159 0xcde2a8807907e5 0x76e20381db0391)) (q (w 0x8ac5ea83c3057a 0xed4122454f83da 0x34c0ee84070786 0x64413f82790bc6) (w 0x69c0e440d383da 0x2f940698401182e 0x10a4242849d094e 0x1c1c3aa854f0d9e))) (q (q (w 0x1ad400281ed0e1a 0x9408d86df0d5a 0x644325833709f2 0x39435280ad00c6) (w 0x1be438f876501d6 0x1fc44e487f90dae 0x1fbc4be8511008a 0x138c32e85211142)) (q (w 0xf8c51f40d3965e 0x131c22b81e311da 0x1e40dd829d11ea 0x1c0407280630322) (w 0x25f428880450ff2 0x197429088a10fde 0x1c920ddcb2f09c6 0x9f20eec3e707da))))) (q (q (q (q (w 0x78c06282e10bc6 0x101c1da81b90e4a 0x64435781dd03da 0xc2c0d38c0c818b) (w 0x10940628401182e 0x1d540dd84f914ce 0x1ad400281ed0da6 0x86408d86df0d5e)) (q (w 0x18c0c8864b0046 0x3ac07286a5015a 0x1be4380871f0eca 0x1143f889c90ff2) (w 0x22843f7897d0a22 0x2cbc271865d0a42 0x34a440e400581a6 0x9e402f82fd0616))) (q (q (w 0x16fc1208aef04f6 0x15fc2c088ed0c12 0x1e427b88390b2a 0x2b407580630c96) (w 0x1fc44ba87f90e3e 0x1fbc4be85110896 0x138c32e85211142 0x76a03cc00501a6)) (q (w 0x3142f183c30146 0x7b4072819104fe 0xc2c16e8306818b 0x1ae4356870d018a) (w 0x94212811b0dbe 0x2f8403c84f914ce 0x144402280d3000a 0x27244ba897d143a)))) (q (q (q (w 0x1d9438f87010df2 0x1fe43f887ef01ca 0x192c35288a1165e 0x64429084e30cba) (w 0x1605680eb00c6 0x1e633c83bb0d25 0x9e2056c4851af5 0x3160c8824504aa)) (q (w 0x128c065873b17b1 0x278427e84ff043a 0x138c18f81c30a42 0x34e228864b0cba) (w 0x127c526827108e9 0x15243c1855f07ca 0x138c10e8d3b0fce 0x39627b87b7063e))) (q (q (w 0xecc13c82430e49 0xc7c19e8401077a 0x90c17282e881d7 0x19ec1018c1707d2) (w 0x13e43f3841d0196 0x181406980e51a76 0x1d44290844d08a2 0x1fdc3bf87f11392)) (q (w 0x197427187ef0386 0x1ae43f186b50c96 0x22843fc86c51986 0x34e10b821d063e) (w 0x13f427f84a30851 0x46e124891e81cb 0x2f9424280ad1ae1 0x85c06980e50236))))))) (q (q (q (q (q (q (w 0x1a9466180eb043a 0x1b1438f87510a42 0x70c3f889c90ff2 0x138c45087ef063e) (w 0x1edc357864b0cba 0xe6c3c140ad8d72 0x64405640d38a92 0x2b60b2815f00c6)) (q (w 0x2b408c821b13c1 0x2b645087f90d8a 0x221c22585990e15 0x106c234827d0482) (w 0x2f5414c829d09f2 0x138c32582150456 0x1fe438f81630a42 0x1c1c45087f11392))) (q (q (w 0x5940af86b5089a 0x70c14e40eb88a2 0x9e4234835d09f2 0xe8c3f341bb84fe) (w 0x9ec054835d0392 0xcdc27c8469083a 0x58c200830b080a 0x1abc37886d30df2)) (q (w 0x6ec22886b50e76 0x46b6844d01d6 0x27244be8511015a 0x5943fc871f0fe2) (w 0x2cbc45087ef02be 0x14840318191000a 0xc14325865d09c6 0x1c7c32580eb0376)))) (q (q (q (w 0x35b43f889c90ff2 0x6440b280ad0002 0x1134597815f00c6 0x22843f7897d0a22) (w 0x138c32e8521000a 0x1f9c33b8d468153 0x11a45df835d0386 0x1cec054855d09f2)) (q (w 0x27243fc871f0c96 0x2b40008d6d0fe2 0x6440af86b50e0e 0x1144597816500c6) (w 0x22843f7897d0a22 0x138c32e8521000a 0x299c607829c8153 0x113405480eb8842))) (q (q (w 0x5940af81910c96 0x35b43f889751392 0x1444056800100c6 0x148445087ef12fa) (w 0x1459784e30cba 0x10a40df84f88153 0x9e41248be5090a 0x1ad438384e30456)) (q (w 0x7220ddc16502be 0x2cd40d785e303ee 0x13e421484850912 0x138c32e864b037e) (w 0x1d940b187ef0a42 0x27243fc86f90e3e 0x1abc37888a10fe2 0xaf40c8816502be))))) (q (q (q (q (w 0x35b40dd82970576 0x2724271897d0a22 0x1fe43b2871f0fe2 0x64459788a10fde) (w 0x6be325865d0a42 0x1cec24687830fcd 0x9e4124835d17ca 0x192c0dd8297035e)) (q (w 0x27243fc871f0eca 0x1fbc4be85110fe2 0x138c32e85211142 0x57c35a86b91ada) (w 0x6be59781650322 0x25f428880ad066d 0x197429088a10fde 0x13e40028b2f09c6))) (q (q (w 0x178c59a84850852 0x1c7c32581af0616 0x43f889c90ff2 0x1fbc4be8511015a) (w 0x138c32e85211142 0x594031819102be 0x6be0548005165e 0xa5434986070c55)) (q (w 0x71413c822b0576 0x2cd403c82490bc6 0x121424584a517ca 0x6bc2ae84f90852) (w 0x27243fc871f0c96 0x35b450e87f1130e 0x25f428880ad0002 0x197429088a10fde)))) (q (q (q (w 0x1ae43f186af09c6 0x6440af86b50e0e 0x14597816500c6 0x6e420340798152) (w 0x7dc317835b0e66 0x86414e84930236 0x165c2eb84a90bc6 0x92441085811ac2)) (q (w 0x1ae450e864b17ca 0xba4392411b8322 0x6be192835b06ba 0x124441c832910a1) (w 0x6e6247848d090a 0x3400b801310fd 0x6e40ddc2a70ace 0xe6c20381e716f6))) (q (q (w 0x58c1ac8783073e 0x57c0c881650d72 0xed420341c5891a 0x90c1af81f70e4a) (w 0x162c13f82790bc6 0x1abc0d781c50fce 0x46c26384c5091e 0x1d444ba80a900f2)) (q (w 0x6fc27c815f02ca 0x35b43fc87650e3e 0x25f428880ad0002 0x18c0c88b2f0fde) (w 0x22843f889c90cba 0x148432584e3000a 0xd7c0fb84068237 0xf0c4b382790bc6)))))) (q (q (q (q (q (w 0x57c0c8811b0432 0x1fe438f876502ca 0x2b400080631ada 0x22843f7897d0a22) (w 0x2cbc271865d0a42 0x46e03c80a9000a 0x1f8c5f286071041 0xca441c41af8d72)) (q (w 0x123424281b90cfa 0x6bc5bd81bb091e 0x28740b1835905fe 0x1fbc4be8511015a) (w 0x138c32e85211142 0x46c18580790152 0x57c031819102ca 0x1e63528005165e))) (q (q (w 0x2a6271844d01d5 0x45427c839910f1 0x2b40008079004a 0x58c4e4897d0a22) (w 0x228459787f10fde 0x138c32e864b000a 0x2df2000c0630a42 0x17b41a283b10bbe)) (q (w 0x107422980ca800b 0x1e62b58708804b 0x9ea020c04110f9 0x10428b8043007e) (w 0x8441078372807f 0x10e30486a28083 0x2b634d856b10d5 0x11c2065c5851829)))) (q (q (q (w 0x1eba033c45300ce 0x2d740b480eb82d6 0x291c5a68a8f041a 0x256c484845b0656) (w 0x45615388f510a2 0xa9c1f985670d21 0x6be31c859c8237 0x2eca081c1030539)) (q (w 0xa9c15941b982be 0x6fe1538a288377 0x29420e2c2a714d9 0xa9c54141c9854e) (w 0x78e1538a5e83b7 0x2832115c2a713e9 0xa9c5204245854e 0x9ee1538b5084f3))) (q (q (w 0x279a14ac2a716b9 0xa9c5ca4297854e 0x36153800c8533 0x5a009c2a70025) (w 0xa9c6174017854e 0xace1538444853b 0x2a2a15dc2a7187d 0xa9c68242bd854e)) (q (w 0xb861538cb885bb 0x2b92172c2a71379 0xa9c69842e9854e 0xca61538a7a860f) (w 0x335a19bc2a714ad 0xc943f342a7854e 0x343df435b8cf2 0xd7e1f4872686bb))))) (q (q (q (q (w 0x13fa000c26d0001 0x5c3dc41038206 0x5c3d74399801a 0x5c00987ba8737) (w 0x18c41b439f801a 0x97c60540638002 0xed64d88bc28747 0xd721ddc23318f1)) (q (w 0x16921aec0170026 0xa4a1e1c22f0be2 0x1e22200c4430116 0x1642202c00d002e) (w 0x9ec204441d8b02 0x237c088883a8853 0xee057803a888b 0x2be1bf837d00c5))) (q (q (w 0xe6a234c60903c5 0x82a1cdc00d0026 0x7ec559420b8a82 0x11441d1896288eb) (w 0x150456444858896 0x27243f888a08917 0x9e2247c0fb09fa 0xc743a944918c1a)) (q (w 0x12962298516893f 0x129e108820d06a5 0x45c41c44a98852 0x211a262ca69105e) (w 0x214a2a7c8eb0222 0x2c43f455f83f6 0x91462a4597802a 0xcac20483d503b6)))) (q (q (q (w 0x83c57983768b7f 0x9140ed89e48bab 0x7cc40945df87ee 0xa6e12e829a8bc3) (w 0x6722f1c27b136d 0x26da2f5c0970a82 0xc540dd46058392 0x584252462b861e)) (q (w 0x12961198d4082c3 0x22c233ac2fd080d 0x91419b4677863e 0x19ee2fa8998866f) (w 0x1ae42c580d30fcd 0x18ac306861681a7 0x1a6425683d104f2 0x12b633f85f30d2e))) (q (q (w 0xd0419f82e701a5 0x8b46a040d389fe 0x5c009801885cf 0xcc4609458b801a) (w 0x183446b81bb16ae 0x9141708a3f0c02 0x22544da867b11aa 0xa4c165869c8cfb)) (q (w 0x20ea348c3150bea 0xda441d46c395ea 0x22440a988508d9f 0x28b436784290dab) (w 0x1a94597848f028e 0x18c290864b09c6 0x49c09c87bc891f 0x270436a46df905e)))))))) (q (q (q (q (q (q (q (w 0x51c51686cf066e 0x123c2a886a5165e 0x54c43c448f80c6 0x123c41c8b2f0dab) (w 0x2cbc05786ce891f 0x1b8436a88388dc3 0x20c2247c48f165e 0x11be2378b2f02c6)) (q (w 0xcac14d448f891e 0x106c1dd8a728dab 0x166c2548b7e8dc3 0x4c3c444a98dc2) (w 0x2a3c68485670246 0x237419582951382 0x166e51680011192 0x12b41ccc0130731))) (q (q (w 0x24da385c9090dc3 0x1c2c2148485890a 0x13e43ca897d0a22 0x197432584e30952) (w 0x27bc51685eb0a42 0x1eba254c1470002 0xa541bb825d1822 0x48c099870b0656)) (q (w 0x27bc516859b0952 0x12a659781470002 0xeec4408a67110d 0x21dc1c485eb09c6) (w 0x13f427c80fb0836 0x58c45087f11392 0x138c59781470952 0x1a9400085210c96)))) (q (q (q (w 0x106c68e44a9891e 0x27242c484f914e2 0x138c4b987a30236 0x231c290865d0c96) (w 0x46a2cdc8f50002 0x23d429084e314ce 0x97c5cb470b91ca 0x25f42888a75051a)) (q (w 0x1974271870b0f2a 0x1c2e00088c70a42 0x25f4288844b16d1 0x150407d84fd0f2a) (w 0x51c38580970bd6 0x138c4f788df0b36 0x231c290865d0c96 0x58c43c459b8002))) (q (q (w 0x12a42cd8b2f0e17 0x25ba254c48f0d4a 0x19fc0a387a505ba 0x225446488dd165e) (w 0x136430c459b8002 0x3ae07589088e1f 0x1c3a388c25d0f5d 0x294c65b47138c1a)) (q (w 0x2d8c228872b8faa 0x24dc120825f12c6 0x197448481150d6e 0x10a4370411582e2) (w 0x138c2f581150b36 0x51c51685510b36 0x27bc35284a9165e 0x1ada08ac001091e))))) (q (q (q (q (w 0xa2235bc9090e22 0x1ee40418259061e 0x26dc13d834d04f2 0x45409181330d6e) (w 0x166c5978147145a 0x12a42a8800113de 0x13fa08ac48f0d4a 0x220444384210152)) (q (w 0x192c2718c6710a6 0x17ac33f8a250a42 0xe242a881710322 0x22042aa80248153) (w 0x5c40c88d1d10a6 0x13fc20d867f144a 0x21dc5bd80a901f6 0x27244ba897d0a22))) (q (q (w 0x51c0b1815f02ca 0x228459787f10fde 0x192c271811506b2 0x1a9400085210cba) (w 0x1a42054c4a9091e 0x940814115812e 0x148432584e3089a 0x1cac5b141038aaa)) (q (w 0x23b432e88e514ea 0x2bac1bb8241022a 0x17d418a83f31a56 0x138c4f788df066e) (w 0x23d444c8001118e 0x15440548b2f028e 0x1c2c24786a50952 0x392054c0a9165e)))) (q (q (q (w 0xd040698115804e 0xcf20b2c4ff09fa 0x32ca110c3bd0442 0x21442b589990be6) (w 0x1a9419a8111098a 0x16bc42443418152 0xdec300824104be 0xc7441a824505c2)) (q (w 0xcfa1f9c67b0c66 0x13f42a8848f99a6 0x20ec42883f310a2 0x1fe4362814700c6) (w 0x19743f786a5143a 0xd0427e8551165e 0x22843f889c909c6 0xfce32585210152))) (q (q (w 0x258a254c6cf165d 0x22222cdcb7f1946 0x1804120825f0b5e 0xc7412282e106f6) (w 0x28740b285f50c66 0x1a4643a864b107a 0x10844448ca3110d 0x22444cc869108a2)) (q (w 0x1fe4362814700c6 0x144435280450896 0x13fc32e87ef12fa 0x148432584fd0aa2) (w 0x22843f889c909c6 0x12a4597814d02a6 0x11bc054834107e6 0x21642b5867c80c7)))))) (q (q (q (q (q (w 0xd0632e88c911ba 0x218c22883a310d5 0x7ec4f8885d0bd6 0x96c0e443a38896) (w 0x15ac2c289b70b76 0x28fc3ff82dc87e7 0x19fc2b584511206 0x2274484885d11f6)) (q (w 0x2662237c1170896 0x21aa254c56b1a5e 0x642288333051a 0x22c24284a910c6) (w 0x22b45168337032e 0xe8c105846f0706 0x28740a380010682 0x3ec35288a10fde))) (q (q (w 0xc5430a4341822e 0xd645bd43a38c12 0x74c1d68a3e88df 0x2932242c1c90376) (w 0x94e129872707ca 0xb5c0e484770909 0xfcc443822104a6 0x8862b5831f1112)) (q (w 0x114411080110b2d 0x1d44325846f1102 0x1ad422587f90d8a 0x11408c86ad0e1a) (w 0x82c08281710322 0x51c00086a510ee 0xd040b1855f01f6 0x22843f7897d0a22)))) (q (q (q (w 0x2cbc271865d0a42 0x214c03180a9022e 0x144408b834102c6 0x148445087ef12fa) (w 0x18c59784e30cba 0xc0c06a42218152 0x1f426084c70e4e 0x3943658787147a)) (q (w 0x9c35686b50d5e 0x155408183210676 0x206c0ae8cc3077e 0x1140c8887710b2) (w 0x138c27f84fd0946 0x276a03ec64b0a42 0x1b1443880051a3a 0x106c27e85510ff2))) (q (q (w 0x1fc44e484e309fe 0x7ec32585211142 0xc0c68e8824800b 0x28f439381dd080e) (w 0x9c35a86af01ca 0xc8419d86e3004a 0x330c1df85550646 0x7ec0ff807d000a)) (q (w 0x5c40c8800103ce 0x1fe436b86c50eca 0x106c27e86a5008a 0x1fc44e484e309fe) (w 0x1632585211142 0x19f203ec0130809 0x13f42a88a1d028e 0x192c3f889c90442))))) (q (q (q (q (w 0x1fbc352800111ba 0x138c32e85211142 0x35600088c9165e 0x15040cf838310f5) (w 0x3960a38881012e 0x5c464d8cad126d 0x2c641c183988207 0x94e04b8541033e)) (q (w 0xf6c169812117ad 0xdd41fa89990952 0x3940ae8165063a 0x28b419b81710322) (w 0x40c12988fb0706 0x51c27184fd0aa2 0x51c081825310c6 0x5962cd890881cb))) (q (q (w 0x15440c88cd30dc5 0x29cc1f9890285af 0x1e8416e4303913a 0x19fc1c18375145a) (w 0xd04181885c8683 0x1ad439d87e7063a 0x15240b282d702ba 0x113421084230e5e)) (q (w 0x644072846508a2 0x114225814702e2 0x13fc27e84a30aa2 0xa3449740e589c6) (w 0x1e1c47d84570706 0x9c08186af04a6 0xc74191833b004a 0x39466183bf0aaa)))) (q (q (q (w 0x5c40c8800501aa 0x1143fc86c5028e 0x1fbc4be85110d4a 0x128c0318b2f0cba) (w 0x138c11084ff09fa 0x2a445087f11392 0x8a2002c64b0a42 0x34c012c027077a)) (q (w 0xc7c0af89e1067e 0x88427e84ff000a 0x25f428880450d4a 0x1fc43f786c51392) (w 0x6444508b2f0ff2 0x138c054806302e2 0x4290865d0c96 0x9e195828c800b))) (q (q (w 0x18e146864111f1 0x1642054c2150b41 0x150466040d38bca 0x3962118d4481ab) (w 0x40e080810f0d71 0xb020b2c261051d 0x17b40d742218d5e 0xb3c0dd41af98ce)) (q (w 0x82e0fd820a8453 0x90412f85af12b9 0x2b3c129c5d90bae 0x1d4c4be8a1d1326) (w 0x17642ed87f10fde 0x1a94608896885af 0x22ec1b982450607 0xc0c14a43418656))))))) (q (q (q (q (q (q (w 0x1f545298b87028e 0x2414057834104a6 0x446c88bb0cba 0x11d2057c00511de) (w 0x58c4454253825e 0x2be00280af165e 0xc7c4ce81c30fdd 0xc0e25483368387)) (q (w 0x22843f8849f05ad 0x446c85d90bb6 0x148405781c3120a 0x14271864b0cba) (w 0x15741e5854c85af 0x35bc445434196e6 0xb5c4fc884b0222 0x400280af0386))) (q (q (w 0x138c325865d0a42 0x226453f88c08003 0x27145b14005841a 0x11842dd40af9786) (w 0x21bc085884e8387 0xfce4e28bc285af 0x23b453a8661134e 0x106c23e440588ca)) (q (w 0xa24163824488df 0x233414a447586e6 0x214c085883088ef 0xb9e0ed82e688fb) (w 0x156c21280a50de9 0x8b41188476890b 0xa6c491449f9182 0xa6e0998123119a)))) (q (q (q (w 0xa6a251cd4f0521 0x182c2dc429b8656 0x131e65e84fe8953 0x1526306830f0389) (w 0x138c4c8454d8b12 0x227a2afc1f102b2 0x137c2be85978ad2 0x2a6c4c5459b83fa)) (q (w 0x35da2d7c4e309fe 0xa842a445bb8836 0x176e64688be8bb3 0x19f60fa8aab15f1) (w 0x1e7c377815902f5 0xb5c4278af903ea 0x15f2348c86f09c6 0x358c05746b789be))) (q (q (w 0x138c4f589610fca 0x118418346cb861e 0x8543f289610c16 0x248c197812306a6) (w 0xf44365808b0106 0x1b2e49a88c104f2 0xa42367c1f51559 0xc3c04b870f05ee)) (q (w 0xbde46082790d96 0xed627183b514cd 0x167c25a830f0801 0xd5c5a083bb03b6) (w 0xeee1198253025e 0x7e42288a971269 0x100602f898306d6 0x1004365c3eb111d))))) (q (q (q (q (w 0xa2c120832912c2 0xf3c1ea830f0526 0x1006460826d03b6 0xa4c145804d1245) (w 0xd5c4b8862b024e 0xeec42784011372 0x34da200c2331182 0x24d236bc74f14a6)) (q (w 0x16c4b084510916 0x25f414781650a2e 0x2cdc49187950106 0x13cc1dd89150266) (w 0x1a1411988c109c6 0x17ec0dd4165813a 0x1b8654c81ba8777 0x118c25a85b50c25))) (q (q (w 0x13642248059051e 0x17ac5ad8d1d0916 0x122a2dac589012e 0x1b8e491809713d2) (w 0x13cc2da81230266 0x148c427851f126a 0x118c25a84868b6b 0x122c26c844900b2)) (q (w 0x121e2c485eb1a3a 0x112c28089b10a35 0x138c68e848b0836 0xbc455c46f581f6) (w 0x15c14482ed05e3 0x17ac1a9827902de 0x1c2e04b88c106ae 0x1c3668e84ad0891)))) (q (q (q (w 0x9e44dc8b3f0dc1 0x1b86147829305d6 0x1eba388c233012e 0x2f8a395c08b0106) (w 0x13fc2ca8bc30046 0x1de44e4897512fa 0x1604228846d0ef6 0x76c1ab402389c6)) (q (w 0x28145954731825e 0x1b82399c6551642 0x325a370c233142e 0x180453547398caa) (w 0x1cee2288b3b08da 0x22fa3a9c1030925 0x294c0bd817d00f6 0x1eaa03dc1590dda))) (q (q (w 0x7d42d747559abe 0xf6459447578216 0x7d45f54759944a 0x167c01b8b708ecf) (w 0x93c1b540378b42 0x8b40dd436b88b2 0x1da61a88357065a 0x1d3c5da476d83b6)) (q (w 0x2f0a03dc6b900f6 0x23944768a75161e 0x1dce58e84f88edf 0x281c27f801f1979) (w 0x1b34081807b084e 0x19542ac82c10926 0x148c0ac836b0b02 0x17cc44f407b89c6)))))) (q (q (q (q (q (w 0x223a366c69d0927 0x151c2cd882b0abe 0x148c34884f3126a 0x2faa2afc001109e) (w 0x20ac0fc835501f6 0xc3c18c8b9703b6 0x18243878285050e 0x1dde291838b1182)) (q (w 0x163c08785e9175d 0x1d444e4897509fe 0x115c45f87ab0f46 0x148c271836b00f6) (w 0x16042a9865502b2 0x115c27b8aa48ef3 0x7c41f5807b0ef2 0x11943bb8961111e))) (q (q (w 0x9b434885530abe 0xe2c4ac884f0a46 0x108449a407b8002 0x18ac30687570e1e) (w 0x28941e8827910de 0x1ec4b6867f136e 0x213c29188c10aa2 0x41c589590caa)) (q (w 0x20ac0fc899080f7 0x213c23285470b36 0x88622682208b37 0x5fa3bccb0f117d) (w 0xa6c21447839842 0xd4a214c37d1182 0xcac000829b093e 0x4483884f06fa)))) (q (q (q (w 0xb9c122429b942a 0x248c12e837307ee 0xb9e2df81270272 0x4460855d10de) (w 0x223a2dfc37d0656 0x2304173478582a6 0xb9e000837d0656 0x17c14c8b0d1601)) (q (w 0x21bc16b81f502f2 0x19442df878505ce 0xdf4000817109c6 0x16fe2ee86e685cf) (w 0x25b41be88c10bc5 0x160406945dd8002 0x1e6c4b086990f8e 0x3bc27e802702ea))) (q (q (w 0x85411681430caa 0x10246a08ba312b2 0xcac46084f3094a 0x15ac13d82d706fa) (w 0xb9c4b685dd0aa2 0x138c48388c106fa 0xa6c50a81710002 0x127c5d2846281a7)) (q (w 0xdf404b848b0532 0x2754483884f126a 0x34c28e85230a3e 0x1a3461c40d38002) (w 0x58c58a84f88287 0x106c225888f0aba 0x94c68e848b10de 0x5d6328866509c6))))) (q (q (q (q (w 0x230439882a10a99 0x8b42a4429b8002 0x2304097829b0eda 0x1dca14dc00112b2) (w 0x10842c0873b0bca 0x1e6c3be8795143a 0xfe2173c4e314ce 0x2b7c1968b9704b6)) (q (w 0x127e30488b50d46 0x184c60584c9189d 0x18b449185e504c2 0x127c07d81330246) (w 0x203417389610c12 0x299c3cd8a110efa 0xa6c437855d078e 0x427189590842))) (q (q (w 0x1944342866506b2 0xb9e0b1888e8537 0x34c332829b02ca 0x19942af8001126a) (w 0x112c2dd416581a6 0x4e455285af1562 0x17643b680fb024e 0x564200888f03e2)) (q (w 0x5940ba884f0d22 0x34c13684e309e6 0x434286511182 0x16d4118848682cb) (w 0x194427989590dea 0x213c129886f0aba 0x5d628f89350a46 0x8cc04e88a30dc5)))) (q (q (q (w 0x24d4447816302ea 0x594291851f109e 0x4069866506b2 0x5d61eb82f682cb) (w 0x33bc04580830831 0x94e119809d0dc2 0x199444783eb16c9 0x2894437825312b2)) (q (w 0x25b4173829b8cfe 0x27f444f42f78002 0x1d5c43783d787b2 0x100600086550842) (w 0x110c31c856718cd 0x1b842cc8cef005e 0x213c20089590466 0x25b4279893505ee))) (q (q (w 0x141439942f78002 0x223c0b181750d9a 0x3474129841b12b2 0x25b20bac00109c6) (w 0x7d467843d787ae 0x5d41eb884f10de 0x5d6000896d05ee 0x94c3868b5b1975)) (q (w 0x213c49a82539a3a 0x5d428e85230a3e 0x25b4460835909e6 0x13d45a141758002) (w 0x34c0b2817485ef 0x13cc2cd893482cb 0x1a440ac866509c6 0x5d6000884f0a46))))))))) (q (q (q (q (q (q (q (q (w 0x18bc1e285e90d25 0x20143a88c49175e 0x19944b98d010f56 0x43c1f583590006) (w 0x19440ac81f1155a 0xfac1b584e30a46 0x138c4ac807b111e 0x5641ac80030cca)) (q (w 0x148c348877712c2 0x169203dc001109e 0x227c1ebc5ef0862 0x5d403d82330803) (w 0xb5c3b3407b8002 0x148c33f8a2510de 0x274403d896d109e 0x4069826d02ca))) (q (q (w 0x34e346858e80f7 0x1ea0a1c1430f45 0x19b4479407b942a 0x5d603d81658002) (w 0x121e42d8a690cf9 0x16041da81431785 0x127e32884e30287 0x340430987c318e1)) (q (w 0x15fc35183e30af2 0x23b461486090c72 0x14fc4728a71093e 0x23cc32888eb0cd6) (w 0x20e40ac84f314c2 0x127e47a800113a2 0xc9435786f10359 0x5241b581e1021e)))) (q (q (q (w 0x7c41f58d3d1892 0x1994470855310f2 0x1bbc3a88487036e 0x5645e187ab0e02) (w 0x18cc645436b89c6 0x1a8c43c86011892 0x22641ef8a63074e 0xf7e5e981590cca)) (q (w 0xc5416885790c35 0x2f0c3d5875107be 0x1cc40e43df82b2 0x13d60f381fd02fe) (w 0x7c41f581a303c1 0x3ec2ba887903a6 0xf7c27a836b1336 0x2f0c3d586ef0e02))) (q (q (w 0x121c32888ed14ea 0x20e42798a6102b2 0x14fc47284e313a2 0x9b41c288df0cd6) (w 0x447988f502ea 0x161461441a380f6 0x237c24f81a303a7 0x23cc1368175070a)) (q (w 0x20720bac00100f6 0x1cc26486190632 0x10143b780230c02 0x298447084e311da) (w 0x239441c815909e6 0x15fc42640238caa 0x1864254844b0992 0x18ac194860b0ffe))))) (q (q (q (q (w 0x12a20d1c3d30392 0x1a041b5c1bb0652 0x17d40d185930c72 0x15ac01182e50bca) (w 0x29c432a875710b6 0x346446f889911d6 0x298441c800111e6 0x14fc2c488e509e6)) (q (w 0x23cc342866b0236 0x1ec0ba816513a2 0xd72011c26d0002 0x272451d407b8ace) (w 0x138c5e187e50f46 0x1604210851f0cb2 0xcc431584a282cb 0x18e12f828d00c6))) (q (q (w 0x3ec4478b9b120d 0x28d40cf81a1119a 0x24d44d5809703f6 0x67e032817c82eb) (w 0x68e39e897d1a6d 0xf7e0ac83d392f6 0x3ec08b820b10dd 0x97c5b189608417)) (q (w 0x2c2420a44058482 0x127e5008cc2890f 0x3452135c2eb04d5 0x106c61944a387d6) (w 0x15642a986f689eb 0x152619989228a0b 0x5941da868b0b1d 0x25d432c85810842)))) (q (q (q (w 0x5962718bc30f46 0xc542d98a63169d 0xa4c120825706e2 0x5944ac8235051e) (w 0x11445e187a70fa6 0x138c14c8b0d12c2 0x5960a380011182 0x59449a84630915)) (q (w 0x5ac466808b0532 0x213c1c1896d0046 0x1c1449141658002 0x7ec62b81970242) (w 0xa644b0879710de 0x44608337062a 0x1f3420241218706 0x110a1dac0010842))) (q (q (w 0x17c41e1861b09a6 0x258422883b512b2 0x248c199828d06ee 0x48402f808b0106) (w 0x230419b84f3062a 0x8c23280010706 0x118a090c00112da 0x25c1c1848b0532)) (q (w 0x5d41dac5eb1762 0xe0c0b28121126a 0xf0432c833509e6 0x4427802312da) (w 0x596251888e8243 0x5d600089070046 0xc7c24fc49f16e5 0x13640df8d1c8a9b)))))) (q (q (q (q (q (w 0x5d44d689350abf 0x241c2a6886f03f6 0x138c011896d0242 0x1862090c001109e) (w 0x264c19f4175850a 0x1ba437389f712fa 0x196444781f102f6 0x8c3c281110782)) (q (w 0x4090896d0002 0x1536269857c8243 0x163e2ae81e91559 0x2c3428d81470769) (w 0x27ec3ca829912fa 0x15745cd8501120e 0x112c20d886f022e 0x157c2458d1d03f6))) (q (q (w 0x196419a84e309e6 0x223c4b683c1012e 0x147c49a851d0046 0x40908523109e) (w 0x31621dacd190243 0x2f0c28b89030896 0x56433283d28abf 0x22c40b18d1287a7)) (q (w 0x19942ccc31f0b27 0x20c41da883b0b37 0x16be0908ce30046 0x157a2d9c1f102f5) (w 0x25f419f8a730c52 0x1ba437389f70dba 0x21ec0a981f102f6 0x1964271846507a6)))) (q (q (q (w 0x34f443d455f8222 0x16ee08883df0b6b 0x1d140a981f11805 0x18a4332833f10f6) (w 0x44432c83c10b76 0xed601185af076a 0x23ea2d7c9ad0cd5 0x19dc48445bb95c2)) (q (w 0x5ec37389811a32 0x444448815303e2 0x8c67183b510a2 0x199448143b58242) (w 0x295445845d98cc2 0xfac4c245dd933e 0xfd411545e383e2 0x116422b8d0e8c5b))) (q (q (w 0xed451781208cfb 0x315c2a4828c8243 0x112c20d89ba876b 0x1a4668988b08a93) (w 0x25ca366c5f9113d 0x9454846e1921a 0x960888659067e 0x196450386330685)) (q (w 0x1b8e2b3889e8687 0x317469286110b79 0x23041da82e5119a 0x5a405c88cc85cb) (w 0x15ac46083830606 0xc7c34843b583f6 0x227c1da890717b6 0x3ec08b886f111e))))) (q (q (q (q (w 0x442781210046 0x24d44d68b18876b 0x11d404588cc8c23 0x179434e8d2b051a) (w 0x2c345038739042a 0x28744b984050c4a 0x108427f879512fa 0xe0c00088c109c6)) (q (w 0x8546048b0c851b 0x1b144be834312e6 0x138c27f879f0f2a 0x106c24146258cb2) (w 0x7ec43783bf0c4a 0x26b43088097099e 0x227c2b3828d126a 0x48401186590706))) (q (q (w 0xa36000884f076a 0xc7c1dac6cb0dc1 0x8c146890717b6 0x27ec181428d8002) (w 0x23044478163120e 0x45c43781fb028e 0x213c090802301f6 0x227a181c28d0002)) (q (w 0xcdc2b589990bfa 0xb72267c8c10706 0x287420283790dc6 0x24d421084ff0f2a) (w 0xc0c32c84e3195a 0xe0c19b82a10cfe 0xa340a380231182 0x10160008121109e)))) (q (q (q (w 0x71a2fec2dd06f1 0x144433e81a90aaa 0x17f412f8b0d12c2 0x25f41a182250dc6) (w 0x1e7c3ca86c50df2 0x8c32c84e309fe 0x446089210242 0x108468e8934844b)) (q (w 0x20ac24282250836 0xefc0f6840503fe 0xa840ae84cf10de 0x138c1c18337111e) (w 0x213c46080230cb2 0xc0c14681470002 0x241a112c1210cfe 0x4112830385ce))) (q (q (w 0x112c6054225851a 0xd0e1f2835e851b 0x33ba1afc42b10dd 0xd7a202cc670c72) (w 0x2df21afc001022e 0x13fc2a8841b0d9a 0x1e8c4e484e31602 0x3024586835f12e6)) (q (w 0x1964466808b046a 0x442789fb120e 0x17ec3718696846b 0x8d41afc67f066e) (w 0x213c4fd89071182 0x8bc15342358002 0x8be2f68697080a 0x27ec11a814706bd))))))) (q (q (q (q (q (q (w 0x442788c1120e 0xc7c33283b4846b 0x45c3ad8cc2854f 0x19642a8856b10de) (w 0xa9e17382a686bf 0x8944ac8023046a 0x3252112c0010242 0x17ec4e941c18382)) (q (w 0x25f44c9848e846b 0x5ec37486e713ee 0x15ac447815303e2 0x89408881210cb2) (w 0x330a1dac0010046 0x1b9c4fb897d1326 0x223c0a98ca10dd2 0x89400083b510de))) (q (q (w 0x134c17442258046 0xba62028911035e 0x272446181150675 0x25ea08ac65913ee) (w 0x1b841fd87ab0d8a 0x19940888beb1a6e 0x1fd21dac159063e 0xc7c0fa8cc30e7e)) (q (w 0x123e671883a87f7 0x123a267cd190b75 0x159c1cc448f9a32 0x334c2af4555936a) (w 0x157e68c866b0aea 0x21ea2fdc1530b65 0x152c07645fd9a32 0x10842298411004a)))) (q (q (q (w 0x330c27f85130846 0x1b9c4fb89c912fa 0x245c55686290dd2 0x54c0f88d3d0bf6) (w 0x17f4088865909c6 0x1a14011826d091e 0x8942678121044a 0x26b42518830804b)) (q (w 0x4076cce30cd6 0x1046281833e8243 0x8c01281210449 0x960118025076a) (w 0x110a090c20d19dd 0x2f1c52581c3000e 0x29f41b382150482 0x128e50e82b68387))) (q (q (w 0x104632c84111335 0x196410e84211405 0x1f0c38f84a28a07 0x160410e85910f96) (w 0x18cc50344a3863e 0x1d544b945038a06 0x87421085028a97 0x1d545e145038cb2)) (q (w 0x39620580e48bfb 0x1fa2312cd2d0731 0x2c6a348c33b1432 0x17d412246cd8cc2) (w 0x14fc47d46f5947e 0x1b5c0d181c28def 0x199418f858509e6 0x10e411d85a08387))))) (q (q (q (q (w 0x173c67788b28e0b 0x1c361068213112a 0x1cce18f81630dc1 0x1ce64538097142d) (w 0x1c6c3e9896b056d 0x19543a5874d12ea 0xade18f821d0b02 0x1cee0e580a51685)) (q (w 0x25d427e8bbb0fd1 0x1d5632c89f71392 0x1e323abc4d91a41 0x1d6e00b800d0026) (w 0xcea1efc3df11d5 0xe8439e47678e7e 0x174428143a192f6 0x230c2c6833a8edb))) (q (q (w 0x16363d587a30d8a 0xe8a3b9c65d0e65 0xe4433643a38bea 0x274a3d2c5450eef) (w 0x1e9441a86f58dea 0x2f6c2cc47b18a8a 0x17d444782e1120e 0x2304479860913a6)) (q (w 0x7c455645998f62 0x1a6c447855102a6 0x2b8447981110cfe 0x166632a84e30b32) (w 0x13b23d8c575136d 0x154419c84fd077e 0x1a742fa81ba89db 0x1a6c31c86811832)))) (q (q (q (w 0x4441c884ed0f6b 0x239445384e302e2 0xc7c2c988808f6f 0xe1c2c9c8fb0cca) (w 0x19b410e87b71082 0x19542cc893511ca 0x22cc37a87a48b33 0x185237ac59912b2)) (q (w 0x1cca3d2c5f5058e 0x1e94170890717b6 0x182451f83e3111e 0x1bd457088f31182) (w 0x1e9417085928deb 0x166447288a70c12 0x13b22c9c6f5125a 0x17ec443821d0a7e))) (q (q (w 0x154427e879f0dde 0x26b4088867f0d36 0x13b632c84e30cd6 0x19ac2ccc5430721) (w 0x2b8447246f58cda 0x355a276c4ed0e67 0x183417047b7856e 0xf6e0e483db0f9b)) (q (w 0x24ba20ec5c50839 0x1f1c20e47db8a7e 0xcec31b87430bca 0x2e143eec659043a) (w 0x26b433f81110fb6 0xec42c984e30cd6 0x274a276c73309da 0x57444744938926)))))) (q (q (q (q (q (w 0x25941de83b3018a 0x10745dd84fc818b 0x1d0c3a287c71422 0xfc64280c50676) (w 0x281c38b87a3084e 0x87432c84e30eaa 0x185a01fc5810b8a 0x1d5437440c58cea)) (q (w 0x57627181110bf6 0x1e44378117007d 0x24d42e2815d109e 0x45c3ee403f911e) (w 0xfc1d883db10de 0x2c3446084e30cfe 0x25642c9896111e6 0x22c4447403f89da))) (q (q (w 0x241c18f82b702bb 0x25644b085c5007e 0xfe2c984ed11e6 0x2b8444085fb1359) (w 0x13f43cf86ef0cd6 0x312c2a8865909c6 0x15cc26242b7807e 0x312c1c382b70222)) (q (w 0x1ccc37a803f0cda 0xece37189b4856f 0xef662082c50b3d 0xfe01f82b70765) (w 0xfc46d8ae1119d 0x196410e879c807f 0x112c42642b78ba2 0x185460584c90bca)))) (q (q (q (w 0x6ec17682f30c32 0x28fc2bf87a5074e 0x1312179cc290c12 0x2e12264cccf19aa) (w 0x132627184c90eda 0x13b641a83db0989 0x17442818111199e 0x13262648b8509c6)) (q (w 0x1a6c2f28551056d 0xade271867f13a6 0x307c40886850d4d 0xec43fe877b00ce) (w 0x13240018421056e 0x138c01f85d10a06 0xbcc4db42b7970a 0x21e40a9807b0ede))) (q (q (w 0x20e403b889908ca 0x119453884e3199e 0x1bd447585d10caa 0x81215bc03f056e) (w 0x18e42ce859f0e2a 0x110a264c5ed1666 0x18dc10a85a5001a 0xe1c2b3856b098a)) (q (w 0x1a5433685ed09c6 0x196462584f30992 0x140e336866b0b32 0x1a1408d457388ca) (w 0xfc15b85890ae6 0x1bbc2fd8876856f 0x196408884ff0f3e 0x333c41b84e30842))))) (q (q (q (q (w 0x23522b9c8c70dea 0xadc46385730a06 0xf6a15bc03f08ca 0x15ac46087b51182) (w 0x138c3b6811710de 0x1ff43a5815c8a07 0xc7c21085d10762 0x1f2c3a8815c8ae7)) (q (w 0x15cc34e85e50ff6 0x17442818907063e 0x45c437856b0842 0xab2281c4e30eda) (w 0x140c4b08b0d08a2 0x2562156c4e30ba2 0x2562281c2ad1952 0x23cc46d82ad0856))) (q (q (w 0x255a215c03f056e 0x32044b085cb08a2 0x85410b821b143a 0xc8c19086370f2a) (w 0xd7c34a84fd0c66 0x24844b284e30aa2 0xab44ac85ed0cb2 0xb2c2cf45738a06)) (q (w 0x319c31c868107ba 0xab44ac85ed0ae6 0x23cc43781170a06 0x18a41af89b48597) (w 0xab44ac842b0596 0xfc15b88f311b6 0x2fe42c8403f89c6 0x1c40fc8c06855b)))) (q (q (q (w 0xb2e34083ba856f 0xd7e37486290ec1 0xeee2a181fb0af9 0x72434d82cb0d39) (w 0x34f41af85fa8597 0x19845bb435f8cb2 0xb2e2b582ca8857 0x2c42281c98f1a6d)) (q (w 0x2d425f45738c1e 0x20ac2b587468b27 0x7b40f989ad10de 0x166649a81e703e2) (w 0x227a30ac2170679 0x19d60fd86118c22 0x1f141d780f709e1 0xcac5c140f78662))) (q (q (w 0x1a9e1958d428d2b 0x2b5a013c37d004d 0x19945e846f58b8a 0x6e633281b88eab) (w 0x3392090c2130241 0x103c5d347618c9a 0x1ca615c8728881f 0x2cea3b6c4e91441)) (q (w 0x198c6ab476f8cc2 0x1e7632a896a8ef7 0x17523d2c6551299 0xe2438845d58422) (w 0x1da661b87688e23 0x2faa3dac52319e1 0x46c47a47db8a46 0x1f762068d548237)))))))) (q (q (q (q (q (w 0x35ba3f0c52d1281 0xdf42ef47e38a52 0xd0632983408bbf 0x19f23f4c6670b5d) (w 0x5442f1440d881a 0x19f62918b028bc7 0x34f23fac655140d 0xe0c61647ff8a46)) (q (w 0x128e2e284a2900b 0x1b822fec5270bf9 0x196431b46e18cca 0x80e33282028c6f) (w 0x1b223b7c5c30edd 0x195c25146c98842 0x2036355803e8947 0x23ec42081f50f69))) (q (q (w 0xe346578ae110c6 0x1dc5b047b58cda 0x195417986249023 0x22744808a730ba2) (w 0x5642a5462588ca 0x2096332854b80ee 0x195433582f30f61 0x20d442384210ba2)) (q (w 0xbce6748625104a 0xbca312c421155d 0x20da179c7b503a6 0x28fc1c683e31a02) (w 0x138c31287950cda 0x9e4696807c8f63 0x23542c282670c1e 0xbcc46488950f62)))) (q (q (q (w 0xbce01f880d0f6a 0x1451681850ba9 0x8d4122400586b2 0x2ea400282bd04f6) (w 0xe0419a866f0f42 0x16179803f0656 0x176419a85b51465 0x16d60fa87da846b)) (q (w 0x19fc5128ae110c6 0x1433685af046a 0x17f211ac03f05e6 0x1756271807706d2) (w 0x240c2ea8a330cd9 0x17642a545d5866a 0x33a4424454b8baa 0x19be67488468bfb))) (q (q (w 0x20c23d8c3eb15cd 0x11442e587b119d2 0x17542a585fd0492 0x289442c454b89c6) (w 0x175633f8aa503ea 0x11442ea8ce9106d 0x8d42a588d71192 0x1601f82f3000a)) (q (w 0x178c4404235899e 0x1994335853f11ca 0x8d611a87e905e7 0x8d2267c4430b49) (w 0x237a11ac005142a 0x922a5cd190abe 0x1f1c45f846b181e 0x131c3ca879b12fa))))) (q (q (q (q (w 0x138c21086550c4a 0xe544db446b82b2 0x23ac1ef83fb0762 0x104405643958cca) (w 0xfec0e181a30762 0x1994232831f07a6 0x19fc342811b02b2 0x2b62a5846b072a)) (q (w 0x338c076c0ed1071 0x1411a80ad091e 0x7e40398180815b 0x1450a80ac8237) (w 0x10342d84005945e 0x223c1d8835e815b 0x23cc42785230926 0x148c1da41a3800a))) (q (q (w 0x122c2a48d1c8387 0x16419b423589c6 0x122c14c8a2b08c6 0x201214cc09709b2) (w 0x28fc4668d250c5a 0x2584031825f0c12 0x256414c89350b86 0x27ec48388c10766)) (q (w 0x894447859b00c7 0x2594479803f0346 0x182c13c41a3800a 0x110c26987150c26) (w 0x1614640859d0476 0x30c42d8423b8bda 0x124c24882e086bf 0x101a1cacc111182)))) (q (q (q (w 0xd8443781c104ea 0x1d443808a251602 0x1b843d586230eca 0x19fc27185150b32) (w 0x223c0b183eb17b6 0x140d18395120e 0xc1413782548383 0x101c0dc8247064a)) (q (w 0xfac2cc8ab71162 0x2564213888f0ffe 0x15444db8c670762 0x19fc4b28b0109fe) (w 0x1c7c3a887650382 0x14543d189c90f56 0xe545ed890705ce 0x6e627180050346))) (w 0x1d440dc862302b9 0x138c17385150f56 0x68c1ca8bdb120e 0x15d800a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,9335173963580785205268),(6,1671301),(9,1671303),(11,1671315),(12,702641815212294172),(17,6235476935654773530676),(18,6235476935654840655957),(19,1040432131384615062),(20,130868728892618215167950853),(21,6789217063577542893701),(25,4624934147632914851794182187778205),(27,8449626715836416032917),(29,59243416400319521383055493),(31,76471199675162544740950101),(32,104465954168995),(33,16779108542),(49,76473708436878312956829750),(51,812120101089538250969568321543),(60,139101711081625),(61,139103053447220),(62,13691584552),(68,65288783476248604302254213),(77,900812294652559497),(78,1031423831812808851),(80,2048751176628746425861783922286597),(84,125909249589285),(86,3991994021428548795083833469492981830307168260),(87,255046176716752421241219235862),(92,66498483964537087500370053),(97,47522050948155554692703369871835144196),(98,96722847282313285153030176),(101,15504023718),(105,881451091183166767883663155268),(106,7416311777694326096007),(108,3732416506929978754610264835981447),(114,262470492295739760873408970758),(116,10404368998033204142103),(117,76167972019532010070442038),(118,5050765700806132901858109334937624),(123,75566202609103227361648823),(129,15089819494548301324294),(138,4649841501463635461889897146413960515029188614),(141,10330573038178409807889),(143,207993875794555023565875363844),(144,16980418723),(157,8449599696438547423365),(161,1393954483208468545276599381456186535232176150),(164,84628054382804577703632915),(167,8052809885671217246535492279984153),(174,626433930900009674848736714772),(176,846786653429897554816993058823),(178,74957828426544600848982069),(179,262474118076966323544475885574),(183,99517816037510),(186,1071971072939991207),(188,19275672138467955724088101795205906440),(200,548888),(207,84628054328757533280468999),(209,76471199458972170373996564),(215,139103590645956),(221,102266259734690),(222,14905446623357811671084),(223,118761216057504),(225,391859900516835353),(226,1135037963283333292),(228,1139514621251829917),(233,16711999717),(237,851279847053607069),(238,1783483730783207455),(241,1135037963283595468),(257,28317776298909169624835092882556359134184931999748),(258,954875284611965093),(259,990910679572062229),(260,2941237),(261,5030535284684168246019986028929045),(272,170158797617892902265811495991849829580804),(274,74959636293042663672438869),(275,10773132750418941878276),(276,1067455377946484898),(277,105015844151461),(279,626466878998971511999504334998),(282,4077182800313030768073215924936724),(283,828761848849604741),(285,76473081517828225436655778),(286,810742502202318980),(287,1026915284316102788),(290,105015642783906),(296,3991994021096221501340137090413146846458331140),(297,42041216892119685210052916335342796953),(307,136905171460322),(308,1035923583082487942),(309,1035927981732978822),(315,120960574890144),(316,1139514621721690274),(317,9334903782793958301858),(326,15503507527),(330,6789226077374270161046),(331,6789226075725002719382),(332,76471974510505874632753305),(333,2821381858298024836021329176904116957356679190),(334,8412688192243150422164),(335,1769972931565568044),(339,74957828431049300793286709),(342,7221164292125853889125814194946084),(344,3247018808625449869320),(345,125358017413317),(347,257518126310462717474587705361),(349,64382089111547529435299997),(350,76473745596095335159365794),(351,11363757363134139375652),(352,119688268305299409180672066),(353,130870204740245898366582796),(356,15973613741),(357,1139536611484385437),(363,9150287705672744869909),(365,886396201694690895436865437737),(366,9335178522162974015650),(367,10920940888539839766533),(368,1139541559890772130),(370,189339731944710021555274385427973119087157485646168184),(371,1116958684124471319),(372,9335083946570060996764),(376,139100973047983),(377,616548544473020852087164428313),(379,212523713521858119062874945332025236183443566644854801),(384,1387137825308483604),(385,1116992771199787031),(387,8781690619463803961513),(404,1040433780048076967),(411,6789226072426266509462),(412,1139532215181967388),(413,1387141674136010772),(416,309521886043736398337828888605),(417,1819512527802261548),(418,139103590645948),(429,1022576255735541137062188507191),(430,13691682868),(431,93998336375069806460190758),(432,1396149973036613654),(436,819702964561322007),(437,8523413677835724071074),(458,1139547057448984696),(459,19275915537287626663686616996913905672),(460,13691699254),(461,16913105020),(462,138548666638360),(463,15436709990),(464,36573216159650315363590169),(465,139103724478633),(466,130870721258093759498174490),(473,139104865788024),(477,1121517267454238873),(478,8707894651362471190696),(481,125907236135081),(486,1139511323186667673),(491,125907840344228),(493,1139514621855809693),(496,623978001639660807331530440857),(505,108504892736056754065448982),(512,1117018615159488632),(514,139103590645924),(516,846777347407683732),(518,262474421489161483201370275844),(519,32039670540121858879045636),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(526,107598678076772488547999780),(532,76473708499944104191533176),(533,12618036865563303231561),(534,11953940565911115702276),(544,1026937276964864197),(545,954875284611965060),(546,6715425574331791884309),(547,1026937276696404100),(548,1026937276964839556),(557,9297992278594801811480),(558,15053002578593220976646),(560,13423403142),(561,15436669062),(564,1135034114992898252),(567,936859236700323909),(570,3833831032339546779526326211854472),(571,5030493198955106028512255415451768),(574,702645110458007573),(575,68916741666347340694356100),(578,19275854672725841474703588600423022609),(579,60150848751903525773131908),(581,110514207531161),(586,923326993851793540),(587,2150190453584401461496005454520324),(588,1671331),(591,37782178872765186451062813),(593,32644797613767974375989252),(594,1031427681043259561),(595,101167217795220),(596,127008761045158),(598,1139523417814671522),(603,7564052382712339865754),(610,810733705034899477),(612,1139536614034833596),(615,71335072920924164893999236),(619,7563957791726800871560),(630,626454788375698272806672465941),(632,14228807826),(634,126037785234456074017980436),(637,12544200349672429617172),(641,10367601642015257993238),(642,2535563671855448907461402672087084),(649,1540279456911376406),(652,1860035030454681622),(663,10330573013989153996808),(668,16711852233),(670,16711852185),(674,16711753881),(678,120960776249504),(679,8412526029114077519893),(682,139103590334518),(695,7969952819276588228755),(696,139102516584605),(697,127008962437295),(705,1121500773102297223),(707,15436906723),(709,13691486236),(710,849258604979174418986444431380),(711,20771540411556473721190558071649386516),(713,71334740861516989099909265),(715,136354274189432),(717,3247018816873397919775),(725,824258248752439446),(727,136897251311640),(729,10330573015088665640980),(730,3210116305032304599060),(733,136901412061238),(735,84930839253571485158678550),(748,126456051982423),(749,160630559239959010684460686724348699263001),(750,26297272851911974570049567),(751,57732960210173972947640468),(752,684626310412361752),(753,35666558688424741988196377),(755,107599010100150317097787465),(757,7416419872881677353108),(765,10330573045875393896468),(767,1135037413527748780),(770,1139531663682060445),(771,201218077605934),(776,9335169481973604876312),(778,93091568025196665124528169),(782,1396180210076278806),(783,309517654471344368206515503124),(786,102762421305909871135760404),(789,102266461036706),(795,5132068671073385674467250186518548),(823,1121521663688343576),(826,76473708382835117428113432),(827,1396163716932083743),(829,16980345005),(830,35666521794923948306251796),(840,59156893421050835694568873673198174228),(842,959367338091946117),(851,1031424932129742981),(852,1751936540138848260),(853,16711606453),(854,1769950938648330244),(855,1787965337157812228),(856,4624934140076242909375426030968980),(857,1751958533056086060),(858,1823994134176776196),(859,120960775880849),(860,1842008532686258180),(861,7748447747163028619411),(862,126034354072504369630814285),(863,31133086873886977576738838),(864,3514653),(865,6715317487940734992405),(866,3547445),(867,15237542059880044871702),(868,31133566511758590756855849),(869,136347495424055),(870,108202919607636519910301769),(871,2352987321590326626473949096230932),(872,3219725),(874,6752323575429251383431),(875,11474406286437831090198),(876,128452353101016640017170444),(878,126033652970117782307250201),(879,6678405983748827086872),(881,139104865722488),(882,9297848145814540156980),(886,3514649),(887,3547417),(889,3416349),(890,13134545706772720951337),(891,1121515616441270326),(892,3547421),(893,3383583),(894,19608161676624737146870827046683254806),(895,3514655),(896,3547423),(898,1031448572972146821),(900,120959769223321),(901,42041865901987183153755733841274896504),(902,1139503075641204841),(903,15973556400),(904,76473007604734096521314457),(905,13490323631),(908,1337603178216423456),(909,3481897),(910,1139536614974202029),(911,3547433),(912,126941269622481847775969294),(913,15301836900),(914,1783483730447679532),(915,1819512527466643500),(916,4575283464424686755886),(917,9297920205609078169724),(918,14499618272979467206722),(919,307041169708493860410606764060),(920,55617266207344130883035289),(921,136901277843508),(924,828755251108716616),(925,3166850113202627106908418604445470220431294481),(927,2531609),(928,18740564052032768300023828),(931,990910678767501457),(932,62870636653085369849487502),(936,3547447),(937,2150158272886700134584116373004294),(938,1396163716931960851),(939,139103590490288),(940,1139511872942481556),(941,13691846728),(944,11363739317949035880468),(946,3547457),(947,1265544484197007380),(948,6936804533563708219540),(949,3252549),(950,103367511418528140332621849),(951,13208364209366677250121),(953,299608089085209857249771954207),(954,118760746303684),(955,1121496374854353048),(956,17281749012675380203244990994883747848),(957,11437445230550093045801),(958,3481929),(959,3514697),(961,2109588500407897874208609993408520),(962,1116958684124225559),(963,14610298737421724516418),(964,756685010740740136),(965,1026900988382969956),(966,900800198816596040),(967,32039854998555396720312336),(971,37782732284096247601995805),(972,972894631594926281),(974,107598235323386772274356229),(976,1139511873076871343),(978,102763306808175503287689289),(980,990910679036272800),(982,954843394345042004),(983,1134987379439861884),(984,2109625641027444646751466701504543),(985,80273342496854),(987,2393581855892634949342602126073897),(988,819735405523927094),(989,1035908187637710950),(990,684627416702812184),(991,810728206269186100),(992,657604719426961424),(994,1126024165750956215),(995,3481957),(998,1139511322784137378),(1000,3449191),(1001,3481959),(1004,110514207752345),(1006,262474119257666047147497807878),(1008,126034243319974085320417305),(1009,36574286156389825233756180),(1010,31133566489239492302766102),(1011,124826092412252981700476978),(1013,1139529467276050580),(1014,3209981195945246973981),(1017,1010191111911895880212456988738),(1018,2109620692289638961272484285153300),(1021,107598382910851808959569961),(1022,126034354072493372836585513),(1023,4353823461294360174612),(1024,118760746287240),(1025,9335011878529454473350),(1027,3121473),(1028,1026930674324283433),(1029,15348087403687419478024),(1031,419247152002633912475140212974032112369668),(1032,693273021577906737622934560788),(1035,1116994424628510761),(1036,419247152002633912475140212974033521770502),(1040,13208364209366676987945),(1041,8449581680390435315848),(1046,1134986279256465449),(1049,16980222128),(1055,125908377215112),(1066,815235655193903188),(1072,14228750420),(1081,1031441426146336915),(1087,80273342496798),(1094,11363649245956354228265),(1097,124808865620169),(1099,824258248953725061),(1103,16644669560),(1106,923324245609709713),(1110,6752269527285920596103),(1112,1396163716932059167),(1114,1130504673687732372),(1118,7268841412844082880644),(1119,103366404595866019574505497),(1121,126033763704625420093005844),(1126,9150409303414520447096),(1137,99135643833552435346219033),(1144,59156568563266547544185103954687098884),(1147,93998484012079937745469490),(1159,126035128849273411341033549),(1162,76170776073269245562290324),(1164,15973785805),(1166,4353679326864830840857),(1169,1116972980930379896),(1171,299617156656059775173943246868),(1195,32702415023542671729326757736682564768141433520132),(1199,262463237744567271133242507268),(1203,10920940921525658525704),(1207,855785096552554646),(1208,6936804533563372576901),(1209,12618104419557713813526),(1210,3416421),(1211,1265559879641776150),(1212,26599578080260235085398024),(1213,11363577188362450542617),(1214,3383639),(1215,2810185),(1216,3383607),(1217,217896187293743957622208512008),(1219,3416445),(1220,130857387319462),(1222,8117288054694178078860),(1223,2810137),(1225,1540279456911220758),(1226,9335115471769868869780),(1227,11437373172956055117855),(1228,16980476124),(1229,287233222348656069942127542292),(1232,7969952822025367494789),(1233,1387154318519672857),(1234,1062970470419103796),(1235,108203214782563847118823494),(1236,8006697641899207491636),(1237,119307280253000),(1238,119305065267224),(1239,15973613677),(1241,2793793),(1242,16980418780),(1243,16980345020),(1247,833265447134494760),(1248,139102986346669),(1249,119307279958088),(1251,11474397264393022095380),(1252,3416405),(1253,1391646373744869408),(1254,689132662241525788),(1255,119307279859742),(1256,833250051756556328),(1257,16980476092),(1259,65289853472986468395065491),(1260,8117540287063462060180),(1262,120959769247897),(1263,977366891314610204),(1265,959370087072440467),(1269,1040432680737775752),(1270,900803498021822473),(1273,7969952822025031950483),(1275,3416373),(1277,833258850064728118),(1279,10367592619970448998420),(1282,2924885),(1287,128150748948012475185659933),(1288,3514709),(1289,217903139613466041255649902612),(1290,16711590057),(1293,12618036865012607426579),(1294,3383655),(1295,2941285),(1297,16980287676),(1298,139104999612573),(1299,130855844028613),(1301,139102180974761),(1302,101166009729078),(1303,2039897),(1304,9187433413538822389784),(1305,1121498015665127448),(1307,1031448573777617060),(1308,11363716812595618291732),(1311,16980435134),(1313,11363716799950899028004),(1315,828762948898160788),(1316,257522057164172478927826354196),(1319,62871706505693199774892168),(1321,3514711),(1324,75262642718388286111776792),(1325,107598124629397786098835497),(1326,1035953266741813289),(1329,138000387637410),(1330,217903744076384856869003640854),(1331,102762421323925919114084425),(1332,810733700538114069),(1335,812119194395110487953636663321),(1337,8412616117598292582454),(1338,8486403092793753395252),(1339,1035946675511304388),(1340,846777897297813668),(1343,1121496924677243028),(1344,812120101089475198925517692953),(1348,7379400237759766667285),(1350,7379454324941129851014),(1351,828761849185280148),(1353,99438428704291852191825940),(1354,1121499673590669476),(1355,9150490359409638965264),(1357,2793753),(1358,65288783485265699161669767),(1359,2109588490735310590562870363340808),(1361,84931392655893696445202454),(1362,26297272838392927807021076),(1363,56829324605287432133439569433671172183),(1364,15975263202941212065817),(1366,2352987321590326626475598363672596),(1369,7416419872882147139732),(1370,84628054247701536751951879),(1371,1396163716931960863),(1372,16980492478),(1373,84628054328761381772492805),(1374,1031448573777313925),(1375,103367511405016790554009622),(1376,103367511535621730644574230),(1377,89464237222577360865640456),(1378,10367606130769331109908),(1379,900767759061950487),(1381,1126024165952250003),(1382,102762421323924269040902169),(1384,136903493353625),(1385,136902688047257),(1386,2941225),(1388,1135011022027194523),(1389,14942159953224739758086),(1390,93998336303003415255498774),(1391,76169374120719644240347284),(1392,2040009),(1393,125909249663140),(1396,17613609726801645310645872814238875652),(1397,15839584432),(1398,15973589168),(1399,1368207),(1400,89464347903039054343880729),(1401,10939990167),(1403,16711852216),(1405,7969898772232433442952),(1407,10201784453),(1408,292188911514715843286486138900),(1410,8412562077158187901096),(1411,2941269),(1412,896317493198864519),(1413,19275996696640531701773550594036367368),(1414,136354877857879),(1417,7969822193993922060423),(1419,65288783476258500376731781),(1423,703177750965524787600768081940),(1425,6896583820305423996690734640431124),(1426,65289410679057909577621637),(1427,124523639479311455545344068),(1430,8523251547150365376687),(1432,107601666485341776270606372),(1433,139105000005820),(1436,127008760733831),(1438,1071983718196297894),(1442,8523224525002509566087),(1443,17282053251296826546201529867038933014),(1444,886400735498763035596462563366),(1445,1135011021691650204),(1450,130855843790957),(1452,8523368653936024158343),(1453,12215050373),(1455,792721505079361672),(1457,13208332683068834390054),(1458,2393574423416105608748880187596822),(1459,15302492260),(1460,118760746303624),(1461,9150485846462082768921),(1462,12618104419007823683606),(1463,16711614617),(1466,7969952822021810364549),(1468,1040450274668380295),(1469,1135007169977704471),(1471,9298185943824139460677),(1472,125355601207437),(1474,16980410468),(1476,138553766912117),(1477,7859263343234412232836),(1478,990910679572709523),(1479,109963377180735),(1480,125356406153333),(1481,9298185943824139755625),(1484,287228385538451353318900097044),(1485,35062058772539289297477652),(1486,56830784658962734433899197080849817622),(1487,127008761110697),(1488,990909030103941189),(1493,227807566732794247322431291400),(1494,13208332683068297371689),(1496,954862087519248519),(1499,2454463750953809558977229491585032),(1502,19275672138467954986321925487148081172),(1504,139102986404027),(1505,103366958002694580072947734),(1506,886400735277397602011667947561),(1508,8117540287063797440669),(1509,9335025395928628043977),(1510,8117540287063797440645),(1511,255046176679795867854066466838),(1513,138551150149807),(1515,66497856892333821558669452),(1517,16644489335),(1518,11363649242107258052628),(1519,138553901129830),(1521,215421516141055859897210675204),(1523,84628054382809525573066757),(1524,1022438075987951764),(1526,2454463750953809558968432324689940),(1527,2454463750953809558968432324689928),(1528,15503851696),(1529,107598678076773038438522948),(1531,9335043396581295685780),(1533,2040021),(1534,8523251546600273993878),(1536,10330573045875393896456),(1538,76170185763930494244798588),(1541,15503769766),(1546,15503999142),(1547,1819512527466668073),(1549,1671254),(1550,855784546662424726),(1553,68916741670855888258367620),(1554,9150292209824074612856),(1555,10330573013989154013204),(1556,16711999714),(1557,7859141737249454194841),(1560,2941239),(1562,26598397344524330000916488),(1565,7969930299079226695815),(1566,16980287693),(1569,68916557090809215412502669),(1570,47282691186711),(1571,102763306749625409193877529),(1573,1139536614571540648),(1574,108203214755541699263078479),(1576,215511728767022),(1577,2039961),(1580,15504023750),(1581,1396146123605008409),(1583,12483518615),(1584,684615316571127832),(1585,139104999669921),(1586,1139529467276329108),(1587,139105000005852),(1588,129661574212671980068962324),(1589,756652568838610967),(1590,125908041703600),(1591,7969822188495894134932),(1593,63778253305456582278062212),(1595,7969822190145161560199),(1597,8486529194685113376822),(1598,68915560935102388437680260),(1599,125909249466541),(1601,129757876101316),(1603,13208620914545437368393),(1604,7261573110939566468578862659461193),(1606,103669742931986839857840166),(1607,1035925232349929606),(1608,139104060350652),(1609,15839338672),(1612,8449437547608159789189),(1614,110514073182344),(1615,855786745887121574),(1618,139104060408019),(1619,136903694655641),(1620,16980418748),(1621,8117540287063193264261),(1623,16980025501),(1624,8781690611767021191318),(1625,13691453464),(1633,1387155418031472669),(1634,13872496543862660726837),(1635,8449559153044570308740),(1637,972890232944361608),(1638,8449581680390569533588),(1639,16711606425),(1640,139104999932109),(1642,16980082845),(1644,2393542236974973494869998593818644),(1645,2474746160557239841457292339200020),(1646,15827837887833084313622),(1647,972894631594926228),(1648,130855843733649),(1649,16711491737),(1651,972894631259308180),(1652,16711590041),(1653,178283314408939000453610389508),(1654,8707894651363075236021),(1655,139103590695076),(1657,16711999678),(1658,16711999551),(1659,84628054328761381772509201),(1660,11363757332347545362452),(1661,11363716796102272589844),(1663,846844682976048207787620491286),(1664,15237406969484215246873),(1667,139104194502857),(1669,16980476117),(1670,10920940888539705516040),(1674,26297272851907576523563039),(1675,1139529467276443844),(1676,16711606441),(1677,136903694672053),(1678,110514073313433),(1679,881448370657337264749968695332),(1681,93091568209844249846685716),(1683,84628054184646193696636945),(1684,792717656788680840),(1686,16980222140),(1689,950360688592978068),(1690,824258249356419222),(1691,12618104419007823290390),(1692,419247151880939454853230208444748456411142),(1695,103915929854108),(1700,990909029500002437),(1701,11437373172956055117849),(1703,13423403145),(1704,89464348029142593159110664),(1705,113643491687329514818035737),(1708,93695551328666361425813529),(1709,84628054139606348930883592),(1710,84628054382816122173046792),(1714,119989023840511190087385094),(1715,64382642428287602228510852),(1716,84628054391816724358004743),(1722,1035927428419862556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272411d862512b1 0x145435f87a312c2 0x138c279888f02c6 0xe545ed89071182) (w 0x57423280050346 0x6e61ca830282bb 0xfac427861d0469 0x1eac3a8888f0ffe)) (q (w 0x2f6c48384e30a2a 0x236c49a81b9072a 0x70600281a302ba 0x1ffc42789bf0535) (w 0x6e41ca8bdb120e 0x57446d81c1111e 0x8a20aec0050346 0x9ec1a789d3160a))) (q (q (w 0xa520d1c37f0f42 0x9ec466834f0472 0x1b9a0e0c37f0d4e 0x1b8c35b42298d8e) (w 0x956185882b03fe 0x269c22b82f70de9 0x25944b08b0d0b8a 0x1a8c30086091242)) (q (w 0xfb450e87c70d82 0x1cf43a1874507c6 0xc2c242833b0e82 0x7fc437882b077e) (w 0x138c30881e703f6 0x148c447867f109e 0x87432c815d0a3e 0x2562137c00511b6)))) (q (q (q (w 0x14479826f0766 0x68e19581a284df 0x1f7213ac67f18c5 0x146c0f281a9018e) (w 0x2adc123824903c2 0x1d7437d898112fa 0x9d41d88485080e 0x241c5ed816307d6)) (q (w 0x138c2c486550346 0x79c44788c112ca 0x20ac18581fb10de 0x213c28f861103fe) (w 0x1446d815d0a46 0xcac0e040c784de 0x161425441a99182 0x2adc120824912c2))) (q (q (w 0x9e4203875d1302 0x241c1f58ca90762 0x9bc06389590352 0x79c0ff882b0616) (w 0x230446d888f0c22 0x57428f8523109e 0x118c5b440c7800a 0x241c4fd82988353)) (q (w 0x23cc32c83bf1736 0x223c49a80c71182 0x147c30881fb10de 0x140ae8523109e) (w 0x94e1c482528383 0x24d406381c10852 0x1474291851f109e 0x13cc00288c102ba))))) (q (q (q (q (w 0x176c3198a64800b 0x1c5a063c1590cca 0x42c42b415d8ffa 0x2a3c23b41c1906a) (w 0x23041bf832b0d4e 0x9ee0b18b6484df 0x2fdc34082cf0d61 0x15ac51283d90d3a)) (q (w 0xc0e544884085ef 0xd3e41b810b10b1 0xe5612485cb168d 0x19943a78a530a29) (w 0xed455b847c876b 0x42c0ac886b0492 0xbb430c43b589c6 0x15d42bc82dd07a7))) (q (q (w 0x19fc51f86090cd6 0xf7e33f8a250382 0x92422887b108f9 0xed433788490ba2) (w 0x1b0c570830307be 0x33a40e0834f057a 0xaf633f8a2509c6 0xcb4322801709e1)) (q (w 0x183c13c81bb1a5a 0x19fc2c282670e3a 0x35d4085884884cf 0xfac0b1839504ce) (w 0xd3c361830308fa 0x138c27986850382 0xaf4570867f144a 0x1401f86ab19d2)))) (q (q (q (w 0x218c08b88e48383 0x23b408b886a84cf 0x23ac08b8868857b 0x70651781c0872b) (w 0xfc28f8675109d 0x23cc08b811110de 0xbda01fc1c1000a 0xed601f800501f6)) (q (w 0x7b40b183eb0df9 0x241c4378959111e 0x230401f81a317b6 0x70400283b505ae) (w 0x1d744be851487bf 0x9d41f583b1080e 0x954308888f03ce 0x138c1ef89ab05ce))) (q (q (w 0x241c437810b11b6 0x230401f81a317b6 0x70400283b505ae 0x25841e98a3e84ab) (w 0x1d744c08ab70492 0xc2c1f584070c1a 0x9d441583b104f2 0x184448381e703fe)) (q (w 0x223c46d88c10346 0x95428f893509b2 0x21bc08582d7007e 0xecc00281c1076a) (w 0x1194179403f8382 0xfc0028d19088a 0x182c2bc86188347 0x170c4768605061e)))))) (q (q (q (q (q (w 0x13142b5854f0cd6 0xfc47780231132 0x1408881a311ca 0x26942fc835c8347) (w 0x15ac08881a30d0a 0x11120d1c005098a 0x1401f8d1901da 0xfc6718a2f0346)) (q (w 0xa42076c03f142a 0xf4413c862b04ae 0x9e43b441a38812 0xfc15389fa8383) (w 0x3b40028111109e 0x7ec12f82e484ab 0xe446642758ad6 0x256411781af080a))) (q (q (w 0x22b413a89610b86 0x2acc49a856b1182 0xa9c483422f83f6 0x9544b28225045e) (w 0x3ec01f811710de 0x3b40028111109e 0xb5a117c0ed11e6 0x9b400289bf195e)) (q (w 0x95611780ed007e 0x8bc00280fb0eb1 0x68c129427584aa 0x230449a89ad012e) (w 0x6e414d80628347 0x89407d84f30346 0x9541178965007e 0x9d4437810b05ae)))) (q (q (q (w 0xbc2031c00501da 0x9e419482910456 0x5be0b7835107a2 0x274410581890c21) (w 0x147c49a826d000a 0x3b40318523109e 0x5bc23141a3807e 0x8c4116847f00b2)) (q (w 0x45c47987110e16 0x2acc2f581fb10de 0x213c49a80970346 0x18c28e85230a3e) (w 0x3ec01f80ed1182 0x233a002c4f3000a 0x170446b403f9012 0x2352031ca5d11aa))) (q (q (w 0x184a076c5cd0ba6 0x2ccc26c82790c1a 0x1f20b7c5ed0cfe 0x18246838b670b9e) (w 0x4076803f00c6 0xef4575403f800a 0x18e01f85850bda 0x159c1cf85c900f9)) (q (w 0x5bc11d40ed936a 0x1c3427980ed00c6 0xfe01f80050002 0x18e51f83a30489) (w 0x18e0318213173d 0x5c43f87730f7d 0x14841cc8013001a 0x134c2f9861281db))))) (q (q (q (q (w 0x18241f1806301da 0x3b601f8005147e 0x5be47585c111d9 0x21240d1c383066d) (w 0x28ac28a814702a6 0x22dc497888909b2 0x148427185cd0b82 0xfc00280010cba)) (q (w 0x54c0d188468373 0x13645158515028e 0x22cc44385c7125a 0x148427181b912a6) (w 0x14000803f0cba 0x72415e858c8373 0x159c2f9869d0762 0x28ac170860d073e))) (q (q (w 0x170445b892f09b2 0x1ffc423420b8b9a 0x1a740e48395046a 0x18345b385670be6) (w 0x24b426c8a2b05c2 0x254c45988870b8e 0x192c32e81b90416 0x4076816f007e)) (q (w 0x21aa0dcc0050a42 0x1d2c03c89f71986 0xc7c2f189971092 0x240c497888907d6) (w 0x432e85cd0b82 0x240203cc0050a42 0x6e403c88870b36 0x148400080ed02de)))) (q (q (q (w 0x159c1cf4079800a 0x1064677416f936a 0x8540068013002e 0x19fc4da86370ace) (w 0x148403c85ed09c6 0xe0c14c41b9800a 0x26d44e9833909da 0x171c0dc81170222)) (q (w 0x17b4002800102de 0x3b401f80790242 0x1b143b085548373 0x154432584fd0f3e) (w 0x17b44e983b1136a 0x25c00981a88393 0x45c262826713be 0x26d42b3856b0392))) (q (q (w 0x138c0dc816f0b8e 0x3b403c803f0002 0xba20b7c0050a42 0x1d5c18782cb00f6) (w 0x5bc47685c711ca 0x403c812101da 0xe7a03dc03f000a 0x2122076c8b7095a)) (q (w 0x21a2090c8470b82 0x18c076416f8b82 0x434287230b82 0x18e03d803f000a) (w 0x3b613c8bc10375 0x6e62e685c1125d 0x6e449685c712a5 0x72600b887e8373))))))) (q (q (q (q (q (q (w 0x82e10782131829 0x1064112c4150b6d 0x12b40098017001a 0x1ec01f820b0c12) (w 0x5be0b78d74845f 0x1a1433f8a250b6a 0x4840318c7b00f6 0x8ee0028001045e)) (q (w 0x42c3428caf02dd 0x411781210476 0x1d6a090c07b000a 0x159c5c282350b9a) (w 0x192c000865d0a42 0x5be090803f000a 0xc1c387808308c1 0xaac187860b13d6))) (q (q (w 0x82c0b789c101da 0x1ec01f81210712 0x27ac6a7830682df 0x1ce2117c2ab0c16) (w 0x94a11ac8b30b9a 0xa84117423b8a82 0x6e40b780fb0382 0x4841c482350476)) (q (w 0x1400084f300c6 0x1062002c07b007e 0x159c0098017001a 0x14119840519de) (w 0x1a6a002c03f00f6 0x2fec494403f8c72 0x27dc4ba869080c7 0x25dc0bd407b843a)))) (q (q (q (w 0xd601a850e8243 0xdda0b7c43f157a 0x1d1a0e0c211041e 0x159c430422f8a66) (w 0x8ee2c28a36846b 0x6ea129c56d113d 0xb7451f425585da 0x158c2b5886484cf)) (q (w 0x17cc6528bca84eb 0xa66190833e84f3 0x248a14dc4db0905 0x195c69142a78252) (w 0xb2e2948b6a857b 0x126400980170825 0x1432170c43f0876 0x341598017082e))) (q (q (w 0x80a159c4990026 0x33da101c21d042e 0xc7c10142e583f2 0xda2101c3590006) (w 0x1b6c08e42e982b2 0x345a08ec1910d52 0x5c24c84170826 0x15f42698013001a)) (q (w 0x2e82178c5370ac6 0xbce03d87fd01f6 0xcea183c0fb0a1d 0x2232103c7fd040e) (w 0x94c16e4321863e 0xb761fb88c10cfe 0xca60bd873f0ec1 0x14544c98621067d))))) (q (q (q (q (w 0x1ba437389f712fa 0x25f467f433782f6 0x19a43fc87ef0ea2 0x1cc49a43398cba) (w 0x39c48e40739056 0x56441840e7864e 0xa941fc436982c6 0x18a456243958542)) (q (w 0xaf219bc33702f6 0x1f2c38f86c505be 0x171410e84a3083a 0xaf6124831f0cae) (w 0xb7e5b18ad51585 0x6ba1cfc7670301 0x18c41af41af85c2 0x22da1afca6506ce))) (q (q (w 0xd7a1b3c2131852 0x143a063c0c70c6a 0x5c0a043a3896a 0x143420d87fa8767) (w 0xab21dac63b0bca 0xbcc446863b0c66 0xab610e89750ac6 0xec464883b50d35)) (q (w 0x158c03d80fb055a 0x341d9407b92ea 0x1fc4362807a855b 0x20d46a9807b8ff2) (w 0x19a2179c70d1166 0x105c03d8d170a3a 0x3400b85cf0826 0x17cc5b3807d0026)))) (q (q (q (w 0xbc203dcb910cba 0x22541ee82f303f6 0x342c2fa807b055e 0xd7203dcb910cba) (w 0x1ee03d82f3987a 0x1ec1d9cc3d113d 0xed603b8c0080f7 0x26da1dec9350596)) (q (w 0x158c4da856300f6 0xf461248b6280f7 0x265425a84990fd5 0x158c09b853718ca) (w 0xf7661e8cb287a7 0x3b21e9c07b07a6 0x30f403e43df8f9a 0x1fac29982b287f3))) (q (q (w 0xfee61e8563094e 0x7d432485cf17d9 0x30f42b8858b16ce 0x5c41c983fb01f6) (w 0x270424c83de8727 0xe4a1efcc3d0ac6 0x19741fc83df05d2 0x1ee03d83d30a52)) (q (w 0xc4404080cd01b9 0x1ee03d83b2819b 0x1ee03d85631369 0xe4e29485251081) (w 0xf4e4ca85f30565 0x19a40dc867f04cd 0x3ec3b089f70fe2 0x288c1d88d3f07a6)))))) (q (q (q (q (q (w 0x158c29b82f103f6 0x6e632e83dd1722 0x10bc3f580131acd 0x99e2458d1d1a92) (w 0x6e41ee85630a66 0xf7e61e875a8373 0xf7c1ee856304cd 0xbcc0dc851d0a4a)) (q (w 0x19ec0d183988373 0xbc41e98183187a 0x14dc13385630a6e 0x68e2b181b907ba) (w 0x1d6c07d85cd124d 0x197418f82b316ce 0x26dc1ae83b10a52 0xd720dcc563187a))) (q (q (w 0x1fac1d880fb0652 0x79c2b18c3d136e 0x5640dc853304ee 0x5020dcc5290ac6) (w 0x34159801707b6 0x158c61e89b70732 0xab2133c1a302e2 0x30f44db87eb039a)) (q (w 0x54c19b41cd8ac6 0x14cc0e68276855b 0x68c0b881b904ce 0x30f424c41a38ac6) (w 0x1ef20d1c1a30373 0x173407d887f0fc6 0x4c00b81370c92 0x2d9c3ad800d0566)))) (q (q (q (w 0xc3c3898563187a 0x6e42b189c101da 0x6bc03d83b30346 0x564063407b8ac6) (w 0x31a0d1c249018f 0x352a0d7c24908a2 0x1b9c60041b9938e 0x73629380771a02)) (q (w 0xd14625863919d9 0x99e2f68c670cda 0x1fb20d1c6610345 0x2fec03d42b38616) (w 0xbce24c841680f7 0x6be2938665035d 0x26044be844b1739 0x5fc12086e70b7a))) (q (q (w 0xca60ac86651306 0x2182076c9c101d9 0x19fc11a86970be6 0x6be2e581ae846b) (w 0xe660ac85190fdd 0x1ee03d80050469 0x343211ac2c90489 0xc440dd43b380ea)) (q (w 0xf6e049847a87a7 0xce0198c4303b1 0xf762eb876f12b9 0x2d8c39682e318a1) (w 0x10b2171c3dd0ede 0x86239846d0042 0x10321ccc4510731 0x1144540406980d2))))) (q (q (q (q (w 0x14cc2b1827887bb 0x120c027847884f3 0x114450d825087bf 0xfce1f985b084a3) (w 0x16dc2dc805b08c1 0x2b6c55d86b487f3 0xa610f802887f7 0x9464be8a1d04a1)) (q (w 0x1fd2202c7ed120d 0x17442108a490c6a 0x28e427e4409843a 0x10a61218ae88823) (w 0x1e1c16085570239 0xcf208ec1910d5e 0xc7c3a886c50406 0x313431885108407))) (q (q (w 0x299c2e880d2887f 0x452235c6510842 0x205208ac6350646 0xdea23bc1f903e2) (w 0x1ec457447d80b6 0x2b0c16c827e88ff 0x2fca242c21d00ee 0x1c46ad448f8842)) (q (w 0x5fc00e817a8923 0x93c22c80c6803b 0x88c2c844938cca 0x316402d80ca8447) (w 0x128e2b085068933 0x337a1e4c3c90c29 0x1447e44ad8c86 0x1c6413f44c591fe)))) (q (q (q (w 0x25e2263c30b00ea 0x220a26dc4510a4e 0x1dc26d84ed83e2 0x333c4218d1911a2) (w 0x13c40a9888289e3 0x1862278cccf1086 0x209c30484df062e 0x9141e081f1098e)) (q (w 0x333c42188ab07c6 0x33cc441821d0ba2 0x5b227fc07b128a 0x1aac473451581de) (w 0x24f468c88d109fe 0x6e2278c93b09e2 0x268c5e141b9863e 0x1ba437389f712fa))) (q (q (w 0x13fe2938109184e 0x146620486310c49 0xf8228dc07b11d1 0xabc10682110546) (w 0x1dec61883d0855f 0xabc002885487c3 0x44108838d06a6 0x10aa108c8af041a)) (q (w 0x1e243fe82af8f46 0x1084271851f004a 0x2b443c688ab0b86 0x1ec46283c115a6) (w 0x2c00887bf1176 0x82416d4025802a 0xf941e085e91486 0x162403c87b7118a)))))))) (q (q (q (q (q (q (q (w 0x171410e86610cae 0x2c00887bf057a 0xf041014079802a 0xf943eb815f00de) (w 0x2f3c16f88c507d2 0x1e3403d83e107a2 0x92403c87ad0a72 0xe1c3c487b9063e)) (q (w 0x22bc45d8025071e 0x4410887bf0cae 0x23041b380150016 0x151429e8442804b) (w 0x16842cf84b50016 0x944598213041a 0x1be41a80259182 0x1e603d86a51189))) (q (q (w 0x1e4037415f915e 0x3134227846c80df 0x2c03787b280f3 0x3592037c0150022) (w 0x17243344203820a 0x84c1068a368413 0xb7e2b087a88423 0x836109820d15c5)) (q (w 0xd9e29681110a31 0x349a1f0c5650a1d 0x43c35a43e983f2 0x1dc6ae444f8202) (w 0x204454d86248a33 0xf82290c51f09c6 0x1ec4b643e18a6e 0xdf412e82888a53)))) (q (q (q (w 0x142e09a850a8a7b 0x1b522a2c6a512a1 0x4dc1a8454982d6 0x153e07f86ac8a97) (w 0x155629181110559 0x1b4032866104a1 0xd601c803484a3 0x16722afc435198d)) (q (w 0x157c66645638bde 0x924228835e8abf 0x8a40bf435f8cca 0x15322b6c065049e) (w 0x3cc0e7454d8ac2 0x13bc4f9458b81de 0x74456c81d88b1b 0x10b624e842c83a3))) (q (q (w 0xf8224ec4370a15 0x18d41a043e18262 0xbc5c543418c5e 0xf8463b81a10a12) (w 0xf72017c1fb0aca 0x1a9447a43dd8a4e 0x339a284c8f30a36 0x15a405c450b8876)) (q (w 0xbee17d80ce8173 0x23da2ccc1ff0d6d 0x13ae193875509d6 0x6ea28dc51b11e9) (w 0x1c0a042f985f2 0x1736269835c8b6b 0x186c30c82d105f1 0x115423842f9874e))))) (q (q (q (q (w 0x175619284288ba7 0x2ad40aa82470451 0x31b2114c6270c6a 0x17bc64145d789a2) (w 0x1aba2f5c2e10bb7 0x1182032c06d00ca 0x13e224ccc590932 0x234639446f88de)) (q (w 0x17d626e8ce08be7 0x17e6087840f09f1 0x16d22fec13516e9 0xeb412a45b5801e) (w 0x2409680b88c17 0xe3c428460f83f6 0x4342a7461591ba 0x10fe260843e8a9f))) (q (q (w 0x18a60b581690f59 0x9561d382c704a9 0x12fa171c5a705c5 0x8ba058c43d0162) (w 0x3da117c1fd0aca 0x16141bd83a7048a 0x18ec15280150656 0xd42316c0f509de)) (q (w 0xdb619583a706da 0x16842cf84b5002d 0x3dc4b78347074f 0x3d4277863b0b0a) (w 0x3d41b6862c81eb 0x298c32240f581e2 0x542c2832b01ea 0xe9a07ac2a50556)))) (q (q (q (w 0x161413181bb0472 0x191207bc0f5002a 0x3bc078837b0d3e 0x161407b85b90656) (w 0x167c168835481e3 0x15cc0dd40f78472 0x5407a80f101ee 0x1182078c32b0b0a)) (q (w 0x99420a80070e0a 0x16142dc85b7041e 0x24aa078c60901e2 0xb2c4a783930a62) (w 0x3de0f8885281eb 0xa5a107c16b1689 0x2112132c32b151e 0x234a155c843000a))) (q (q (w 0x16721a3c8d1000a 0x144a7436d85c2 0xcc411543a79286 0x15ce2178cca8a63) (w 0xdae31c868306d5 0x227a2cfc5f909f5 0x2b741b045b78ac2 0x17e627181590a46)) (q (w 0x3d2012c15f0049 0x14cc3cc40f582e2 0x82632d820882bf 0x347a247c655091d) (w 0x194c1e4462d8caa 0x2600480b88793 0x146205cc5cb07b9 0x95417c43dd8a5a)))))) (q (q (q (q (q (w 0x10fe330843e85f3 0x992275c66509d5 0xc2c15b4265894e 0x31e33080c6856f) (w 0xd7a253c5270ef1 0x4f4019435f8b96 0x14660aa856c8067 0x1cea128c07704a1)) (q (w 0xbbc067456d83d6 0x1202177c0e301b6 0x171c4b146378a82 0x17044ad4645926e) (w 0x13645f845c192c6 0x195e2ae8aac8c93 0x31622edc4310bb5 0x5c009800d082a))) (q (q (w 0x127a337c5db0416 0x56436743418682 0x19d61228c9e893f 0xf0c31582870502) (w 0xe6c21883d70bae 0x258c2e488dd118a 0xa0600280010cde 0x347423184310025)) (q (w 0xff46a542878916 0xf5c11988f50742 0x21440ac86d70736 0x23741408909050e) (w 0x1432e89630b92 0xa06352866f0002 0x1400086a50b81 0x173c46e42878502)))) (q (q (q (w 0x78a1d0c6a512b6 0x347430483c3944e 0xe741ebc4d90742 0xa1c1408001000a) (w 0x75c3528870873b 0xba433e80fb0216 0x1a8c12282f9075a 0x12f425c847706d6)) (q (w 0x17d430982c90c56 0xe843048bf103c6 0x4002865d0416 0xe74143828109b2) (w 0xbe430581d683c7 0x298c17585b883af 0x1a9449b42818c72 0x2f7c175c5c7050f))) (q (q (w 0x14175800086d7 0xbae0028bdf03c6 0xbac24c86a51725 0x78e00081e3000a) (w 0x24ea150c2a11695 0x46a175c947000a 0x17dc25f439d8a4e 0x16421d6c0bb0743)) (q (w 0x10e42d043fd856a 0x192c29586688873 0x16e667488e48a57 0x1e1a2e4c1291719) (w 0x1bb4529814f0eda 0x173e3a5874f121e 0x21c22fac07b1291 0x10b4238462b80f6))))) (q (q (q (q (w 0x78c4a8442d88e6 0x14dc337c9450c97 0x1a0e653851a8d03 0x174a348c4d30735) (w 0x1e43c3840f00ca 0x14b431384e509ce 0x138c28f86248ba7 0x1a7e5fd89448d3b)) (q (w 0x1a7c29185e31121 0x23d448489510cca 0x19b430a838b070a 0xfac0e6461591ba) (w 0x7fc41687ec839b 0x15841dd857d10e2 0x1a0c68a89450d22 0xfac0e688510a86))) (q (q (w 0xeee30a88910736 0x18b2341c5d11aa1 0x259c10c871712ea 0xd8431983250852) (w 0x284a348c5d106ca 0x31a234fc4090c66 0x28c36c46a98c62 0x24dc1dd89508d63)) (q (w 0x1aac28d43bb95c2 0xf721ddc3bb1212 0xf762718bc3131e 0x1afe373897d0855) (w 0x2e62718a930171 0x258c1ee81531121 0x21444a8851d0c2a 0x74c29a894518a6)))) (q (q (q (w 0x1a7a361c9370776 0x1b0c4ad8b7f043a 0x251427183bb0222 0x185428e853512a2) (w 0xeee49b8c5310a2 0x10243cf86331551 0x14b4088821d06ce 0xeee1dd866a86cf)) (q (w 0x185626f85650af9 0xeea34fc1bf1001 0x148c2fd43bb95c2 0x284c31987f48d87) (w 0x1b3e2b28caa8d8f 0x1a040d0864b0dc9 0xb6420f87288c97 0x256c20385950b22))) (q (q (w 0x24541d88215126e 0x25142a58c2b16d2 0x418e8633064a 0x25441b283610c3a) (w 0x3ac02c865f07d6 0x1fe43a887650f5e 0x1a040a387f112ea 0x163410a8b3085b3)) (q (w 0x431989451856 0x256c5c489511162 0x5a4197809d1212 0x7ec0c1889105b2) (w 0x1fe43a8864b03ce 0x1a0447a87f112ea 0x1cac4eb866e813b 0x25b20c1c681012e))))))) (q (q (q (q (q (q (w 0x158a16cc3bb03c6 0x13d4374441f8862 0x158e4e4869c89eb 0x3ae44b816901d5) (w 0x24222c8c3890cd9 0xf5c2e040eb81d6 0x18240d443d79726 0x136424583c300b2)) (q (w 0x19a429289371a3a 0x1a040c183d7013a 0xe2419a89151712 0x2d6c2c8896d0cba) (w 0x6ea04ec0eb06b2 0x278c54783a90542 0x3ae277832f0d76 0x3ac39586810339))) (q (q (w 0x2742c8896d118a 0x27616c89450712 0x3ae2fe8643162d 0x22445bd83eb0671) (w 0x2e240b8837f08b6 0x24dc292850b1726 0x14dc09b850f085e 0xeec4b6856112a2)) (q (w 0xbc04e8c7c8307 0x143c4a8843d0306 0x23142b084ad0a16 0x2761cd8537026e) (w 0x25420c1c2ed0635 0x2740d4c94505b2 0xa860fa8baa813b 0x13cc0b8866d0a8d)))) (q (q (q (w 0x1e7420742ed88ca 0x18c411484c10673 0x1df431288e314de 0x1bac2ad89c912ea) (w 0x7d40c08bab0dd2 0x8a603b84210ba2 0x23fc1148caf10cd 0x252c4a882ed0702)) (q (w 0x151c1b388e90a3a 0xea623284f302e2 0x13041ebc5590f1d 0x238c53784fb0f4a) (w 0x1bbc3bf8a1107d2 0x103e21087cb0f92 0x13ec312863101a5 0x108432a85d101a7))) (q (q (w 0x116e489894b081e 0x187a1ebc55307ad 0x10842f384a10806 0x1ab405580288807) (w 0x100c26687910da2 0x23fc0a5802987ae 0x11426082ed0702 0x259c4718a6f03ea)) (q (w 0x1df40c0817d07d2 0x1e7c3cd86ef0e3e 0x151c03b84210ba2 0xea4207836711d2) (w 0x1474279846502e2 0x147422d89131296 0x2bfc63e40ab8752 0x9b41c0832b04ca))))) (q (q (q (q (w 0x10a457842ed8b12 0x13341cb43a9982e 0x12342448553072f 0x7c434881ab0c4e) (w 0x10842e8865502e6 0x1e4c08580770a5a 0x40435786f10206 0xe5a0b9c30b021e)) (q (w 0x1234244855309ca 0x5cc0bf815101d2 0x14b421086550616 0x1e4c08586ef0ea2) (w 0x40435786f10206 0x1c7c4b38343021e 0x3a622785d100ee 0x22120a8c4df17e1))) (q (q (w 0x3a4203817383e2 0xea433c8325074a 0x259c3b2894b0686 0x4042e880770e3e) (w 0x3a6489844f021e 0x23fc17686a5129d 0x23a40b880e90357 0x6aa074c0fb06ce)) (q (w 0x113c07483b70752 0x23a40b8894b1226 0x1dc38f896706ce 0x43c08080fb0ba2) (w 0xd841ff8af081d3 0x23fc0aa8ab5048e 0x3a4352894f05da 0x14b40b885d101f6)))) (q (q (q (w 0x1bbc3a8836711d2 0x5cc0c040e98e3e 0x1bbc03b852d01d2 0x219c2b586b681d3) (w 0xfa40f381f51052 0x1dc29680ab0302 0x6ae07489510dde 0x42c123c2f710cd)) (q (w 0x3a44a881ab01f6 0x16241b388e904da 0x42c12388e881d3 0x162413680fb0222) (w 0x1304265872e8357 0x18944718a6f09ca 0x1ba437589c90efa 0x14b421081811756))) (q (q (w 0x252c48981f900ee 0x91e4a881b70356 0x91c41481fd0d6d 0x25440d580ab0ad6) (w 0x14ac68d894e848f 0x1fe447f86250c4e 0x219c07482290f3e 0x25440d580ab048e)) (q (w 0x23a429685d11296 0x1f2c06940ab86ce 0x174432a80e90f3e 0x34e055852d0842) (w 0x174431885e70671 0x1abc1608a668357 0x29bc26080450356 0x1e043cf87cb11c6)))))) (q (q (q (q (q (w 0x244c080810f01d2 0x2ac29684211296 0x11542f38752808b 0x40c22e41ab8b02) (w 0x15643188a668453 0xc2c54f42478bce 0x1cb43c884cd03f2 0x6ac1148047048e)) (q (w 0x238c53787a50982 0x3a43c0879f0f96 0x1dc05580d3008a 0x17444a589130a5a) (w 0x26a433540458842 0x12f42ff404791e6 0x117c61d40ab85a6 0x173411a86a281a7))) (q (q (w 0x226461486090c72 0x1e8c146851681d3 0x12f407d81d68357 0x1a8c30c86130592) (w 0x15d41ae8b2314d2 0x182447386390af2 0x27245fd8c290cd6 0x149c44c82410356)) (q (w 0x193c46f866502b2 0x7520d5c51b11d6 0x2afc1b241d78c16 0x8a6332898112fa) (w 0x11a123c43d0a1d 0x20e433385230a4e 0x6ac55b404798a6 0x14fc2c2887911ca)))) (q (q (q (w 0x239c271866b1852 0x314c41c88df17f6 0x169c5708a748357 0x302c2bc8174851b) (w 0x23b4336866b0c12 0xd720bac44b051a 0x207418c84df18da 0x8c2e188eb05ca)) (q (w 0x23b4377815911de 0x22fc3d587510356 0x239c271804702ea 0x237c629883917f6) (w 0xf4a011cd190e66 0x2a8c6004175862e 0x138c43c81ab82a6 0x119453a88ed0cc2))) (q (q (w 0x8c463883900ee 0x2fec4738c53008e 0x8c629877701d2 0x1c9a011c8e90e66) (w 0x8c2844047889e 0x6ec53187c48047 0xa3605a80de81d3 0x67a169c1530a25)) (q (w 0x334460d415582aa 0x159c60d419f8cfe 0x319a0cfc19f05db 0x151217bc67f05da) (w 0x272c19f4339833e 0x24e21aec31f077e 0x4ac6024397808a 0xea62c28c7e874b))))) (q (q (q (q (w 0x6ea1e9c37f04c9 0x158412343d78756 0xfa645a8022848f 0x3ae0c5818701d5) (w 0x30aa0c3c3270ba9 0x20021ffc32b06fe 0x13640df8463009e 0x6fe2b089d8809f)) (q (w 0x11ea201c541026e 0x23c2214c05b009a 0x12e42ff443d8e0e 0x197432d8948889f) (w 0x1504046880088ab 0x78c432408d8866 0x12c1bc443390ce 0x14cc0df445b809a))) (q (q (w 0x25240f1893c837f 0x11ee04e885088bb 0x219a244c4f11251 0x24aa245c865000a) (w 0x251c155893906ce 0x27dc1034347868e 0x42c1504207843a 0x40c3f942a18aba)) (q (w 0x2cb2081c06714de 0x1ec428448d87ee 0x102431886c68943 0x6d60da81ce8813) (w 0x24e2256c6ab0045 0x1aa452d44898912 0x283c19d87c70e8a 0x157410e83cb022e)))) (q (q (q (w 0x12f626c869e8973 0x1306328864f1275 0x18e435185790469 0x8d63358c290c12) (w 0x22ac1b38ae1114d 0x8d403788951166 0x1aac011866d070a 0xcda11acbfb03a6)) (q (w 0xba41dd81f10782 0x14b447f84c510f6 0x23f40118171088a 0x8d457088fb17f6) (w 0x5342268028888b 0x5f44b38a6f11c6 0x1df46b4839d0302 0x1e7c3cd86ef0e3e))) (q (q (w 0xa842e8869d081e 0x762014c52d00ee 0x300443d414d83b6 0x8820bec52d00ee) (w 0x1df45338a6f00ce 0x5f437486eb1392 0xeec0148101021e 0x23fc26285d109c6)) (q (w 0x14b42228a151192 0xc57088fb14e6 0x23f40e98901120a 0x20ea014cbfb046a) (w 0xa611a802918a6 0x10842e8821d0811 0x24dc03d892a82fb 0x8d650a80228443))))))))) (q (q (q (q (q (q (q (q (w 0x17fa150c25b0951 0x166c418440985a2 0xb2405581d6881f 0x2bb42b4857b0c26) (w 0x18e465986a309a6 0x20ba0ebcc290c12 0xbe40eb883104f6 0x32cc35184d307c6)) (q (w 0x199461486090c72 0x199c33589ad108a 0x2fec421806f0052 0xd820ebc1d3108e) (w 0xd640018365030e 0x75c5fd82aa830f 0x329c01141d798a6 0x111659c8b5884f7))) (q (q (w 0xbca262c1591889 0xd469942f3801a 0x251a265cbcd027e 0x7344414397872e) (w 0x24a449c8a1511a2 0x8c0eb80290a7e 0x2ac06d44cd8cd6 0x2fc430982c90306)) (q (w 0x11842bc857b00aa 0x16f429f86091a9e 0x1eac3a883610482 0x74c3048cf312e6) (w 0x1994342851d19ea 0x19ac01481d702b2 0x60e2668023142a 0x24aa230c1f11305)))) (q (q (q (w 0x74c469853f072e 0x19ac0eb8183099b 0x75a0c1c023142a 0x60c1dd807b099a) (w 0x14d43358023142a 0x26040c341838cd6 0xbce00982f2899b 0x886342853f0441)) (q (w 0xfc24582a10c09 0x13ec1d889a30aa2 0x44421087e10c4a 0x147429a8939068e) (w 0x251c457822108ca 0x75c0b8818300f6 0x16ca01fc9c913ee 0xfc3748885098a))) (q (q (w 0xa429a89390222 0x75c0c1807b0a3a 0x19ac03d82ed136a 0x234c18c8150807f) (w 0x46c41481d3072e 0x14b44bd87450dda 0x75c01489390222 0x60c1e08ae11256)) (q (w 0x5465fd803f12a2 0x74e0bd873f19f1 0x712110c03f0775 0xfc1ac8285072a) (w 0x18243368ae10932 0x294c289844b1816 0x33cc1f18d4b0e9e 0x149c01481590306))))) (q (q (q (q (w 0x19b41c881d702a2 0x60c19a817106b2 0x18a01fc1d70052 0xf0467a81b90222) (w 0x5441108653007e 0xa40eb818315c2 0xfe57089288053 0x285401181c317f6)) (q (w 0x546570892a80c7 0x16bc1c285bb00c6 0x8a031c66d0cce 0x15942e441838716) (w 0x1574635899a8373 0x5ec0f88876838b 0x31ac28b87ab0dde 0x1144271851f0cc2))) (q (q (w 0x1f20ebc02911ae 0x206c54682ef016a 0xb942c185790af6 0x29fc1958a8f048a) (w 0x44401183811a36 0x1eac37781d701f6 0x198444a8c6b0a2e 0x235c228846509c6)) (q (w 0x1f641b851f0052 0x11e126824f008d 0x14cc46d81e311a1 0x4f401141d78a7e) (w 0x154c0d681de8443 0xae407086930182 0x1bc41e2840705fa 0xc9402f8065008e)))) (q (q (q (w 0x2adc36181490c5e 0x7c42ee83eb0356 0x1d940ac86510cc2 0x1eac38086ef0ea2) (w 0x1e8c4e48c47130e 0x21dc2718451117e 0x206c42c84df03fa 0x1bbc4e482e5188e)) (q (w 0x56445f87ab0f46 0x235c22888d91196 0x234c46884e30052 0x21641a781c480cb) (w 0x194403288c900fa 0x150c46788d1106e 0x19ac28e81d70a6a 0x235c469807b11ba))) (q (q (w 0x1ec46940658052 0x19446d86a511ba 0x1f6097802280cb 0x532070c32f0045) (w 0x4d4123412f827a 0xf54011413d8a6e 0x53611680228293 0x8a0d5c38d0045)) (q (w 0x8dc01141ad86a6 0x75e4b78022838b 0x8a0efc3510045 0x4dc011422d8702) (w 0x8de1aa8022826f 0x8a123c3570045 0xcd40a042a192e2 0x4e609c80228283)))))) (q (q (q (q (q (w 0x8a0a2c3350289 0x48c0114127824e 0x4ae09580228247 0x8a099c1330045) (w 0x4fc01142ed8692 0xcbe1a58022827f 0x8a1a4c3890045 0xdf401142318462)) (q (w 0xd3e1bf80228697 0x8a195c32b0045 0xf3c011432d865a 0x8ce119802286a3) (w 0x8f211cc2390045 0xd34011423d866a 0xd4e1ec8022869b 0x8a1aaca790045))) (q (q (w 0x76c0114357952a 0xdf653f802283b7 0x8a1bfca8f0045 0xa54011438195be) (w 0xe2644b8022852b 0x8a1c5c9a10045 0x326401142bb8576 0xae0158022871b)) (q (w 0x8a1c8c33517a5 0x2240114395948e 0xf3e2b880228113 0x8a1eac3351761) (w 0x34d401143d98d2a 0x13c6353802289cb 0x8a27dcc1d0045 0x16ac01143cd879a)))) (q (q (q (w 0x146e36f80228a13 0x8a013c0270045 0x177c01144a5894a 0x151639880228a57) (w 0x8a137c26f0045 0xcc01145478e0a 0x3b607680228067 0x8a2b3cd1b0045)) (q (w 0xcd40e8454b8a96 0x15262a4802283a3 0x8a29ec53d0045 0x99401145718b1a) (w 0x15e619a85b484cb 0x8a078c0f10045 0xffc011409d813a 0x11ee23d802287ff))) (q (q (w 0x8a1e9c3d30045 0xe9401140eb81d6 0xcd619a855e874b 0x8a201c4030045) (w 0x132c01143a98752 0x157e5e480228997 0x24f2011c12f0045 0x10e2097c9430052)) (q (w 0x10c425f44398b0a 0x4b401d4583816a 0x186c25585a48077 0x2814566412d8bde) (w 0x1a6c2f28551091e 0x340e4458d8d32 0x144a441c98026 0x138c6234591825e))))) (q (q (q (q (w 0xd4411b45958a46 0xf2c5cc459b865a 0xba2d5c651022e 0x32ac153402f8a6e) (w 0x32ac0948494854f 0x4cc1a482468253 0xae615c83fc892b 0x21ba002c00505b1)) (q (w 0x27fc0bd42d98866 0x27dc4e4841087fb 0x314c4a744118cb2 0x16ce671894e8867) (w 0x6822dac3390865 0x14ec41145cd80fa 0x175643982110be6 0x10d42ce84af05e5))) (q (q (w 0x12be2ea88730c7e 0xce22eac07b0865 0x21420a45dd80f6 0x127426c848308f2) (w 0x844439853b095e 0x10d43ba4085886a 0xb400b8414893b 0x158423182110476)) (q (w 0x20fa016c49d107e 0x1c2bc8335010e 0x502016c085005a 0x143c31f84ef02de) (w 0x21421a802d0a0e 0x105c20f8012805b 0x141c09d85c90c7e 0x159401684350422)))) (q (q (q (w 0x10543ba402d805a 0x10d401685710422 0x4c26883de810b 0x151c31f838a8277) (w 0x10d409d80848283 0x23fa016c02d0282 0xbca042c2e9098a 0x14cc016413b89de)) (q (w 0x50602c847c805b 0x5be2f882390b49 0x2582108c2450d45 0x8ee12082490196) (w 0x8da174c07b129d 0x193467d42f38472 0x46e088811a866b 0x33aa1c5c2b51485))) (q (q (w 0x42c24f44158612 0x142ae84e30a46 0x10d60d78928883f 0x122a178c2f1074d) (w 0x170c33f8cd50b1a 0x2bdc2c8807b1272 0x11f601486670306 0xbac23e8ce30555)) (q (w 0x253a175c18315ee 0xbac03d847d8672 0x122e0c18af685d7 0x179456685511331) (w 0xa44a485c3091e 0x1b41fd843c893b 0x309c0aa81810296 0xc24e879f0dde))))))) (q (q (q (q (q (q (w 0x16042e181f506b2 0x195421080291292 0x156c2e9414b8216 0x604566862500da) (w 0x1bbc50e877f1422 0x170c3e587c30f92 0x52c08584210b02 0xa424589491272)) (q (w 0x252c13683590006 0x219c422847d03ea 0xbac1a9807b128e 0x1b419c85b280db) (w 0x2fec4a7406d80f6 0x178c442410b80f6 0x338c155807b1272 0xe9c01485910cc6))) (q (q (w 0x1ec19c806d0216 0x1474335894e80db 0x1b603d833900da 0xe5c01481af0b21) (w 0x19408583a70556 0x1774036c5d500da 0x143c45e83d28217 0xd61ff8137006a)) (q (w 0x52e195852b06e5 0x1e1c3c7876b0041 0x55625280648043 0x542175c5c3091d) (w 0x1b617b866700da 0x104443386e90a5d 0x1dc1d885510ad6 0xd1c49584c904ce)))) (q (q (q (w 0x24e428e853f0222 0x21142568bfb0cd6 0x346403286670866 0xe7a036c06d11fe) (w 0x192035c10d00d6 0x4441fe4235846a 0x7fc4ee42678cb2 0xd1e149806485ef)) (q (w 0x1921a9c64103bd 0x3840d642338466 0x22441540e18246 0xebe19683ae8763) (w 0x1920efc63d03bd 0x4c401740838106 0x4c61478064805f 0x2f6c147c0291291))) (q (q (w 0x76a1fdc3590cc6 0xcac020837304ae 0x1a9442740418696 0xffe29986ce87fb) (w 0xa3221ec22d15ed 0x29641fe428d89aa 0x8b41bb43fd86b2 0xfdc3528269109e)) (q (w 0x3621fec32b07fa 0x213c1ab822d058a 0x91435281490166 0x293c00940d98656) (w 0x134029835789be 0xff406c805386f6 0x366417806f0656 0x146028804b06ad))))) (q (q (q (q (w 0x7cc40980d9105e 0x79c41881ed18c2 0x2cc2c581b486af 0x6e20dac2a50292) (w 0x229465941b98a66 0x146c57f87bd01e6 0x31840f380d906ae 0x7cc40981ed105e)) (q (w 0x3cc1d740d99062 0xa840ef81bb0f7a 0x75c0208257036a 0x20bc28d852b0296) (w 0x53429e414b8696 0x1fc1b982450626 0x3641a5814b04ba 0x20c40f681f31026))) (q (q (w 0x1fe03781e70656 0xd3c189814d0525 0x2bbc69440d98122 0x9141b980910632) (w 0xd3c037832b01b2 0x10416c40d980fe 0x65c1be847506e2 0x8c41ec808b092a)) (q (w 0xd3c0f3832b0266 0x1f040f9887e8083 0x5a409183d28297 0x1062a480410296) (w 0x1040fb81ed1029 0x10603f806f01b2 0x221444181e3111d 0x9a458985370a86)))) (q (q (q (w 0x3661a784e50a12 0x17144418001111d 0x22444385370a86 0x5a4442887f09e2) (w 0x222440a80d902d6 0xd3c0f381f703da 0x6020806500fe 0x273c05784e31105)) (q (w 0x2eda057c51d0a6e 0x223c02f830b0a4a 0x159c0d08881102a 0x9040578b250112) (w 0x9142e2864f06e6 0x198427881c5110e 0x5a423d888510fe 0xf3403e814702d6))) (q (q (w 0xcac444885301b2 0x2be032834f00de 0x18a206cc3b11245 0x5ac00c88bd07c2) (w 0x3ac413414b82d2 0x27340d0814b0112 0x2243d940eb869e 0x36407581e31052)) (q (w 0x5a40b5834f0ace 0x3ae2da807e81b3 0x287449d82451911 0x52c3f784f1038a) (w 0x191c0f182091386 0x14741a7832b08ba 0x52e2a1853705b2 0x1f9422082150075)))))) (q (q (q (q (q (w 0x9bc4d589590012 0x248c415894312c2 0xf3423d80eb0296 0x62c2a1854105b2) (w 0x1bc06c8537030a 0x405781f300ca 0x5ac0a381e70082 0xb6201dc07f02d2)) (q (w 0x65c03e81370a86 0x1424134804d1626 0x104000803b09ca 0x60f3807f069e) (w 0xee00081f501ed 0x323c17a828d0391 0x8c441404184d2 0x5cc0e481e30ad2))) (q (q (w 0x91405983f703ce 0x8e23b81f110ea 0xddc1bd822d111e 0xec23b81e70082) (w 0x10600081f10656 0x2cc5eb85690025 0x21d412283f50292 0x11dc0208053001e)) (q (w 0x40f881e70656 0x49c43f40418076 0xa54295825d038a 0xd2c27d81c106ee) (w 0x7c4195803b0082 0x114495403b8002 0x3cc45281c88083 0x14457f887f0a2a)))) (q (q (q (w 0x5c40f8803b08ee 0x7d442981e70002 0x842000c00103e2 0x73c0ef8c5f054a) (w 0x12342a281db1702 0xcac1a7802500fa 0x134c1d0403b81e2 0x12dc2b480458176)) (q (w 0xfd40a48c5f0026 0x15c02c8b3d048a 0x182401d8af302da 0xe2201dc00103ce) (w 0x302c10984870056 0x97c1a5832b173e 0x20c2015c0010076 0x5c45284770bc2))) (q (q (w 0xac077816901e6 0x7d40f688308057 0xec07b882e8077 0xb6429b80d88077) (w 0xa40f381ed03e6 0x146015803b0002 0x205444185370111 0x221443f81f703c6)) (q (w 0xec0f38853111e 0x14c012805080a7 0xec1a7820f02d2 0x4014832b0056) (w 0xae3528c60804b 0xcc0118bfd03b5 0x78c4418565045e 0x11dc43a888f110a))))) (q (q (q (q (w 0x3c4014832b03e2 0x79c0008025004e 0x213c0db802a8047 0xec00080230052) (w 0xd3c03e82648047 0x640f6887e804f 0x9c13281330246 0x94011834f041e)) (q (w 0x209a000c32b0002 0x66414882b03c6 0x8e44781f1109d 0x9643781f5109d) (w 0x1eba013c4dd07b5 0x2fec491807b0d4a 0x2b84221402b8f66 0x1eb40f188c1041a))) (q (q (w 0xce20987b30056 0x15f418d80d70901 0x12d4031861b08c6 0x119426c853f0966) (w 0xa401984470892 0xac3d681e31182 0x104c15482a30f66 0xee23f87ae8067)) (q (w 0x1463d9807b0f5d 0xea029c66507f5 0x1654002403b802a 0x18e32982be80af) (w 0x1212037c53305bd 0x1e5c002407f8ba2 0x2be33285f88113 0x1205dc52707b9)))) (q (q (q (w 0x14b408d40d78b56 0x3ae331851881b3 0xa5a077c6530971 0xcac07bc359145a) (w 0xdfc1eb81de8237 0xe3c032414b8c7a 0x138c28f814282db 0x108400286510b86)) (q (w 0x5ce18a80648287 0x1920a6c14d00c9 0xc640324185870a 0x68618780648317) (w 0x1920dac28500c9 0x25403240918122 0x25e04b8064812b 0x192045c08b00c9))) (q (q (w 0x8c40324087810e 0x7161c180648383 0x1920e4c34b00c9 0x96403241cf84ae) (w 0x7de12d806483bf 0x192104c26100c9 0x23c032420d84be 0x83e1418064811f)) (q (w 0x192109c25d00c9 0x60c032422d8692 0x8be14580648307 0x192118c28900c9) (w 0x9b413440658522 0x8fe136823e84af 0x26a11ec26d0479 0x9b418d409b84da)))))))) (q (q (q (q (q (q (q (w 0x266136809884b3 0xd8c0ad832512bd 0x1420adc3eb06c2 0x8cc2d0425b8d4a) (w 0x1684167823c84bb 0x287c316425f8b3a 0x2dba130c58116c6 0x96c491816d82da)) (q (w 0x96c2a1892284d3 0xb6c1f2877a84db 0x1cf42f48981143a 0xf043c58321057a) (w 0xe1c0d587b904be 0x1eec20c803300a2 0x9a412d89230052 0x9b412d89230ce6))) (q (q (w 0x1824105822480a3 0x178c43f41ab8832 0xa43dd86610a46 0x1ef401587ad0f66) (w 0x614336420b80a2 0x82e10587b9044b 0x136429f846308f1 0x1e2c1b3878d04d3)) (q (w 0x248c014820b04be 0xcc01587ad04b6 0xae02887bd0832 0x82e014803304d1) (w 0xac0d784ad0f71 0x82c3c680510f7a 0x50a12fc0290f76 0x12b43c587b902b2)))) (q (q (q (w 0x82c3c6825f04ba 0x1443de84190066 0xce01487bb0056 0x1e32105c02b0469) (w 0x1ef410581af0a72 0x1eb401487bb00a2 0x10f43d6420b8066 0xac10587b90066)) (q (w 0xce12d87b31246 0x82e0c581fd16bd 0x2c7a12dc53315f5 0x257212ec86f05ae) (w 0x6ea12fc9650052 0x33e2134c1730342 0x25c240426d8782 0x17bc21d85a484df))) (q (q (w 0x24ac03d82868507 0x17d41b542858a66 0xa142e385330bd6 0x20ac0c5861a850b) (w 0xcec3a286ed073a 0x3ec269884f0782 0x18e45f4869712da 0x17bc10a823306da)) (q (w 0x25842e582878506 0xa144a789350bd6 0x14cc29b85610876 0x10fc01042858a6a) (w 0xf1c0e584730aae 0x1bcc4be8a1d0efa 0x1ba437386eb12da 0x3ec1a681811a5a))))) (q (q (q (q (w 0x114449089650936 0x1afc0c0428980ee 0x1bbc1de888e8517 0x1ae43b8842d0f02) (w 0xf4145810701fa 0x143427084ef082e 0x1624279823d0512 0x248446082850a3a)) (q (w 0x14dc427807708a2 0x253c4b08533126a 0xf629a85610876 0x1b3423984c30041) (w 0xa2c50e877d09d2 0x3ec0c086e70dd6 0xf42d1857f17d2 0x2d405b802510de))) (q (q (w 0x126c05884bf013e 0xa1428e858909e6 0x2584228892112ca 0x1dc2b0843b129e) (w 0x14dc4278533126a 0x17bc26a80d10a6a 0xf63c289788043 0x1dc010882b03f2)) (q (w 0x114429b884f0a3a 0x14cc49a894f12c2 0x14dc14340218a6a 0x24d42b0843b129e) (w 0x17ac01085350a66 0x38c02480de8043 0xb34018823c8093 0x134c2f785a3097e)))) (q (q (q (w 0x27e56388408063 0x16f2058c42101dd 0x91a05bc45f0412 0x4c2068c1330382) (w 0x19206fc34704d6 0x38e1bc83770a62 0xcc41bc81cf0375 0xd1a077c297048a)) (q (w 0x32340b040fd82e6 0x11442e586610496 0x4ce1198394820f 0xa62032c20d00c9) (w 0x38c09842098772 0x8f6109808701c7 0x336c19184970159 0x13f42f485530d16))) (q (q (w 0x28743e38a11083a 0x109c39e87430e8a 0x8743fa833b084a 0x138c33085810b8a) (w 0x35a2056c0050ca2 0x19840ab84591546 0x2c008803a82af 0x2de30480b68077)) (q (w 0x1340dd814d068d 0x534117404d83be 0x1704016864483bf 0xb54258861684d7) (w 0x7dc25442858bee 0x4c00b803283ef 0x20cc102400d801a 0x18e4134859d19de)))))) (q (q (q (q (q (w 0xec1a28c670756 0x186a102c5ed0d0a 0x6a2143c5f102e6 0x128a144c5dd0d4a) (w 0x14441cd82e109c2 0x258c22882890a6e 0x149466287ef12fa 0x1154352809d0672)) (q (w 0xc1c19a428b8bba 0x7ec03c862b0836 0x126c2b0854d05c6 0x14441cd863509d2) (w 0x1dfc145895b0b02 0x1fdc362897d143a 0x114466287f90fde 0x24dc322809d0a4a))) (q (q (w 0xce42ee86a512c6 0x644144853708aa 0xc4143409d82e2 0x12fc09b863f017a) (w 0xb8428585ef0a0e 0x7ec269813d0b32 0x2242018c5370a9a 0x145c3d587511162)) (q (w 0xe6433486230c42 0xce4228845502b2 0x2f62ee86a512c6 0x1b9c5f7897d1581) (w 0x2e22143cc0102a6 0x331433481c90266 0x25f403b80fb0fde 0x54c16982870242)))) (q (q (q (w 0x2f4484889103e2 0x24dc32284a108a2 0x11542ee86a512c6 0x27619c809d0726) (w 0x1f8c428818d0ae5 0xe6c0df806f01f6 0xce4352826b1122 0x2740168b890a66)) (q (w 0x214204ec5dd0512 0x141c07d85370fc6 0xfe41e1863f17d2 0x2e2444883390c12) (w 0xa242b084991726 0x274352839b09a6 0xd7443840bd8bba 0x3ec09481e7074a))) (q (q (w 0x224c03784451712 0x14cc0168561037e 0xf8c48481a90736 0xbf414080430422) (w 0x2f426c86490592 0x27430486a50076 0xb24140403b8bba 0x2f63048bf1013b)) (q (w 0x185a026c04d045d 0x32090c4d30bee 0x22c015406f80de 0x4a6199802b8106) (w 0x1341a3808b0065 0x1f42a2859b0342 0x136119822d01c2 0x636119812d0019))))) (q (q (q (q (w 0x5400580110065 0x462f884ce8017 0x173200ac14d01f9 0x150404b822d03f6) (w 0xdc412a823081fb 0x4c402d80de8343 0xac134806480b7 0x32c41b9816907ea)) (q (w 0x18241068989038a 0x6ec19681ac80cb 0xea411981f7006e 0x6aa01bc00b0b0a) (w 0x8cc2ed8439002e 0x6d401b4017816e 0x5e065818d002e 0xfd4122826903bd))) (q (q (w 0xcac0e4820d06e6 0x2de101880e806f 0x61c1f783f10e49 0x26604c82ee8197) (w 0x1f9a0a4c14905e5 0x7720d5c32709ce 0x92c05bc3ed016e 0x10c04e8648836b)) (q (w 0x324a04ec4d90c12 0x246400641df8be2 0x142101c60903ef 0x8346054051826a) (w 0x92e33185e2826b 0x6ea135c00f1319 0x2c53141bb8016 0x76e00581da8503)))) (q (q (q (w 0x1faa122c00b0489 0x2c40142878016 0xa2e00582ba8513 0x3b2146c00b0a89) (w 0x2c17c40ed8016 0x95600582548523 0x3a2149c00b0c15 0x2c0ba40e98016)) (q (w 0xbe005802e82eb 0x52a108c00b0421 0x2c01a414b8016 0x136005804c806b) (w 0x682032c00b00c9 0x2c13441a18016 0x2f600580bc84d3 0x19d2077c00b01dd))) (q (q (w 0x2c01b42958016 0x2e005809c806f 0x19c204ec49704f9 0x10444054185830a) (w 0x7d608883bf03ea 0x253a14bc0950535 0x8428542998a52 0x114c1e481668043)) (q (w 0x144c4c98ac300fe 0x27dc4be871b00c6 0x1dc37486e70dd6 0xf2c19b4063843a) (w 0x223c0a9810903d2 0x3d44a7886f00ff 0x241a0b3c299109e 0x26044b08677026a))))))) (q (q (q (w 0x25e4373844b08a2 0x223c01181531802 0x213c07a8935129e 0x18c62c8958826b) (w 0x25e4225845112c2 0x8c0a983b5039a 0x253c4b28135111e 0xa6442780f5126a)) (q (w 0x7f426b889e80c7 0x1cc03b818b02ce 0x213c49a806300be 0x213c03f894e80c7) (w 0x1fe174896d10de 0x1bb40bb805f0905 0x54c14b8bdd0e8a 0x227c4478201085e))) (q (q (w 0x250c016895900de 0x136403f851d0a46 0x253c43780250212 0x160a012c063109e) (w 0x8c156407f8bde 0xf04427894f111e 0xf7c15341098532 0x159444f842f037e)) (q (w 0x42428e85231286 0x18c427894f09b2 0x6fc44f4025804a 0x3ec08889430213) (w 0x964278063004a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281348129),(1,1491011),(2,8322211925),(4,923325895078477957),(5,15503794366),(6,204),(8,69218825511269059859349636),(9,1671303),(10,828757448319205416),(11,1040457422231470120),(12,136353670103056),(14,10330573015638421454853),(16,1031441426414731384),(17,136349643374625),(18,136349643374645),(19,7969898772232433508497),(20,2040039),(21,689131016530862120),(22,15369674953),(23,117110337675417),(24,1031445275242766489),(25,9798992004),(26,8117540287061985271860),(27,127005874356264),(29,121),(30,614054530507155863850723778568),(31,136903425425480),(32,7379152540330889650201),(33,16779108542),(34,990904631118110877),(35,17614360242809067532637432951517421589),(36,7674638256168252833927),(38,1031410636598706216),(39,1035946675041525920),(40,959350843269857414),(41,974903),(43,1531271707766267929),(45,69520577260744911948415016),(50,1040432129504616488),(51,812120101089538250969568321543),(52,17614360255194815450199046304487841801),(53,217895582757060687011158106117),(54,16980582486),(55,14295834784),(57,9150485859658302169097),(60,59489605733910268203474826212166672452),(61,2072663),(62,86321931657268),(63,69219120677191388379717777),(65,84121834545192),(66,12214018071),(67,110510113611816),(68,3800421139085892427805),(69,84121834528808),(70,112713431982213),(71,110510113595432),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,4219236421937902848173483385454633),(77,900803498022608937),(78,3300654586388159899672982579552849538878341124),(79,900803494196871191),(80,2048751176628746425861783922286597),(84,125909249589285),(85,138554371768461),(86,144296839433664913013340230195304942870548),(87,26297272838396777641328665),(88,37782658488106155097006109),(91,3434472669205962391637121308944305590364061700),(92,19275895244974200466237708197312012308),(93,255041945365640239257001074710),(94,16846217424),(97,47522050948155554692703369871835144196),(98,96722847282313285153030176),(99,257522661258232982507327111193),(101,65803073630516355561479434714822656004),(102,7674750854405274304647),(104,6936804518167793008680),(105,8523368653936024232071),(106,7416311777694326096007),(107,26297272802364132197392413),(108,10330559527381406785553),(111,69520023849405603923410984),(112,828752501658509364),(113,6789226069126456344616),(114,262470492295739760873408970758),(115,4353679316419067682835),(116,1017928976788996268),(117,255042247154292218702101422087),(118,139102986289204),(119,828762948294066216),(120,127008962437172),(122,136352864346137),(123,828762948696899734),(126,905309847032332328),(129,2010713477733794357728998179068635011523182542116035436565),(131,2089330852023400122526418786836487),(132,1117009819066335352),(133,139103522332727),(138,567607605159135185196445648264706773909510),(141,828762948294066228),(142,20771337599837721755763337266649415684),(143,207993875794555023565875363844),(144,130855642464429),(145,84122639949876),(147,86321663205428),(148,6752314559432829083688),(149,117107988783156),(150,125907840139428),(151,116556286443604),(152,828753601908244520),(153,8449437548705657290792),(155,117108257234996),(156,86321663090740),(157,14295916748),(158,117111746928773),(159,117107988668468),(160,896320791733747847),(161,3800484190580992712726),(162,7822122130718134927413),(164,8449410521610939695156),(165,1130504673217904692),(166,95118829191208),(167,8052809885671217246535492279984153),(168,16710811720),(170,1031427681042202664),(171,255042247670922645007635742727),(173,421969743245000364900510564793079249813508),(174,89766579484054497595400233),(175,117112082899145),(176,846786653429897554816993058823),(178,74957828426544600848982069),(182,16711360552),(183,125907236134964),(185,11879686184),(186,12483698833),(188,19275672138467955724088101795205906440),(190,30528623955072463600427028),(193,136901613223976),(194,136903694671912),(195,6287839163020111044943508718927876),(197,11879456808),(198,125905892966440),(200,548888),(207,2072662),(208,472950223541218124266982146088),(209,257522661258232982507327135769),(212,16913170556),(213,1022575349041176426090508771347),(214,828760198978109492),(215,3800421132487614603289),(218,230483559269484421616885963490557091564296840524587012),(220,117111478526099),(221,12483674284),(222,14905446623357811671084),(223,117111747322004),(224,90718635196456),(225,391859900516835353),(226,101717107744808),(228,101717106917416),(230,3210062261837581508633),(231,100617059360808),(232,623988277066311086771828523061),(233,2535519096039289704697708442468372),(235,855785096552300596),(237,103915527053364),(238,1783483730783207455),(239,125907571703981),(241,8120885333),(250,27808540860928551230316552),(251,1949925),(257,1892581),(258,9335083946572208734248),(259,8458309563629885174702225714749481),(260,11363757363134139375636),(261,707144865486536744),(262,127005875298344),(263,91820295004200),(264,137454926880940),(265,100616522227752),(272,117108525670452),(273,881448370804924729788666847237),(274,16711606312),(275,10773132750418941878276),(276,124824837894019089818902550),(277,105015844151461),(278,101715093651496),(279,828759099600830504),(280,6789194543930004275240),(281,125905154768936),(282,16710533160),(283,846774597487591476),(284,125905692565556),(285,9150616450848994435111),(286,7416419880578057297960),(287,1026915284114505769),(290,12819292332),(291,846777896022474804),(293,31133086864869882583048217),(296,68623504908040331697814292930874253321),(297,1139547059999383672),(298,12819341489),(299,1035923583015108649),(300,797232803100098601),(301,7859218307790176133256),(302,386601978054487695099226113023435073650719),(303,8053940326),(304,257522661737848336671320621092),(306,828762946817654836),(307,217903138801741746367543582742),(308,12483698728),(309,8117288054694178029703),(310,1387177408398270484),(311,7969930299079226761256),(314,139103052660764),(315,120960574890144),(316,139102516781257),(317,136903694426164),(320,16845750444),(321,125908377247908),(322,8781573520375263109284),(323,139102718173332),(324,1139527817203187846),(325,7859141735599918260276),(326,6789185535630768283700),(327,16710942806),(328,13960208573),(329,105015240130715),(330,842274297670369446),(331,972888033585143848),(332,16644014200),(334,8412688192243150422164),(335,1769972931565568044),(341,139102449238040),(343,15348154988472316870729),(344,3247018808625449869320),(345,26296165957179614920155153),(347,31435318121604709032820753),(348,107598678058756990325628973),(352,119688268305299409180672066),(353,130870204740245898366582796),(356,15973613741),(357,1117002664724062233),(363,9150287705672744869909),(364,136353670201372),(366,9335169511115428651128),(370,10330573038178409824273),(371,1116958684124471319),(373,13134568225872584286281),(374,103916265185332),(375,7674566190327542120582),(376,1139547055905251448),(379,120959769190545),(381,16040190086),(384,1387137825308483604),(385,7379400274594278998037),(404,4827785440566825450830532121403400),(405,12282388532),(406,12550823988),(407,101715899752500),(413,1387141674136010772),(416,37782916756040584928862237),(417,1819512527802261548),(419,828759099466383400),(422,103914923008052),(423,101717107744820),(424,103916399468596),(425,1022420481855356980),(426,846777897297674292),(429,1022576255735541137062188507191),(431,255042247670882120309248696342),(432,1396149973036613654),(436,83568722632727),(447,828760199582089268),(448,76169374120717993496444980),(453,93091568025197764837515309),(454,8449437545957482864692),(456,138551150108725),(459,8412670108016457359385),(463,217895582757038166813528195080),(465,8744747601617900642452),(467,139104865648760),(470,8117504253867792375965),(471,9224227824150619832372),(473,10920940906132227260433),(474,84628054391834317617881113),(477,16913473660),(478,693321382779867170222953979929),(481,1135037963283595461),(487,139102516387892),(488,108202661339699891323461673),(490,954848892909838389),(495,972891882211803271),(496,117111142981785),(500,1130504672009945140),(505,160630559239959010684460686725998973337622),(508,130857387704520),(511,117111478526085),(512,1117018615159488632),(513,959379434061897780),(514,614073270037951501975567982621),(516,1135037413527748797),(518,262474421489161483201370275844),(519,45942428164172782036754456),(522,1460496914359107618120211330285572),(527,4280036485001132613657),(532,7969930299079092658311),(533,12618036865563303231561),(537,10268639318),(538,524947026748403106550892535833),(542,136903493345332),(547,1026937276696404100),(551,1135037413527888044),(557,855785096552194183),(560,217896187293743957072452698120),(561,15436669062),(564,1135034114992898252),(565,59157542141209536726412096308383391785),(567,56496409059768226784690631932992200786),(573,138546787024920),(574,2031702),(580,9187505485984052994132),(582,1040432681274720431),(584,84628054184645643940839441),(585,31435871735624142365597703),(587,2150190453584401461496005454520324),(588,15504023752),(595,2109586025132282222282367259844616),(598,16711606324),(606,118760745992328),(608,125358553669749),(610,3691192343),(611,257513593355233567821487407121),(613,8117540287062052216884),(614,8376927352196233098610075601387524),(619,7563957791726800871560),(621,31133049917325893372657672),(626,824254949345116212),(629,36876517584271886373928979),(630,116553869959193),(632,1031424930250530868),(634,84934307367558682077970452),(639,31133049917337438513209366),(641,10367601642015257993238),(642,2535563671855448907461402672087084),(644,824250001542791220),(650,83573018370182),(656,250090185208498719256916205588),(668,16711852233),(677,7859159753297231028276),(678,118761551667360),(679,14499438108649850052614),(682,26297272793355832021737497),(687,8117540287063797243956),(689,15385039468870591127572),(691,136903694671924),(694,386578382959305066761281567924922548912145),(695,7969952819276588228755),(707,15436906723),(711,20771540411556473721190558071649386516),(713,71334740861516989099909265),(715,136354274189432),(716,120960775823505),(719,462803294968578417144156475555498315423750),(727,136897251311640),(730,1253462),(731,136354274648184),(732,1121506268646277172),(733,136901412061238),(735,84930839253571485158678550),(743,1906517999721711573969727810007613245279563958229842255897),(747,125907840344240),(748,126456051982423),(762,16980426854),(765,10330573045875393896468),(771,201218077605934),(775,112710479192197),(776,9335169481973604876312),(778,972894628239089809),(790,107598235323386772274618404),(795,936859236700463240),(804,15503794352),(811,20771540411556473721195061671276757012),(827,1396163716932083743),(829,16980345005),(830,35666521794923948306251796),(833,89464237222577361335427080),(846,12544240881519320178708),(855,1787965337157812228),(856,1052281676603528315020660416529),(857,1751958533056086060),(858,1823994134176776196),(862,126034354072504369630814285),(864,3514653),(865,10330568541176254898196),(866,3547445),(868,31133566511758590756855849),(869,136347495424055),(870,108202919607636519910301769),(875,11474406286437831090198),(878,126033652970117782307250201),(881,139104865722488),(886,3514649),(887,3547417),(891,1121515616441270326),(892,3547421),(893,3383583),(894,19608161676624737146870827046683254806),(895,3514655),(900,120959769223321),(909,3481897),(911,3547433),(912,126941269622481847775969294),(928,18740564052032768300023828),(932,62870636653085369849487502),(936,3547447),(946,3547457),(958,3481929),(961,2109588500407897874208609993408520),(978,102763306808175503287689289),(994,1126024165750956215),(995,3481957),(1000,3449191),(1001,3481959),(1004,110514207752345),(1014,3209981195945246973981),(1024,118760746287240),(1027,3121473),(1035,1116994424628510761),(1036,419247152002633912475140212974033521770502),(1040,13208364209366676987945),(1103,16644669560),(1112,1396163716932059167),(1121,126033763704625420093005844),(1126,9150409303414520447096),(1147,93998484012079937745469490),(1159,126035128849273411341033549),(1164,15973785805),(1195,32702415023542671729326757736682564768141433520132),(1203,10920940921525658525704),(1210,3416421),(1214,3383639),(1215,2810185),(1216,3383607),(1229,287233222348656069942127542292),(1237,119307280253000),(1238,119305065267224),(1239,15973613677),(1241,2793793),(1242,16980418780),(1252,3416405),(1262,120959769247897),(1270,900803498021822473),(1275,3416373),(1294,3383655),(1303,2039897),(1304,9187433413538822389784),(1305,1121498015665127448),(1311,16980435134),(1313,11363716799950899028004),(1331,102762421323925919114084425),(1339,1035946675511304388),(1355,9150490359409638965264),(1358,65288783485265699161669767),(1359,2109588490735310590562870363340808),(1362,26297272838392927807021076),(1363,56829324605287432133439569433671172183),(1366,2352987321590326626475598363672596),(1370,84628054247701536751951879),(1371,1396163716931960863),(1372,16980492478),(1381,1126024165952250003),(1385,136902688047257),(1389,14942159953224739758086),(1392,2040009),(1398,15973589168),(1399,1368207),(1408,292188911514715843286486138900),(1411,2941269),(1412,896317493198864519),(1413,19275996696640531701773550594036367368),(1414,136354877857879),(1427,124523639479311455545344068),(1444,886400735498763035596462563366),(1450,130855843790957),(1457,13208332683068834390054),(1462,12618104419007823683606),(1463,16711614617),(1468,1040450274668380295),(1479,109963377180735),(1494,13208332683068297371689),(1502,19275672138467954986321925487148081172),(1505,103366958002694580072947734),(1506,886400735277397602011667947561),(1517,16644489335),(1518,11363649242107258052628),(1521,215421516141055859897210675204),(1523,84628054382809525573066757),(1529,107598678076773038438522948),(1533,2040021),(1536,10330573045875393896456),(1547,1819512527466668073),(1549,1671254),(1553,68916741670855888258367620),(1554,9150292209824074612856),(1562,26598397344524330000916488),(1566,16980287693),(1577,2039961),(1581,1396146123605008409),(1591,7969822188495894134932),(1603,13208620914545437368393),(1609,15839338672),(1614,110514073182344),(1639,16711606425),(1644,2393542236974973494869998593818644),(1646,15827837887833084313622),(1653,178283314408939000453610389508),(1664,15237406969484215246873),(1691,12618104419007823290390),(1692,419247151880939454853230208444748456411142),(1701,11437373172956055117849),(1708,93695551328666361425813529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8341bb812901c5 0x4940284063838a 0x161c3e281ba80a3 0x4ec30689b50cf6) (w 0x19fc51f8ab904a6 0x227a094c2dd187a 0x20aa09ac57d0956 0x6640ff80c38186)) (q (w 0xfac01289651242 0x3ec3a786ff02c6 0x290c15a826d0226 0x194c33b874b13ee) (w 0x1fb41df807b12da 0x30a09dc94f120e 0x944b289210122 0x1d3c37f816307d6))) (q (q (w 0x290c15a826d0226 0x194c33b874b13ee 0x1fb41df807b12da 0x2464a78907111e) (w 0x8540128189068d 0x19dc3a589f71486 0x227a061c907129e 0x4ec06181138a9a)) (q (w 0xbf44b686530122 0xefc44787ed00f6 0x9429b8907129e 0x159409a83e08123) (w 0x244061c86f03f6 0x250a048c0250a6e 0x253c49a809102ca 0x7ec25e4135920e)))) (q (q (q (w 0x2444a180d710de 0x150404b888f07d6 0x944a78907026a 0x35e10980e28123) (w 0x14dc0e2819d00a2 0x227a028c0250122 0x24402888cd027a 0xa940d94051804a)) (q (w 0x3e40cd81fb01de 0x49427781690666 0x71429b80510056 0x3092028c0250122) (w 0x21bc0fd819701ae 0x71403189610112 0x1444a180250122 0x227a06bc94f126a))) (q (q (w 0x2584044886f0c1e 0x24406b88cd00ca 0x24d40288943004a 0x4b40084065929e) (w 0x165c022889e8023 0x2244378011088e 0x3bc1bb8173041e 0x5a4199806312c2)) (q (w 0x250c032802b0116 0x7144a7893500a2 0x118a015c0250122 0x2440e28063047a) (w 0xac2a084d904de 0x8342314045804a 0x23340b580390262 0x25c400826f008a))))) (q (q (q (q (w 0x714015854109b2 0x20aa015c0250122 0x253c0ff888f0566 0x14dc089802b004a) (w 0x9429b80c3004a 0x59449a4039920e 0x253c01c8943120e 0x1d2402480ce8073)) (q (w 0x7441c882c70166 0x2244a1404583b2 0x944a7853700a3 0x1c5a031c93510de) (w 0x227a032c683040e 0x9403289590062 0x24d403a886f077e 0x144018c02b0616))) (q (q (w 0x172c437894f00c6 0x25842db802b126a 0x2584437894f00a2 0x4a41d34063926a) (w 0x7fc29b811280cb 0x18c41580510113 0x24d4012894f12c2 0x80c4ac405190de)) (q (w 0x24d401580310ba2 0x16dc012853700a2 0x80c4ac80b11286 0x25b443789350056) (w 0xc6028803900ca 0x138c28f89af0681 0x20ac26f80891286 0x25b402886090062)))) (q (q (q (w 0x944a7886f00ca 0x572018c039126a 0x1462e886830842 0x9f410b821b0369) (w 0x1c7c36284070766 0x172c21587ab0eca 0x1444ac849912c2 0x147429b894309c6)) (q (w 0x7cc44f84d30afa 0x259449080750616 0x194c49a802b129e 0x223c178896d0782) (w 0x146012803103f6 0xc5c0ba8aef0529 0x6540c9804901b6 0x227c05a8045184a))) (q (q (w 0x14441584df0b32 0xc401281fb05e2 0xc601885970072 0x51201cc405129d) (w 0xdd4321833302be 0x3ec0c7874107c6 0x16042e28956808b 0x2c340518457034a)) (q (w 0x72c2b681c712c2 0xfb450e86c10016 0x1cf43a283e307ce 0x15740508bdd0e82) (w 0x6fc4a184e3022e 0x2594490821d008a 0x25b41df81eb129e 0x227c04688cd00ca)))))) (q (q (q (q (q (w 0x223c015830b0072 0xe6012886f0062 0x2564218820314ed 0x942a0889f0072) (w 0x1f6201cc03109b2 0x1162a08203009e 0x1844b085c504fd 0x7741f186af0016)) (q (w 0x28c0d2830b080e 0x1b043af81cb038e 0x1d0c3a289f70e36 0x256410e80a10676) (w 0x12cc2718117008a 0x227c2a889430796 0x18444ee806f12da 0x259449081eb0072))) (q (q (w 0x11940158171129e 0x21bc0128031111e 0xf5402c80d48057 0x12ec25982ef004e) (w 0x7fc04482f7113e 0x1504015882b0126 0xae012803109b2 0xac01cc5970e11)) (q (w 0x1aa012c0250062 0x10cc422402b8436 0x11603689508063 0x12604780870065) (w 0x11c2027c5230171 0x2fec49c405184a2 0x92c4424061804a 0x18429680291292)))) (q (q (q (w 0x89447f4063804a 0x940a8802500c6 0x1c6c04e833e80c7 0x1ba4375821713ee) (w 0xc2c06c82b70056 0x172c296811103f2 0x17bc60d402b80ee 0x85436e841b0b4a)) (q (w 0x7c40c0839f0dd2 0xe5c2968077110a 0x13cc1e080630222 0x544012804500c2) (w 0x9341864061804a 0x101c1728d3916c6 0x1d74373873d0fa6 0xd0c6a582290e9a))) (q (q (w 0xc7c075845102b2 0x81427f827480c7 0xa40858bfb0bea 0x11940308159004a) (w 0x1ae5fd802480cb 0x1d7439e838b080d 0xfac441406d8452 0x1ad439a806300da)) (q (w 0x74c08680ff0a9e 0x194c0ac831f01d6 0x13b4228893f0782 0x1941dd806b127a) (w 0x18401280290006 0x24a4570802480c7 0x18e031806580d6 0x1b628e866b0049))))) (q (q (q (q (w 0x1ac47e406380c6 0x18e012822500c6 0x138c228808519b1 0x70c48185230222) (w 0x18403180290bb2 0x940e185bb004a 0x21ea03ac06100c6 0x1840e1807503e2)) (q (w 0x18e012822500c6 0x7bc42e8615103d 0x79c29a887b03d2 0xa45fd893c80eb) (w 0xac44414089804a 0x1144031807700d6 0x7d2044c0610112 0x7c42aa408f8aba))) (q (q (w 0xf0401280291112 0x2460448061000a 0x164a04ec2c90489 0x137c00685690bde) (w 0x222c443802b102a 0x54c20d840b10a6 0x23c04880bb009e 0x14088817d0782)) (q (w 0x18403b80890cb2 0x13e032802b80c6 0x1b0c13381150dd1 0x27c0ab80ad03e2) (w 0x24bc498890b1102 0xf0408884e302e2 0xac0278ae1000a 0x9403180610052)))) (q (q (q (w 0x20ea015c025145e 0x1534006404f844a 0x18e629884280c3 0x19603580250056) (w 0x194012816d081d 0x5b4027802b0062 0x1c82027c0250056 0x1f443018c170192)) (q (w 0x39435a8819016e 0xc8c24b81070b62 0xc0410484230c66 0x6444fb88c3067e) (w 0x141e084e30cb2 0x1144330884b00ca 0xa442485cb0062 0x1ae027802b004a))) (q (q (w 0x19a044c4e3055d 0x172c330816112fe 0x2d24138833c80cf 0x11c403c84c30c66) (w 0x1e9c3be87d308da 0x13dc033811d0856 0x27dc03581050232 0x15642a988310112)) (q (w 0x141e084e30cb2 0x1144330884b00ca 0xa442485cb0062 0x19e027802b004a) (w 0x18cc2bf80a90679 0x16b430081f680d7 0x1ac21587a70fa6 0x27dc4e484f90836))))))) (q (q (q (q (q (q (w 0x141e084e30cb2 0x172c01884510cc2 0x211c02780291092 0xac0328067004a) (w 0xc403284e3055e 0xac01280291092 0x1ac03386c880d7 0x19401280291092)) (q (w 0x314c027802b0062 0x9401585af004a 0xdca012c03b00da 0x9ac04c402b839e) (w 0x2542004c0b50012 0x134c006404f833e 0x2de421b803280cb 0x12629980491002))) (q (q (w 0x1bc0c5856f0401 0x19242998049001a 0x14dc0ff80608093 0x1ae01d829880cf) (w 0x2112036c0250469 0xec42740798b6a 0x4dc010889e811f 0x6f2010c03b004a)) (q (w 0x2461b083650486 0x227a010c021011d 0x9401d82330506 0x28e10189608133) (w 0x2a60d7849912c1 0x8423e89350132 0x116a056c03b005a 0x724117813104aa)))) (q (q (q (w 0xf2058c0250426 0x84165809900ee 0xb449a847d08a2 0x241c00080f112c2) (w 0x86012803b015a 0xb601285650abd 0xd7c319863507e5 0x8204cc4510492)) (q (w 0x22c06f402197f6 0x14022408b8066 0x210c5188b6e808b 0x250a056c0250042) (w 0x8405680b38076 0x2de01281ac815b 0x8da05cc02503ad 0x9412340bb804a))) (q (q (w 0x32601282208187 0x4aa067c0250245 0x9417640d5804a 0x366012813e81af) (w 0x89a06fc025065d 0x9419540e3804a 0x3ae012832c81cb 0x8e2077c02506a1)) (q (w 0x941a640f9804a 0x416012835481ff 0x28ca083c0251461 0x940ed410d804a) (w 0x44e01284ac8223 0xe0208ac02506fd 0x941f44117804a 0x476012811e8233))))) (q (q (q (q (w 0xe3208fc0250515 0x945f14123804a 0x4a601283ce824b 0x13c2095c02509c9) (w 0x94284412d804a 0x4d6012828c8263 0x159a076c02501d9 0x942a5413b804a)) (q (w 0x4fe0128264827b 0x16e2078c02501e1 0x9423d4145804a 0x55e012840282a3) (w 0xd3a093c025024d 0x9403e415d804a 0x4de012813680fb 0x4e20afc0250995))) (q (q (w 0x9413d4139804a 0x596012816e82c3 0x8ca0b3c0250305 0x941164169804a) (w 0x52e012814a82d7 0xd4a0b7c025075d 0x940e04173804a 0x6012800082ef)) (q (w 0xd20bec0250879 0x9408d4035804a 0x60601281c88237 0x3820a6c0250299) (w 0x9402640e1804a 0x60e012818c809b 0x4ca0aac02502a9 0x940684133804a)))) (q (q (q (w 0x3f601280fc81a3 0x52200ac0250029 0x9401b4149804a 0x5e0128016806f) (w 0x8415580050b69 0x18da012c0ad02a2 0xb9c4cd415189b2 0x78c2ae8151126a)) (q (w 0x3ec0b6807905b2 0x16c13480eb016e 0x3840458083068e 0x169c010816b009a) (w 0x213a026c1690ca2 0x13442281e300da 0x227a026c025015a 0x101c17e80838bae))) (q (q (w 0xe416c83c703da 0xfac55b89810eba 0x842a08161111e 0x3ae17380988117) (w 0x58449a85cb0a3e 0x172c07541518cc6 0x54428e85431356 0xc412486630116)) (q (w 0x2b4012804d0076 0x78c335884e804b 0x172c1b480988117 0x78c045851d135a) (w 0x2b40268025108a 0x314c05180258cc6 0xa4047404d8076 0x96012804d1092)))))) (q (q (q (q (q (w 0xca026c6d706c1 0x8c61a408b8272 0x24e204cc171111e 0x141455640a3886a) (w 0x2b61268651008e 0x1d740bf8415080d 0x260408781010dda 0xd945de80470e9e)) (q (w 0x18bc34486870cf2 0x3ae12783eb0ca2 0x4e60b48ae10801 0xb94415818b0305) (w 0x25845e187ab0dde 0x3d40ac84e3002e 0x1b44a1894f126a 0x13200bc0210272))) (q (q (w 0x253c0ac823b0d96 0x5c02980211286 0x2a449a404d95c2 0x118444240a9929e) (w 0x92444283eb098a 0x24ac4a4852d00ee 0x4e601480211272 0x22045c786d71ab1)) (q (w 0x14c01080a3035e 0x734444415182b2 0xa409c8151125e 0xec00b804d0152) (w 0x16fc1da4017804a 0x23fc43d8085004b 0x20ec28e86f709c6 0x1b4335890311fe)))) (q (q (q (w 0xec483802918a6 0x5e010801711fa 0x13642081451269 0x2a60d48045074d) (w 0x2a9209cc28f129d 0x1402380ad08ae 0x11e291815909c6 0x5c416c82d70b1d)) (q (w 0x138c29180a90ca2 0xec05440ad929e 0x4b40708032828b 0x38600b818102d2) (w 0x5a433380b1011e 0x3820a8c01702aa 0x5540b4884f0162 0x6040a8866d002e))) (q (q (w 0x44c4a140e1802e 0x54600b80210076 0x14742918185129d 0x49c0194161802e) (w 0x60409980e50246 0x5a42004123802e 0x4cc21589348267 0xb6402b879512fa)) (q (w 0x258427180b10246 0x5a40788021129e 0xec0b0801702aa 0x60433680e102a2) (w 0x8405940b1802e 0x3ec0a482d681c3 0x5a091c01701ca 0x77c00841338226))))) (q (q (q (q (w 0x46c07c8105058e 0x213c096815d119a 0x1e401080e103c6 0x4600b8113002e) (w 0x962041c03b0105 0x227c48c807f0c1a 0xec26c85970162 0x16fc1de407f8106)) (q (w 0x17ea041c153126a 0x1fc091816509ea 0x258429180ad0106 0x11f40a984e30076) (w 0x8405981450ca2 0x440b8801701e2 0x223a008c1330162 0x5c08980110076))) (q (q (w 0x35406c80328023 0x3640bb80b6802f 0x1fe093808a8043 0x8fa041c2b90619) (w 0x190c611408b822a 0x35601d89588163 0x31ba017c16b005d 0x5c14440d980fa)) (q (w 0x2724487859e81c3 0x7f400440f18c9e 0x80405f80cc8013 0x9e4070827702be) (w 0x4a449a84d90a66 0xe9c08580ed0cf6 0x2da05fc0110dc6 0x5fa045c0110116)))) (q (q (q (w 0x1a7205bc5230a06 0x157410f89c9024a 0x50c36482610f9e 0x55c00640cd87a2) (w 0x1acc38180e281c3 0x59c0b5884e81c7 0x35600880d481db 0x5ac09e80d10161)) (q (w 0x2ac06e40b18022 0x62c1e1861b05f6 0x13641008095052e 0x50c49a40958022) (w 0x36407e80b3028e 0x36642780ed005e 0x1024168844f0745 0x138466e40dd8022))) (q (q (w 0x1804366829d0faa 0x24d422885a7161a 0x37430980f98022 0x19449a80b10b86) (w 0x4dc447816301c2 0x213c48386850b02 0xec06a847d0a3a 0x1a840b7410b80d6)) (q (w 0xa040dd80ff0362 0x3c02c860d033a 0x120c231805b0786 0x25c26c826f002a) (w 0x42c059851f126a 0x3542d3851d01b2 0x3b423e806b0d0a 0x3e008803b109e)))))))) (q (q (q (q (q (q (q (w 0x5601d80e1109d 0x112c20d8229164d 0x9bc241816307d6 0x21bc2ae84d9111e) (w 0x2cc27180fd0a82 0x1ac3278097002a 0x213c483847d01aa 0x50a00ac00f0076)) (q (w 0x35401780b305ce 0x24d4427890708fa 0x31202cc03b002a 0x8a43ae806501f2) (w 0x3740b183eb03da 0x4dc29b80b1111e 0x213c48386850b02 0x21bc1e384510b86))) (q (q (w 0xec00a893500b2 0x354035847d001e 0x7c2f480e280b7 0x11c431682eb049a) (w 0xd6c3be87c716c6 0x13e43ca879b143a 0x2cc27184210aba 0x114402c886f00b6)) (q (w 0x3c00a89350b86 0x354035864f0b02 0x25942d3847d161a 0x4a007c03b120e) (w 0x6e40648033037e 0x10bc1ef401387fe 0x13640378095113e 0x2cc00ac6850026)))) (q (q (q (w 0x5c4035851d0a46 0x7e23e803b001e 0x1ac0b885330029 0x1a200ac03b001e) (w 0x259404c80af09d6 0x88c206405987d6 0x8a40d589750b52 0xc24203875d0ebe)) (q (w 0x23dc458405b8b02 0x16c034c047064a 0x1a1c2ac868d00b2 0x193c2c0868f0aa6) (w 0xfac0f884e302b2 0x1662d38b0d12ca 0x17c22589c908dd 0x2adc04c80af0e96))) (q (q (w 0x11a02dc3eb09c6 0x101a023c3b7078a 0x17a41848693100e 0x3ac02380690c9e) (w 0x193c2c0805900b6 0x7c4271846502b2 0x5405984d907d6 0x2594483800f003e)) (q (w 0x35403585a7161a 0x7e23e803b0006 0x62c10580ab1925 0x1a1400f882b152e) (w 0x54059841f10de 0x1ac327890708fa 0x4401d800f01aa 0x47200ac03b111e))))) (q (q (q (q (w 0x20a00fc1b701ce 0xf1c56d84070e6e 0xb940bd801f10de 0x1d7437387c3003a) (w 0xc0f883eb0452 0x2c34035864f0b02 0x5640a184930b4e 0xb2c22880c7049a)) (q (w 0x24d42e1847d001e 0xec48380d5002a 0x2b2a007c03b111e 0xaa00ac0330232) (w 0x760c080e507ee 0x41200ac0170029 0x12c122814d0342 0x54109837706e6))) (q (q (w 0x6040728021023e 0x4440614015803a 0x25c1a3401f80fe 0x2d8c5838a668043) (w 0xb1c01089350a3e 0x33c43780c30aba 0x84c0a68033026a 0x2334098811b0482)) (q (w 0x1400e89590302 0x161c00a80b309c6 0x227a010c0110b4e 0x11f44278021011a) (w 0x321a015c00f0076 0x51c3ca8131143a 0x24d428f814314ce 0x444437855d0056)))) (q (q (q (w 0x604427802101a2 0x138c002801d12b2 0xec00a80b308fa 0x442d38587001e) (w 0x534109801e8043 0x604072811b06ee 0x9a4118402b803a 0xdcc1fa8245029a)) (q (w 0x6040728213010e 0x256423e8143126a 0x161c00780150166 0x11e008803b0b4e) (w 0x534122816f0375 0xcc00f814b01e6 0x44401580470a2a 0x223c0a98171003a))) (q (q (w 0x8401d800f0302 0x1574580402b88fa 0x54c015886f05ae 0x2c344ac8655111e) (w 0x842918171000a 0x3c01d80150166 0x4423e85a70b0e 0x11640528cea8057)) (q (w 0x6940bc8517081a 0x24844b2815304ba 0x169c58689590caa 0x1e544be852309c6) (w 0x1e7c37c81cb038e 0x14437855d00ae 0x223c008817105ae 0xf1c00d800108ca)))))) (q (q (q (q (q (w 0x5dc00f886f000a 0x60400e802b000e 0x3c01d80150166 0x8423e85a70b0e) (w 0x108402840058022 0x1449a85c308a2 0x15c3ca879b0efa 0x1c0bb801f10de)) (q (w 0x11f401085230056 0x160400e80150166 0x60401d892112b2 0x169c2c3800f06b2) (w 0x2bb423440058022 0x1e008860900ca 0x38435182910161 0x14dc09b860900ca))) (q (q (w 0x213c01781370232 0xec002896101da 0x1cc1f58328801f 0xb2c0c5888f0046) (w 0x1ec02480070c12 0x2584483800f02e2 0x3e01d847d000a 0x21ba00ac0971939)) (q (w 0xfe437e817300fa 0xa440f98015126a 0x58c1f580430032 0xf0c44780bd0316) (w 0x25643048065000e 0x4bc483866512c2 0x11f400783a7000a 0x4401d884f01da)))) (q (q (q (w 0x20042bd81d4802b 0x3bc02f80730526 0x165c05583290d46 0x8c05e82690316) (w 0x1b2c16486130786 0x21bc3048065000e 0x540b8841f0a46 0x3c09783a70caa)) (q (w 0x2564483896108fa 0x1e00880050076 0x1c01d803712c1 0x2b4a002c06d000a) (w 0x2cc4218929020e 0xec070804c800f 0x205c321808a801f 0x14cc064802d07fe))) (q (q (w 0x19ac0474015800a 0x1c00788410a66 0x1f7c0d3829e800f 0x20845d6860703c2) (w 0x1d343a787d30dfe 0xbfc32489611ab2 0x25644b282fd060a 0x4400283eb02b2)) (q (w 0x34c00b8116801f 0x356418e89610016 0x101c3ae89811162 0x223c10083eb001e) (w 0x1bc0f384d90a66 0x5c405f896d078e 0x241c002853910de 0x205c00a847d0076))))) (q (q (q (q (w 0x1400381710a72 0x560be8108801f 0xa1200dc42f113d 0x37c44f86a102ea) (w 0x2c241fa824501ae 0x20400d825b0282 0x80401d8015002e 0x1c0b8806f0026)) (q (w 0x1e007817d01ca 0x1c01d8bfb1269 0x1c01f80b2800f 0x3e03180b2800f) (w 0x1d7410c821f0999 0x21bc1e38407098e 0x1744185816307d6 0x20ac44781e703f6))) (q (q (w 0x25644838bdb12da 0x19c143806112ca 0x1409b853718a6 0x2adc41840138022) (w 0x9241e887d70ea2 0x20ec42780291092 0x1e401d8013108e 0x440028007001e)) (q (w 0xd42bb80608027 0x3c0be808f0a6e 0x137c5aa400f8026 0x119c300882917e6) (w 0x2f1441082fd0616 0x25d438d87d304fa 0x30d462d874b0e9a 0x170c029807703e2)))) (q (q (q (w 0x251c027864f0492 0x4e44428011000a 0x734447401391fe 0x136a00acbfb000a) (w 0xa403a8903010a 0xec0098015120e 0x23f2009c00500ee 0x4c01d812f0146)) (q (w 0x14007800708ca 0x5617e81208027 0x1dc4b084510079 0x3a200dc00502fa) (w 0x9041318a9f002a 0x3431c863b154e 0x1430480e50086 0xdbc02e8016802b))) (q (q (w 0x26c08280bb0482 0x5d41158255153e 0x48422580c105fa 0x91444f803d03ca) (w 0x25f400a83e307ea 0x54c60086e70df6 0x3d400d8609111e 0xec4ac85d1129e)) (q (w 0x1dc0b8846502fa 0x40728007001e 0x3e00880050026 0x4c00784890165) (w 0x1e008800708ca 0x9cc0ad400f89e6 0xc440884013800a 0x182404e401583b2))))))) (q (q (q (q (q (w 0x2b2005c4d90016 0x3c003847d02a6 0x23341d680f6802f 0x134c3078569088e) (w 0x119401d815d113e 0x6e008800f01ca 0x61c2f482190d61 0x101c3ae87631302)) (q (w 0x15741e3830b0142 0x9a00ec007000a 0x12cc17780db00aa 0x24c17b889f0976) (w 0x7b400e801903fe 0x223c16c83eb02c6 0x25644b289ab0072 0x241c23e84e30152))) (q (q (w 0xec49a84d917b6 0x760088007001e 0x68c6ac84570b9d 0x1400385230b8a) (w 0xf1410c82c2803f 0x32c00980a70bd2 0x2f9c24887510da6 0x1eac600814f156a)) (q (w 0x126c44780230dce 0x1b2c44f8d011a6e 0x213c0ac841f0a46 0x19544908965003a) (w 0x241c054847d12b2 0x1c0028bdb0076 0x11aa009c011001e 0x27244ba88b10c66)))) (q (q (q (w 0x2db43d587a30ea2 0xec4ac888f02c6 0x14003851f09c6 0x241c5ed80130022) (w 0x1c01d80a908fa 0x26cc2034013801e 0x185c07d82fd0a02 0xf8c3508a9d0836)) (q (w 0x2e412b84290bee 0x2334095813101ee 0xf1c2ae889f011a 0x26ac0ae803905b2) (w 0x138c05489590caa 0x136400080e508fa 0x4c01d89350016 0x440078005000e))) (q (q (w 0x2d400a84d6803b 0x1c407d801903fa 0x2dc33e856900be 0xec4478153113e) (w 0x11f40058b0d0002 0x2e0038005001e 0x213c0058017111d 0xec0098935003a)) (q (w 0x5614082108017 0x48416282c70209 0x2584304848d002a 0xb642ae86c9113e) (w 0x2a44ac815d0036 0x1c23e80e50076 0x56008800f000a 0x1df434e87a50205))))) (q (q (q (q (w 0x1ba437586bd1392 0x223c0a983bd0f06 0x147c00a884f00ee 0x2c23284210ba2) (w 0x11f405480130002 0xec4b289591242 0x1c002800f0022 0x251c57080408017)) (q (w 0x1400586670062 0x24b2009c011000e 0x314c42381af15c2 0x4c005802912a6) (w 0x2a00ac0050022 0x314c005401795c2 0xd6400180cc8033 0x1400385c50492))) (q (q (w 0x2e3c0f8801e8037 0x5c02689311102 0xd6400180530cce 0x11400980150036) (w 0x24200dc0070016 0x1d2c38b89670686 0x1ad435782c101e2 0x404087844d08a6)) (q (w 0x174403b8521094e 0x14c27180450842 0x97c00a83590006 0x21240ac85230cce) (w 0x2c014801b18a6 0xe00380050026 0x6c0018017125d 0x92001c00b0052)))) (q (q (q (w 0x211c496888702a6 0x4ec66780170a3a 0x4c271800b1202 0x1c00880050006) (w 0x3ec2b18088802b 0x147c0a18147027e 0x199c026810d1076 0xc00b80190016)) (q (w 0x6e0038013002a 0x108403b868d1615 0x11426086c908a2 0x542c085c50016) (w 0x14009801b0a46 0x27c008800f000e 0x7600980170032 0x3433e80fb0011))) (q (q (w 0x26003800509be 0x3600585750275 0x3400489ed016d 0xc00b88fb0002) (w 0x1600380050026 0x1443183030cad 0x740a188fb0002 0x5c00c801b0a46)) (q (w 0x2c02284c1002a 0x4c330800309c6 0x6008800f000e 0xc00081131205) (w 0xb0052 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h111 h112 h116 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3871,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z824 u79 79) u96 96),(R u64 (R u32 Z1621 32) 64),Z2806⟩,⟨⟨Z174,(R Z3969 u79 79),Z174,Z174⟩,Z1016,(R Z1869 u116 116),(R u121 Z3138 121)⟩,⟨⟨Z463,Z4057,Z463,Z463⟩,Z1188,Z2142,Z3467⟩,⟨(R Z591 u28 28),Z1424,(R u57 Z2490 57),Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1726,(R u57 Z2917 57)⟩,⟨⟨Z258,Z3991,Z258,Z258⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z486,Z4097,Z486,Z486⟩,(R u57 Z1242 57),Z2226,Z3517⟩,⟨Z617,(R u21 Z1464 21),(R (R Z2591 u116 116) u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3928,(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,Z1759,(R u121 Z2943 121)⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z3337⟩,⟨⟨Z506,Z4119,Z506,Z506⟩,(R Z1312 u28 28),(R u112 Z2267 112),Z3566⟩,⟨Z687,(R u32 Z1513 32),Z2649,Z3774⟩⟩,⟨⟨⟨Z147,Z3948,Z147,Z147⟩,Z972,(R (R Z1813 u103 103) u107 107),(R u57 Z3013 57)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R u21 Z1141 21),Z2064,Z3425⟩,⟨⟨Z530,Z4151,Z530,Z530⟩,(R Z1362 u28 28),(R u112 Z2366 112),Z3616⟩,⟨(R Z747 u47 47),(R Z1550 u96 96),(R u101 (R u85 Z2745 85) 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),Z1659,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z178,(R Z3974 u79 79),Z178,Z178⟩,Z1036,(R u37 Z1875 37),(R u64 Z3162 64)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,(R u32 Z1196 32),(R Z2166 u122 122),Z3496⟩,⟨Z597,Z1434,Z2541,Z3666⟩⟩,⟨⟨⟨Z61,(R Z3908 u107 107),Z61,Z61⟩,Z906,Z1734,(R u57 Z2922 57)⟩,⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1065 85),(R u37 Z1913 37),Z3317⟩,⟨⟨Z492,Z4103,Z492,Z492⟩,Z1256,Z2233,Z3525⟩,⟨Z622,(R u85 Z1481 85),Z2604,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,Z1763,(R u57 Z2948 57)⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,(R u85 Z1106 85),Z2011,Z3351⟩,⟨⟨Z513,(R Z4126 u107 107),Z513,Z513⟩,Z1326,(R u37 Z2284 37),Z3572⟩,⟨Z695,Z1518,Z2656,Z3782⟩⟩,⟨⟨⟨Z152,Z3953,Z152,Z152⟩,Z985,Z1822,(R Z3076 u28 28)⟩,⟨⟨(R u1 Z417 1),(R Z4040 u107 107),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1154,(R u57 Z2076 57),Z3433⟩,⟨⟨Z541,Z4158,Z541,Z541⟩,(R Z1366 u28 28),(R u112 Z2370 112),Z3632⟩,⟨Z778,(R u32 Z1558 32),Z2771,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3892,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),(R u120 Z2889 120)⟩,⟨⟨Z184,(R Z3979 u79 79),Z184,Z184⟩,(R Z1040 u116 116),(R u37 Z1885 37),Z3178⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,(R u120 Z1218 120),(R Z2191 u47 47),Z3505⟩,⟨Z605,(R Z1441 u96 96),Z2563,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3919 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1750,(R u57 Z2926 57)⟩,⟨⟨Z286,Z4001,Z286,Z286⟩,(R u85 Z1073 85),(R u101 Z1935 101),Z3322⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,(R u121 Z1274 121),Z2243,Z3539⟩,⟨(R (R (R Z666 u69 69) u79 79) u109 109),Z1500,Z2618,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,Z957,Z1773,(R u57 Z2952 57)⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,(R u85 Z1111 85),(R u120 Z2049 120),Z3373⟩,⟨⟨Z518,(R Z4131 u107 107),Z518,Z518⟩,(R Z1337 u122 122),Z2329,Z3579⟩,⟨Z719,Z1533,Z2663,Z3787⟩⟩,⟨⟨⟨Z158,Z3959,Z158,Z158⟩,Z992,Z1842,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1159 85),(R (R Z2112 u107 107) u109 109),Z3445⟩,⟨Z565,Z1384,Z2374,Z3641⟩,⟨(R u32 Z783 32),Z1570,(R u120 Z2792 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z896,(R u101 (R u65 Z1704 65) 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z191,Z3984,Z191,Z191⟩,(R u21 Z1048 21),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,(R u120 Z1227 120),(R Z2195 u47 47),Z3510⟩,⟨Z613,(R u21 Z1452 21),Z2567,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,Z1754,(R u121 Z2939 121)⟩,⟨⟨Z291,Z4006,Z291,Z291⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z3327⟩,⟨⟨Z502,(R Z4114 u107 107),Z502,Z502⟩,Z1296,Z2263,Z3559⟩,⟨Z677,Z1507,(R (R Z2642 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,Z1785,(R u57 Z2956 57)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u21 Z1130 21),(R u120 (R u112 Z2054 112) 120),Z3403⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,Z1341,Z2346,Z3606⟩,⟨Z723,Z1545,(R u37 (R u21 Z2719 21) 37),Z3810⟩⟩,⟨⟨⟨Z163,(R Z3964 u79 79),Z163,Z163⟩,(R Z1011 u28 28),(R Z1865 u116 116),(R u57 Z3112 57)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R u85 Z1170 85),Z2138,Z3458⟩,⟨Z587,(R Z1392 u123 123),(R u112 (R u111 Z2466 111) 112),Z3652⟩,⟨(R u32 Z794 32),(R (R Z1600 u79 79) u96 96),Z2796,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3872,(R u1 Z7 1),(R u1 Z7 1)⟩,Z830,(R u64 (R u32 Z1622 32) 64),Z2825⟩,⟨⟨Z175,(R Z3970 u79 79),Z175,Z175⟩,Z1018,(R Z1870 u116 116),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z466,Z4058,Z466,Z466⟩,(R u32 Z1190 32),Z2143,Z3488⟩,⟨Z592,Z1428,Z2511,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1727,(R u57 Z2918 57)⟩,⟨⟨Z261,Z3992,Z261,Z261⟩,(R u85 Z1061 85),(R u37 Z1910 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z488,Z4098,Z488,Z488⟩,(R u57 Z1245 57),Z2227,Z3519⟩,⟨Z618,(R u21 Z1467 21),(R Z2592 u122 122),Z3718⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,Z941,Z1760,(R u121 Z2944 121)⟩,⟨⟨Z305,Z4013,Z305,Z305⟩,Z1102,(R u37 Z1961 37),Z3338⟩,⟨⟨Z507,Z4121,Z507,Z507⟩,Z1313,(R u112 Z2268 112),Z3568⟩,⟨Z689,(R u32 Z1514 32),Z2650,Z3775⟩⟩,⟨⟨⟨Z149,Z3949,Z149,Z149⟩,Z980,(R (R Z1817 u103 103) u107 107),(R u57 Z3014 57)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3427⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R Z1363 u28 28),(R u112 Z2367 112),Z3617⟩,⟨(R Z748 u47 47),Z1553,(R u101 (R u85 Z2746 85) 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120)⟩,⟨⟨Z181,(R Z3975 u79 79),Z181,Z181⟩,(R Z1037 u116 116),(R u37 Z1876 37),Z3166⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,(R u32 Z1199 32),(R Z2167 u122 122),Z3498⟩,⟨Z600,Z1435,Z2551,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,Z1735,(R u57 Z2923 57)⟩,⟨⟨(R Z271 u5 5),Z3996,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z3318⟩,⟨⟨Z495,(R Z4104 u107 107),Z495,Z495⟩,(R u121 Z1265 121),Z2237,Z3528⟩,⟨(R Z640 u5 5),(R u85 Z1482 85),Z2610,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,Z1765,(R u57 Z2949 57)⟩,⟨⟨(R Z323 u5 5),Z4020,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1107 85),Z2024,Z3352⟩,⟨⟨Z515,(R Z4127 u107 107),Z515,Z515⟩,Z1328,(R u37 Z2285 37),Z3574⟩,⟨Z697,Z1519,Z2657,Z3783⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,Z988,Z1828,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1156 85),(R u57 Z2080 57),Z3436⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1367,(R u112 Z2371 112),Z3635⟩,⟨Z779,(R u32 Z1559 32),(R Z2777 u56 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z185,Z3981,Z185,Z185⟩,(R Z1041 u116 116),(R u37 (R Z1888 u5 5) 37),Z3183⟩,⟨⟨Z476,(R Z4083 u107 107),Z476,Z476⟩,Z1220,(R Z2192 u47 47),Z3506⟩,⟨Z606,(R Z1445 u96 96),Z2564,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,Z1751,(R u57 Z2927 57)⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z3323⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R u121 Z1277 121),(R u112 Z2260 112),Z3543⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),(R u32 Z1501 32),Z2619,Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3940 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,Z1774,(R u57 Z2953 57)⟩,⟨⟨Z377,(R Z4024 u107 107),Z377,Z377⟩,(R u85 Z1112 85),(R u120 (R u112 Z2051 112) 120),Z3375⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R Z1338 u122 122),Z2335,Z3596⟩,⟨Z720,Z1536,Z2667,Z3789⟩⟩,⟨⟨⟨Z159,(R Z3961 u79 79),Z159,Z159⟩,Z995,Z1843,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4047,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),Z2117,Z3452⟩,⟨Z566,(R Z1389 u123 123),Z2375,Z3642⟩,⟨(R u32 Z785 32),(R Z1579 u63 63),(R u120 Z2793 120),Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z897,Z1712,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z192,Z3985,Z192,Z192⟩,(R u21 Z1050 21),Z1905,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,(R Z1229 u96 96),(R Z2196 u47 47),Z3512⟩,⟨Z614,(R u21 Z1456 21),Z2586,Z3712⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,Z929,Z1755,(R u121 Z2940 121)⟩,⟨⟨Z293,Z4007,Z293,Z293⟩,(R u21 Z1081 21),(R u101 Z1940 101),Z3328⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,(R Z1309 u28 28),Z2264,Z3560⟩,⟨Z678,Z1510,(R (R Z2644 u116 116) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1788,(R u57 Z3001 57)⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R u21 Z1131 21),(R u112 Z2055 112),Z3412⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,Z1353,Z2347,Z3613⟩,⟨Z736,Z1546,(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩,⟨⟨⟨Z164,(R Z3965 u79 79),Z164,Z164⟩,(R Z1013 u28 28),Z1866,(R u57 Z3124 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R u85 Z1171 85),Z2139,Z3460⟩,⟨(R Z588 u28 28),(R Z1393 u123 123),(R u112 (R u111 Z2468 111) 112),Z3653⟩,⟨(R u112 Z816 112),(R u32 Z1609 32),Z2797,Z3865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R u64 (R u32 Z1626 32) 64),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z176,(R (R Z3971 u79 79) u107 107),Z176,Z176⟩,Z1020,(R u37 Z1873 37),Z3158⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,(R u32 Z1193 32),Z2161,Z3491⟩,⟨Z595,Z1429,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1729,(R u57 Z2920 57)⟩,⟨⟨Z262,Z3993,Z262,Z262⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z489,Z4099,Z489,Z489⟩,(R u57 Z1248 57),Z2231,Z3521⟩,⟨Z619,Z1470,(R (R Z2593 u116 116) u122 122),Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3930 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z943,Z1761,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z308,Z4014,Z308,Z308⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z3339⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,(R Z1314 u28 28),Z2269,Z3569⟩,⟨Z690,(R u32 Z1515 32),Z2651,Z3776⟩⟩,⟨⟨⟨Z150,Z3950,Z150,Z150⟩,Z982,Z1818,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3428⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R Z1364 u28 28),(R u112 Z2368 112),Z3619⟩,⟨(R Z749 u47 47),(R u32 Z1554 32),Z2753,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z182,(R Z3976 u79 79),Z182,Z182⟩,(R Z1038 u116 116),(R u37 Z1879 37),(R u64 Z3172 64)⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R Z1205 u56 56),(R Z2168 u122 122),Z3500⟩,⟨Z602,Z1436,Z2557,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1737,(R u57 Z2924 57)⟩,⟨⟨(R Z272 u5 5),(R Z3997 u107 107),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1068 85),(R u101 Z1933 101),Z3319⟩,⟨⟨Z496,Z4106,Z496,Z496⟩,(R u121 Z1268 121),Z2238,Z3531⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),Z2615,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,Z1770,(R u57 Z2950 57)⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,(R u85 Z1108 85),(R (R Z2035 u48 48) u56 56),Z3353⟩,⟨⟨Z516,(R Z4128 u107 107),Z516,Z516⟩,Z1331,(R u37 Z2296 37),Z3577⟩,⟨Z709,Z1525,Z2661,Z3784⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,Z989,Z1839,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z429,Z4043,Z429,Z429⟩,(R u85 Z1157 85),(R u57 Z2083 57),Z3437⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4165,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1372,Z2372,Z3637⟩,⟨(R u32 Z780 32),(R u32 Z1561 32),(R u120 Z2790 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3897 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,(R u101 (R u65 Z1698 65) 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z186,Z3982,Z186,Z186⟩,(R u21 Z1044 21),(R u101 Z1890 101),Z3194⟩,⟨⟨Z477,(R Z4084 u107 107),Z477,Z477⟩,(R u120 Z1221 120),(R Z2193 u47 47),Z3508⟩,⟨Z607,(R Z1446 u96 96),Z2565,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,Z925,Z1752,(R u57 Z2928 57)⟩,⟨⟨Z288,Z4003,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z3325⟩,⟨⟨Z500,Z4111,Z500,Z500⟩,Z1288,(R u112 Z2261 112),Z3546⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),(R u32 Z1503 32),Z2639,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,Z1775,(R u57 Z2954 57)⟩,⟨⟨Z378,Z4026,Z378,Z378⟩,Z1128,(R u112 Z2052 112),Z3390⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,(R Z1339 u122 122),Z2336,Z3601⟩,⟨Z721,Z1543,(R u37 (R u21 Z2710 21) 37),Z3791⟩⟩,⟨⟨⟨Z160,(R Z3962 u79 79),Z160,Z160⟩,Z996,Z1844,Z3105⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1167 85),Z2128,Z3454⟩,⟨Z567,(R Z1390 u123 123),(R u112 (R u111 Z2462 111) 112),Z3645⟩,⟨(R u32 Z789 32),(R u127 Z1592 127),(R u120 Z2794 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,Z898,Z1723,(R u57 Z2914 57)⟩,⟨⟨Z193,Z3986,Z193,Z193⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,Z1235,Z2223,Z3514⟩,⟨Z615,(R u21 Z1458 21),(R (R Z2588 u116 116) u122 122),Z3713⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z930,Z1756,(R u121 Z2941 121)⟩,⟨⟨(R Z294 u69 69),Z4008,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z3331⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,(R Z1310 u28 28),Z2265,Z3563⟩,⟨Z681,(R u32 Z1511 32),(R (R Z2645 u116 116) u123 123),Z3765⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,Z970,Z1791,(R u57 Z3002 57)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u21 Z1133 21),(R u120 Z2056 120),Z3417⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1355,Z2348,Z3614⟩,⟨Z741,(R Z1547 u96 96),(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩,⟨⟨⟨Z165,(R Z3967 u79 79),Z165,Z165⟩,(R Z1014 u28 28),(R Z1867 u116 116),(R Z3129 u63 63)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,Z1182,Z2140,Z3463⟩,⟨(R Z589 u28 28),Z1422,(R (R u112 Z2487 112) u128 128),Z3656⟩,⟨(R u112 Z818 112),(R u64 (R u32 Z1610 32) 64),Z2799,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R u32 (R Z1627 u28 28) 32),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z177,(R Z3973 u79 79),Z177,Z177⟩,Z1026,(R u37 Z1874 37),(R u64 Z3161 64)⟩,⟨⟨Z470,Z4062,Z470,Z470⟩,Z1194,(R Z2164 u122 122),Z3495⟩,⟨Z596,Z1430,Z2537,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1732,(R u57 Z2921 57)⟩,⟨⟨(R Z269 u5 5),Z3994,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1064 85),(R u37 Z1912 37),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,(R u57 Z1251 57),Z2232,Z3524⟩,⟨Z621,(R u85 Z1475 85),Z2594,Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,Z944,Z1762,(R u57 Z2947 57)⟩,⟨⟨Z309,Z4017,Z309,Z309⟩,(R u85 Z1104 85),(R u37 Z1971 37),Z3341⟩,⟨⟨Z512,(R Z4125 u107 107),Z512,Z512⟩,Z1325,(R Z2273 u107 107),Z3570⟩,⟨Z694,(R u32 Z1516 32),Z2655,Z3780⟩⟩,⟨⟨⟨Z151,(R Z3951 u107 107),Z151,Z151⟩,Z983,Z1820,Z3052⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3432⟩,⟨⟨Z533,Z4157,Z533,Z533⟩,(R Z1365 u28 28),(R u112 Z2369 112),Z3620⟩,⟨Z777,(R u32 Z1556 32),Z2770,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),(R u127 Z2850 127)⟩,⟨⟨Z183,(R Z3978 u79 79),Z183,Z183⟩,(R Z1039 u116 116),(R u37 Z1880 37),(R u64 Z3174 64)⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,(R u120 Z1215 120),(R Z2169 u122 122),Z3501⟩,⟨Z603,Z1440,Z2562,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1749,(R u57 Z2925 57)⟩,⟨⟨Z284,(R Z3998 u107 107),Z284,Z284⟩,(R u85 Z1069 85),(R u101 Z1934 101),Z3321⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,(R u121 Z1271 121),Z2239,Z3534⟩,⟨(R Z644 u5 5),Z1496,Z2616,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,Z1771,(R u57 Z2951 57)⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z4022,(R (R (R Z352 u69 69) u79 79) u103 103),(R (R (R Z352 u69 69) u79 79) u103 103)⟩,(R u85 Z1109 85),(R u112 Z2048 112),Z3359⟩,⟨⟨Z517,(R Z4130 u107 107),Z517,Z517⟩,(R Z1336 u122 122),(R Z2299 u47 47),Z3578⟩,⟨Z718,Z1532,Z2662,Z3786⟩⟩,⟨⟨⟨Z157,Z3958,Z157,Z157⟩,Z990,Z1840,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4044,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3439⟩,⟨(R (R Z564 u79 79) u107 107),Z1373,Z2373,Z3639⟩,⟨Z782,Z1565,(R u120 Z2791 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z187,Z3983,Z187,Z187⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,(R u120 Z1224 120),Z2194,Z3509⟩,⟨Z612,(R u21 Z1449 21),Z2566,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1753,(R u57 Z2929 57)⟩,⟨⟨Z289,Z4004,Z289,Z289⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z3326⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,Z1294,(R u112 Z2262 112),Z3550⟩,⟨Z671,(R u32 Z1504 32),(R (R Z2641 u116 116) u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1782,(R u57 Z2955 57)⟩,⟨⟨Z396,Z4027,Z396,Z396⟩,Z1129,(R u120 Z2053 120),Z3399⟩,⟨⟨Z521,Z4143,Z521,Z521⟩,(R Z1340 u122 122),Z2339,Z3603⟩,⟨Z722,Z1544,(R u37 (R u21 Z2716 21) 37),Z3792⟩⟩,⟨⟨⟨Z161,(R Z3963 u79 79),Z161,Z161⟩,(R Z1010 u28 28),Z1849,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),Z2135,Z3456⟩,⟨(R Z586 u28 28),(R Z1391 u123 123),(R u112 (R u111 Z2465 111) 112),Z3651⟩,⟨(R u32 Z791 32),(R u127 Z1597 127),(R u120 Z2795 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1724,(R u57 Z2916 57)⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u127 Z3252 127)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,(R u57 Z1239 57),Z2225,Z3515⟩,⟨Z616,(R u21 Z1462 21),(R (R Z2589 u116 116) u122 122),Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,Z932,Z1758,(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4011,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),Z1957,Z3335⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,(R Z1311 u28 28),(R u112 Z2266 112),Z3564⟩,⟨Z684,(R u32 Z1512 32),(R Z2646 u123 123),Z3773⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,Z971,Z1801,(R u57 Z3003 57)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R u21 Z1140 21),(R u120 (R u112 Z2057 112) 120),Z3424⟩,⟨⟨Z528,Z4149,Z528,Z528⟩,Z1358,(R Z2353 u48 48),Z3615⟩,⟨Z745,(R Z1548 u96 96),(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩,⟨⟨⟨Z173,(R Z3968 u79 79),Z173,Z173⟩,(R Z1015 u28 28),(R Z1868 u116 116),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z462,(R Z4055 u107 107),Z462,Z462⟩,(R u32 Z1187 32),Z2141,Z3465⟩,⟨(R Z590 u28 28),Z1423,Z2488,Z3658⟩,⟨(R u112 Z821 112),(R u32 Z1614 32),Z2804,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
